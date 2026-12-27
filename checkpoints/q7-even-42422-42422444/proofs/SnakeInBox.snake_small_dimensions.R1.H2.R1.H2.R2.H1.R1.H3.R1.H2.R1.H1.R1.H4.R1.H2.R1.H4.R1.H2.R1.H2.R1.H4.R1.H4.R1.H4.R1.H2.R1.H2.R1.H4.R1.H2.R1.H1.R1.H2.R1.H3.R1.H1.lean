import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s33274 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 34637770743847) (lf 7526983229984559317008) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854107422429315212) (lf 1157532865903755278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17047617710) (lf 945846087204503578) (lf 17047617710) (lf 17047617710))) (node (node (lf 7527046286980976582788) (lf 1134996725959720976) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825655861) (lf 7527109337371195686940) (lf 3825655861) (lf 3825655861)) (node (lf 12544200349672429731908) (lf 141300800765994) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144050661371592886) (lf 7748380198661611896868) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14362787992) (lf 819747502097350696) (lf 14362787992) (lf 14362787992)) (node (lf 4228341815) (lf 9372080988917983051816) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 882780298319118344) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114816735) (lf 9076861025044543668262) (lf 17114816735) (lf 17114816735))) (node (node (lf 1368103) (lf 981886984287633466) (lf 1368103) (lf 1368103)) (node (lf 113263121064130) (lf 9298239979323086733370) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587295) (lf 9224254819355742208012) (lf 17114587295) (lf 17114587295)) (node (lf 3162411) (lf 9224281871739832057924) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3211639) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 9371765723749927010320) (lf 3288702993) (lf 3288702993)) (node (lf 13893198023) (lf 141300532297754) (lf 13893198023) (lf 13893198023)) (node (lf 16577896691) (lf 107756703268890) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206245908618) (lf 981874339165716504) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622837) (lf 9150566931048665137180) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 135250735710258) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 1107975676205875236) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6107144219) (lf 954857689941966892) (lf 6107144219) (lf 6107144219)) (node (lf 12819226783) (lf 9371900847131911159852) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 8707502790911056789516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 909835981346619434) (lf 3252619) (lf 3252619))) (node (node (lf 10920724719606218145828) (lf 954875282128011340) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14564270279) (lf 9372081009808703979598) (lf 14564270279) (lf 14564270279)) (node (lf 1810641) (lf 9224470992137856385036) (lf 1810641) (lf 1810641)) (node (lf 3359031) (lf 9076861042636729712710) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294115631236) (lf 3391869) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3959857203) (lf 6862900447727854010392) (lf 3959857203) (lf 3959857203)) (node (lf 7583965261) (lf 1157532867380150308) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028053) (lf 891820483057057818) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697059465) (lf 954852741669879836) (lf 114908697059465) (lf 114908697059465)) (node (lf 94905178124558541550665770) (lf 8043600158137004769310) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967038151) (lf 1157540566243360838) (lf 14967038151) (lf 14967038151)) (node (lf 1144052860663316666) (lf 9224434976534976888868) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696870927) (lf 1116988376039227438) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 9297996781644673400884) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 7231862344203410636812) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 1126034055449444394) (lf 3375377) (lf 3375377))) (node (node (lf 32438747504683) (lf 1080980469741125716) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982156300482) (lf 141298384551969) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16712081609) (lf 747675606824828942) (lf 16712081609) (lf 16712081609)) (lf 3162439))) (node (node (node (lf 95117487743115) (lf 878288798419763216) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098981675520925860) (lf 6346391615862070296604) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 891803996489564198) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 1107996566926999578) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295670937) (lf 918823944785068062) (lf 14295670937) (lf 14295670937)) (node (lf 8389107765) (lf 9150512888952648220702) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 630578717978099720) (lf 14564384969) (lf 14564384969)) (node (lf 139104664527069) (lf 7748515307749944885286) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319065) (lf 900819991971561526) (lf 1319065) (lf 1319065)) (node (lf 178125984563269) (lf 9372062982216054931510) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087583) (lf 909804095509184524) (lf 6376087583) (lf 6376087583)) (node (lf 3522845) (lf 1098989367538040882) (lf 3522845) (lf 3522845))) (node (node (lf 90673421238059478307602444) (lf 1144046259834699888) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082829) (lf 1157515273583230988) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639371844329504812) (lf 8707745986390446866446) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3424597)))) (node (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 9150296708473952649232) (lf 11879702695) (lf 11879702695)) (node (lf 43435743043599) (lf 1157562552718147598) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 1125990074983677978) (lf 1974385) (lf 1974385))) (node (node (lf 43433863553039) (lf 774708756306296856) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639465) (lf 9150422815860589019164) (lf 3825639465) (lf 3825639465)) (node (lf 14564368595) (lf 141303619682346) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445950812216) (lf 891802890870800420) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774792) (lf 981877088682983464) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228309023) (lf 9150404810258172526636) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694811) (lf 1107960283043086344) (lf 67626072694811) (lf 67626072694811)) (node (lf 17114783935) (lf 108856349179946) (lf 17114783935) (lf 17114783935))) (node (node (lf 1324087980348211239) (lf 1135009371618508858) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535120453701) (lf 9372080998813587701818) (lf 44535120453701) (lf 44535120453701)) (node (lf 778273) (lf 9224263826554996965388) (lf 778273) (lf 778273)) (node (lf 3309867) (lf 9224317900536851087428) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 8855274904083629555728) (lf 7583703057) (lf 7583703057)) (node (lf 13893197967) (lf 141301337702426) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 129749620178970) (lf 16577880275) (lf 16577880275))) (node (node (lf 927837191354310794) (lf 1144003925751349272) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 141304022384690) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702428837122097210) (lf 8707745998485074772004) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 50031738740763) (lf 1116987276527599660) (lf 50031738740763) (lf 50031738740763)) (node (lf 516145) (lf 9372062976718496792620) (lf 516145) (lf 516145)) (node (lf 1126020867820241098) (lf 76968632729612) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3449251) (lf 1107994367903711274) (lf 3449251) (lf 3449251))) (node (node (lf 101716168335525) (lf 1117004868713644108) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490495625) (lf 9372026971011221946454) (lf 13490495625) (lf 13490495625)) (node (lf 2105561) (lf 882783596853805070) (lf 2105561) (lf 2105561)) (node (lf 3375425) (lf 8707809069770579001418) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 9297870665461944008728) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965201) (lf 1157554857613033508) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 1098986069003108378) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6493974569610265067656) (lf 1116982328255512604) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 137451705696443) (lf 7600896314765679738910) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777753) (lf 1157554860163170378) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 945847186716180518) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550798350) (lf 837768497676632116) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105529) (lf 9372080995515052818484) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 8707601870102859120652) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 1062957271447273522) (lf 3490065) (lf 3490065))) (node (node (lf 163831125229611) (lf 981902377450422358) (lf 163831125229611) (lf 163831125229611)) (node (lf 1679437) (lf 1157503178686709768) (lf 1679437) (lf 1679437)) (node (lf 16644964552) (lf 9076545759876487626766) (lf 16644964552) (lf 16644964552)) (lf 3195211))) (node (node (node (lf 112711552835723) (lf 810737552788455440) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633258023) (lf 7600770212876601507868) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953392339) (lf 945847186716147745) (lf 120410953392339) (lf 120410953392339)) (node (lf 13798732086666477617206) (lf 1108000964973576218) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 98966516727940) (lf 963859941058854942) (lf 98966516727940) (lf 98966516727940)) (node (lf 12685107381) (lf 8855419026968287068190) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 74770146344968) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345131228) (lf 7748524314949199642662) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 963870386754863158) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 8043699252721969889338) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604047) (lf 1125976880844193804) (lf 8523604047) (lf 8523604047)) (node (lf 3473695) (lf 1098993765584617522) (lf 3473695) (lf 3473695))) (node (node (lf 103915460010125) (lf 1144052856904466556) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629963) (lf 141296639754252) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 7748542316153569624078) (lf 132507057627309) (lf 132507057627309)) (lf 3359063)))) (node (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 12819226767) (lf 6862963493724590800912) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720590862) (lf 2818842650) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1657395039200477232) (lf 891803990382395418) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 96216999387275) (lf 810737553325326360) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639529) (lf 7822338307344378200092) (lf 8120639529) (lf 8120639529)) (node (lf 14295916741) (lf 141304022384682) (lf 14295916741) (lf 14295916741)) (node (lf 136905775554777) (lf 1098968476816850980) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1777817) (lf 1144006675268616232) (lf 1777817) (lf 1777817)) (node (lf 8523341855) (lf 7527109346167288709164) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357895706) (lf 9076707886164538376200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056893) (lf 134148203626538) (lf 1056893) (lf 1056893))) (node (node (lf 100066833784994) (lf 954873083104755784) (lf 100066833784994) (lf 100066833784994)) (node (lf 44535120437257) (lf 8855419052257054507084) (lf 44535120437257) (lf 44535120437257)) (node (lf 663585) (lf 9224281840953506480140) (lf 663585) (lf 663585)) (node (lf 3457327) (lf 9224480030123436720196) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (node (lf 16174686383) (lf 8043699229632225706000) (lf 16174686383) (lf 16174686383)) (node (lf 14966972559) (lf 141303619682330) (lf 14966972559) (lf 14966972559)) (node (lf 68727597867093) (lf 107756703334426) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361898509) (lf 774708756574732316) (lf 44531361898509) (lf 44531361898509)) (node (lf 67624193450035) (lf 8043555122140730982430) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384967) (lf 1157559257807093828) (lf 14564384967) (lf 14564384967)) (node (lf 140204713140411) (lf 9076689887159191650340) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10478164982626875817996) (lf 837765199141748782) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 96718788214909369626001440) (lf 8855274920576303972398) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 909804095509053452) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 1098989367538040874) (lf 3383707) (lf 3383707))) (node (node (lf 11879653543) (lf 963883580894396494) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 9298276025712291807322) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 1062927584632979470) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506497) (lf 9003074072938827055186) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716799950966136868) (lf 6862972505321892069400) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448465) (lf 1157562554194542628) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 945864778902454298) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7674638256168252833928) (lf 774708756708950046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16778772667) (lf 9297996769550045495326) (lf 16778772667) (lf 16778772667)) (node (lf 5973401625) (lf 1157559258746617938) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 891803990382493734) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999903581619609742) (lf 954862087988478004) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9445588753034933305504) (lf 9371846809433940754486) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353229) (lf 7231871351402665394188) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 909835981346619442) (lf 3424537) (lf 3424537))) (node (node (lf 24741897609229) (lf 1144031964036055126) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 1157540562082611208) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355549610152) (lf 1107963581577904142) (lf 136355549610152) (lf 136355549610152)) (lf 3391821))) (node (node (node (lf 112711552868493) (lf 918823943845543952) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 9297870667660967264284) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089988771796639938) (lf 1157559255793827878) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204444672183) (lf 1126029657402867738) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 116560313417860) (lf 1080971123556745246) (lf 116560313417860) (lf 116560313417860)) (node (lf 12685058221) (lf 9150666011339979096094) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 6125057697579801018376) (lf 16711884953) (lf 16711884953)) (node (lf 9445872510601273245884) (lf 9224263840848648126502) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 160531650773029) (lf 1135007172595253302) (lf 160531650773029) (lf 160531650773029)) (node (lf 954875284410613892) (lf 8043708259921224646714) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967070927) (lf 945832893065084940) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 1108015258624950322) (lf 3195173) (lf 3195173))) (node (node (lf 846773498580074636) (lf 6346382602065745772560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306960629957) (lf 1157559254048997388) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957301805228) (lf 9076861011850404134926) (lf 131957301805228) (lf 131957301805228)) (lf 3359067)))) (node (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 3288719401) (lf 9297933711458680799248) (lf 3288719401) (lf 3288719401)) (node (lf 14027448519) (lf 8657453082) (lf 14027448519) (lf 14027448519)) (node (lf 16175177905) (lf 1098969576328445978) (lf 16175177905) (lf 16175177905))) (node (node (lf 113811198713999) (lf 900809545872900120) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639129) (lf 8043708243428550230044) (lf 12416639129) (lf 12416639129)) (node (lf 14832804037) (lf 115459526115378) (lf 14832804037) (lf 14832804037)) (node (lf 16712114361) (lf 909817289648783396) (lf 16712114361) (lf 16712114361))) (node (node (lf 2080612379) (lf 837764099630121004) (lf 2080612379) (lf 2080612379)) (node (lf 17114325179) (lf 8043699245025388494892) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066955) (lf 6051171644292049518604) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105597) (lf 945863679390810154) (lf 2105597) (lf 2105597))) (node (node (lf 31338833174565) (lf 1117002669690388552) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512069) (lf 9298276018015710412876) (lf 13490512069) (lf 13490512069)) (node (lf 1827025) (lf 9224317869750525509644) (lf 1827025) (lf 1827025)) (node (lf 3277107) (lf 9224281872839343685702) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261177481) (lf 3277179) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653521) (lf 9372080975723843518480) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 747687708901818404) (lf 5436465225) (lf 5436465225)) (node (lf 1675407239156768820) (lf 129749620244506) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 82209907429036952849072136) (lf 837759151358033948) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 32439015923739) (lf 8855220868584682405918) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116164807) (lf 1157536168196784198) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578660539) (lf 9224281854147646013476) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12684861581) (lf 954858789453594670) (lf 12684861581) (lf 12684861581)) (node (lf 1564833) (lf 9372080992216517935150) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 1125976880844062732) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 1108000964973576234) (lf 3244301) (lf 3244301))) (node (node (lf 11879653541) (lf 1135020366734786638) (lf 11879653541) (lf 11879653541)) (node (lf 181425459019851) (lf 9372081032898448162936) (lf 181425459019851) (lf 181425459019851)) (node (lf 16241934498) (lf 738668407033200654) (lf 16241934498) (lf 16241934498)) (node (lf 3195205) (lf 9224480052113669275756) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1207006483456327693) (lf 3539327) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12685058213) (lf 9371864807339775852568) (lf 12685058213) (lf 12685058213)) (node (lf 16174948553) (lf 91268122558502) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 1126008766681628698) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147990681) (lf 819744752982736926) (lf 12147990681) (lf 12147990681)) (node (lf 4094124061) (lf 8043699237328807100446) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 1157560360003092588) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245805) (lf 1098969576328544294) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270361) (lf 1116991674574110772) (lf 270361) (lf 270361)) (node (lf 1728707) (lf 9371900852629469298742) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 9076545758776975998988) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 1107994367903711282) (lf 3391773) (lf 3391773))) (node (node (lf 59926403964941) (lf 1144034163059310682) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 1157503178955145228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 945833992576712718) (lf 62129722466349) (lf 62129722466349)) (lf 3359055))) (node (node (node (lf 7526974222789667537028) (lf 981874338628845584) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16577454263) (lf 9371720694350722990108) (lf 16577454263) (lf 16577454263)) (node (lf 51132995625029) (lf 10804936746) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310192311) (lf 747687701452734500) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429905055) (lf 1144003926154002462) (lf 14429905055) (lf 14429905055)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 51133398212635) (lf 747672308289945608) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711704186634616894) (lf 9224281855247157641254) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517145063557) (lf 918836589504331834) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839118407) (lf 8855419042361449857082) (lf 5839118407) (lf 5839118407)) (node (lf 17114587351) (lf 1125976880844259340) (lf 17114587351) (lf 17114587351)) (node (lf 3326245) (lf 1126035154961088562) (lf 3326245) (lf 3326245))) (node (node (lf 1062952877763625100) (lf 9297861653864642740240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132676) (lf 141296773840910) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114734767) (lf 90163309215770) (lf 17114734767) (lf 17114734767)) (lf 3375457))))) (node (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 7600770206279531741200) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 1157540562485264398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16107815086) (lf 1062939679260966938) (lf 16107815086) (lf 16107815086))) (node (node (lf 1171471) (lf 734172511369134104) (lf 1171471) (lf 1171471)) (node (lf 3825655849) (lf 7600896313666168111132) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262711230546) (lf 141301337702442) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144050111280234678) (lf 9076545771971115532324) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14362787998) (lf 837761900606865448) (lf 14362787998) (lf 14362787998)) (node (lf 4228341807) (lf 9150395803058917769260) (lf 4228341807) (lf 4228341807)) (node (lf 67626341195803) (lf 891787497708077064) (lf 67626341195803) (lf 67626341195803)) (node (lf 17114816703) (lf 9076897053841562697766) (lf 17114816703) (lf 17114816703))) (node (node (lf 30239724216359) (lf 981891933633462330) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661167575234) (lf 9372026955618059157562) (lf 117661167575234) (lf 117661167575234)) (node (lf 778333) (lf 7748524300655548481548) (lf 778333) (lf 778333)) (node (lf 3195179) (lf 8707809066472044118084) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703085) (lf 7527109330774125920272) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 111061479538714) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 108856349114394) (lf 16846332147) (lf 16846332147))) (node (node (lf 927828394321764490) (lf 1080953530968047640) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416524441) (lf 9298140883638609985564) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 141303753916466) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979451) (lf 1125990074983792676) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50031738724379) (lf 963864889196724268) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 9298140892434703007788) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253867210) (lf 9076437672385918910476) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 945864778902454314) (lf 3318163) (lf 3318163))) (node (node (lf 10920724719606218145800) (lf 954875284275494988) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512009) (lf 9298140914424935563348) (lf 13490512009) (lf 13490512009)) (node (lf 2105565) (lf 738668406630465550) (lf 2105565) (lf 2105565)) (node (lf 3359035) (lf 9224434995226674561094) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900812294652502148) (lf 3416479) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1378133375436881971) (lf 7600770210677578252312) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436448785) (lf 1157533966891794468) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 909834881834975258) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114910844559503) (lf 963859940924637212) (lf 114910844559503) (lf 114910844559503)) (node (lf 94905178124558541550665754) (lf 8855256897381701435422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577716439) (lf 1157554859894734918) (lf 16577716439) (lf 16577716439)) (node (lf 1135045111048782010) (lf 9224471005331995918372) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 52231030431771) (lf 1135002774548742190) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 9371864822732938641460) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 7305649320498383061004) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 891820483057057842) (lf 3408145) (lf 3408145))) (node (node (lf 1342104577880981547) (lf 1117009266760155220) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 927853687049044106) (lf 141303082745889) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712081577) (lf 7231871352502177021966) (lf 16712081577) (lf 16712081577)) (lf 3211591))) (node (node (node (lf 112709673787531) (lf 756694357259911184) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 6420178592157042720796) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 891803994342080550) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523800631) (lf 1126010965704917018) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295474309) (lf 927831144039825438) (lf 14295474309) (lf 14295474309)) (node (lf 4094009373) (lf 9298086841542593069086) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 8707493781512778776584) (lf 16711885015) (lf 16711885015)) (node (lf 139104664527037) (lf 8707745999584586399782) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319057) (lf 918834390481076278) (lf 1319057) (lf 1319057)) (node (lf 178126521434181) (lf 9372080996614564446262) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054863) (lf 945832893065019404) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 1107996566926999602) (lf 3359007) (lf 3359007))) (node (node (lf 97318390243469) (lf 1135043456478969976) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 1157516373094875148) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441399271468) (lf 7748524301755060109326) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3473749)))) (node (node (node (node (lf 106663500660868) (lf 3309933) (lf 106663500660868) (lf 106663500660868)) (node (lf 11879702671) (lf 9297870661063897497616) (lf 11879702671) (lf 11879702671)) (node (lf 52232104534031) (lf 90170758299674) (lf 52232104534031) (lf 52232104534031)) (node (lf 1657395039200706640) (lf 91262283989018) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 43433863667727) (lf 878296495538143256) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 9297996768450533867548) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 141303753916458) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259286072) (lf 909817289648717860) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10330573028833030774792) (lf 1080956280485314600) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341879) (lf 9297978762848117375020) (lf 8523341879) (lf 8523341879)) (node (lf 67626072629275) (lf 1125974681821003784) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099733975230) (lf 111055640870954) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100617059377319) (lf 1144016570873266234) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964805) (lf 9372026963314640552008) (lf 48933166964805) (lf 48933166964805)) (node (lf 761945) (lf 7748542315054057996300) (lf 761945) (lf 761945)) (node (lf 3326251) (lf 9003074065242245660740) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1188989885655154697) (lf 3424633) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879702701) (lf 9297996761853464100880) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 129753177489434) (lf 14966972615) (lf 14966972615)) (node (lf 16846315731) (lf 134148203560986) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 734173611149213724) (lf 1187857) (lf 1187857)) (node (lf 67624059232299) (lf 8043537107742221467678) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804250415315) (lf 1157533969039278148) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936633724986) (lf 7453376408669798318116) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 6107389979) (lf 1135001675037114412) (lf 6107389979) (lf 6107389979)) (node (lf 516129) (lf 9372080991117006307372) (lf 516129) (lf 516129)) (node (lf 1126021967331868874) (lf 76969169600524) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3482023) (lf 1126008766681628714) (lf 3482023) (lf 3482023))) (node (node (lf 92919941079177) (lf 1135019267223158860) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399305) (lf 9372081014206750490710) (lf 14027399305) (lf 14027399305)) (node (lf 1777825) (lf 891790796242763790) (lf 1777825) (lf 1777825)) (node (lf 3408193) (lf 9076743951245441122378) (lf 3408193) (lf 3408193)))) (node (node (node (lf 111060205011083) (lf 3539325) (lf 111060205011083) (lf 111060205011083)) (node (lf 64325255864357) (lf 6862963498122637312024) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448525) (lf 1157559255659610148) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863540) (lf 1107993268392067098) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7674566190327676371080) (lf 1134996726765027356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 8043618172535514284062) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401685) (lf 1157560357721391178) (lf 5973401685) (lf 5973401685)) (node (lf 68727732019293) (lf 1062940778772643878) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10551960982613844549646) (lf 900818892459933748) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1450145) (lf 8043618185729653817398) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 9224110704167666089996) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 1098986069003108402) (lf 3522833) (lf 3522833))) (node (node (lf 1417261) (lf 1080981569252753494) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 88519813054472) (lf 44535388921925) (lf 44535388921925)) (node (lf 16644964520) (lf 78068681359374) (lf 16644964520) (lf 16644964520)) (lf 3244363))) (node (node (node (lf 112709673787525) (lf 819744752043212816) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437512784544570728498) (lf 8043492070646436053020) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 133605361377491) (lf 945847192018108454) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672243) (lf 1126015363751493658) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 116558702772356) (lf 981874339568369694) (lf 116558702772356) (lf 116558702772356)) (node (lf 12685107373) (lf 9150566932148176764958) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 945830694041632776) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345131196) (lf 8707755006783841157158) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29140078370853) (lf 981884785264377910) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 8855355991966666555450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6375989279) (lf 882782497342373900) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 1108000964973576242) (lf 3490079) (lf 3490079))) (node (node (lf 130304812884133) (lf 5829855753602429288464) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849485) (lf 141296639819788) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127393965) (lf 8707809036785230168078) (lf 139104127393965) (lf 139104127393965)) (lf 3424599)))) (node (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 855780697969049742) (lf 7527046280379342618640) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300615) (lf 10804871194) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188794928) (lf 909818389160312858) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113809185431691) (lf 819744752580083736) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639513) (lf 8043699236229295472668) (lf 8120639513) (lf 8120639513)) (node (lf 16443416787) (lf 141300398063666) (lf 16443416787) (lf 16443416787)) (node (lf 16712130777) (lf 1125990074983727140) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563877001) (lf 783720904101576748) (lf 14563877001) (lf 14563877001)) (node (lf 12819325111) (lf 7600896322462261133356) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439179) (lf 9224317867551502254088) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056889) (lf 135247849472042) (lf 1056889) (lf 1056889))) (node (node (lf 100067236438178) (lf 963880282359513160) (lf 100067236438178) (lf 100067236438178)) (node (lf 12101460473106039095304) (lf 9298140910026889052236) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 106390194915959185433296928) (lf 8707809035685718540300) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522863) (lf 7748542346939895201862) (lf 3522863) (lf 3522863)))) (node (node (node (lf 110510650499205) (lf 3539321) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686313) (lf 9371864802941729341456) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 135250735710234) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 108856349179930) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175854089) (lf 783715955829489692) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638576050203) (lf 6862972508620426952734) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577667287) (lf 1107993268392067105) (lf 16577667287) (lf 16577667287)) (node (lf 139105067229403) (lf 7748542328248197529636) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10478164998020239958042) (lf 900815593925050414) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564861) (lf 9150422825756193669166) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 945832893064888332) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 1126010965704917034) (lf 3211529) (lf 3211529))) (node (node (lf 101716168335497) (lf 981897979403911246) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033081294923) (lf 9372081016405773746266) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990851) (lf 1098956382188814350) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 9076861049233799479378) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622757) (lf 9371765728147973521432) (lf 12416622757) (lf 12416622757)) (node (lf 14027432137) (lf 91270269976614) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 1062958370958917658) (lf 2023543) (lf 2023543))) (node (node (lf 417819) (lf 783715955963707422) (lf 417819) (lf 417819)) (node (lf 1548349) (lf 9371783745845017919518) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 1108000964973576225) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 909818389160411174) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 963869287243235380) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 9298077847537477845046) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 7305658327697637818380) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 945864778902454322) (lf 3473689) (lf 3473689))) (node (node (lf 59926403964965) (lf 1080983768276009050) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 1157554855733985288) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1125977980355821582) (lf 1941613) (lf 1941613)) (lf 3440973))) (node (node (node (lf 112711552835717) (lf 927831143100301328) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577405111) (lf 9371657643955939688476) (lf 16577405111) (lf 16577405111)) (node (lf 1089990970819895490) (lf 1157560355305472038) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905775308983) (lf 1108019656671526938) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282224793) (lf 1116982328389730334) (lf 12282224793) (lf 12282224793)) (node (lf 12685058205) (lf 9298239963929923944478) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 738665108498317320) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 7748542329347709157414) (lf 2089087) (lf 2089087))) (node (node (lf 160532187643941) (lf 1144014371850010678) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 1062926485121548300) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 1126029657402867762) (lf 3227941) (lf 3227941))) (node (node (lf 1062952877965025444) (lf 6862891436130552741904) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121509793800333) (lf 1157562552583929868) (lf 121509793800333) (lf 121509793800333)) (node (lf 138554371571884) (lf 9224480000436622770190) (lf 138554371571884) (lf 138554371571884)) (lf 3391835)))) (node (node (node (node (lf 1351813) (lf 3506545) (lf 1351813) (lf 1351813)) (node (lf 3288719377) (lf 9371720687753653223440) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 17247387674) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974481) (lf 1107976775717404698) (lf 1974481) (lf 1974481))) (node (node (lf 113810124955787) (lf 918823944382414872) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622839) (lf 9298113862040845713436) (lf 16711622839) (lf 16711622839)) (node (lf 16443482325) (lf 141301337702450) (lf 16443482325) (lf 16443482325)) (node (lf 136905641107641) (lf 945846087204618276) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 32437673631771) (lf 900814494413422636) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 9298077842039919706156) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356819) (lf 6124958620587021942796) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105593) (lf 1062957271447273514) (lf 2105593) (lf 2105593))) (node (node (lf 22542605918217) (lf 1135017068199903304) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 9372062994310682837068) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105567) (lf 9003074034455920082956) (lf 2105567) (lf 2105567)) (node (lf 3309875) (lf 8707809067571555745862) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110512261243017) (lf 3309947) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 6862891440528599253016) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 1157516374705487908) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576213) (lf 134148203626522) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849055752) (lf 900809546141335580) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67623924949035) (lf 9150368773764572102686) (lf 67623924949035) (lf 67623924949035)) (node (lf 14430134471) (lf 945864778902454305) (lf 14430134471) (lf 14430134471)) (node (lf 1144052860663513306) (lf 8707809048879858073636) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 14832345229) (lf 963865988708352046) (lf 14832345229) (lf 14832345229)) (node (lf 2105535) (lf 6863008549512073887796) (lf 2105535) (lf 2105535)) (node (lf 6241820701) (lf 6125057699778824273932) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1126015363751493674) (lf 3293453) (lf 3293453))) (node (node (lf 12416524453) (lf 1144027565989544014) (lf 12416524453) (lf 12416524453)) (node (lf 120410416455883) (lf 88520082333708) (lf 120410416455883) (lf 120410416455883)) (node (lf 974919) (lf 738668407570071566) (lf 974919) (lf 974919)) (lf 3227973))) (node (node (node (lf 1207006484530069517) (lf 734170311808974864) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134702859460773) (lf 9372026936926361485336) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027399313) (lf 882796797234806822) (lf 14027399313) (lf 14027399313)) (node (lf 8121147479) (lf 945866977925742618) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474329) (lf 837759151492251678) (lf 14295474329) (lf 14295474329)) (node (lf 8389107771) (lf 9371864810638310735902) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 1157562559026380908) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245789) (lf 1107976775717503014) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270353) (lf 1135006073083625524) (lf 270353) (lf 270353)) (node (lf 1613893) (lf 9298140897932261146678) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 76969169731596) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 1126008766681628722) (lf 3440925) (lf 3440925))) (node (node (lf 26941055082509) (lf 1117024659922944112) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 88520081489932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 1107963581577969678) (lf 68726792233005) (lf 68726792233005)) (lf 3457359))) (node (node (node (lf 7527046280383705464964) (lf 981891930814890000) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577388711) (lf 6715398554930970476572) (lf 16577388711) (lf 16577388711)) (node (lf 64327135158341) (lf 17247387690) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822294) (lf 7231871364596804927524) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 12215107736) (lf 774711505823563816) (lf 12215107736) (lf 12215107736)) (node (lf 16980091037) (lf 9371765736944066543656) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978075) (lf 8707610875103090622472) (lf 67626206978075) (lf 67626206978075)) (node (lf 14093889002893577273406) (lf 8707809049979369701414) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 774711505958748292) (lf 927843788759089210) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1468220762757857351) (lf 9150566947541339553850) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 7453367388276404027404) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 7748524331441874059332) (lf 3211559) (lf 3211559))) (node (node (lf 8707709976289488437388) (lf 9371648630159615164432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1157515273717448718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174932143) (lf 882795691481792538) (lf 16174932143) (lf 16174932143)) (lf 3408225))))) (node (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 11142112670088899674126) (lf 8043492064049366286352) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1695823) (lf 1157554856136638478) (lf 1695823) (lf 1695823)) (node (lf 139654084542638) (lf 1098968476816801818) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 25840603766799) (lf 734173610880778264) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 8043618171436002656284) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230532) (lf 129753177489450) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2039929) (lf 90163309264932) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 918826693899681832) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 9371756731943835041836) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694859) (lf 909801896485994504) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578693311) (lf 9224480013630762303526) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 3691323431) (lf 1080966176089964602) (lf 3691323431) (lf 3691323431)) (node (lf 117661570228418) (lf 9298276008120105762874) (lf 117661570228418) (lf 117661570228418)) (node (lf 778329) (lf 8707754992490189996044) (lf 778329) (lf 778329)) (node (lf 3244331) (lf 9002956971651933814852) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852274697) (lf 3277175) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 7822257235954015617040) (lf 3288670225) (lf 3288670225)) (node (lf 14966972619) (lf 141300800765978) (lf 14966972619) (lf 14966972619)) (node (lf 16443662547) (lf 111055640805402) (lf 16443662547) (lf 16443662547))) (node (node (lf 927837190414786698) (lf 1116982327987077144) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622825) (lf 9371927859933582409756) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856315822162) (lf 137447141163041) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 68727731871803) (lf 7453367401470543560740) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3959676955) (lf 981879287706239020) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 9150666019036560490540) (lf 17114325151) (lf 17114325151)) (node (lf 1126021967399051474) (lf 738667307118837772) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3350935) (lf 1062958370958917674) (lf 3350935) (lf 3350935))) (node (node (lf 10920724719606218129416) (lf 981896879892283468) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399365) (lf 9372026969911710318676) (lf 14027399365) (lf 14027399365)) (node (lf 1810593) (lf 78068144357390) (lf 1810593) (lf 1810593)) (node (lf 3391803) (lf 9076897071433748742214) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 8043492068447412797464) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 1157536165915082788) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 945863679390810138) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 97316510998665) (lf 981874339434151964) (lf 97316510998665) (lf 97316510998665)) (node (lf 94905178124558541550600218) (lf 9297978755151535980574) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577650887) (lf 1157562556476244038) (lf 16577650887) (lf 16577650887)) (node (lf 1144052310303523002) (lf 91262820892710) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10551960966121102983182) (lf 1144009973803499566) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1515697) (lf 9298140896832749518900) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 7453223273088327909388) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 909834881834975282) (lf 3440913) (lf 3440913))) (node (node (lf 163830319906859) (lf 1135023665269669972) (lf 163830319906859) (lf 163830319906859)) (node (lf 981896882577490058) (lf 137449759055994) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16174882985) (lf 7305658328797149446158) (lf 16174882985) (lf 16174882985)) (lf 3424585))) (node (node (node (lf 95118293049483) (lf 774708755769425936) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772796967) (lf 6641539521041959993372) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107603027) (lf 1157533967026012198) (lf 6107603027) (lf 6107603027)) (node (lf 69826975031351) (lf 1062964968028782618) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295670941) (lf 927848736225869854) (lf 14295670941) (lf 14295670941)) (node (lf 8389107757) (lf 8043735266125826129950) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 6124958618387998687240) (lf 14564384921) (lf 14564384921)) (node (lf 139104664395965) (lf 9076680881059448520742) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351843) (lf 927841589735833654) (lf 1351843) (lf 1351843)) (node (lf 178126521466949) (lf 8043681238323460374586) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604055) (lf 1062926485121482764) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 1126010965704917042) (lf 3408159) (lf 3408159))) (node (node (lf 130304007577765) (lf 1144050655733727352) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 88520081621004) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 9076689875064563744782) (lf 139104396091597) (lf 139104396091597)) (lf 3490133)))) (node (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 6346436645261274316816) (lf 12819226791) (lf 12819226791)) (node (lf 12322848423588720623686) (lf 141298250317850) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1657395039200706608) (lf 91262820859930) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 1215997190170869775) (lf 783715955561054232) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8120639541) (lf 9371783744745506291740) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 137447141097505) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710125068344) (lf 945846087204552740) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1253513) (lf 1116985077504344104) (lf 1253513) (lf 1253513)) (node (lf 4228243487) (lf 9371765739143089799212) (lf 4228243487) (lf 4228243487)) (node (lf 104575551798932480008470554) (lf 7748524298456525225992) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105473) (lf 115454224252970) (lf 2105473) (lf 2105473))) (node (node (lf 819750800968704162) (lf 918844286085726280) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 40136939708425) (lf 9298113888429124780108) (lf 40136939708425) (lf 40136939708425)) (node (lf 761937) (lf 8707773006888699510796) (lf 761937) (lf 761937)) (node (lf 3391789) (lf 9224434994127162933316) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1188989886728896521) (lf 3449251) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702697) (lf 9371783738148436525072) (lf 11879702697) (lf 11879702697)) (node (lf 122609439662223) (lf 141303082745882) (lf 122609439662223) (lf 122609439662223)) (node (lf 1126035163149394130) (lf 135247849406490) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 9346855575561) (lf 878288799225069596) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624059232283) (lf 6862963501421172195358) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384979) (lf 1157540566109143108) (lf 14564384979) (lf 14564384979)) (node (lf 140204713140467) (lf 7748524313849688014884) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1286173) (lf 1144008874291871788) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 7600896323561772761134) (lf 466993) (lf 466993)) (node (lf 1810525) (lf 882782497342177292) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 945866977925742634) (lf 3514795) (lf 3514795))) (node (node (lf 11342766245) (lf 1144026466477916236) (lf 11342766245) (lf 11342766245)) (node (lf 14564270217) (lf 9298239996915272777818) (lf 14564270217) (lf 14564270217)) (node (lf 2105553) (lf 909805195020681230) (lf 2105553) (lf 2105553)) (node (lf 3440961) (lf 9003074068540780544074) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 64325524299813) (lf 8043555118842196099096) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448521) (lf 1157560355171254308) (lf 14027448521) (lf 14027448521)) (node (lf 1117027414004367540) (lf 1126007667169984538) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7674638256168252850316) (lf 1144003926019784732) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 8855274911780210950174) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401673) (lf 1157562556744679498) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366077) (lf 1107976775717437478) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14966579343) (lf 918833290969448500) (lf 14966579343) (lf 14966579343)) (node (lf 2105521) (lf 9297996782744185028662) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 747674506776330252) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 1107993268392067122) (lf 3375385) (lf 3375385))) (node (node (lf 26941055131685) (lf 1117010366271782998) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710789) (lf 1157516372826439688) (lf 59928551710789) (lf 59928551710789)) (node (lf 16107765928) (lf 909805195020812302) (lf 16107765928) (lf 16107765928)) (lf 3293515))) (node (node (node (lf 95118293082253) (lf 837759150552727568) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544570728486) (lf 8855148809891132719132) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8929206034056162730178) (lf 1157540564095877158) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775538359) (lf 1099008059235991578) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 116560313417880) (lf 981891931754414110) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685107357) (lf 9298140884738121613342) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 1062924286098096136) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 9002902911963730853926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1315079681447624741) (lf 1080963977066709046) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 918844288368394372) (lf 9150503897146556252218) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523603999) (lf 891789696731332620) (lf 8523603999) (lf 8523603999)) (node (lf 3522847) (lf 1126015363751493682) (lf 3522847) (lf 3522847))) (node (node (lf 130303739076749) (lf 6862873421732043227152) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1157532865769537548) (lf 130305886871693) (lf 130305886871693)) (node (lf 138554573168844) (lf 9076743918260092289038) (lf 138554573168844) (lf 138554573168844)) (lf 3473751)))) (node (node (node (node (lf 1155205) (lf 3441009) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 8043555114444149587984) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 17247322138) (lf 14027448523) (lf 14027448523)) (node (lf 1974509) (lf 945847186716147738) (lf 1974509) (lf 1974509))) (node (node (lf 96217938927759) (lf 837759151089598488) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639157) (lf 9298077833243826683932) (lf 12416639157) (lf 12416639157)) (node (lf 14564368581) (lf 108862456250418) (lf 14564368581) (lf 14564368581)) (node (lf 16712130745) (lf 882795691481907236) (lf 16712130745) (lf 16712130745))) (node (node (lf 14564139161) (lf 810742501865848876) (lf 14564139161) (lf 14564139161)) (node (lf 12819325103) (lf 8043618180232095678508) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139091) (lf 9224479997138087886856) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056881) (lf 137447141163050) (lf 1056881) (lf 1056881))) (node (node (lf 1384489) (lf 981894680869027912) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 9298239989218691383372) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827037) (lf 9002956940865608237068) (lf 1827037) (lf 1827037)) (node (lf 3162419) (lf 9002920943954426413126) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686289) (lf 8043744265628499492880) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 137449758998554) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 111055640870938) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361898505) (lf 810737553593761820) (lf 44531361898505) (lf 44531361898505)) (node (lf 67624193450027) (lf 7600842271570151194654) (lf 67624193450027) (lf 67624193450027)) (node (lf 122609976631495) (lf 1157560357318737988) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 8707773020082839044132) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736280076) (lf 918829992434565166) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564857) (lf 9298077843139431333934) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 1062926485121351692) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 1062964968028782634) (lf 3326217) (lf 3326217))) (node (node (lf 12416524455) (lf 1080977171206242382) (lf 12416524455) (lf 12416524455)) (node (lf 181424653697099) (lf 9372063014101892137072) (lf 181424653697099) (lf 181424653697099)) (node (lf 1990819) (lf 1107963581577773070) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 9224480037820018114642) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 8043618169236979400728) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 141298384584742) (lf 16174948557) (lf 16174948557)) (node (lf 8523817079) (lf 1098987168514752538) (lf 8523817079) (lf 8523817079))) (node (node (lf 679963) (lf 878297595452440606) (lf 679963) (lf 679963)) (node (lf 4094124085) (lf 8043681222930297585694) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 1157560358258262098) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 945847186716246054) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270367) (lf 981883685752750132) (lf 270367) (lf 270367)) (node (lf 1630403) (lf 9371864823832450269238) (lf 1630403) (lf 1630403)) (node (lf 16980353181) (lf 7748380185467472363532) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 1062958370958917682) (lf 3490073) (lf 3490073))) (node (node (lf 33538124898317) (lf 1117012565295038554) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551661581) (lf 1157559253780561928) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 882783596854001678) (lf 68727060930637) (lf 68727060930637)) (lf 3457357))) (node (node (node (lf 112711552966797) (lf 954852740864573456) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819292327) (lf 6862963500321660567580) (lf 12819292327) (lf 12819292327)) (node (lf 1089990970954113218) (lf 1157562554328760358) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204310421719) (lf 1126034055449444378) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429708441) (lf 1134996726899245086) (lf 14429708441) (lf 14429708441)) (node (lf 16980091061) (lf 9372026940224896368670) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278219) (lf 738665109035188232) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243728991) (lf 9002920926362240368678) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 160532187676709) (lf 1144021519950659638) (lf 160532187676709) (lf 160532187676709)) (node (lf 47834058006599) (lf 8043735281518988918842) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 1098955282677383180) (lf 14967070879) (lf 14967070879)) (node (lf 3260709) (lf 1108019656671526962) (lf 3260709) (lf 3260709))) (node (node (lf 1062946280693858444) (lf 7526974222785304559632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 88520215707662) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399170220) (lf 747687700647411738) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3539291)))) (node (node (node (node (lf 1613957) (lf 3539313) (lf 1613957) (lf 1613957)) (node (lf 7583703087) (lf 7527055287578597376016) (lf 7583703087) (lf 7583703087)) (node (lf 14027448463) (lf 107762944606234) (lf 14027448463) (lf 14027448463)) (node (lf 1974449) (lf 1125991174495322138) (lf 1974449) (lf 1974449))) (node (node (lf 113811198697611) (lf 954852741401444376) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622761) (lf 8043744272225569259548) (lf 12416622761) (lf 12416622761)) (node (lf 16443416773) (lf 141303082745906) (lf 16443416773) (lf 16443416773)) (node (lf 9445854497302812229816) (lf 1062939679261081636) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50029859676187) (lf 918828892922937388) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 9371864818334892130348) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356811) (lf 639588115719241740) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 1098986069003108394) (lf 2105585) (lf 2105585))) (node (node (lf 26940786663433) (lf 1144024267454660680) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399367) (lf 9372081008709192351820) (lf 14027399367) (lf 14027399367)) (node (lf 1826977) (lf 9076861010750892507148) (lf 1826977) (lf 1826977)) (node (lf 3391797) (lf 9076743949046417866822) (lf 3391797) (lf 3391797)))) (node (node (node (lf 756688309946753156) (lf 3342715) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686353) (lf 8043483061248158040088) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 141298250367012) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576181) (lf 135247849472026) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724190736521) (lf 918823944650850332) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949019) (lf 9297942726354516951070) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577650899) (lf 945864784204152902) (lf 16577650899) (lf 16577650899)) (node (lf 1144052860663513274) (lf 9002956954059747770404) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 14832607389) (lf 981880387217866798) (lf 14832607389) (lf 14832607389)) (node (lf 1548473) (lf 9371765743541136310324) (lf 1548473) (lf 1548473)) (node (lf 8389369933) (lf 738667307521572876) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 1099008059235991594) (lf 3326221) (lf 3326221))) (node (node (lf 11342749833) (lf 963886879429279828) (lf 11342749833) (lf 11342749833)) (node (lf 113813212455051) (lf 141296773898254) (lf 113813212455051) (lf 113813212455051)) (node (lf 974887) (lf 7748371179367729233934) (lf 974887) (lf 974887)) (lf 3293509))) (node (node (node (lf 1207006484530167821) (lf 734172510832263184) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16443220149) (lf 9372062965723380514840) (lf 16443220149) (lf 16443220149)) (node (lf 16174948497) (lf 1157532867514368038) (lf 16174948497) (lf 16174948497)) (node (lf 8121147447) (lf 1062960569982205978) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147957893) (lf 878304192522305566) (lf 12147957893) (lf 12147957893)) (node (lf 4094074925) (lf 8043708244528061857822) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 1157562559563251828) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 1125991174495420454) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319071) (lf 1144013272338382900) (lf 1319071) (lf 1319071)) (node (lf 46734412161093) (lf 9371927874227233570870) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 882782497342308364) (lf 6376087631) (lf 6376087631)) (node (lf 3473693) (lf 945866977925742642) (lf 3473693) (lf 3473693))) (node (node (lf 59926403915789) (lf 1135039058432458864) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 141296639623180) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639378441600868428) (lf 1125977980355887118) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3539279))) (node (node (node (lf 7527046286980976582794) (lf 1080953530431176720) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1107989974287311014) (lf 6862972507520915324956) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327403610181) (lf 141300398063658) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144050661371822262) (lf 7305658340891777351716) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14362591384) (lf 783718705078321192) (lf 14362591384) (lf 14362591384)) (node (lf 9298010295745849426076) (lf 8043618178033072422952) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 52232909905995) (lf 9002758780282980319240) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093889002893308837950) (lf 9002956955159259398182) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 810740302977712260) (lf 954865386523361338) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 118211393167559) (lf 9298140900131284402234) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587343) (lf 8707745985290935238668) (lf 17114587343) (lf 17114587343)) (node (lf 3424553) (lf 7748542345840383574084) (lf 3424553) (lf 3424553))) (node (node (lf 1433647) (lf 6420178585559972954128) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1157516373229092878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114456239) (lf 891802890870751258) (lf 17114456239) (lf 17114456239)) (lf 3440993))))) (node (node (node (node (node (lf 1335435) (lf 3178861) (lf 1335435) (lf 1335435)) (node (lf 11142112670088899641358) (lf 8855148803294062952464) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 44535523139599) (lf 1157559254183215118) (lf 44535523139599) (lf 44535523139599)) (node (lf 17047339182) (lf 1107975676205760538) (lf 17047339182) (lf 17047339182))) (node (node (lf 43432789811215) (lf 756694357796782104) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639543) (lf 8855274910680699322396) (lf 8120639543) (lf 8120639543)) (node (lf 119311307530437) (lf 141303082745898) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710259515480) (lf 882795691481841700) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1261056277933719577) (lf 927833893154439208) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341883) (lf 8855256905078282829868) (lf 8523341883) (lf 8523341883)) (node (lf 50033349713947) (lf 945830694041829384) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783967) (lf 107756703334442) (lf 17114783967) (lf 17114783967))) (node (node (lf 3691372583) (lf 1116994973108994106) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 9372062984415078187066) (lf 1646665) (lf 1646665)) (node (lf 778321) (lf 9076689873965052117004) (lf 778321) (lf 778321)) (node (lf 3260715) (lf 9076743947946906239044) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703081) (lf 8043618164838932889616) (lf 7583703081) (lf 7583703081)) (node (lf 122609439694991) (lf 115459526115354) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846348531) (lf 115454224187418) (lf 16846348531) (lf 16846348531))) (node (node (lf 927837191354318991) (lf 1134996726496591896) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622809) (lf 9372026939125384740892) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822150) (lf 137449758998578) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827243499579) (lf 7748515306650433257508) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 6107160603) (lf 1080958479508570156) (lf 6107160603) (lf 6107160603)) (node (lf 516153) (lf 9372026947921477763116) (lf 516153) (lf 516153)) (node (lf 1126021967399051466) (lf 747674506507796492) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3416479) (lf 1098987168514752554) (lf 3416479) (lf 3416479))) (node (node (lf 97318121824421) (lf 1080976071694614604) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270277) (lf 9372081013107238862932) (lf 14564270277) (lf 14564270277)) (node (lf 1777873) (lf 78068681228302) (lf 1777873) (lf 1777873)) (node (lf 3350935) (lf 9224480031222948347974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 8855148807692109463576) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436416017) (lf 1157540563961659428) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 1062957271447273498) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697043081) (lf 1080953531236483100) (lf 114908697043081) (lf 114908697043081)) (node (lf 12752224443) (lf 9371765731446508404766) (lf 12752224443) (lf 12752224443)) (node (lf 9076798002144061571270) (lf 1157540566511796298) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 891803990382428198) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613844549658) (lf 819754099167117364) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1515681) (lf 9372026952319524274228) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 7748371178268217606156) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 945863679390810162) (lf 3457297) (lf 3457297))) (node (node (lf 163831125213227) (lf 1144030864524427348) (lf 163831125213227) (lf 163831125213227)) (node (lf 981897982089117834) (lf 1157502079175065608) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16711753897) (lf 7748380186566983991310) (lf 16711753897) (lf 16711753897)) (lf 3162443))) (node (node (node (lf 112710479093899) (lf 783715955024183312) (lf 112710479093899) (lf 112710479093899)) (node (lf 34638307680295) (lf 6862900449926877265948) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107619411) (lf 1157536166049300518) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 1098993765584617498) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295670917) (lf 954852741804097566) (lf 14295670917) (lf 14295670917)) (node (lf 8389107741) (lf 8043744273325080887326) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 74769609474056) (lf 14564368585) (lf 14564368585)) (node (lf 139104127525053) (lf 7453376409769309945894) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368227) (lf 927848737836482614) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 7896125300132025040954) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 1098955282677317644) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 1062964968028782642) (lf 3440927) (lf 3440927))) (node (node (lf 130304007577741) (lf 1144052854756982908) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 76974471331852) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 9224263827654508593166) (lf 139104396091565) (lf 139104396091565)) (lf 3539285)))) (node (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 11745419407) (lf 6715389541134645952528) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720623630) (lf 91270269943834) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13577380161132188794928) (lf 882796790993436698) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1216014783430656015) (lf 878297595049787416) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825541145) (lf 8043681221830785957916) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 137449758998570) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130805) (lf 1062939679261016100) (lf 16712130805) (lf 16712130805))) (node (node (lf 1515673) (lf 1134999476013858856) (lf 1515673) (lf 1515673)) (node (lf 8523341871) (lf 7379535393577343860780) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961242) (lf 9224263824355973709832) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056895) (lf 129749620244522) (lf 1056895) (lf 1056895))) (node (node (lf 95668787273890) (lf 918844288233209928) (lf 95668787273890) (lf 95668787273890)) (node (lf 48933166964745) (lf 9371900864724097204300) (lf 48933166964745) (lf 48933166964745)) (node (lf 729169) (lf 9002920912068589207564) (lf 729169) (lf 729169)) (node (lf 3359023) (lf 9224471022924181962820) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188989886728962057) (lf 3473785) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702673) (lf 7600977371862391160848) (lf 11879702673) (lf 11879702673)) (node (lf 13893165199) (lf 134151224066074) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 137447141097498) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 756694358065217564) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638576115755) (lf 7527046288075924013086) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804250415303) (lf 1157554859760517188) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140443) (lf 8707755005684329529380) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 33537051025421) (lf 810743601377476654) (lf 33537051025421) (lf 33537051025421)) (node (lf 401441) (lf 8043618181331607306286) (lf 401441) (lf 401441)) (node (lf 6241869909) (lf 891789696731136012) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1062960569982205994) (lf 3547567) (lf 3547567))) (node (node (lf 97318121824393) (lf 1144026468625399884) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 9372026973210245202010) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1712289) (lf 945833992576516110) (lf 1712289) (lf 1712289)) (node (lf 3473729) (lf 9224480033421971603530) (lf 3473729) (lf 3473729)))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337380) (lf 9150359763266782461976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948559) (lf 1125990077601628196) (lf 16174948559) (lf 16174948559)) (node (lf 1135041812513849524) (lf 909835981346619418) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7674638256168252850312) (lf 756694358199435294) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16778756283) (lf 9150422816960100646942) (lf 16778756283) (lf 16778756283)) (node (lf 8120901719) (lf 1157554860700041298) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419804) (lf 882796790993535014) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14966841503) (lf 927840490224205876) (lf 14966841503) (lf 14966841503)) (node (lf 2105505) (lf 9371783759039157452854) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 747674507313201164) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 1126007667169984562) (lf 3408153) (lf 3408153))) (node (node (lf 33538124898341) (lf 1135024764781297750) (lf 33538124898341) (lf 33538124898341)) (node (lf 42336231399437) (lf 1157532865501102088) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644636840) (lf 1062927584633110542) (lf 16644636840) (lf 16644636840)) (lf 3342667))) (node (node (node (lf 112710479126669) (lf 900809545336029200) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639143) (lf 9150296715071022415900) (lf 12416639143) (lf 12416639143)) (node (lf 981902380739748034) (lf 1157554857747251238) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204444672215) (lf 1108015258624950298) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 116560313385092) (lf 1080953531370700830) (lf 116560313385092) (lf 116560313385092)) (node (lf 16980091067) (lf 9371927861033094037534) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 1125974681820807176) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513899808129212) (lf 9076689888258703278118) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1315079681447624741) (lf 1116992774085738550) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 954873085387358340) (lf 9298077849736501100602) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14967070935) (lf 909804095509250060) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 1099008059235991602) (lf 3178789) (lf 3178789))) (node (node (lf 130304812884109) (lf 5829873768000938803216) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 1157554856002420748) (lf 130306155323533) (lf 130306155323533)) (node (lf 138554573168812) (lf 9224317870850037137422) (lf 138554573168812) (lf 138554573168812)) (lf 3539287)))) (node (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 3288719405) (lf 9150359758868735950864) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 10804936730) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177937) (lf 1062940778772611098) (lf 16175177937) (lf 16175177937))) (node (node (lf 113810124972175) (lf 878304192119652376) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639145) (lf 9371864809538799108124) (lf 12416639145) (lf 12416639145)) (node (lf 16443449557) (lf 141300800766002) (lf 16443449557) (lf 16443449557)) (node (lf 16712114393) (lf 891802890870865956) (lf 16712114393) (lf 16712114393))) (node (node (lf 14563877001) (lf 819749701120606252) (lf 14563877001) (lf 14563877001)) (node (lf 12819325087) (lf 8043681230626878980140) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139083) (lf 639588114645499916) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105599) (lf 909834881834975274) (lf 2105599) (lf 2105599))) (node (node (lf 26940786663461) (lf 1080973872671359048) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 9372026965513663807564) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827033) (lf 9076743917160580661260) (lf 1827033) (lf 1827033)) (node (lf 3227955) (lf 9076707920249398837318) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686381) (lf 9372026932528314974224) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 141304022384666) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 115454224252954) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 819744752848519196) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624193450011) (lf 8043564129339985739806) (lf 67624193450011) (lf 67624193450011)) (node (lf 14967038163) (lf 1157562556342026308) (lf 14967038163) (lf 14967038163)) (node (lf 140204578857179) (lf 9002920925262728740900) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10478164998020239958028) (lf 927837191689322542) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564849) (lf 9372026949020989390894) (lf 1564849) (lf 1564849)) (node (lf 6241820749) (lf 1107962482066145292) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 1098993765584617514) (lf 3178765) (lf 3178765))) (node (node (lf 11342766217) (lf 1117005968225271886) (lf 11342766217) (lf 11342766217)) (node (lf 181425459003467) (lf 9372081028500401651824) (lf 181425459003467) (lf 181425459003467)) (node (lf 1597603) (lf 1125977980355690510) (lf 1597603) (lf 1597603)) (node (lf 3178821) (lf 9224471044914414518380) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1206988891270283277) (lf 3506559) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16443187381) (lf 9297996766251510611992) (lf 16443187381) (lf 16443187381)) (node (lf 14027432081) (lf 91262820859937) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 1107994367903711258) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 679987) (lf 810737553727979550) (lf 679987) (lf 679987)) (node (lf 4094124077) (lf 7600977379558972555294) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 1157559260491448428) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 1062940778772709414) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270365) (lf 1080962877555081268) (lf 270365) (lf 270365)) (node (lf 1663171) (lf 9371873831031705026614) (lf 1663171) (lf 1663171)) (node (lf 9298154428528259072156) (lf 8707610877302113878028) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3375389) (lf 1098987168514752562) (lf 3375389) (lf 3375389))) (node (node (lf 59927477723179) (lf 1135026963804553306) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344237589254090412032012) (lf 1157560353292206088) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 891790796242960398) (lf 68727060930605) (lf 68727060930605)) (lf 3490125))) (node (node (node (lf 6346382602072256233604) (lf 963859940119330832) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802505322663) (lf 7527046286976412385308) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 3355787297) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 1126035154961088538) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14429905049) (lf 1135014319085289502) (lf 14429905049) (lf 14429905049)) (node (lf 12684992669) (lf 9298275992726942973982) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978123) (lf 7748371176069194350600) (lf 67626206978123) (lf 67626206978123)) (node (lf 14093889002893577470014) (lf 9076707902657212792870) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 99517413531813) (lf 900822190994817082) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839069255) (lf 9371909862027747311674) (lf 5839069255) (lf 5839069255)) (node (lf 14967038159) (lf 1107962482066341900) (lf 14967038159) (lf 14967038159)) (node (lf 3309861) (lf 1126034055449444402) (lf 3309861) (lf 3309861))) (node (node (lf 1062952877965025420) (lf 8043483056850111528976) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306960629901) (lf 78073982828558) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734799) (lf 90162772344858) (lf 17114734799) (lf 17114734799)) (lf 3318163)))) (node (node (node (node (lf 13221798021) (lf 3277173) (lf 13221798021) (lf 13221798021)) (node (lf 3288703017) (lf 6862999522521609830416) (lf 3288703017) (lf 3288703017)) (node (lf 122609439695047) (lf 108862456250394) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177937) (lf 3355787290) (lf 16175177937) (lf 16175177937))) (node (node (lf 113811198828687) (lf 963859940656201752) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 8855419025868775440412) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 141303619682354) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 1098968476816916516) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 927836092177694764) (lf 3959660571) (lf 3959660571)) (node (lf 17114325175) (lf 8043708252224643252268) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855819) (lf 639588116256112652) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 1126007667169984554) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174537) (lf 927853684363739212) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614601) (lf 9372026966613175435342) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810649) (lf 9224434963340837355532) (lf 1810649) (lf 1810649)) (node (lf 3424565) (lf 9224317901636362715206) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900803498022609028) (lf 3375485) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 32439284441139) (lf 6420178589958019465240) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 141298250432548) (lf 5436448841) (lf 5436448841)) (node (lf 134706483601589) (lf 137447141163034) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114908697059469) (lf 927831143905607708) (lf 114908697059469) (lf 114908697059469)) (node (lf 67623924883483) (lf 8043591150937750011934) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804653068487) (lf 945864782056669254) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501002938) (lf 9224317882944665042980) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 990895282853224588) (lf 1080959579020197934) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 8043618184630142189620) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 738667308058443788) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 1126029657402867754) (lf 3211535) (lf 3211535))) (node (node (lf 6789194545579406164104) (lf 981901277938794580) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410282221707) (lf 10805583898) (lf 120410282221707) (lf 120410282221707)) (node (lf 581671) (lf 8707601871202370748430) (lf 581671) (lf 581671)) (lf 3342661))) (node (node (node (lf 86321394720907) (lf 734173610343907344) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443154597) (lf 9372080980121890029592) (lf 16443154597) (lf 16443154597)) (node (lf 8855378520966094717072) (lf 891803990382395425) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528440148023) (lf 1098989367538040858) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295441541) (lf 900809546275553310) (lf 14295441541) (lf 14295441541)) (node (lf 4094074909) (lf 8855364983772758523934) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 1157562559697469558) (lf 14564384981) (lf 14564384981)) (node (lf 139105067180221) (lf 7305793449980110340134) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319069) (lf 837769597188259894) (lf 1319069) (lf 1319069)) (node (lf 1459212463857270853) (lf 9372026953419035902006) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 891789696731267084) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 1062960569982206002) (lf 3490077) (lf 3490077))) (node (node (lf 90673421238059478307651596) (lf 1144046257687216240) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323595) (lf 738678858970333196) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441600868396) (lf 7748515294555805351950) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3391829))) (node (node (node (lf 7527046286980775231620) (lf 1116982327450206224) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515577) (lf 9371765730346996776988) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 141300532297770) (lf 64327672045637) (lf 64327672045637)) (node (lf 1117028513516011702) (lf 7453232293481722200100) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 117659959279768) (lf 810740302842593320) (lf 117659959279768) (lf 117659959279768)) (node (lf 1564735) (lf 9372026945722454507560) (lf 1564735) (lf 1564735)) (node (lf 67626341195859) (lf 1125974681820938248) (lf 67626341195859) (lf 67626341195859)) (node (lf 17114816759) (lf 9224317884044176670758) (lf 17114816759) (lf 17114816759))) (node (node (lf 810742502000967812) (lf 963872585778118714) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 963883583378350274) (lf 9371927876426256826426) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14966972575) (lf 9002893890470824935436) (lf 14966972575) (lf 14966972575)) (node (lf 3522857) (lf 9002920942854914785348) (lf 3522857) (lf 3522857))) (node (node (lf 26941189349391) (lf 6862900443329807499280) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 141296773971982) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17047617742) (lf 909817289648668698) (lf 17047617742) (lf 17047617742)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p33274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15041738b4f0e861c9c3ac813694a71c5c38e8b5f0e322d8c2ea8b550bae2c34196871b16c225cc4ba834d06860a44149828d15f6294c59e817701ba07ec5aec069001520ae38b871b16c22d6426a871916c618c438e8b5f102a17545aa85d7161a0cb4386834d06861a3441587290e8a2d7484d8bd5144208a43288b4f211e07ea5aec7170e362d845ac84d50e322d8c318870d0d1a20ac39487450e3a2d7c40a85d516aa175c586832d0b5a168c5ae8b4f0752100a5a7c04d00e228840ad8b4e902b0cb438b871b16c21c745af871916c61c345e98b5d198e2054394882b21422f0c5ac8631214b13543464bc38e2e1c6c5b0832d17a642841d1871d16be2d7466388150e521df46618bc309ba294c01d8afb0b7e068a3e0c3630f6e1f02850c29105262bec01d8a5297870cb45e987170e3a2d7c5ae8cc7102a1ca4415875117861c6c5b0871916c61c343468633167a04240708a52998f1c5c38e8b5f0e1a18325aec22704522bec01c8a2096a30cb438b871d16be1c645b1836716aa17541d48bd2969f112405d432d8ba61c5c38d8b610e3a2d7c38c8b630e1a16a42d185ef0bda2d3c196858b0b1e135426c84dd16b22d445298367093e18bc06d8a7f05ce1b5c420810d0e4e426c4098a210452184a196cb4f0e3a1c642f685d30e2e1c6c5b08b630e1a16a42d1859b065a18bc318863316b22cf424f80e101ca0f945298a7f02b2150417390a10e4e1d6442081330daa148c5ae85090a16331a850c7170e362d841498159213f1d3c083432d8ba61c5c38d8b610e3a2d7c38c8b630e1a16b41a7834d214229fc0ab854105ce427c36b832d05220a4c420884915f6294c393872d10261d7c3098137088a11240268b51144200ec06850a18e3a1c642f685ef0ba61c5c38d8b6116be1c34850868d105220ac41887270e521cb442088150eaa429452981590216008484d8a21214f08a42248612a14b1c6438b8b630e1a036c06c8b59167a14e4851c2e10dad4286149828d14a6036459e509f85ce150434686d7105242764218840a13716b41a7834d00e2034284cc63109aa14e43468483206e20a25a7cb4f0edd425e84a83648edf1c6c38e85ca8e3f1c7c3b78174a12b1efc3bc8174a1271ddc64fc7f70f792d3e38e87190bde1c5c38d8b6116c625cc4ba834906860cec84885b90c56407c59e8633193e2d3a848c6250b71423e0bb85caa11b1c6c38e85c8a1171c6c38c825f0c952d3e1648b4e99bb150409b4c9f99ba322415d8c9ea113321c5f781d11891421e0fb8b0ca10b1c7438c85eca107333c840c0d7193941fe38e87170bfd3f6e1e78fdaa0fb12ec1c2507b8e2e15f42d850798a9204fa827d04b209d41de1198177037d41d682087ac870b0d541c2505f88a6417a839d03f026d41c638b8600a08f1134005904706a60eba837c33b0b36054281cc59320721212835c59320d61be2836c593201e41ae42687f8a0bb057c2a4905ca0d3057c176831306a1419e032817ea0cb414c2914fbd868a0cd47de50638c4616e2830c22b03ed417e1b383aea0bb15c42d8505b8a8615141b85059877610ca82bc7ab0661415621585b0a0a711bc238862b0a4d41461dd83fea09f064c0df504d86a60dba81ad0350661412e0b28167037d4126310867ca08f0d5400550458c4e19ea52ec70f0e262972821c72f10094106394882aa07f164c3ac88430ff540f6421878ca077057c2a98075027d40e63fd903790861f7a400c72d1002164a3ebc8030fad40d63d4884d909e213275ccebf0a0e3ae2819c8430f3940c612883310f3a210c3d5502f857a3c1a816c4d5090940ae24e8260a05308cc178817717bf2f845ef8350a04f08cc178817703e1313e6278c5106a1409609b82510eb6408e416879ea043189c2dc501f82ee40761788260a0370bc41198350a0331d7c198872d0f6131e663d8c7906a13156381860098a7314c62a8350a02f0c4c1634fd9876a3f640e350158fee20ea806c2e720191bf638785650df9404e37f86828f47213c3d1437f86aa0dfa808c70f0ad21bf2807c70f0df940363888541066204dc3d5900b90861d62804c7150c220cc440b88190f5d1fa642787e88fb3213c3ec50078bbe20d63c08807906a201a802cfd9076d400e3c0871f100e178a3c2c25f02fd1c863908784a003080c0e44fff821a03aa7f3c0451fcd1c96392878a9ffb1e2c1b087250f7d3fee1dc8fed9fb20722651cca31f97189c7e58fec8e7f20dc39f4fbf8976040a651cca30e321c5c7fd86bb0c563efa7fdcca31ff6147c7df4ffb86761c6438b85a30b360d0c291862b1ff30b1c35e4ff78036002a651c5bd19451f2e41187ca9fdb3fb461480d319353fb606b8fec8ef31c943bc4ff586ae00641f383709fe705d47f8cfe30f013fbe23d83649fdb035460d4feb81ce002a7f4c3990b913efe06b8fbe9fcf00640054fcb8e361c5c7e54fe5803603c27f1c8350edd1cde41a87369fc31c6c38c84930c911e6640787989fbf3f5c1dc4fdd879a3f6e1db8fcf9f9e0d827ecc7891faf1fdc3e64fd5879a3f4e1db8fd186ca3f3e3e387b7906a1eda7e6c71b0e2e12e433d4fcb897a19ea7e4c04500153f1e1e683648f8720dc3e147858f0a071a7e2c8230f093f0e0ec83d116313f0625d84748ef720dc3bd4fbf81a630a27dec16704253eee22282270c21) (ReplayFast.packedGroup 6 0x1ef608681008f3f0b2c841474b86a61d2a0b6c16d152d1c8e6618ccf094633620b6c1410e3a1c6c38c834d06920cec1aa85cb0b92412c1c3879f210a2bec0b687230c96188465a87bd17a609f45ab8c5c8f7b32bc3ceca2105951c8e0a0871d0e36172c2e48387210a0d543cf8349069a412c57d816d195e421c165c71d0e321c5c58e8b97176d05b61a6819502821c6c38c87170b5a0d3c165864b0c922e6c122825f08ee039c510879d01a21ef46248bef02da015402989fa85970d241a6904b02821c6438b83430676188c312872304be2b6c1e687bd002a002c0238a21059632046668b1d05762e223dec34d068607ec58e8b8e8e4718941a4834d2096065438d87190ca211dc56d81410e3a1c6438b83d5079a325c1b187bd0e461ddc5f58170992f0d341a18c9717c2006c0fb817e992f0054005804701d2419c6224afb99262bec0a04beb8bb2176c5db4afb993a0f541e68beb15f6325a66eccdd187e05b46494cdd99ba05b406b8c4699bb035c656416d82da2d6684983628f3f421438d871d0b920e1c2e581410e321e7c6578cdd01c22d6266ec1410f3e33740ca871b0e321944325847701be18845af81ad144231243ce83630f7a1c8c3bb908902e12d7e64e8cd906920cec5af479f869a3374317871d0e361c6438b85ad069e423c5db8bb5154e14f458e82e7210e2d1c146902b02d21e7c026805101a228da847c34d19ba18bc38d87190e2e16b41a785d50bb22ee45548b2b0a7e421c5a4828d05be28840b4879f009a01440688a38a10f097c510502b8e3a1c6438b8bb714422c72812c16502f9332e65a83cd1995337638d871901b603643284cc78e361c6438b8bb90cbe2eaa5cdc71b0e32192c0728648972f17645954b8f8e321c5c38e8bb70b5a0d3c1a6834301a207ec51c8b2b00a617645f74b1d8e3a1c5c58e4b438e3a1c6c2e84b1d8baa176c5934a978e3a1c6c2d685a9075e17223a5c49d102905060a090850e2e1c745cb8719173a1d2c2eb8a2116391d2e3a589af832a1dba3a5d0850282312438b89af0e362e6c38c8b9d152e2e3c3188cd70ca220548468245195e0e1c3a58360952f421464e814118921c5c38d8b9b0e322e7423b8a97195e1e343198cd709262b6e06b8cce952f42140a0871b0e2e2e6c38c8b9d152e2d0c319849d19ad2a5e1a48343205529661d4836c8f1b0d943a5d09302e51d0e38e871b036e172a0f0c72f0e9505e61a681410e2e421438c8b9d0e3a2e5c1a181fb163a175c84441418ede1c6c38e85c902f201340b487170e322e7438e8b970282008401c8a3302b608a422480bb0e861c9c3c68a59168605dc58e85d705ca078252cc717028200ec52c803914661c6c5cd8719173a18cc663414182f2005c38b871b17361c645ce81410c6618c45a18b8f02ee03943cec5ad069e0d34040807f008a033a0a0c179002e01340b4871b0e2e2e6c38c8b9d0b5a0d3c1a681411466033c022879d152e01fc2a082e702ee2d0c146879f82ae40923cec179002e421438b89ad0e322e7438e8b9700da2c742eb878519ad050684287170e322e7438e8b97028205dc58e85d704be335a0a0c71d0e2e2e5c224822902b605e402681690e362e6c38c8b9d0e1a2d0c170828d198e2964128879d0f3e1c9c39487430f561d6c05b83310282337454b414181061c6c38c8717069e036c837865115b605046184cc78e361c5c5cd84dd051a1c645ce82e102b605a4128879d0e4e427a5e1c5ad069e0d3401c80d082f3421438d871717361c645ce871d172e2f0c5a18cc70ede05dc0bc8b1d152e175c66b80e50c622e3a663c7171786097c5a141798e2e2f0c5a190850e322e7438e8b970b5a0d3c1a6817702f206f458e80d112ea28ca5e9c71d0e3606b42e54bc3a10a1c6c38b8b9b0e322e7438e8349067609143198bc319ae192c64e86210b9633640d68b5f96be31ba5e1c343210a0d3438b871d172e1c645ce85d703ee2c725afc27d16af09a41964a5394a617d25aac36116a3424c0b84b4f8eb2210c3a74b0d8e56205a563c0610015294e1a6834303e128861a6834303e525d609681cb0bae013c0408bee9057005c005477f8e5e1dfa196c32d2119205600e8370865b16b440a8021065a0d6c38b871d16be294c5aa84410e322d8c2ea853d12e625d4386834f069a20ac02683db0fa21c9c4098613045228847f380ce90571c5c5298b55102a00842d6834f069a20aa196c71714a62d5440a80210b5a0d3c1a6832d105703444158a20865b205401085a90b5a0ebc5a787170e3a2d7c38c8b6314a62d542ea881500420cb42d6834f069a011483780cf180a2b1c510808716ae0df40814a5394a60cb45868cd70b5a168c5e1836716a2100a5e1c32d0e361c645acc6490c4a420a5a8c32d0b5a168c1b383f9008e2d3e38b897312ea2cf600a800a961b0cb438b871b16c21c645b1897312ea16b42d1863116b20d9c1fc840315f7005453fc0470015294e19687170e3a2d7c38c8b6312e625d42d685a30bae2c3452983f90806011c039800a94a71c5c38c8b6314a61c6c5b0870d06b60d9c5ac863109aa14e434688290e4e1f7c242482b8e2e1c745af871916c61754196834d06862fbc0299086902b0cb438b871d16be1c645b185ad0b4620542eb85d5161a2d54529882b16a2100c026807100ea288453f815b0452)) (q (ReplayFast.packedGroup 6 0x27841b38b9f00151d460bc80af0e4e1f7c38c87170e3a2edc2a080650e362ed42d685a30ea2100c1ad8367174a18c481647518e2e1c7438c8bb7015e1c9c0a087590a82055c032834d06862d5c02a81f7164d0f5e38c871d00ca16b42d180490bde0ffa0bcc0b3037a2d0a059c0af0e4e1d6438c87170e3a2edc2a0815700ca1c6c5da85ad069e0d340688a3702f218cc5a38b57009e2c9c0bb8b430e2e1c74057872707ae02cc5d241798e3a1c5c057872707ae2e9442087590e322edc17385410e1a1b4c36b85d30d3e1c5c38e85ad069a0d3c03280d1146e1c645db82e70a82055c2d1859b16ae04cc028817908061274248852519a214245d743d78e2e1c742d6834d069e01940688a3710821f7c3ac8719176e0b9c2a081570e362ed438685a30c62135436b85d316ae1214028835b080605e2059cbd30e2e1c742d6834d069e01940688a37015e1c9c3e887590e322edc173854102ae168c2cd80b306b60d9c0a08051088604d45f183d719460ec45f985270fc902ce38b871d0b5a0d341a7806501a228dc057872710821d6438c8bb705ce150438d8bb50e1a168c2e580b1009e0144593817902ee100c5a385d3163902c60ab8136815f1c5c38e81570e362ed43a780af14b613741498106815f019438b871b0e3a16b41a7834d015e28dc0688035006e1742057c7170e361c745da87511752133c3fd87650e322edc2a0815700ca1c340578327050e0cb4079810d15ea159c2c9814b016a02c45e340af90521c5c38e80af168e1c6c5da87511752133c05987ab0e322edc17381570e1a0d0c19d83310ec61a2432f832d01e62bd4182908a8ea31c5c38e80af168e20a438d8bb50e1a03dc19682870ec603848528ba48167019438e8717044a088457f9027164d02be3d587650e9e1c6438b871d176e0b9c0ab80650e362ed438685ad069e0d34146873114b61d442c284cf175203d407b8af5065a0c24198814b0106033451b80b30e3a1c5c19480af029603d457a40b38e2e1c7438d8bb50ea213645c584cf175216143a7873114b60a343d587650e322edc173815700ca1c3407a80f715ea0cb41848331029608940598aff00762f1a3a8c7170e3a1c6c5da828d0e322edc31988290e1a1a32398c28d02ae137408340658e321c5c38e8bb70e362ed4026873114b6056426e8293211e1c5c38e801513be278400587190e2e1c745db871b176a1d445a3863300ca019c59385f5028205b483347518e3a1c6c3a885ca8e9705643a547518e2e1c748498af517061c6c5da873114b60a4c26e81590e322edc38683492056407c59382e5020e03ec3a8818b0e522cdc3d6830d042e0cc2815c16d0c5e005438b871b0e3a2ed43988a5b052613740ac89df0e322edc4f0810700161d3c0338727154e03ac2a082e7093a40aa824c71b0e2e4122851c71b0e32123c850c6250c91427e19881090f5a426e4168750a127302438e871713be278459e508f954e15045ab8b4f020d421e3d6833098130d3c022906e97071c7438b89df13c23024005871d0e321c5c1a7834d067601145c1821320de2cdc57a8085146e018c03081410bea0b2c643908718dd302638e871b069a0d2400b800d17fb06fc2e54b838e321c5c38e8bb70b46166c1a1833b008a011c5fe8ca3059a149c6048b830d4a2eba843c71d0e2e0d3419d80830406084c59b5075a0ea0cc2838c71d20e130c60ac810b01761d163a8882d0e891f962858bae8e5b1cb43f24731809a005438e871713be1c645db89e10e362ed438685ad0b460d3c0058045008e421c8378aa715ea055c2a082e716ae1d6c3af87290e5a1f8442487630e6230c436b832d02da174c07b83f917520d6c24e84cf090a2e923b1c7190e2e1c745db871b176a18c43198ba501c22d1a398c7190e2e1c745db82e70a82055c38685a30b360c2484781350eae1d7c398872d0ec621240a386d30ac21a7c2938baea11f1c5c38e83430676423a3d0c84f0f4130c638b871d069e41bc57a8343067630c4847c11b21170b1c5c150878e321c5c38e8bb70e362ed40338065028217d40b68b2701b6176c5d2863119ad419e2ed8cd6a07f055c08e8561207e04d25cfc71d0e2e16b42d1834f069a0d0c1fd83bf00920ef45d780cd027e41bc5cf8a37154e2bd4043811d17f140ae38685ad0b461d644208b570dae01342e9840299bb20c464bc8030ea92fae10e8612972f01240054b8f8e3a1c5c107860096af0b9c09b4b1d8c66428a410c71d0e3217ba40ac751105a1ff23a3c47701d51cae39587468f3f213c3b1479d86a620523a5c10b169e04da31fc837104105b631f87190e361d2c0b6871d0c9218842f6879d0e862d7a3cec71d0e3218fc38d85ed0ca2097c3ce81408c7f050438e87190e2e124c31f89e113d217b42ea90828c7f42140a08b1d059618fc8458a208c7f05043a5816d0f3e2c74165800f0c7e28840d59024963b124c841479f8e9605b400781410e3a1c642d1834f06861e7c2da86210c7e17b45af82cb021a03a40058065027d1e7e3cf8afb21162c7438d87170cf92c760a090850f3a2d7a57dc71b0e2e0d2419d827d0c42131433d479f892611dc3a581410e3a1c6c38c908d070e2bec310864b0b96091412f8195163a28843cf4b1d8e3a1c642fa81cb19b92bee3a5816d0e86124c2d4859b06920cec56dc4c704fa) (ReplayFast.packedGroup 6 0x2e841be8103010a2ce40c5876e859700540774033a11a16340828729016602bc38c87170e362ee438e838717a60e642e581950066301c600802f0e6a1e9c3df836106c60f2431a847b1692300c0bb84bb0ea60b2c2fa8b5e80671c7438d80b30b960e645e983870b1a041438c871713d2279c00d800b0e5216b41a6834f0066033c51c8169067602b43aa8c0915f2084c0428b388eab065405787190e2e1c6c5dc834906762fb45f8802f0e6a1e9c3df836106c60f2431a875120522d222c6c7190e2e297c38b87190b5a0d341a78033019e28e40ad871b1772137414981070eaa200c40d8065089208a42c64729806602cc5e987290eb30e6484647298e5212ec3948bcd0ea616f45eb47538c521d7a394cbcf015e2f5438c87170b52168c5e8849f08f62e9a35fc3a3211912063148fcc81671c7438d85c90e3a1c5c38c85ad069a0d3c01980cf14721d64394871b135e172c1ad86bf00ca1124114815b17721c342d4859b068641c4308818b03e2205c5b18b2b10320a1c059882f0ea61f8c82f8ba709aa1a2c3468653198e18d42638b4908c2041c2408a5f0a76036455449af869a00cc38e871b06922ff23acc34d06762f4c10990708e5300cc54b46bf8e321c5c4f389e9002a29fc38b85ad0e3a166c21985fe80c30f9c023807880671c6438b871b17724234394908d0e2e1c640198a3902b6008403088030eaa1c6c5dc89af160200ec52f84dd02151636386861080c342342c68a7900ca1c3435f4033a11a008438c87170e362ee41a785ad069a00cc0668039006e2c0452f82910e2e1c643ac8b9d0e362ee426e804d13ce27a4005805f00c22aa4595853f154d1d6638c871713ce27a43ac458d80421c6438b871b177201941a785ad069a163c2c68449088228e45ce80cd007200dc038806f009a2c0452f8b2b15520a44553c2e30e9529e603287190e2e089c1148b01007228e2510cbfb0e321c5c5108b2b180a074c5ff482190361f9640187488fa308a422480b68edb20c4401875502130564084475f8e361c5c33d475980c6002a394c29105262c0401d8a5e8e471c6438b861393ce27a400540af815e05b63128fe0815f1c8c3a180af0c2616a42cd8349067605b43108ada82db1c6438b89e9015e05b43ac8aa7009a279c38d85a30b361d7c5cd80471812018c554852315f228e43948bb28eb31c8c00787190e2e27a424e83a906dd1c8e05786130e2e1c64595816d13ce27a438d85a90b46166c54b90a3093a00745d388210c921e143118621098e2eac39187591766118c62381d319051d6629083bf001502be3b6816d0b5a168c057849d07f61d6438c8717069e168c2cd8343067601241df82c702a204fc5c486c10fa22aa2057c76d0e361c641a68343015e19423acc7590fc927ee007800a81bb037400547e58e321c5c4f389e9001600740078a968edb05b438c871713ce27a43b1c01516b91d7e3258feb0c911ca603284490452056c3868535023a04c43af88030d7f206c308461382da1d6402687e5008e019c03186130e321c5c1a1833b058e2e243b686bf0ec5184e31780650e2e1c343948a7913f60b94309472982da18bc032871b0e2e1c342d685a302ae15041738137154a1d6c2e985d70e520fe459487e106b612748168b208fcb1f941aa8b3d0eb12a962a08b5714a61b5a3f2c0650e321c5c0b389e7125a2bec41085d70fc91d661aa871b0e321d64552816d154e127400e86490b6a002a57ac4bb01f91d4638e87190ea20502553c5ad0b4620842014aa58eb20d541a6834303e22a360b28ff694e7056414984dd020e33743464a5b8a820b9c36b813314a7212451bc8030ebd286e31085b893c327845528a8d025229ca4f0c9e115a604745bf484186aa16e235fc7190e2e188c35f47df86aa18947e047638ec61f7c15e82bf18f51f7e64882b919511db638c87170b46166c29385230c561af2397c72f0ed91f4638b89e10ec7305461b82bb18351d663b180490eb11d8e2d18343069e04fc2d6834d019a1f7c02587d10e4f1c7438c81410bea0b2c3b14613889208a42eb8a1b10821c9c409861294371c6438b8aa90e1a168c2cd86d70da214cc34f852715492786091811b15dd1f968248b5e8fbf0d0c1a6804b0e3a1c640fb85ed0fa30ef483f47ab857e071a3b1c717069a0d0c5f781f70ec627ec02a8a1a8ec701440298a788eb31c6c38c85ad0b460d341a1816d07fe0fec24e8651104202be12f81f080cb1c7438b85a3069e0d0c03280af027e2a9a3a8c5f505962fba1ebcc2507a22f720bcc4d502ae0a4c0858b4f0265039e0f885ee81670d0c1a681f10e3a1c640a085f505964222057c7170e3a01941a68343016602bc0f88b26815f1c6438b871d176e15040ab80af0e4e1d64386871b176a21043a885d3163a2d1c17386d716ae18c45d280e702f201944ef89e10b5a0d3c1a681cb009e28dc06683d700151d4605980650e3a1c5c1a6834906860cec0fd8b270ea21d8c5ef81d317d11d8e3a887170e3a01941a1834d016607ec59381d903ba30f23a8c7170e3a01941a1834d016607ec8448b2682f302cc032871d0e2e0d341a1814102f207ec59382cb00aa2fba0bcc0b30e321c740328a5281671d44842871d0e2e1c645db871b176a0b9c05787271082150438687510ba61b5c3188ba502f202cc008806513be))) (q (q (ReplayFast.packedGroup 6 0x418a552c3d10769177e2ef860709e62c9a539c24502e9296e307884f961a1ff2421c15720e502ce0ac80b2906f055c552482d8a6a40fa411c35920a505e629d8178903f055c52d48198e224262407c1572019042e26b810a90131c4c539470d82b21c32394c5370e511d4e388875290071c4c58e47f78e2a2faa3dac15716ad1e9e14e901a8d1b1c4c346468b8e261a2a343c7130d0d04d60ab81348267055c099413182ae04c237cc70f0df11bee38786fa8def1c3c37b46898e261a22368c7110da102ee0ad80ba816f056c05b460d8e2a1832305c7150c15041e0ac81068da71c4436946d78e221b5a367c7110d9d1b5638886d48c1f1c5430747938f6a1e4a3b0c7b50ec11dae401876a8e7b1e9c39e473b8fee1cea3edc8190fb51f5640c87d48f2320643c847eb905a1faa3f0c82d0fc11f1641687c48fe7210c3f947a590861e923f8c84f0fe12016407881e8fff208c404473990461ce2399c8370e65164e40285928ffb1ffc2c947fb8ffa164a3fcc7fb0b251ec63fc859286631ec419847af8f5e0cc25cec3531fcd05160aa8144828f05540a3414982aa052205cc15b0171052e0aa814a935f15c44d7476f8e321dba4f4c71913d1297e0b18a5e902b058c40a4061803201821b7c01f06dd05f60b2817c8c270b84309478580361e123e8c15b0fa11c8e29a872297371c548534b9186a6416a5c5c15f20f12e0e14e907696ff0a7480f40d182c60342065c163019503260b180c8819f058c067436d86a60db2066c163019904fe0af813e87870d5c1e1436b86a60daa1b8c35306e111c61ac847088df0d64237446d86b211b25b7c7151f750e0e1aa838287030d541c0447386b211ca1e0c35707810f1e1ab83c6831f059c0c743c586ae0f12378c7190de106460b381908327059c0c9418d82ce063234ec71b0d3905ee0b2817a82ff05940bf415182ba0542385c7170e151bbe38c86ee8ddb1c6437646eb8e321baa374c7190dd128860b18a208ea30d4c3a84b6b85ee40ea3d6c1a306621eb43bec82d0ef92d8e36386c296bf182420286028f670cc42c990430f652d7606b8e788f531ea41984b5b86621ed43d94b5181ae3aea5a6c42f0709177e36086c70bbe18243004b49879a0d8254bc47706c51d0e3a18a968f1f213c3c7447586b211d23e6c3b90d5640543e64b478b7e33125a1c3c907692cf623d836282df09240b747ed8fb620643f64b398e321c5c28f86ba904b203c4124839901e20e259bc3430676328c1664aff83a6071a196caff00661c641968aff0d462d6a032c71d0e3201945d686a316f12cd628583b8907b10140fe86048f171e2c35587a710792cae01c80a2964f10141dc4b2198da09a464d4aff8e320cb4557cb4b0d422d32019c6a70d4a00ca4bac71902822dbc3508b68869f2f8c0ec8c6e81c70ec42d18343069e04fc07185ad07fe1c7438c859b06760b342938b27155e2bfc1eb8a2315022dac4ba8b6e87af0ec41eb850b145d2bfe38e871915fd2abe59385ad0762168c1ff871903822c8459a86a3155d2c9e1d885a30b36149c38c8b2707ae28bc2858ada964f0ec42d1859b0a4e16b41ff8b01155d2c861d883d7057e28ba580cb110d4e2c62557c3b10b46166c29385ad07fe2fcc61b8cdb1f8607645888129155d2bfe5bc8a8516fa25d451343d787ae30b256dcb150d462c8a517cbf307a2336a50ed005038d280650e8a2f01162802554c08701122ada553cb931722175c58c4a7987ea17b2085c157051e042a31dc63b0b71297e11a80cc94b315e42634a2188ba08f406749e985f61bba4d7c44b20b1205e22985450b61184638a8610902b116c066476f8c8e1534376475f8e320a84321869c8eab08d40fb475385ce1b523a8c01314b11d262708577089a16c2394c35d087e0f6a391c15705b2048c099470d89a2041a0bec01b02f904de0ad80510a7e04da35fc15705c6013c09b46138e2214e431b86d68b1b18941ac849308e502ce14984dd0b262054083403381661c5c38c80150066011430940b38b1a003c2d185ad01661afc1fd803300921c8a35fc7190e2e0d3c2d1834d06862e7435f81f716561d4402a813f15511afe38c858d0e3a0d341a185f503e206f43b7458d8e321c5c1a785ad069a0d0c0688a390b1a1c3435f81f68e1b1c5c38c8b9d1656014c3a846bfa10a16362d680b30066168c1fd858d084641fa2c6ca9701671c5c38c85a3006600743918343069e011409f8aa90b5a0d3438d871d009202cc0688a3900ca055c041870d01c6174c853881b10061d243e8804f165601445ce87590b5242342e5905f204e03c2071c5ad0b460d341a181f707fe1c9a059c3a90b9102be00e800a806702cc3ac80b30e321c5c1a785ad069a00cc51c86bf019d00ce2c68033177a019438680af01c61ca4510804d0ba61f4441090a681c711dc019858d17f6300438c8717001e005406f80e317922f6452f8aa9004a008c027873596a20d8a057c0af0b1a301c01987190e2e1c6c5dc834906862e9c31a826116911ca638c87170e522be44f389e9001616345ec87190e2e0d3c2d685a3068604fc5fc8aa9023a01445d98b9d077e0fea394c34f20dd16361a7859b06760544059908d07460d3c38b87190b5a0d340678a3906762be40428b3904261c6438b8af9211a02cc2d6834d069e0e8c0678a39010e) (ReplayFast.packedGroup 6 0x19a46318c5f16be285c3b987bb02ea05c41b284d307221e243c08fd7100e0ed41db85e108721574297884f16dd0e462698289079a074c0e381c505aa0c0c66e82190f8e1eb41da83b70722157429787b28cd31a7c0e983cd0cd21ddc3b98c9f1fae3f143ff836106ca0ed41db81c7038a178421c855d0a5e087430888110fe204ac287466983a60f340ba81710cd21e243c08c9f1fae201c1b08365076e178c2f084d30a5e18dc5b784830e5a206a334c6690c56074c0e281c7079a285c1c383810706101420c84a9076a1f1c4038cdd16c6054c5e08c5a8cd3074c0e281c7079a31a466e8a170f8e19a25e6c78916bb327c7eb83610cd32f341da446d83a6119c2368c6b0c5619a43bb87731fae3f143ff81c70b7616f41548edf18ca31845838b5d00060f241b8836d090e0e945f546698b7a19a2806c62b08e540162e685c9054a1a725f5cc5b17d519a6233846d18d619a4636c5bb1dbd19a631583590b72000c0e98c6d0b7640141e483b709e619a4239500586e219a6247866898db074c3e78725038e16ec76882b91c2131ae2dd85bd1dd1316e28a851b0b612fae31586c51fde15e462d85b08c7f1384238446d88da119c25d863e968710145a1836c8c7f2fac3c48fd70b7a3b846358c6d07320e04202857708320ed431f83d11aa93fde00c836c97d7074c0e385bd1dc231ac636839907023b542bb84190c7e35541208bea98b7122c239446d83a6119c1c28383080a113459283a108da1e247eb83b90b7a13cc7f78ee088db071c0e282a9085610bc6ef862b0b7a316c62e85b10a2a11b42a686c29bbf3b841018dde9fdf18ac23a4feb88ca0d927f3c2570c993f860ec8d3e97e706d413781909773034c74b446788ce209606a84f581ae37e223cc0d71a7d06c610481b1031d119e23c84671772074c7f08ba9076e13d40e98ba9076a10145ec82630d3e2d7c3b9817102ea06540c781fd038a1e0440385e10bc61824113843b05c22094308863317e53f861e684671f9f03545f64c2585f61b0a5f6c0d71c612ee62518bb9184a074c5af87bb17520edc5f685071c8130965dc84a103a63f3c1c24bb9879a128c0e98bb918493f3634e85ca88cf11e47e6846703a62d7c3b98171175206541da818f032210140fe8263038a1e0440385e10c12209434285ca9f9f10145d7446783a62ea42334fcd879216ec7e083991f8700741b64fc181aa177606b8e3283af17842ee81d70da53eee39e87be99bb0c0c7f187b7100e05d40b883610bc20b541448219088a4022668c385070610141c38bb498b31c940e24c5787320e02602c19b02e12fe6009904c96bb074c668446788ce0eda23cc5bd08f12ca63ed87fc964b0e641c1447988f21982585c5bb1cf919a67688a0f1dd919862dd8b088c7f0064826836d09be152c2d845df89c61a7223cc66116ba1a7c0e985df0c7e0e042028b25079a11e47ec463f83a62ca22efcb0b0c46074c34f839907020354202842f0c7e1ddc3c48175038a071c5fc823f0bbd18fe7eb83b507920f441b6801901ae353a2efc2a9085e0e640e9869f03fa30140ba87710eee1dcc31f8fd70ffe177c37985f70cd21a142e44c0581ae2fe616a830318b2315c6e08ed9058607fc12587a520ad2d867f881c496172d841c0840503a62c2c5fc8fd918070f345924bf996161a7c592847983a60f345af83b5142e1dcc3dd87c702ea05c41b2880705aa11ec23c85e10bc62dbc5f9c6d3213a204a5b0c1d316162ca61c38a17164b035c7674b0b87321d645838381070603540018419085641341b684df0a96303c2d84a0f849205d2330c4a30ca6199c32d8661141e2c2606b8ed0960f0d4c2dc4a4f821a003c0214a17879a0d845af87ba941f12841c2842f080a0e0c1d183a1073a174c5ae81d3149e2fcc0e381c503fa283c50b86010c3a170459481f306660cf413e4a178e0617dc13e829b142d283e0fe8a0f16c217043004a0f8606188c2fb86ad16120d1419e827f019e07cc5838b0b141e087416d8c0496131a742e58b09046606fa527c1d309420e14217842b06aa174c2dc8a4f164a0ccc19b870303e624b2592c15104fa0a6407e4a4f870a10bc215897317f2040a50bc30304fa0d1419e827f052a0a6406781f31606293c50b8b2505aa056410d8c0299a32d8c27983b6998f080c0e24b63838e178c1548b6299530e1c5a44c9b84c606540c84c3782c2057407e4c2581ae3d0a60dcb0d0c21305631186c50d861c0c36e835084ab09540d49024981313c40774c07879a3fba602c15b180711248044c018d5a16e25ffc7010bfd2ff6414909d0da52fee10481a7031d0fce1f9837097e72fcc3c44bf98e0605425f9cfd708ce0ee25f8c3d117df02b402d4bed879a0d9423183b697d7074c1e88b5f0ee605d25f1c73b0f112f7e107818e97bb0f345d98b5f080a1eec1c0838706c12d7e7e287cb0ffe07141da85e103fa2d7a5ecc193032207f40ca8bc8979f07240fe8192979b0e1c2028380979307145e3cff102e12ef631186db0d85209630185ff03fa1bcc0e28669104a1e1a5d3c7770f122e9a5dcc4a1070a10142338ba907712ede1e68bb59f9e0ed25d9c1d3079a2ebe5d483b497571eec3ff85e297531f1c3e78fe30e4a2e9e0b88ba5838a2e860ca81fd031d2e7e1aa8b1c96af07641e885e2964f007c0bf4b1d82ca)) (q (ReplayFast.packedGroup 6 0x1c640a08b930d4625d2553c71d0e322a9a861c3cd16a943060b883b51fae1dda85bc0e7216e335a85fc2910d1942f682087faa17716ec66c50b999b2074c62650b783a6322285ac7ff0bc142ce3508ad2981b039c5f482bf185a074c60650b1804a30c2853c1fd0c0142261aa908b214d313e109860097d3039c1a6834906860cec66d8c4f03a632425f0d08917d230f40ec8be097d3074c0ee8be8a0e300448384ccd999a0f3465b50af826a42b63ab883d8f3e051a019c0330e3a1c5c0e2883d077142ae15d81c8a11b320c06b8c78a10b1c6438b90849fdb3fb41da50858d761af427982a91ff541c60d5817a81cf039c655c3872119039e838871d0e361c642d4834d06860cec65585c90752039c2f785ed07ea0da40f88bd3042641fc04e904699571c7438d87190b5a16a42e585c9032a42ac3a183af037a42142f783c9039632ac5aa8c3b0b7e310a655c743195616fc62e50aba10a0f2438d871d0b9641c4853818b17a61c648558c7d188242b45ec50ab8e361c742e590a717a6065438c90ab215b072c2f750aba0e207f48558ffd038942ae5aa8c3ca153168c2cd84690a4131ee64180d718f5316662c83b4a14f41c438e8717069a0cec109842f0bfd429638e8717069a0cec10984290bfd2ce63158b38a147059c8105099897611d284ad09506c1424e38e8717084217fa3c5c78b039120e641c8786a11f0d54845c1670b7141e65e381c69057059441550779fae0eda839d09d0ff141be5cd88210fa1419e586875c9fbf3f7c3c440338066071a82fc4c50709416e2628382877b0ef40054a79898a1a02073c71d0e3229e40735059961a2152073c71d0e320d341a1816501cd415602383ed0785414e3ed8854a087050435083b6a07f04fc17980eea077153c176813ea05b150c293502b803e0db2774c32102a13b8627384df06fd355618d8cc1853209f265ec7cb076931ae84e905698d30c5c163425584aa18ac1ac81d7185305942dc4b09879a2d8a330c2e9058d0e46178822b06a109562de8b090cc20e440eb8255035a31ac77083cd179a072476a82b91c2909560eb85d3076230a40d88bd318ca06441068255003631a2614cc6b1dc235546144c6183b20712614c3cd179a07121c8cb090cc2075c2dd8391035a31846354391803e05ec0e581c50f123f5c1c88cbd198240ac7744c279852309c1a84c55841a3152815cbfb003e05ec812818f03220bc4106829506a12d7e31186470d852c262dd85bd161109565e981ad02ca418c0048005204a05ec12a82f120c20d442d285af02be058c1fc80789613075c8158b0900362d7a5cfc3d1079a35aa5afc1d716be035c76881b1035a2f4c1068191204a05ec14a82f1192a0d425afc1d7173e035c5af81b1035a2f4c106819118d340940bd829505e20d440b085a502be16ac24f80ea96bf3b3c76c83cd08f63f1c3dd87cb076e141c7064b0983ae006c0eb8c6520562c240eb8c65173e035c7678ed9079a11ec7e387bb0f962d7c63483b4a057075c330801f205606c40d68bd318ca0644812817b041a0a540e582f1038a0d443c48fd701aa0e4460f502b98c22c22814c4e5098d407e820868ca037043407750159a66034c6b84edf88120ed273dc10d007d370e0698e4498d310140e58603070217140bd4c07a06a1bea50bc603047a0292330c1fd03ae319450b85bd0b763ba42de866098071f1c3db8fc6942f07f40eb8c0318ca16f40eb8c61142e3b846e3842f1dbd285e63081d70b7a0d546348c07076a0edc20285071c1e0e041c386030b8a006c0bd81cb142d354606b8ed898d305941e883cd1aa2370c00b8fc8980707f40eb8c6503fa31a42de81d7180639ec76a4edf8702180c1c385c5142e35560e581d902f6005c6aa4e7b81a63852601c35503fa300c60383b5080a02241c083a3003605942e9800b0106180c30385c50c3a28843808703204a05ec17881f700d205445004c078f8e1edc6034cdd83b2016a603cb9f01ae3b3c6038ed8995306f41d185cc98d3075c6308c65835a063a631c1d917dd31860eb801f06aa194c3ac8c57164a0e642bb836f06da137c2a5844b0b62058419c815d068e09f407d4c5998b21f3a5fcc3a917f1020625d907d070611340404bb9977237f2040c3831fde0e8462d407d8102000403e446d89762c920ebc1d708da317e1ac8167187318ac2dc4beb801a010a5eec18b17b12d0e17a86f096170a6c34e446788320e741c041d788da119c0eb84671c02034c74d439187322d0c1c041d79616075c2dd818117ba074c65f8cbb1ef60f3450b8b5f0ee61eec0ba817106ca0e4431b900297bb074c5ee81d317d61e047f1817504923d1a5f5c1d3038e3d1c15c8e4483af2c2c2dd81d303021a7c5f58cbf19763dec1e68bb316be2ea450b87730f760edc1c3843902ea05c41b2855d032a0e4429784d3100217343c088490c12201c0eb4beb83a6059c1aa906317ba3e12585c5bb16162f067a98baf81a63942585c1d307320e042028baf07923f0a334c7210ee511b62de866908da2c2a5b1c3b709e62d8a334c5bd0cd12d8e239847706c919a623684671d0219a473d884f879a213c1da840520f9213e3e387b719521eb625d83828e5b1234239466988ce3a0461d8c390c560e645838003209a0e04245848708324152236c46703a611b41e685bb0b7a) (ReplayFast.packedGroup 6 0xb40198b3918f500ce1a6834906860cec1eb80330b52322c314908c8b5300b401990930b7631fa019c02d0e3a1c5c30090a50e36172c0c58bd30b5200cc15d8605189e30fa302c0330b52039c30245a987ae00b484980e70e32330c2dd85a88e3300b41eb871d0e2e1804852909300661c641a6834906860cec3a18c7f17a616ec3938c8b0c42322413082c918f21b241248b408e871c7438b860103fa1c6c2e581950e86074c5e381c28e871c7438d85c9070e00b438b8601214a172c0c58bd303fa41fc2029093188616ec0e48c4d0f061a043e184a106f51c9e016871d0e2e18048528bd31879181664382bb193916ce65c8aec8b5b047454545a999b218a484143d7805a0d5c38e87170c0216e40b390a480730d5c005403380663314849802c8067324438e871b0e2e16fc63a85cb17a631445f48bdd0c0100b601c83d7005a00cc3ac8ccc80670f5c01685a9196e32ac2d6802d07ae31d40198bc300721c7438d87170b9606545a487b90ef616f466f8a7904c6429c0c445ad99560f5c01685a9196e2f4c5f483d7005a1c7438d85cb17a606545aa8c508b531d6401c45a38ada0c44835459b86221bea290ca9315b2046c5b4448194c22ac40918aac87af00e438c87170b46166c1a1833b211218ac16385230d810d7e2348522859b16d47fc4141810e021462c409d817a00fa032c1350fa21cac3ae403381ce00b466d803301ce328c6374033805a039c66d8033199e18ac84780388067039c840402d97860b3403283cd006600b42d685a301ce00e43ac83f90d3e1c642cd834d068607cc04e8b1b0282074c62284810a420f5c623414180ca02745e182cd079a00cc2d685a301ce00e43ac83f90d3e1c642cd8c8b090214841eb8c8280cb00cc1a68039005a0b343ac869f1786039c2d1859b06860cec65a8c41090214846568c93059207cc63e85050576074c58a40338e361c742e5834d0b9200e41d18349005a06fc16681950eb22f0c0328c4118fa074c0b8877317523f1401940658e3600e416685ad0b46039c3ac83f917861c641e6814100ca0276016871b0e3a0d342e4803917860b341e686c9013a16b42d180e70eb20fe40a086a1070e1a7c38c859b068607cc55385210c4a192423b90a906be0e143dd84051979027638e871b0b920e1c2e58195189642dc5aa402d859a2f4c04e802d0b5216cc36485bd18e116ce2d685a301ce00e43ac83f917860f340a0871b0e3201922d4c0390eb216f462e402d813a2f4c16685ad0b46039c01c875907f21c7438d85c90746172c34f8bc30e3216a42cd802d196a32c424086c90a42127c656850517262eb45d88ba30bb218d45918b83168900b65e180390eb21c7438d85c90b9606541c385ad0b46039c1fc82cd013a0f3401685ad0b46039c01c875907f21c7438d85c907461a7c5e187190b362f5c5ea84810d9214845e883d78a0a2e4a016c3cd16921ee43dd87330f9600bc01690430e3a1c6c38c8b9507ae2e62196c29309ba0cb21ebc29309ba1124114832d8d1605b63088b0d105d0276166816d00722f4c57d90490b5a168c073875907f21a7c5e187190b3614841968505013a33540a08b210d422d4a196c03917a62bec82485ad0b46039c3ac83f917860f5c4ba832d079a332c62e826919250f5e34f90c6859b039c84180e700721d64657871d0e3617241c385cb032a1c642408cd90b7a31bc5e98c49059a09140b98777193e0d8c23b90a106920d0c13042cd807205b41a1834d01ce120466c85bd18de2f4c0f9871b0e2e0f5c1668b050caa2c0a166c0e71786321c34f85a30b360f5c86382cd0a4e30342858b3e87af039c66b8c4904923272166c0e7185902760738ccf079a32b2032c655173100e604e80391786168c2cd8b370a4e0b340fe85bf00c90d3e15f81c880cb039c38c8cc318fe331461082bf0a162df40e480650f12175483b42cd8e3a1c5c16684050c090b3601c80e7069e0b342df8cc2869f00e404e8b46859b2f0c01c809d18ce168c2cd8527166e1c642df8c21057e142c5be80650bae17547ec40e38c22208405c409d994600e65e1871d0e2e16b42cd834d06920d0c19d907f080a10cc01c8b8f0c02314c0fe8c3b210a05942d98be0807300e41a7871b0e3a172c0ca85ad0b3641fc21984051786039c63a816717a61d0c6288b9d145e430201cc34f0e3a1c6c2e485cb0b5a166c83f843301ce0d341a1869f013a059c5e98743007207cc5ce80e70b5a168c1ff869f17861c642cd834306760b34293813f0e4e2c041eb8ada813b1c7438d85c90b9616b42cd907f08662f0c07385a9069a0d241a1833b18a630ec0b281bd00720ebc1a98b9d003e002c0fb809b013a038a5f0cbc301ce31bc2dc862704aa31ca1a7c71d0e3617242e585ad0b3641fc2198bc301ce16a41a6834906860cec5f08c53069e30ec00b804502ca06f48234be181ce059c5e98743173a2f8261dc0e718de1c7438d85c9070e172c0ca834d069230ec0df81d30752430c62e4c678b7e31fa622c0e721712f0e38e87170c0232040738cc917861c7438d85cb17a6062c6228c4f83a62f625e1cc4f18ce10bc83f40398b5a16a401c8bc3173a0eba627c71d0e2e0d3419d8c4e94f31c6c38b8a7899732df408d8aa298cf32e42df8c66a18f0d0c19d82c8a18b142c15f8ffa999b039c6668cda92eb)))) (q (q (q (ReplayFast.packedGroup 6 0xa3e1988c97020d07ee2a084490165042e0d286cb1302260c0b08a5502be2a140b18a2702ba2b2c13585ab068e054c1a085a51512042c147828505162bf45a58b3f0b862a0c5bc89e1089215b40fd86f10d3a171c65c865316ca150426d85a283f7058452a815f150a057456581530c5e19143218b75197214ec26b8b52834b1b2c4c0898302ba2b2c135815f068216943888bc50e4e32e2085c6cb19062a24551816114aa057c5428163144e0574565826b02a60d042d2834b0662415c84387e5192e28ec84e877d16ca2bac57e802302162dd456786f1197217042a08753034a2de40b484490bae02ec58a804d03f52bae3658c8315122a8c5754c839302260c0ae8acb02be0c4418489e115062d2a544c15f0d962a140ae8acb0682169416f82e7167e2a2465c4aeb82c229540b18a2702a60cc451d85c716c928ee64b84db14752b3e3178641197215043694aa382c6289c112822915fa170c5bc4aa182ba0a3c2e38aaa948316ac1a3815d10b2212c37c86530d3a18bc3208a40953b16ac2ce8347067219bc641869c9533057447588ed02be0c041838ac1150627824fbc28f13ed2a2632186f0950f057408d8163140a0b642d5875f16162914576862f0da6211c5868c0c950716ac2ce83390ce2320c5854a7b868e0ce413e4a418da62bb251dc02502111b2e08f86ca93ef008c112909e9067167419c8a1b19051b2e0ae815f0b5b0494535426b8b3a057419c81610d3e16b4385826b0ce219bc07f42ad8ff61fac252426b8b5a16941a0869f0dde05740af826b055a04a409186a514e10ab634f859d06721c2c329816302be27dc1568833023a27cc224843d150e17dc54142ad855a1b2a4fbc15d02be2b3c08e8a889067058c0ae89ff089210f456685f715911b2e0ae815f02c228ec08e8a40855b140c27d8153192509ae34f859d067216b438586530b4a0d04377815d02be324415e82ad056e1b2c13586799542046c575426b947a194c0b1815302be1c4c14984dd0d16209c41788330f422c345ad8aa31926321408d856b0ace27dc54c8a9d04d6086c2fe867914f532160b1815d140a303410d8ae90bf22ada551c16302ba2a8c08d8a05181a10f457485f715b92a8e0b1815f13ee303421e8a9f0bee2a62365c2bf0b4a0d0434f86ef02ba057c5228aa30d963212522c11b0a822bb251ec15d02be0584522811b1479324e389829309ba42f43454c9182c605740a9815f02c22b2c5138b7d150a29545bd87110a820a4c26e868b105e20c45868c0d16f217dc5b8856b087a20022d6c15d02be27842d283410d3e1bbc64585ad02ba2b2c0af81191509322e0ae815f0d4e1a8c2d945ad82ba057c35085ad15a132266118bdb07a230aa5dec5451779321e0e881709907418c3854593899a158c2c94beb819a2fac0674c8184f62d3a63fc383089a0e1263ec2f9045607c263dc6270d891f063e0837a98eb0f1422583c698e7188c36c86c298e307641e88a1c98df12443ce4c6788ee03c262ec1f51239316e2c0870a87e700641f94adb889618ac2d8862b1fde2b6c2394487890e41321b7c35306dd31660068fc898a70e642e64c5182c6057c00b8078989b1bfc2ff4c4b82c60574624c4230145311e60f838d17952bd60ae816115e93116347864a988742b40994c4185ce1b4a61fc303066130f684d81068313062413180fa973b11445ce4c3b853a0a540c84c2d802e07b40bf435f8a8615bc1af4c2187460e020fcc03d0086116c52f41f583ea0cfc0fc4c15808600f4270845b059d303611484490c212fa614984dd0e8b04243a280b897c713842634be1810a0c340a54bdd89ce137c1c141eb8a52149c2b884b5070907960f581e501cd078e0f181e901cd2f5e17a876e97ab012421183c297a710a41e14bd184ea064a5e3c45b019d06ae0d5801118ca40948388bc383220c6c14a802c97630a640c84bad864a16040a84ba3835a0a6c0c84b9d845e02640664b998d821b1431186f08a1b1ec43f8850c972b15f45c9c31f0e152e3e1c08385164315bc5904b83879e0d825b4c57b1dd12d4e83986d28e7b1cf44064b4f841e064a5a3c54b059d10060bd82f120490ff620085a107f92d161c6836096830a8c07d4b398ae215dc23a4b378a3e3fba591c1b7031d2c86270834c872f0f8c1cb82ce960b15fc2c086069607058c0b08011035600f2580c01501d52bee2f785f105ea15443764adb89be2ac62bb82ce955b1bfc33d4aa78a3e0f12549c3cd076929e63398b0a8f97175c3e54a2f897a18a423841a18efe2d6c13381a092eb0c041409056902f150484e900b207a1b5409a82bf03bd1f2e111860e8f4f15e418f86790e151d6617c85eb0ddd1d2611e80d08e87138427781008e4f418c378413982720054074471d969e041a38dc1d919ba2f8c0e2463d8c7a16e238cc3f51fed1c5e30a8605064617fa302c6150c0516c62a2854b08e516a61fb83918c2a17c2016c02d07210206016808087af00b460a4351805a316a1a6c02d102d0d260168748868700b482e433b805a1e9a168c02d20d10b3e01685b081cf00b41a84033859e0ccc168402d867600b438e871b0e2e424c30090a50b962f4c0c580e7006616ec6278c42806700b4019871d0e2e1804852871b0b96062c5e9833b1f9631145ec8c4c81cf00b401990931f96039c85d8cc28677) (ReplayFast.packedGroup 6 0x128461b403982be042c6158c13025e058c01c81cb03a607646058bdb002e01dc022804717ea308c042808702f60ed43e4877b035a06540ae81610312303a01cc10b182604bc61585af0b4a1c9c01c8c2307fe05040268bf5008a304c0a08bf502c6057403083b70f9e1c9431e81c480c3304c03281410ac201842f04065901620347eb8725076a07fc0e240618fa21d043cf814480731c9c0af810b1856304c0978bbf02c6054c1a0834b076200e40fb804d00d2018460e8369179601942b0807317ea021405a81c50f121e0464f880706ca0d847f585e30a72134c28640738762020c51f8c4b183e2d143dd8fc50ffe070c2f185e114161f440f087f480cb042c0af8369179630ac0b1834b068200e40fb8061183a1c9c034804d00e6304c09785ab0b5e0ef45fa8c4b183e311c1d78b45151e1eec3ff85e30bc2150403282d916c90ef60af8161010a07143c48c9f0e8e0d921b4c34b068200e40fb81f30e4e01cc0b18161037a00f201cc3570e4e042c09785af0b4a280c20180390fe624641b48a4717ea021c1de8b12948f2464521c357172d0da60b08a4b00260da45e58025161d00e65018bdb02c22934521803900260da45e58025162d00e602489250071290e492835717ea02b40438bcb163e004c1de4a0382c6057c023801500ed1fce0978561060a0ec40858c2b1826280c5fa81490eca1fcc5058a3f2006071251fc04902c6057431e4a0b8a661a942884a038216304c0978c2b010a07143c088070bc61a945014a07837a05ea501cc35068e0d041a583390d8e218436147278216057c609812f06820d2c50181f714ee2c6458885350ac20c1416c8727140e1a7c504c5110fea1d840994a07868216943778c350d4a2c6a393c14102921c9c3b24a039826058c0af8341069601f40f98c51008a011c5fa8141184527f62828c2691e31a3c2e548618c562182419c62510c10ac606b8c26825f042c09782b111e227f41ab85a506821bc4615815d069620cc58e8c0b03e6304c0e988d093fb0ac409789eb821627ac60949ef8b7a303a4f5cc2b184623de37f8255186523c6097810b0d86239631588d586720d041a3834b10c3309c365c0d7182d166e8338132856309ac097414382861a943518aee828742cc565412f82ba042c61a8c2b025e1b24617859d067221840ae810b186a30ac09786c9185e167419c88d4825f05740858c350b4a0d043778143025e2bb456886a705b22be42cd86cb0562305a456cc270a0a308a365c15d02c6282c224822902a640222cdc16102ba292447a88f7050a0a4c5628a8315ed07fe0fe816302ba10143654143821605740b183410b4a07fc3778c350b3622b45768ad114161a9c57c85f90bee050c3658abc915b05740ff810b186a30ac2ce83390d9230bc45688d59596237446d86a10f662b4a456c59d02ba0ce4430c6a50d4623b44758aef0f67286c385459b959a2ba43528af283ff05740ff826b0b3617e42fe8ade8b3709ac0ff815d0b362ad42fb8ab88b3709ac0ff812f021605740af83410b4a05843d9814311de23c4579859b0de1050e0ae85f711ca238c0a18ae28f671bfc0ae8bbf0b560d1c0b1815302c21b1c2a082e70d86188c34e88610bee2b245218a030f662b82430c2e70a82058c0ae815302c2291c5668a0715e21ece181821b05260cc451b813283ff042c0ff826b080a058c0ae87b30bf2029c5fa88611416022455e486182c605741a085a50de222b4044885f10c2050a456c8d511a6418a3d9c15d0682169447788f115e61df641986f08d97029c36542c580fa34c20ffc6c70d82101434f810b02ba16ac1a381630dfe30cc3618623182e1a740ff8bf5014e17e41078c0f14f609a456141ff82ba042c0978bbf02c60b140ff89ff159a02242fc8ab2858b058c0ae8a0515d217e455441ff85ce15040ae815302c215740ff82c5087a1ecc2fc8a3f0efa2aea3d9c2e70a8205740a98161148e2bc43bec4dd0ff21c9e8058132858b058c0ae89fd0bf2281a0ffc2e702c605740a981610606022450489eb05261c8c3ab8a370f460cc40ff82c4825f042c0ae815f02c622ac5338a6b115a27bc0978a6d028629c43528c350d8217e42fb87268c7b07f4050412f82be0574097863d14e11c9e53180a714d21b2e0448bf48c7b16941a086f102be057445681611156166e31e863b01d904be304815d02be29ac533810b185616ac1a386c70d4a175c61a8a610d821bfc36186230d3a30bc537863314ca2dfc2e5410b825e04ac08541a58dfe16ac2ce83410b4a131c31586c3034a11ca097c10b02ba057c097812114cd09ae1a085a51731069631d86f0825f049c085c15d02be1b2c565812f16f2042c188830d13c217e4597410b82be1b2c542815d1596260c4c0812f16f2050c65c82e70a82058452a810b16f6137414981a502c6289c13581530b3627842b686fb10ae21644008b5b087a086c5b885fb165d166e0b18a2702ba2b2c0a985f90bee2cbc5b8821b0ad610f43d9428f8ada166a0fdcbfd0d19050e1a085a50e4e1bba097c1610d9629540858b7b09ba0a4c0d2815f150a058c513815d1596054c1a085a5069608a4224814319721bc414781fb05be0b8c0978b3f162a30c40118afd02ee07ca147c98113060574565815f062220cc4f041fb84520a3a0a1c22909ba0a4c17381fb0286)) (q (ReplayFast.packedGroup 6 0x57c2d9407382ba057c33c406180c203fc03980610c560d64619814113dd01ce0398c368263011c1e240738b561674263815f00720184639807317b616940b08131093e2c02098c3990e3101ce030804d00e6072409885af0b4a0fec1a981c282630724611803900c231cc1a3834106960ce4098886103c104c661785ab0b4a0d4c1ac8c1d093e0f3c09889a283c3422c03941c980e6059c030835711ca16e20e1c34706820d2c19c886102831b0c3628167180104c61a3834106960ce423b847b201a309a097c6150b72069435685ec80e7018403980ff8dfe31ea039cc0f0b7a30ca030c061182501a631484bd08e901860308c3500e600e403481a502ba058c3798c1705762b2c3558a27010a20ec0ff8bf51fae2dc421483b9184501a60978b2e80c301a461a814100e603fc2ce83390f66018207fc1c9056101a60ae8c350282167419c8161026201a43858c170576070c07f8c288387305c617834702c60d0460582610492287a098c07302ba30d401c859d068e058c1a0834b0672070c38581e1056204c45fa80a7085209ac611862913f904c61588bbf0ba609ac3358c17057604c2158c12f126104c60ae815302be05845598a5114fa15840438535165a17dc09841e183920784135c1410b7107860ae816101fd07260b1815d000e059c60780a104062fd20e1c039034b185430041898c5212e423a40b588520f1a039c3410b4a02d40c486ed00d230d460b82bb00e6070c4c589810d422622039cc17057630bc0fe85ab068e30cc34e807317122e1c0e486330f0e1e6432e824280e730cc60b82bb177e0d1c19c807317ea083c607827d04d22aba039c6f50072174c0ae815302be05840d286a11516295c5688b850a6a021c26e8b7300e617ec5c041c3986a305c15d81c30282260a0e1cc17038616e205ac1fd02ba30d42ce834b06720584379870b016a084c0b38c1705761e2c0a085b901ff19d433b80fe816b17f405a816302ba001c05140b58b3a0ce43858c17038617f405a85b883870d1c1a0834b067218a415840b582c6057405a41a58caa2dea0c4c34706820d2c19c883300c205140978c34828b26044c185b880c3018460b4141868e0d041a5833906ae0d64456413196622ccc26e8072816b002405140738452112452d4061986a04c41a3834106960ce40308073016a0aec1ab8c2906ae01341a0834b03e224642dc407380722f6c039810b808e0fb41e24073868e0d041a583390169018661a82bb00d200e41a3834106960ce40a0806102162f6a030c15f028200e4026804f117201840398c228283072c0b1815f00fa2f6c029804f150104c631288d480e7072c1f68bdb03a21e146054069986a05040348c1702c605740af82bb13fe27cc5168a1f0ac214d418882df188501a61a085a502ba057c61a8163028207843768073177e00e40a9834b02c21dbc60b82bb13fe28444f689f3144a15842f585e70a6a135c0348a290882097c3fc81f1201601340984141828a30d2039c1cb02be30d401c834702c60d042d2834b067207843768073181607445ed807d02170fb405acc230a0a163461340738682169461a816303c21bb40e5806480d3288c3538a3280cb05943c24061868e0d042d785a506960ce41d8850507f6309c247862508e500e60af8163068216940858c2b182600e403080650396074c03e8c0b0386057c085806100ca072c0b18c2b1826074c605801700ee011c05a8c2280cb0194034818880cb01941e48341069601cc0f9810b18560184628800902ca00e4609859d02c6169419c81410d3e1bbc0f0870b034a16e20a0c10b186a01a61a0834b00e607cc0858065185601841e48c51008e050461140658072057c0b18069144628c403289f480d30d041a5807303e600e408581630b4a01a40e1c6ef186a06240e181e183c21a943508a2c83c328ac3538a388387070c0858c350b4a0d043778039182630ac2ce83390e16069461441c38b5e16941ab835307f106960b18621185e1b240978a2a8313042c61a8039182605160b18a27025f0aec60b406980e601840348341069607cc097826b028a0f1c01c816310f605940858347068216941a583390dfe10846198c1f034a2c7451a86f109461b0c3158c26828b27ac135412f80c2013401c810b182604bc0a2816302be27cc34f8c2b038e1e04403818905ce178a0c4c16302be27cc29a8561026a1d5c3f886cb0a1d051609785610d3e01cc0308341069607cc0268039021616940a28b99031214d416c81350a221fc43ab418998460d5c18285610d3e05940c485110fea1cbc0a3418982c6057c1a085a50a661df44fc4145821630ac0a0cc13016b23dc1354065825e0c142b08061009a042c032407380c2013401c810b02be04bc0b18a11142a27c4182856100cb14d416c90ae80c300e40858c131856058c1a085af0b4a0d2c5ed81f703b201841ff8c89142501860af810b00720d2c1a081f71856304c5ed81d902c6284450a80610d3e27c416c8535025e15841d88a0880c3058c1a085a50dde30d43528a188073042c0978c2b00720f240308c2300e6011c0328bdb17960f543a88c1c80e70f241e24065808e01245ed80ad17e901861e48c2b1826058c0af83b1079a322460e807d0032072c03c804506da2fd404281c50f061f0c0228bf5010e0e1c1cc8c1f06f6) (ReplayFast.packedGroup 6 0x11c3774a8f8c46423a545c2eb058d2a2636c86ba950f10841c24a8586ae059c8314a83836e0642540c5071f5d29f61aa89fa94f706f400890249347003c4d14005800a28aa53cc16714850ef602483bc94ef18846224a718db217ca537c6150b911c7e0e5871e94db083c3024a6b8c421a3c3244a698a0e3cca533c5091f31299636c85ec94c71bcc0d24a618c2a173252dc29704f9295e35d86c314ab0c641634a518db2193a526c1ed0b51292e2178b4d0c2a19d42ff4a498a0a0aec7fd47e98fd2129a523c5071df1291611a881e8ee71dcc0b84a41a0ea1a2251fc2490ca9278612289e081db04fc0764a398c4228e251ed00f1477052c397c72f10b128e6347864c946b126c3274a338d1e19ea518c50b076d0a06347817f0c9a0a043254a2d85763872515cc65035a40945e1817a945310bc1078602944f0f346684a2585720af47494a23898a2d323c2c26f0f09287e1c38a96915b20d42f043ef87de22b2505ca0b130528660e981c4942b300c5494a0b879a2d723f3c7610fcd10b6216841b059d28265ae8776940b0cdc0f94a0388560e124ffca5309a127f608280ec93f323941b2441f8da6294c2404413883e147428b84128ba3174433c441f878e107c1e244238636084a1dec3bd08451b3e15e8f2a88472f5421186ce8edb1db403049f78fc2120a4fac73b0eed27ce0ec81c693e33eec02e49ef84f62f624f6c03d102a010a3bfc1d1174a321a0d1cb6f03461dfc40e49eb9d9607746a649e98e6600ba4f0c6c70fad268e05580409307074c5d349759e3e393415c8f4e817b02f401e48f78572071a476c4b30a191dce3b985e08e6b11ec39a48e5a16a1eea46ac22f01cd22b61fb82ce90f715c48164861819e01f22e8cc21036e063c0c883690ba1104e02385ab059e104c1e1483b853e0a540804837846e08f403d4833878e0f0c2b785450a49107e20f85aa903f0bc40f9481797520eda0b1c15f02c601da402c27b189d1fd617482608fe70a7c07546a98d921aa23f8c13b01d51f5e0ba85e30ee71ffc3b947c3827601fa3dac31301cd16ae1f085aa8f670e7c01f478b86261e2a3d0c3c718ea2ac23ccc26f168206423c5c31503251e1e37f86ba8f0b06cc0c8477d80f20bdc03d477b827603c23bac27b03211dbe11780ce8ba30df42fd85d08ebf12a41d083828eb33f1c39087ba8ea716ec6ed474f8a8e1ba23a4c1ef03ce039a3a3c3a109620e0a3a0c5430a960f122d6c5ad1b8d1c9e023841507c20f0a38cc4ad08e11bd62dd8dc88ddf10841e186cf971e0f1a28fc51f154e2b6c1e346cb89d211c2355c38720b519e61d183828cd709240b9465d900a1dd232ac2bb0b6518f615d81c68b67074c7f98afe8b5f108482f45ad81ae37022d5c3eb059d0dfe272837e8b4b08c410941a1850606822d1c1550b45050e18081428b2710e42c9439785aa25d21cac395072d0f5e01c83d681671c4c059459d85ce20da2c2c16518b90276006809c8a571c4440f406189ba0182294c5411881148600e849d2099121e1d384868a230124624450f8c4e404a286c627155913462a08752890315043da43bd8092312a1bdc32518b506ae58181aa86d3138c53c432788ba1d2215bc5510eb10ac62aa89e885030be42a686ee84db18542e5426b8a56165429441ff8412064a0f0c27b0325077e26c868a8387151c37641538456084a00bc01703da05ea0a1c2d505021eba0a0c22d0636062c1094073821209b43d0874c80c30a4c345403980c200e4095803900c2048403940ff8212121481b874e80e7018401c815d02be049c533403982be00e4542806102ba16b201cc0610072174c0ae81e1147a046c0a181ff02820c9c15b8a9900e613740a980ff148a1d4c422909b021201840f0811b02ba058c5028a3d028607fc0a083270072174c15b8153148a03fc3a9884914762b544238b0d00462aac2e28b9b0385054e03081e1147a046c0a181ff02822a6403984dd02ba057c18389e106062adc1598163140a0b6401c85d302a609ac0e1844903be12042f58ad900a214fc158881b0fca1f5c40080b707b2102c2fe8adc8563058c0ae8a050892183a0efc449009e077c81e88130c1d09ae0ae8163140a057c2f285e715b201f40288be483ff058c0ae806103c2046c502803902be1c5438881c315da17942f38ad900fa01445dd414382c6057403081e10236281410d8229156e070c2fc816302ba01840f0811b140a08a40e1803902be088424085e701fe1b040a18c8f0572329a0a0c15d00c2078408d88eb11da0b6451e815302be0d042d281410b0a162c26884d709ba136c5738ae500e62b5454e8aa113c22d6c520869f19161904376414182ba01840f0811b11d623b451e80390ba6057c0ff828505260a2c5608073157e2a0c4f0826b01fe2914645875310920ac42b28ae70ce6050454381c28563058c0ae806103c2046c5028153100211240a081c284d716ac1a085a50ebe190c63d86ec83ff058c0ae806103c2046c50282d9147a054c3d7905706622c3451d81ff13ee01840f0811b02ba2aac56a80390ba6183c2e281c283ff058c0ae806103c2046c50282d90072174c0af8443089214840e185e50bd203fc240804f102d0786030815d02322b2a0e4c5330d9d070e0ae815f153e046c57441418c2a00e2039c06100e62dea07fc06102ba))) (q (q (ReplayFast.packedGroup 6 0x17cc5d38f5f091a035c7d445b38b6a35846b786550b66364415486c2974f153c23c854d1256150c2a5891d0006001c03f8741048a16842ca849b162e12345d38bcb1256175449389250b6a0f341d98d7f123e1b246c085f70d752f2e6c580d71add2e9e2da816507aa0f447528f7f1e2e16cc36482a90d863e0223cc003000e153c2a5807f0a8615343a085a10b2a14b40b28b17091a2e9c23c8b1b83b2077458d447982ca2f2c23c8d469797074c6b180d71ab52e9e2f98003000e01fc5d388bd178b2e3c5e1c165177607445dfcf2f079e3c6a5ddcea9079e3ad25d3c1650be6000c003807f05c62e9c5c78055134a2eec75d8eb50a0e14144ffc9ff02652eee0e88f3501ae3c3a5d3c9ab00aa2e3a5d2cadb0d4a2e660e88f3e972f232c2ed88bc971f364c06b8d7297130c5c3304b8785221a2a5c2c21d187d02e611480b897030074248803896f70e1463f8571059d0d06004834096f316ec7804b75a0fa12ec040887a96e709ec26283850706064c0c885c70bfa1a025b8c10d01f92dbe7d682491d6906ce0d781b301cd2d962bb836d08962a9a43dc47110f611d2563c625091e00e250ac359187120261aa800d02ca281c0de8ac7073f0e8c020405f880a15fc04b8451175a05447748333066a0cdc18e8317019e03343de800f021a0e7c02f804701d60d7c2198477162e223c25d84c503261b040d28809142a384c2de8e60942b285470b85bd1cdd285650a8b2f9c1e16f4725478d9bee38a471083cd0f19202659780d516ca2dbc40482bf1f112dbe50a8fb30b7a3bea5b2cfab0b7a3bca597c0d51e7216f47644af181ae3c2a55ac0d71c3d222e73582bb1c6d202656e8b2f01aa377a1cfc451019e03344048355151a0e7a404c451019a033c086800f08660d5c5b089fb151a2b0407580ef15e20d0c13084ad09c618bc55a888b112e20244c3488b96ca222c0e0880912510e7e086800f073e04ec07480eb093609825b2c88d101225025b0cac3078a01bc0754ab5955a16fc71180d51e45259e06a8e8c8f6725944b3800a873f043400784b1059e0e7c55a87b2807300e42384b53889a1164626498f931a263c2dc4b4b8e4e145c1674aaf85d2039a01cc039155d235601c88d4954f00e45534b1780722c5a447c039111d2b3601c8acc958700e456147a180721e82560c03915811ed601c87b495db00e45764a9980722a62002c03900090fbe01c83ee945700e4515442d807210b2209c0390825147e01c851e8b5700e42d54a9380722a4a377c0390ddd1d2601c8748968f00e45c741e38072078a0f2c03903c92cfe01c8c14964300e4590439580720e52016c0390059020601c808086a300e41a8434d80720d321a4c03906912cce01c907a867700e419d42cf80720b3a073c03901cd02d602480b4963f007c0bd902b0bd21732053c31b014d27d64fa8bee95eb14141db4a078022281a0b1c01502c52b5e0248bd28cd307443348c8688d7003c075434b801e2a8a1a3c4771fa50ce608c805682c3066c0b9415f83a23f620aec08501122b5a01cc039182e2c7c01c8af5192a05740b080fd097a16ec6504039867200e40af8c3708d6000c1a3415f80720ce40ae815f02c203f423480ea868f0d642dc4341800e16e219cc0d7068e0d041a5833901a6309a598cfdf03892cb60df85cc963f035464c47878c4e1e1a01cc34106720b1c01c4b1d96c2301258dce8d163303546fb4b17892a12641674b15879e3f4a589c4f30b192c2e2768b0a962301240544b0389ca13ac2384b01835a05f257fc23901a105de0bb864e95fb0afc533c2bb1bf1223e26f854d059d1ac618e81008b2319fc38545898d620dea208c4111c9e299c7c9441188223e7c2858e508823141c2828e58865f0dd4208432b8b220cbc19585890c22416437d488b9116002c44481c11119222e44581c1111d225e44a889700152be617b81f091ab0c6c46a4af7846a07c2128c8452046094246ec8db11ba002a579c2ed058d2bc60368a5e95a301bc5684aefa03e2112567c45d159d2bb617b80e7046608d401e4aeb98ee034c6084ae9808e27ea573c10d01d11f0e58687f682c7011c0b182cf0b561f0a3dac2950f692b9636c8c730d7a15cc2a18522841b08345e848ad915a07120fcc00f021a07e2571c0e901de153c09f4ae1874a173256fcdaf1bd2142c6f74add95ba2b7c28385091f012b7e7c4850b1ef92b767268e450a0a390a56dcadb1c1238042828dfe95b73ae428585091d65291e5238eff1c2a142c7794a47948e14242828e12948f291c70e4ac38e822b0a56cc5450776149a56ace030d9238123d4c2d50f512b4e2aa813e95a3154c09f47a985121ea23c9c79310b12b3e11e80cc959b0c6c11880e6959710ac5ff4ac98c2a2b162f885ed05f215343764ac389be1e82560c54309be15bc1674ab588a20e02557caaf20991a46271869115692afe604864c957b0f3c1db4abb8276155a55cc5cf156f172411d904a956b1a6c278810101fa2ace18e827c956315e43624aaf86e22c842394aad82ce3b140698e0a955715cc23a4aa9853a0a842e74aa7a09a0db426f8b468cbb077448d46398cba18e2551c16700152a8615d8cee953f011c6924a9d84be40922d1c70f0b4516761ab8c38833f1c442ce419d833e0674818437f89de0dfa54cc3a106992a5e1aa8fc89527) (ReplayFast.packedGroup 6 0x1fdc48c812102ca1fc43508ad513160a4433786c912fe118c73247f78b6a13cc239812308ca1fca36dc4f30b6a1b0c239800301d6059c0b288b11196230445c86a50fe204a4455810d01ea06fc46188af08c63bfc75f819b1a250b260b28479000603ac14f826104ae0b2436d88c9119618c446046db88f2095c17486870b6a13cc3618473066607242ca81230e461d6c82086db1256278c4e284d50fe21a9c4f3870b0ca61fcc23189cf0f4e25c4143868a8fe7222c71347f182ca39c470481d31c5d1b6e0b286a51ce2382471781d3124218c449446879312261c318897c8593059423c800301d60a7c13082e909e616d412b86c30aae0b4c19f83330392167c2ca82c90b561b6c3e989191312261c4be871109aa1fc44c586a10d0d1fc600384f3078e16842ca84290bee03340a8898510da236c224804f10591f4e0918e751c560aec71d46db8b6a13cc36181651162232c45c86a50d0f3edc76181dd1b410b2627985b50d8611cc00180eb02ca2b6c33f82c91162232c45c86a51f6e074c7a042c98006001c08e812311ba03d407982c88cff397c73385051ce90b264c4898712fa25fc4af8463050e2062148ce6d03a638aa12bc4790006059417a855504ae1fcc13042578a8e001c2a883c50b6a11e4239855505ea072429680030c5e190c37086db04ae03ac14882c9066e000c003807f06e2059c0b2803315b6291c56e867f0e961a1c45c8443025222ec455803b063a0c8445788b7030622ca343c2e3024625e44c3897d00aa13543e980b08cff1fc4458444391820d7445e42c98b6a11e42a384730006154436d852d03920bd42aa862f0c861b8412b816501d60a4400383c50592059c5238adb01ce085403f84431162232446088b90e961c4c26a82d702521a1c45580f301ea22dc461867f050e0c04231865f19a6421a221c4430fe32484494891909aa1c8c3e9c6870eb5110e22181230e971d2c0ee81d11c511d2e69a81d31a511a1e82085bd0d0d110e1718979130e25f402a84d501621d6c3ae9041217e240c11c823b045a21b44c28931088617643e14291924a27544df89a5118a0b8c26a805502ae02c43ad875d146e41043f08b0d090a0d744ca829105921d2c4c042918e260bfc19b803b1212087c1488330807700ec825474b81ce08543a58291121208e411d822d10f2274c49e84430bb21fda3a5c71302ce0cc434483010ca609f44b5471d809e014448e41c982ca1c740e485510aaa1b843a5471d85e211e40018165203a0d1414f87f103e1072617884790fa613cc0e48abb11050726178859f0b2a05940e4881f07de07c20e4c1c9148a0bc43e9862f0e3a0cdc11a823311e2229c2e648f19102120451b88490a521a7c35282c910d9229e23c871d05e216d43e98a45039208ac11988a707d6085419b815709e611cc31788f109021d7451b872b109214a434f86a5059226142248be5017523c623c85b509e611cc317859f0b2a14b44e289dd0e2a11244fb89cf0c060df447884c6914f08cc115823502ae16d427984730c5e14b40b281f50ba6067c4e289dd1102250c38a844913ee273c2e689dd0b3e1654478906f098e02241be89b8839329142a987d309e618bc178859f0b2a059445385d307de2bdc0f8833704560722453c553148a11e40b282f10b6a192415087d302ce07d440f83eb066e08ac11988b3115e23c413e88a7116d29160b282370bd2207a3e9cba70fa6154c2a288c48fa70bc42da84790c9218bc38e852d110604ec52288c1117a174c2f685c10fa622ea5d3c2f10b6a11e4324862f0e3a14b40968ba713ae27142a289ab110629142e985ed0b82266c3e9c4d306ba1ca424287e10fa5220e0b2888303e92e9e096871d0b2a05940cf84810ba61d740fa881f0e56291419b8235045608dc2a28879127a274c3e88083010a0544475471d85e214b40b2804d03ea2bdc0f885d3066e08541a2822b046e098431786e10bda154c2a281c90e3a274c4eb887905ce112436b8847161a183a38ec2f1009a409c0b28af703ea174c0f88337045608dc1a282610c5e1b842f685530a8a0fa40e48479000603ac2da85b1024214ac48789c512861c744b888a78306229a4fbc55b08c6132c4fb87fa914f16d42d88167058e2ef4523471d9286220400380f701e6273c05088f508c602146d741c9918a232c42e88b3118e2f6c22481c90f86211a23cc1650a9615345ce871d009a11e40fa82f1110717b411b81f08e3b220c24d871c9143008408448838a9e152c0b285d3174e1d2e52281f48e3b059407085431796153c2a6854b000e1d040018bd30be60bc480e8b7f066a09fc15088830e961c7445088a7090228dc42484d10d3e1a9416488968e9727544f18481146e2124268869f0d4a0b244c3471d8a5a16d426e871d121e1d2c16386c28e97275c0b381650592262456d8a4705b2066c3a5471d8e3a12025f2c69f02ce05943528adb148e066c48148838a5a2314465888311922f6c5f288450daa0b6c16388b897cb137461e4bdb8d3e1a9416488b897a7153c2a58bd3148b000c003816500f2291403f4bd38a862e3c5e5c5b50e592e762d08595162d11e623c854f1162152c48e805110ca2e9c2a189250a9a17cc001800700fe059c5e583cf07663b8c78d891f173a244c1018de1012e234408e8e469797001c3a0854d0a96)) (q (ReplayFast.packedGroup 6 0x10344bc8291117a14b423c825703f618bc0018007039201fc2f9855706fa0b9434f85150a5220fc424878f146e0814058851182ca2c6a102c7f7023623845d6808309021c744388095126a070410b8303040912066b982b91ac910360e482570be6000c003829100fe11e42ab83710bb6103428a85171789103629681fb0c5e0b942ed86d7109228dc12b82910006001c0e4807f0be6061c20684810fee0af415f8f0e86fb0b942da86bd06fa176c36b8849146e103428888cd13160154416451185ca1a8c240c8b900aa02c2206c2db1b3e015445c437d82ca25e44d686a305b62bdc0ee81d91d250b6e0b2882d17323b020c3c03305d2072412b84790522155c0fd862f0d3e1ae41638317030e24ac458892d11a214a441f884d051d061e174825708f20a442ab82c7062a0cdc17f90170a2e1a7c00180eb039217cc003807f06e2168416d8187178622f44d58963126a055c17184d10e3a1c4410b884b10e22d6c0688283006a24120c3cb9703b201545568963030e24d216dc2e904ae11e41488557058e0c5c17f86b90a2a1a7c0fd81c90be6000c003807f0c5e14b45c78b9705c602c43ab8a37109a212416d852913550b6e2ed89e711ea15b437d42918b6a095c23c81fb0c5e0724122852d05e6154c2a4813b01b20a44164c2c700660c6435d4291800e0f142f9800306e216d43618291130224644bc8bdb0fee2f0c6c6850b1b3d0a462da84730be6000c1b88291125616cc28842918be6001c1e285b508e6000c1b88165052214442408bc3174a2692148c2db000e0f142da847300060dc40b3891d124a22244908a4715ba1a9426b835d0da6246c41f88450fb21f842418463124616fc208837d123e157421b83b3081907ee12b81c908f20914296816505220bcc2a985490276036413085f3066a09fc150829d058e0b2449589251112248448c89290d4a135c16d863103f50b262da86c3000e0f14239800306e2059c0b285930a2216cc1648481108a2f0c84d89a1134a226c4828a4715b6135c0cd81088b67001c1e281651356275c5e181dd15b5144600383c502ca20b457b85111356275c56d8add079a16ca288c5db0a21164e001837112f22f6c3438bc31b350b2600383c505ae0b242408bc30daa144635289a48903001c1e2816503ba176c56d89a485930b5c4168abb0d922bda148c16504ae072423c852d0b6a000c0b3800701d60a7c130833305a60ba4288815705221b0c35e854500fe17cc164892b138a26ac4c48055103202c42ec8a3713ba17e437f894304fa070410b830312e22ab45f38d5b04ca0cc2164c003000e07240b2847901d60a7c13082e90b6a095c14886c30a8a01fc288833f0b420b244248a3709021c7447885a1114e2192164c1c904ae059423c800301d60a7c13082e90b6a0a4436185450d7a1a7c288859f09a214a42c989210c620b2449445938b3e176c4d0863113520b2637f869c85231444164816508f2000c075829f04c20ba4169833f04ae0724296829117220fcc3ce83f113ae24944c089f710f2013c35f882d146e2bdc4248ba6852314440ab82c902ca11e400180eb053e098417482d3067e0ccc12b81c90b3e165429685b5000e1d6c2d8854513ae24944df89810e222f5402683ef00ee02c43b0859311d6046c3f987f115aa0a4423d86c91c8d164e2d0859f0b2a14b40a88097021a03d41c289b313920ebc2c9899497ab14b40b3816513ee21e402782210d7e28dc4248abb17aa046c475810d01e606fc4b5890906020a0c4074bd59a5a11ec69949f78b42229a3adc51102ca11e400180eb053e098417482570392001c03f89f70eb62f6c5ea805503ba07644d58e910d923a4a5eacbd515ed2f6e4c485db12f12f560b28bcb17a7074c15d8d3e9797356c15e8d28974f1b2455d4af782ca352c0e98d6895771b4c6b382bb1ae91d6e4fb81c904ae000c003807f0a22059423c80eb053e0984169833f048a1684296891d125624842ea8927148a02c43ad904115760d7448d803b0b8223ec49484d50c6242fa55dcd7f0d923602522c91d02ca01441ea83d110ca033456b8f811e8a3c5c32a8ea493ef072412b85f30006001c03f851102ca11e4075829f04c20ba419f85a113ee24744908919105a014443280d1006e246c1ae8f8d1e360aec7a449f78392095c2f98003000e01fc23c851102ca03ac14f826105d20cfc2cf89f712f225f402a8d9b1afa1a1c23d869d145e364a4fbc5a1105a013c478c05510e2229e08680d0905b367c6b982bb1ac91446164816508f2000c075829f04c20ba419f833304ae072400388b1118a230445c8545172201fc2f988bd172e206428887f69033000c5c885150a2e2f0c6cd8d7d08f6364a3fbc1650e96380a288c8bd000603ac3fb8443117614445e18d9f057a35ca3fbcf8d057a3d22288c8bd0fee043445585a10b3e059c06883af10ba144402982131a42021445947f78b42167c2ca8151021a2f541d742c98592095c0e487d38c2a17ba36dc1230fa611ec3f942c982ca11e400180eb053e098417484f30b6a095c361833f03920b2436d87f7124227144be81230d4a1fc23fbc59f053e1a740b2826105d216d412b84f30d8611e423981c90fee24ac4c481230fe61fc423186a7139e19bc4f347f78b3e0a7c34e816504c20ba42da825709e61b0c23c84730392) (q (ReplayFast.packedGroup 6 0x35ca0edc04d03a2076c47d42b389fe150c0fd81630b6a1b0c15988ff121e22bc481890902461a9471f81878492061a159c0070a8616d4361854b02c6000c0cb8199056617cc03f852b02d61b4c48c452b929224540e8882c856706640cb854302c614b4295895b116a25241738723055e0aca295c54b0a86065c0cc80070b6a1b0c3a086d3131222e44c0897905c214ac124875b1c6a38fc24685051c6d1d6e09088b88a57055c38885a10a5a000c00386d7033e14ac425804d00a204745ad886d11ba080452f809512611b4e2a185b50d8614b416a82b304920ae415d849b1ce90ace2da86c305661b4c3888723118a1a9436a8ca518d51c8e388815720ae427480584d1057e04ca369c8cb13ae055c09187231832406215ac4370766103a159c2b3056a38fa232c2ff101d0b8e00183f106e10a4630a85ec830f059448788af030e067c15c804d03a2240c47d82eb058e0cdc0f8425783a2355a0fdc16302ce07ec12b847901a6126c76c425782c6000c0b382571dae03c424680d71df5095e0b1800308ca17cc12b80f102ce123406a8ed484af072c0b182b90492095c4a4804d03b507ee0b185b502ce07ec14882e308ca220c17584ff0a861b0c70e8e0d057609244a444ff82c611e600180f088cb058c1f5c00305b50b8e0b1816705c6074448a892b049218dc76b89210a9617ca171c1630006059c6ab85f305b7152c078429182ce385c026859f0b2a000c0b3800707de01fc0e58e0d04af058c296824912b622d417380b1146e212426882bb040b071c3c08fe3141d07ee0b1800302ce03c424d848d1aa23bf20edc2eb1105061e487852b115d058e0c381fb02c62ef417485b504ae151452a86ba83932d4474e4163840a061c2a2829108f2000c0b2803302c6013417181c903b60b6c1f586a5118a013c43c8465057a0afc08d8e8511d607740758bad012e025478789f70c32180a232c1870a8a0b8c16d83eb0d4a0a444628163040a07ec31784650ba614aa232c04d02ca13fa1f5c2db0522061c2a282050066058c17181c903b601342da85b104ae11e40fd864902ca260445c804f10da0fac23283e909ff1fdc3a581d91bed11960b28adb03a222221f5c981009a000c003811d11ba2eb41bd8095012e19bc33886030202043419342db8522061c2a282050066058c17181c903b6001c2da85b1000605941f58465130222e4027811d10da23745d682db012e07441e38ada88cb08140b183eb08ca034c78a41db919a27644c581230d4a0faa0e4c2e3030e151401981c90d461a844c041c9840a0b8c172871102c6001c14881870a8a00cc2da85b104ae11e40fd862f039214b400181650da6212c1f581db130222e4027811d10da237416d81d903a22b6c1f48ec085b7001c79d850700be0f1c79941db809a16d43248165060e11945568c8d1d26076c0ee812b16b60b6c0cc85ef0b862422232c16503a20ae475143eb82ca0faa171c1630522061c2a28033040a095c0b288cb1312275c09182e313ce1a9c1f5ce2f03a23822171c25708f227140c3854513ae0a4401985b50b62262446581230fe6118c4e7820502c6013c440804d03f619242d085950cde1e9c385837b066e229c07d41638522061c2a28033040a16d42d8825708f207ec32485950a5a058c46589c51312275c1718123026a1fcc3ad875709fe118c353879f139e279c337870b06f60bfc0a388f482c7058c14881870a8a00cc10285b50b62167c2ca816511722314352875b08ca0fbc1f58adb0ec21f865348f3a8ec30ae40e98f728eb7061c102859f0b2a1fc41f78d3882c71d6c3b08291030e151401982050b6a16c412b847903f61924150862f039216842cf859502ca09740cf85d30bae1f844c088db023a10340b18adb03a6222671285051c4d1f8600180070d4a1a8c4e988eb13b2046c2068077047a039c19185f7127a02a44d981c1011636923b0c75b030e151412b847903f61f8435286a30ec227623f0c1870a8a00cc12b847903f62604350898b0ec329ac1bd475b840a0b940fd862f0a5a107a232c75b1ad108160c385450b6a16c41488257039211e4495892108ca08122abca530a51119612b81870a8a16d40fd8bbd0d760ba452a4205840a00cc48c4205924a22c409186a508ca39aa0c3c29104ae072423c82450b42000c00383710aae01fc2f98187040a247449588b112321d8402888650fc222242ea8927047a2912444c7e1107f20fc7878f3f057a38a241fc83f1ee60afc71c483f85760ae473847e18a2e1f8440c8bbf0572391c1e78e5c90333d241e78f5e8fc30f541e88f171e8a0ae472147618392095c102892b052222c417381871232000c003807f03f618bc296837d0d3e107a1bec37d0eb71d6c6bc82b91a711d6e15f82bb1a550df65e58d68840b061c0e482570be6000c003829100fe11e42ab8371040a232c4d5898900aa0df435c8517081a2bdc15f8bca8d73059434381d31aba0f346b046879a820f346a2440d82ca1d2c692437d89021fda102c1870392095c2f98003000e0a4403f81fb0c5e059420688bd12f208141be882d05b61a1c15d81d11d391a1e78782bd0a550df61028187081a25e414882570006001c0e4807f0be605941be81dd03b23a142d9ce930b270af46fb437d92f2059457b8bd312f22bdc0b28d3d1ab60af43a54205830e) (ReplayFast.packedGroup 6 0x9344ad85d512ae0b8e11b81f305ee0bac159854301e10ace4a488b512b616d44aa86c302461a9471f424b8176174c001824b05660b846ad81d30b0a2e7c24c837085c3174c0ee83d10b090ace12580bb0ba609340cb41998a160662126c003000e05942aa807f00f20be4159424b8aa2065a0ccc2bf1301065e05d81630b6a000c00381970c9e03c409d813d0aa615244418371078a06645cf8f4507aa35ba0ccc9ab1342247431b81d31e21065e0cc8196839b074c1e68fc7135626943dd86a50e4106662a1854b000e1d0405d85a10b2a126c58b848d03321b244d589d7039a3d742848e34839b0f342828f4683333d2c7b08f69079a14144d24197800e1d040cb819909363d820cccb9d0a8611dc05d85b509363c447a58f7703a607320cbc24d049602ec0cb81d30a86153c2a580070e8211dc2d085950a5a16d458b848d03323db47ae8f47039b1b0c15487588333059c0cc8ed3039a3d9216fc079056708d40f941cd8f0e16f47b1419983323d3c12a87871e9906660e983cd01aa3f1c4fc88bd0f761c540ab81331f8a28dc0e38b850389065e2a18aad1e2a16f43c38f128177058c2d085950006001c05d818703321d042a5854d0a9e150c24d8b17091a03a40e682491e1e3c2c7838f0d032e141c70f41978be617b411b824b04922ab446289d7134a18cc1e789d51ab6170c15381ef121231e40cb8464839b3cc478e8f3705663d0428289a5079e0732159cf3d0be616d436186bb05d629520e6c8c5033e275a0ccc0bb030e058c2da800301e204ec09e85530aaa220c32785f31e1e092479e418782c6000c003818701e204ec09e85530a921554441894d06e20f142f98bbf1ac9061e0b18003000e152c2a6854f0a86253445a8137059224542f9807f00aa359209bc955116a256c2da89490d86048c3528e2e8177059405d85530aaa04dc2f685f3046e04ec57c41378176154c0038549078a16d42a7847300060dc40b185550c9e05940c3813b03ea04dc1248b6f1f62366c73681d10a0e24920c3c0bb0a9216d42a7847302c6059409d81f5122a07445c740bb82c6000c0788187056606640b180bb12b60b9c2968003000e1d042a58543129a255416f82c9122a01fc0e881cd0a5636341d9894f05c21d7451b8b0d1092134428286a11b2625742458d7d0bee0f2c307895685c3034c09a42df92aa256c2da89490d86048c3528e70830f06640c3854b0a8617cc16f82c98b6a0b2216fc16301760acc0cc81870a8625544ad82e70a5a252409186a513fd061e159819902c602ec0c385b50c9e0b8c4a884fd086e0b8414881630b6a16c42a283e905bd10de0b1895112b6167c2ca804d07de17b42e1843689fb058c05d8951056606644ad81870bde24542e181d1086f2564318819e85c3059411982e087d70594170c2eb03e10b7e4aa85b512921b0c36d8adc8177000c0b180e90332058c2da8a35017606640c381630b421654003816505be11e43a0854b162e0b8409b824916de3e2c6cd81d1079e1612170c2a30006001c03f8079046600d482542df82c6000c16d85ec826f35cc0e888190b0902ee1598199030e08ec05d82e1054600ec825899b006a170c44089e3088e1364146888105be14b40b283eb0d1a20a480580b1026e1afc02689ab125617a40fa43eb8e26220416f852d0006001c1248635138a1d042a58543135601e44eb80511ade210c24684fd1ae10b860b1828b800603a205dc711030e08ec15981630b8617141708999017610dc42288471092426c3ea828b07d626a2145ca3705be055c2d0852d087e200414583d9026a1ca428089c30a862752145c04d00a221fc57f8021006a22941458108886f184c26889c30d3e150c21b89d481770acc16f8187032a1684296858f099a134c26d89cd13862294560854b054627544d4904b004200d443f80bb09a21a7c21bc6a50066261a05dc051108e21243958a37017604d4110812320f10b8616f852d10060b8442484d909ba135451b889913220a8c2a5904b131a00d409b886e8567061c0b1852d116a0acc0cc88cb0b86171446488bb09b20b8614688030c662bba159c163116a061c2cf85950b6a05940cc88cb056617b42f7854b0b6215141f483ef0466193c46088c503e218dc17586c3117219fc35282b91eed0ace0b188b50332232c17088c7030e14b400384790e82152c2a188bd05662314220833f067a412c3a8860b1026427436a86d70d4a092445c881905d614aa159c163116a066446582e1118e061c296800301d203c424d82a30a862314159803311721a947b982491f6d0ace45e8441119616d434f86c30d761b5418c884701ce08b43e188b2830f058c00181870a9a03c20fdc2f902ca179c0edc23703e50666001854d02c603c20c3c16303f613fc2a182b3030e256c45a88ff05ce055c0cb81990066058c4ad87110a5a16d434f86bb0daa211c4258b0d16b6080449785f90c1a255a0c3c2b309fe150c2a580070e8207ec0c38197033205ac0ed85f3125622c448e892502ae10dc2da86bb006510de17087110a5a1b4c49385f90bee244c48f82030402157421b83b316b61f7420746d385c2110430690091026080484e89130dae17f4124891f07663d7a0edc003000e0594175888300f208d414881f2830f16d40c381db0a560b2617582c88a57000c00385f300fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd445f45b185b2046c62145a189820e122cfc1010b2715ec07d451b82ce0a5c28d458f80fe139430d82ce8aab059c52d4501828e1cbc37c42df8ace15b44e8428d8c6a0a34344414f829e10c40a785710b3201fc2cb8b330afe15dc2aa82df0b6a059c08180fd0b1e0a64101827d06261b14280458f8b6a059c07e82c9053209f418989310d8a0ae415d8e768aab059c2aa854f820603f41898cc0829f053c0a6854f029e001c16480a88aab16d436285548a9f130425b854f01ae16162df8f588a9f16fc7ce414f85be16d40b385bf029e15bc2bc854f0bfe08c410983150d8a16140cc84c11cad16162608fa68aab0b7c7bc81991c79153e0a785118af2181a0a7c5bf05be16d41c28de50406053c30387010ae63e9c23a893d0a0a3e72280c2df1be606646da414f82ce14ac2c0814f08cb16942ff42df9e260b7c2808464879716d41e54501955a01fc2df8f29049a0e8427fc39d059d119623284ff1e2616d4280857108ea0b7a280c46509fe01fc2da8501059e113c16d8f3908e2124c802450188ca140227ec5b50a21119627e8f291e26119427e82eb1e51153603f8383096210b2296c5bf1e5114ae0b380fd0592040c30382990a370c7c13e45018b6a1404288c48908e1140616d8f3889ff0e0479484fd8b7e2ab224dc22d0425119625482de883f1abc2f643cb89ce18fa1a6c51b06a20d3430b85ed0d5e17fa175c07f07060e042bb82e388320b3a16fc0d71e710b6e06b8f128593059c07e8d5502050aa62da84710ade11ca126c5b5096a0e142b88474804b0094011894b0b8e23fa125cb5902e9065e22984550b91045e001811701d5058e27782a3156d04de119904a81771ac40a8407f826e15342a58163032e17cc00180070a9e01fc3a080bb02ca092c1268e8b1d1e0f442c2848d0a21093612581370a9a152c0b181970be602ec0b2824d1d3a12345a8424d826e12640b18197000e04dc3a0854b017605940ec891d07aa0f44752424b817605940018007026e152c2a78163032e01fc69f848d01ae351a0b1c137091a058a0edc4bd06f5065e09b854d0a860b220b1c007026e1d042a68543017616d40b286c3032e26040c382b30b263a1209bc16300060aa40b18003026e03c20e6c16503b5072674d80d51bf1061e0b282da826f061c2da80bb0006001c0b285530a920dc41e28473026e3a9c74a8ea509fa04f46a08dfb11060ae428385f3134a31c45dd4137826e16d42a484730aa602ec0b284fd027a220c2f981c8826f16d42a48473000e154c1e2800306e2058c32780bb02ca04dc75b8eb308f6268427e83d50d0d04de2da854908e6154c0b1864f026e02ec0b283cd135626944d086371d7a141c70241878b6a058c05d800302ca03c42a48df708e6259a09bc0bb02c6000c0038165049609340c381370aa615242a7894d06e20f1474383cd1d1504de0b1800301e2092c12681630a86073409b424d8176058c2da800702ca093416f85530a920f144aa8473027a295c56d42df82c6093423c42db95fa0ace0b28ea3144a3822126c0bb02c616d40b285430a9e07344a482b30d860ae415d8e08839b058c2a5854312b6073416485f2839b058c2a788b50a96253405d8003000e05940e6891500fe176c02a8d48839b000c003816503ea0bac16f41978b6a05943618ada8177058c2da8003000e059405d85d3032e073412682db03a624540fa82e30a86152c2a78741129a01e411a81f305d6252436182b90576398c1e684991c990b8e0b280bb0ba607340b1824d05b6074c48a84fd03e909360e680bb0ba6058c001800702ca15442a3854d049a25341e2837103ea24540ee86b885b707340b1800305c60b6c4a642e382c607344ad80bb0ba605942ea85db12ae245411b81f503e60bdc17581370a8613f20e6c1970176058c2da8249039a0b8c12584650796193c27e82e11acd0f2e0e681970492126c24680d71e6d0b8e0b1800305c607340cb824902c6000c003846507961d0427f43cb82c616d451a8f30839b058c00182db079613f428080bb0ba60f2c126804d032e091c124852d0b6a000c003816508ee150c2a7807f00f208d40f982eb0d8614ac1e681cd1356107c45e452b8936150c0cb824909323e3c0cc8e488a03065c12480070a021d0424d80d31cbd14061e584fd82c6000c3bd43cb8176074c0cb82490ba6058c2da8003000e05940fa8585049624ac2ea8927079613f41b8864f0a020f5427f8f7e8a03058c00180071b1e13fe1e2854901e113f62e98585000e1d0427e83d50936363a27ec1650ba607d42a788b1000e1d0427e871d10ca0c9c3a8849b1efd13f66c7849d1af50f2e0b280bb0ba607d40e98585032e092c49585d5124e091c12481630a5a0b841e683cb0a86153c49288b1076602c448f8a37109214a435085f712590f2e2da800306e2193c6bf424b82c6000c171419782c6000c125819705c71534154c55501e1092e232824b0176174c0b1800702ca0aa42a3824d078a07d478581d312290aa60b1894d0176174c001816512b617542ed895705c62452125c0bb0ba6058c12582a908ca25341e583d1122a356c2ed824d12b511960b1800305b7154c16d42a9849602ec2e9816302ca074c48a83cb079215142a8855305660aa41758fd903e610141158437846e180a1e5c1650ba607d40b18003129a) (ReplayFast.packedGroup 6 0x2abe36c86230c921a5c3e98a5105421b642f68be50e92079c1f787170ae22aba5f2c6d90bda0bc40f89027066e08ac2e686010c0a11345998a8b17791f4e36c87d297bb15142b782ce955f2a246398705155d2f6e167827780fe16e2138c27704e2039a5eacd1903b236fa5e9c62908e920ae023882a971b097c7f24b1f837a0ea458f4b4587322d1258dc35916352b1e0008ac68e6f1cdc3db805d06ca04b46334a9b83ba2fc254ac8530fd6129a37ec6650df92a4654d8a910a7214ec54a4a9195362a442a08b8c953714dc29e853f15352f4604a8b689797291c5e3c5bf08212f160ad88008c870bd4321467f8cfe05ac468892d114e247a5e1c67102012efe37180e68e5310e438785690e512eee1ae853701fd212605d80fc887f10fc29b8848974f1c3c60347298a6e134c3fe87d50e51229e18788a68dfb0c2c37e4ba59ac22e766c681d31a892e662b2870f06161994659906c97231c3c2b2866520d929d617482f314e9190e150864304c1155e18886f8826b155c09a401f803e28aa5c7c4e109c629ba5c2c455059d2dbe2df8aad0b7129463118a5096d715c42ba80a881bf09ec06f810096cb033c3b78239031d2a263118a88953b0f04560838489af18a454e41ff85d21e2c0ff84d696c70f540ee8bab06c92d66024851e89af30ec07340ff89ae03fa5a8c44d08b6028a5a2c38316ca0e02593c62b17012c6e31485b885c710ac171476f88a21dba118cc4d0c0e08c42114af78ade149a577ca21019e115c2f84ae9837205ea571c5090a163cb256ace691cca095472d4063836e018a55dc22b03e641540f84aa38aea3ba254ec4b914d311d4533c47114bf0e1463f85710a862f741674a5785aa08fc1cb87a505850cc610f82dd0661041e1428106823b047409948c9806e2322209c04708251ed617487b48c2715c422582ce84a318dc1288612912313b434e400582ca00142dc4751808e147a031c18f06a60ea400987510082115c551809100c6224252ac333067e084a529c3d503b2178a522c35715d11a6e311869b092e3f9a4dfcb2518ae0e642bb89be895718a423984710a2612ac167471989121c6251bc3d516891dbe04c876e946b08b40df83350425283e0e881c493ff0a5413e833304c127de00d8a9c93c70f3c5da49d5815a1c6a4dfc01d06da41342258b16934315fc07e406796d6154c1a98a8d164e019c179813e932b12f459b498d8b7639ba13acbd104ea0c8407d49718b7639a24b5ca0b1c4d259e2df8e5092c316f472b495b8b76386a4aac5bf1bf925461ea81dd0fad18f60e8863c928f0f3c64f8fd716c524be2798fd2868f11c4279834692430cfc1a28260921f0f540ee9094920340fc07548ff958611ca478c4e501d523ae06080a281db0b2c07648c9845e2f1a407c565101d231611d829701cd22d661481f0915f1bfc300432f88720cba453c56d011628f23c9d00f0f26081a452c2a3037d04d62a082e70269224e184856b0295224611780cc910f0c8c385486b89161e722efc5ed18fa17c2152cfe918a60a942ef8b248dc31b84148434186821bba431c4e1059d20865338df68173303441080b89097189424984709093134c1ae9038874f0e9c82648458d2e0b3a421c8570df51c3684d870c905b0c140a44829897611ba407c6570df1200e320869c8fef1d2c6928df703b2380a146c4d505190ab6231855b05591fc62a587dd88a60b3a153c4f1054e1a72197c563065d1f0e0ac84dd10011e1e1ba84a68ef719bc2ef40b9889202e23adc77b0eb63c940ee8d5e8ef73abc6a181d91d111d6e0e981d11b0917d62f7844b20a10dae1e485db06ba17d41b58d7c8d6716e435981c28e8b0ba418a80e68e03035c06a8e348db7035c06a8e3a8d2b18542ff463f88ce1d7c16784b51405009614d82a70b3e00922c9c4ed089a0b3a0c2c721059d0096012807f054a1b6c39182ce81c71c1c2ff40258b261c0415082a701c606144488025005221a422d894a81c70a94071863f08ba173231fc2a705420a9431f875b1122038c4a584db0536251c21a870104fe21a434a82251f7a020c3a240e3854e0a84152863f0eb60a6c4a384350e02116c22c886912ae0894071869590d2253c0b38007125e02940c1808919c9038e7de808301c518fe001803d08b6010a0c2c701054a0a6c153833d066a18fc3bd845b0d2a119c0c281670f0e08fc76d85bb1da11e1e3e180230f0d1f0e0038003058e225a3c3c2c710d91dee15287618c36173231fc8930c7e008c22d886a8eb70a6c153810102ca059c34c875b0eb219bc3b085bd1a111d8615082a7000603bc2d385990d3201fc2da829b067a0cd4337870b08ce186c3ae84c7200a3ef4234845b01060b1c57186c3009a1bc42e98761047e2614837886c8ec325b4837886a8ebb186c301475b99f233f41248cf08eb3186c2ff47018d320a94150829b054e23fc34a86db0e02164a391c44d0e43113c2e64701910e0564480833d066a186c48590050e2a116c43182c7045230344818b0d0285164e153829b02021b6c153829b0b251b6e153829b0daf138c08046d38792000c0038165039605ac02985db00f617cc6a446bf92d6255411f89808d6313041674689857a0ae467f46878af21aea33fc8fd02d6244a31fc901005225822c9c07f0b260b3a31ac91f06ea248a2f3c8bb1186)) (q (ReplayFast.packedGroup 6 0x5aa146c167047b0c5452a82c6833f01fc5bd40b18162239c47c88e90aca01c42da8003000e1a7c164810301fa234c14c84eb061e067435e88dd100623cc32b84cf101e214c3f584a501ae3c4c0e088d103f61802058c0710b6a067c058816b0d89067e03885b502d61af20cec16717c905ae0b3854e816323a426588f90e1e159400180070d3e1ad446e830702d623cc32b880f10a2214c42b900b206e410414688d701fa0bd403f8165053e036413088ab0c5e1b640ab82d90a7620040588485086a01341e9835b080623820b5c8f9000e000c35a88dd060e1c3c474807102ce0594012864311ae0b540cf866511b209f416480fd06660cdc46982a70c5e1b640f988d103822bac0868aad004a059c0b281bf119e05ac0ce8cf2833f1a7c47c88e90aca001c00186b511ba0c1c37c885709961c3c03880fd09e214ac2b8807f0c260b3c470843508a214dc5e2885e80e3067c822807f047a03f427880710ae2164c167844f004a17345b8822d209501c62da868300e208f418d86c5060b0bbc163423d833e411403885b500fe08f4199833f05de1b1407e857109e2038c167423d80e2411403f88af0d1e08c630a86f0833f411403880250b6a1a0c0cf86c505de181c5668c4c833f16d4341827900e21ad40b290450c8600942da86830ca6059c34f819f047a0b7c18282310ca6001c0b2898b13762574466891105f631340fd8acd125a2514054867f011607046dc4305847a01c482285b50d061a7c19588cd05f60c12195c2df0b6a1a0c012865300fe0c442ab885510ae2c343b5814b0106050445382fb01ce231410a82390d1e1bc42e9860d10fa021c4da423d82ca41140388643004a16d434186530006001c34f88dd11d223e445588d7060e159417d86f901ce213411e88cf060b2314626423d842a1c3c18387a902b60cac42f823d11dd067e2da8683208a03f403886b502ca190c3298003000e1a7c0968157033e0c1438783510aca10e446e83070df2213419d80f08873194c0b3869f04610cee07085c70b82235c46788ef044e1ea2182c0710d6a274447c898b0ace0c1416c811b0676162c621433b8d6a262c08d83050d3e0b644e88567028e1d943d282c30ece1fac329825181ae12920cfc19f13a223e44c589bb133a159c182811b06ea13340a384a70fd61d9a0cfc19f06a209444bb833b11bd0d46474897f0677046c18c42518006001c266825111ba238c1838375152a1be2128c4cd0632155c08d885312f61fac3c34071a08a16d4341865300fe1a7c35e86bb062603f427880710c2609445798351033e10e419d899b139e23d44dc84cd06ea2a542ab44399156230c0cf85e71176155c2668a94833f160c0cf433b84a201fc2da86bb208a03f427880710c26194c34f854106a20cec0cfc5870aca15a40cf8992867741142da86bb0d0603f4278807100fe184c1a8854102ae0944387865302ce1a7c19d82318622155c42b876b0296020c118433b91d2238c19d88de86a301fc30985c11899094603f85b50d76411434180250d7a0c4c07e84f100e2184c32989d111f2279c4dd856702aa1c441638a8b067e0b4c17482ed125a2574466854106762674229803b06a22444144816b087209444e383671466127a21cc5d70b82277a19dc4cd06ea10e43f487b086330b7c188850085a317642ed89dc833f26c447189bb099a168a038d0450b6a1af435d8683062603f4278807106a20b1c19f80e38c3614fa038c69f208a16d435e868306262a2c168807101fa28cc01285b50d7a1aec54584f100fe038c15082c7067e14fc30d85c1059e264448d899b129615c417688bb00aa176c31b819e854305943fa40e380fe000c24f836d074a2c5c2e0857101c501c601285b502ca263c470891d13560b94150862f0b8e1fd403842d180060e1c1b69045004a16d435e86bb0d060c4c07e84f106320cec3da853f0c360d4416884f100fe127c23c453f80fe059c4578c4d042615c4269c41d059d0cee30e85cd045a22ba18cc5b514650a864d689ab051e214484e852915e622f210fc53d0a7e232a038c8e1135a24144a6891d02aa0b7c1888289043e2e9a016c7150e26276a00bc6230db2294432482a10fa60bc400b802d046e039c19d8319151201c42b8844f0b72059c03f8691059d110e37d828f0aca23a2038c02d14a21f4c11b86230db21924150801705e2039c19d87b5062e1a5c038845d0a420c6454485e90ba618bc2dc88b500fe0134036884514d62a442b7819f1176230445f88cd116e230c221843909a62e620cfc157033e27144cd89b913561ca44f346978c461b6432485c100590cee36c862300ea1a5c30f8bda84ef0c8c18a86bc80e31b6452887d305e200b42f48071000e000c441807901b203ea038c623002e16e2016c6d90bda188c3248697002e09dc5f38a510fa601c415085cd08a60b3c03a802d0c0901d636185730d7901c634b86d90bda0a842e986230c5e0cec2dc9027009a01c41f780750e0a1af40168bf5033e22cc42e88bf17e2231a5fac9b913ba22044a18bf1811241ba13bc62304ed2f9e225861316662a225f2c31304f900b618a802c977b09f408048a7919a22cc45388be955f15b451d86f682ef15b421f40178c2a188c36c8a510c920a843e9835306ae17b4557817703ca005c2e6845307f615145de83191511) (ReplayFast.packedGroup 6 0x1bc421c853d07a71ff42b1891f136a014c3e842e5867a0d140b289cb0fa2013402981f1124501460b284cf09ba13544e5889f137a1f44026805100a6036c0f888b0844701c41928241004a0d140b3812584260494301410f8006043c080829501dd073e05b80e5048201c419e83450b6e16d40b281cf044624744d381f3116a174c026906f01062eb2111c025032d073e409909d00e20c9412e81070482009419e869f032e072c03f8003000e269c03d85f10de226ac2eb82e509a21b5445e85331716269205bc0e5016e30344e540b781ca090426780b7181a00940cb89a6816f03941208025005a01c4192825d020e0cf41a2843500fe000c0b380070d3e0f2411183d30396088402981cf00f617c442386f10e560b4405b8b9b1aca355c0418203042624fa1e9c3c9067a0d1403f8165049e2e6c2ea85d303e61bc4495424f867a0d140b2892713a6107c0f941cf879201fc001800702ca072c029807b0be21bc41688b9b1aca35244ee81cf0a7a1b52111c3c902b631fc21a807f0b6a000c003816509e6156c298847518ea1ff43ea82230396014c03d85f10eb61bc412782d106b60f6a111c07f02ca088c2e981f30de20e5e49385d51255088e29885a7086a01fc2db85b51736249c45a804d07b60f641ad83b3093e26d44e0844d06ba265a072c24100e20c942cc825d020e0cf41a285a7086a16dc2da81650d3e21dc43e80e510ca07cc45a85d307de17b443886af10f2156c29882231036182a111c02510fe00b421a87c310b60a8c05840e5804a21fc43e833d086a01fc0e5822301ca220437885d30be2183c22584531022180c439886f0fb23ef4041832e81cb175c17287cb1026427436884d10c6618c442e886901ca21d212ec45d0909041e0388007020e113c2fc80a51759093e02986b907a5050e0b2887710ca21cc43783750eb5041e3178241004a09fc19e8345086a059412e86d903e6041c43b887d10fe2194267822302da1a32083c16504820cf41a2825d0db207cc0388589004a00b4317827f0d3e172c14b82a3053a093c08389cb12fe248c4b4814312a5041e267868d105e20c45868c97181a25b408388a285bf050c2ec82c192f2114c4bb424f805a25bc4ed8987125225640a1c2d70452056c180823f02860e5c58690330f4a2e6c12781d30581097612080250b6a20ec32542418b3201c41928c7f00fe16d40018167000e059434f827d0c361214251862f175a040420e831901ce090416986dd0a562b5c22f85ed0b8e0974425864f0a46036c1eb807905be2a2c21c852910e22174439887910ca0ecc02a8ba48a5314fc6068813213a1b4429485d5117914fe4d3890b124e1b4c4ab452b82ce059422985cd021a06fa280c22b04661c8c3ae44a38c36169c34e90050b960904226822d0c0504d609a85290e3a211c60d887c890b11441e880950c0511e630d85a702ce059415390050b96113451a8602887317c40b289dd110226ac49580530bb21d6c1e9cd9d0946364a1e8c16708a2044430143518e561f6c58680b7081e0f445cd42b5856a14c4594433b804202e2195c41d000e029422e860286331074003820b0186029216fc9cb10ee273c60688c31026427429442418c36059c0b285cb0b920eac0df41c182ce001c0b2822d037e23ac109408b8116234c044885e8117022c0438866833b001c05084510151058e2278125889a1722089c44b089e17b2088c22f0425036608981630b9d01c6038810302ce0c7c07e82990dfe09f2058c5cf08b2172a038c0d9016207044e8831102220b7c038869f020603f414c819d065625fa06cc0b103822744188812502220b7c03885b5155a09a44b480fd0532067435e897f01b209044a940d982ce0a640ce897f02ca27fc06c8647118626f429d85b0860f251432b894085bb262c32b8986838304940e085bd15590706088812501620b7c03885b502ce059434f82c9020603f414c819d04fa1af417f8333066e0c6436c81f3060e070416e86430656252216ec1c102aa0cac4988919042e0b741478ba710ae0a243b5890317c2412c01a886c86570ae40a3876b108507064c58945038224b2183c3070656195c4c581c112890cae4c381c112810c660b38071020603f414c827d066e0bfc0ce82c90222049405882df02aa059415389ff06322dc40df833b0e1e195c4c38941121a0ae4195433b82aa262c4a289e512220ae4389832b843220f43d4431992ba195c4ac4111824a16ec0884307925a195c49442518cae197c4b9412793ca19944b74111824e049403885b502ce0594164810301fa0a640ce827d0d7a1b14199833704a23c2474b8111128a195c4a082a70db23d540f981d3122504460b38ed11e1201fc1018dd70c0e10c420e8111059d067e1c184ed033d049e093811101f9049e03882c9016224ec4e8831105be01fc34f8307011602144d8887708a20b3c147857110ae27243b58127028d0c1e4e8831105be1a7c51d828e85ab0a741504125824a040a0b5c45d0bfd0496038816b1e26059c76d80b10d3e0b2407e8299033a09f417f8e3d024a0b520b5c5b502d611c403880d305eb035c7344251870613bc0cf416b820616d40b586bd016201c40b3869f01fa0a64275827d10060bfc069825085ab262c4988203155d094616f8319028e27444f28767099e1fac128416b80e2))) (q (q (ReplayFast.packedGroup 6 0x138c26f8003021e03ba060c05100e2000c03f84e509be2402038c02d00a215ec03f82cf08b6117406180c1024500b602880f500a215ec03f85b502ca039403882f3005a00942718643059e2e2435e8325175a0c64073402d805a000c01f8071021f2aa455c40d982ce346c68f82691a4501c6072822305f600b4028857b00fe16d40018007046e2b4c165888f00e20c94362835f021e0f8436c805500f501c6028857b0446039417d8ad30596223c26f802d00fe054403886f107de185c20e845e80e301442bd822301ca0bec56982cb111e00b40a8807109be03642da84930c82131c37f867c844700b4001803f00a215ec03f85b502ce059420d84df059e088c3258025046e1af45d68319037e1d8211bc31705d1088e028857b00fe137c16785b50006043c35d86c3064a0ba2087c4df05bd03960168003007e01442bd807f000e0594087807900ee039411b85e908aa07cc167833d09c604dc2e740e581ca088a119c02505c9043e01680510af601fc2da800305162e24119890109be0b3c08786c305bf11a41af849f07ba0db2087c00302ca0a2c016803f021e0b7a119c28b005a000c01f810f02ca08cc16fc6430b9d08ce028857b05162e240168003007e043c2da80070d7a1b0c5d685cd04661924560835f089e11541e1423380fe138c16785f90655088e001803f0247059c0b285c9004a2cb208ac05100fe1b6400b8a710bde137c5c2410f80fe000c0b38165053a2adc0df89210c8a240205bc2690ed900b621c83d7060201442bd807f09c20b3c22c82ed005a043c07a80070692114c1e18435070e03642da81650d3e02dc63486c30d8a0c945d68083014a177c63e86f100a6048c317864d0fee2e941118233091e0f6416883db083e039c35c827f12c60b7c4a640b78af601fc27082cf067e0cf408a80b688730f5c180810f00a203d403f85b5083604fc81d8c248837000c07743d78602043c02880f5000e01fc1a4857b09c20b3c22983c300060a2c1af903e8603043c02880f5000e01fc1a4857b09c20b3c22983c30b6a000c03c807b05ee0c0463482cb06be1b12180c0510af601fc27082cf08a60c0422c85ed0ba60134176802d01ea0c1421a8349064a1abc0a8808307ae107c83789db114626d420d89a6883f0c1443f885b10e621c420dc4dd0aba0ad21edc3d920de21cc1d9887087b326d41d989a687af21e483789d2863b054c30143018006001c028857b00fe1384167845300f601e417b8459069205940f9822b0c050bb6176805100fe0d242bd84e1059e116430183191dd10bb6012810f00a201fc2bd84e1059e16d4176866f064a1dec07384670dba2f8c249864e85db01442bd807f09c20b3c22c83490bfd045627083ab059d043e001800700a215ec03f84e1059e114c1a4811508b2059432185ed05da01ec07a83c3021e1c0c2ff42ed82ca0bb208ac0510af601fc27082cf08a6116408a8a650be22dfc058411580a215ec03f84e1059e114c1a48003000e059408a807b05db015440f830102a1045602880f5000e01fc1a4857b09c20b3c22983c308b217fc192810f80a201fc2da800312020ba41af8b5f16861b0a06cc0f900a101c620d838080a301fc0b3807100a2043c08a82cf01b213c4080831d0d2609f206cc071021e1434166805100fe045406c82ce85d3000c16382ed05d203a21e9c4f117850c160ad815910b50c06003823504560292168c0070416285a156c52f05590366080874309e20362166c1671565049e32984f104a2049a08ac0710b6a15d42c083010d760c5c182410f821e0cf4028807100fe31a41808115059d043e0808025021e0a5c136410f859a0b4408742cd867a0144038807f059a1bc4634869b06020b3a087c051004a173c038807f0b020b3c273810e872f00942e7434d812e2faa0e7c1cf12090c062da85750b021b12168c29702010146168844f00a21d62166c33d066a0b32168c05105a201c202ac16506662812029c05300aa2472172c1370b990b460b386010bfe1074190844d042608b42e6425182ce0c74660412784a2049c4e6425184a2274432c896884bb0c742aa40518dfe0142127c635123509060118be8839f242c2ec88fa82af34d40e784811205015602980551161048e4938917116224644328915124a1c54114830102ae048c52b42238be2001c001807702ca1fdc0298223173a08cc2838d9303a6351a119c9a51302274c2ec8480844735846ad8d630a0e1afa029c053009e088a029c85d00a622f2111c05510e1087e1688396839f059c0b28d571a92066c671412581a635ca02ac71d00aa2192083c4530b99039611985cc806b059c0b28239006a06fa05bd04b0161014630d8071064a0904012834502ce0144041812480a30904012805113b6039419e83450b6e16d40b280b7125207cc45a85d3009a41ba05bc241004a01444ed80e5016e065c4d440b780a61764837405181ca056c1208025005a01c4192825d067a0d142d3843500fe000c0038165016e206c58687e5039e0f241118083083a117c1728051099e3fbc1a686af03e601ec09f821f07a5014612080e5016e206c3f281cf0446020c1728071065610741e48b0d02b60094016832504ba041c19e834518fe10d4001800700a20f5c026807b0fa2072c4da824f0ac60ad21ebc3c902b601fc0b285df03e2) (ReplayFast.packedGroup 6 0x30c08781670245014e028807f01ca03641d58003006e001c0b5859900ee020c2ff870307a20364229807b0786059c626802d0226295403a811501c601440b2846717c6041c02982c702ae1634357821f123a267c3ad84091749041e03f813e81b3038c2e6407781c6014403f813500a201fc06c810708aa0b3c2bc8076820f0364071805100fe033408382ce81b3038c016805100fe001c06c808b02de033406385cc82df001c01680d90152084403f808b08ba0b3c061816f058d0366028807f02ce036416780c3019a043c091c3150b49036603a803714e2001c1e1807f0006059c0b2861b189a17fc30187031f7a295404e827d00f6048c0c2891701b204fc029418597aa07440e98d2082d7038c028807f026b0d242bb8184824705946dc8dcd1b9e0b8468e41138c061174042410f8aee1442076c1d103ba373a071c02d00a201fc0b3800702ca038c0768577059e054c228844f0c0228d41a480031cf503b6071807f0eb20b3c03bc0770185038e016805100fe15e438186ff0a360b3c07185fd16820702071c07f00a215e4167875d005a01fc0288579059e1bfc28d870302ce05941a485f708a2112c20c8a5901f6038c08688a481c7000c01b800700f601fc19f813f067e08540168003006e001c03d807f00a215e4167843500ea0454317869f00a60b1c249858d0d5e038c46888b1123224ac08d813481c71034076848101c6087c47040ed800625dc4be898906d625e2071c11b172e120205fc15502b2221203ac07502d6044c05f802d00a201fc07680e30246043c11880cc82270ccc08940ed80a201fc0f9805109ca137c0b580bf00fe16d435e82d501d905ae05f802d0dfe146c5a080510dfe02fc28d8579005a015403f84a3059d048e03f8007059e054c11581670245054e20e816b0115048e18a849a80ef01442bb816f039a048a03ac0bf00ea0b540288003044603a403b80bf005a014403f85790e061bfc0a982ce80ef001c0018037017e0a8c01a807700fe00b40288223011608cc11a82370ade1ad42348ac10b1e127c5a98c4d0bea0db211bc07f0b6a08da11ac00700fe00b40018051044602fc1518035011608cc2da8235046f1aec177828d034a1bc211acac1021a11e2119c00301d603c414f82a08447137c478407580a201d407184e50b6a1af401680bf044603ec03f8555066607ca111c05109c623b2071c5b50d8a030c05f802d00fe0b3c1118333067e038c0a941f3971e1bc203ac02d018602fc028807f0e061bfc2aa807502a715545a084a2817f014403f80bf0692054c2bc810f02de1a54378415380fe014405f84e1059e001c1a4845916a600b45a886031f7a128a067c3d50e3502fe016805100fe054c067833f0ec207cc30c86f1017d07ce3b08153005a014403f80cd00e9033e028807f019e13940f9816f0ec20b3a0f9c051019e139403f839701ce1c0c11982cf0aee07ca119c70304460c54115c601089e181a111c03700fe16d435e86f10c2e17fc22585f083e7030c0e6c3150c0d033e0a980ce82df043c17780c282270bec089415380a20da42e7413789c2173a091c2c70185045e2b6814a819f00b407d40c789c2116c16740c380a216d42b78ab0817f043c03ac2cf00ab139407d4037805a014403f85b5000e015411a80750692138422d82cf0ade15e408786c505f20b1c80b83150152033c01b80fa80eb01d402a80bf018e014403f80c30b92138c072c2cf019b15dc2bc85fe818701d402a80bf00a2031c03f81fb021e0b3c03684df022d02fe05f813701860cf40128a6f039902fe03a8055019a1dbc09180bf00a201fc2e685cf03f6138c08782ce819b0154072802d00a201fc003819d015215dc16784e3019a173a072ca2101c9030e061813680ab00b4028800300aa138c27284e1007e173c09b829701f5048e2da816702a609dc38181fb0bfd033627084e3026e2e3c2e4833d0399015603a81cb005a014403f85b502ce001c0b280550d8e07ec17c808b024607f41158153064607cc38b83150db210141a485770d8a0bac2e685c909e62d2c0ca868502de088c2df823316623c240668f2684673e540668f508447059c5568b311dea0334769416f82ce05940b785bf155a2cc473f416f82ca3aac5988e888247014403f81650c061804457834916664014225850114ca07ca066c2490c7205ba045c0a30862134a03cc28f0dee23cc32c88d880ab01d403f8003000e059408782cf00aa115441b807905ee187c0f9405580fe043c1678075005a059c003808b00aa033422580a30639044e2da8af30d790336003816500ea043c045800300f20bdc0f9807f0a020b3a045c3ef0bd901d6016807f0b6a059c003816503ea022c2f485eb021e01d406682cf0226028c301827702a501d60668074822312bc167410f80a216d42b7868680eb05940fa808b0bd601fc2da823508ae0fac03a82ce81cb08cc2e440cd82ca07d404585e901ca0142045c16503ea18540b281f500a2177c06685770c05021604588e310e6021449b40cd80a201fc06682cf01cb138c27085c8819b05940fa85b50b6e17b417c8501116901c646d886d010a24c2016c051019a01c40168bd1175a181a066c05f0059030616784e50181030e01285c8818303340658239167d02760b3811080e3014403880c109ca138404e84e109ca)) (q (ReplayFast.packedGroup 6 0x66c50641258fee1184106818f02a207f4092862d0dca194412281f7038a34a46fb890f1c5107de3c08fe302ea13d20aec6771725043e210810f07820e0454384e102ba152c1e8415d82ba108408783c707022a1c27083c1070e0f24023833106fe03bc19c85af09820f4418a836b0aa6154430485c50b8205ec18983970ca20914176415d86fe0612087c317021e1bbc2108381008e0ce40ae85c502f705ec20081f683ff0f540ff4313872e0c4c79a8d6307360efa189c325062607441df8e650f561e047f18a7301e10e5e75d8d471d1a0f5c0ec8396877f0f541cb43259b3236546c98d330d920e6c80387aa821f043c377800706fe03bc1ab85af0c5a16e20aec5af0629043e07786ef06620dfc543856f0a4a151c2a1854908420e041c383bf008e001c19c83bd06ae0c5c6108a1b00a60c5430485c10ca2091407580f5021e07f419283d9072e03b40ae8a0087b30f541ed8d70864b0f647b3410f821e0c941ec83db87aa0c821ecc0d31cc90f5e75d83d51a8d0c961928184873707740e98d62872f23941b0431581de108430185ff062a221a1cac1d911ed0cc6198837f884241f20e6c51903990cc617f833086d70fa41ef82ce86bf25d418ec31d057e0aec718431da05e388211ec9f106c107fe7fe8c60824b08243cc80e681df108407783c10a3a145c1c08a8709c213fa087cd711e1a3d9c1ea831c81df043c1e480ef08420ce41de8381070a130425883d115262d1c1af839507d2154c2a880eb01ee0494360860703fe08f2092c0eb053e0e041c280f7070e41f4381812504b207dc57480e6824b09140928fcf0663370c7a341258662049458c909501aa1d2a092c825212a1d2c0e981d102490cc60c2832503fa064c1768dbd04063a02176d09503a607446c9418586d63c32076c1851a3a03b46dc410f81de108419c8a9307022a1c5a384e108a60e6c1af810f059e154c7ff410f8b2a2b2c08785791202100c30c85e50d820a7c3a240ef867210841988333067e0e5c07780f106fe04f417683d187020e1426087dc85db10841bf83bd078214741c08a87059e11645a986030bfe03dc10986b705da06421d0cf4701aa38c21b3c0d51c790d7e1c0836706bd0cc619c8331072f1084770841306810dae0698e2686d3035c783435f87023b842298b4700f2152c25a857908062a2424f434188420bfc18b8467153a152c201433980021bba198c42101de03c41bf8413027e2e2c2a983c0864b0c7480a432181a634ca18ec31d03a2425218ecebb1b7a275467b43178842181434a8615062a0c5c44383410d5a17b41ef83e907020c661d082ce862f108434a83570dde2a1c00386750b710c560668a8686273db4180c0d31cd507de830843703ed0bfe2108c5683531e243c0873b100e016c05c85e0834f069c0d480e685f728e44f08a6a85e70f342f142ef8f121e0439d8c9f1fc6016c1b0802702e10426149810885db083c2b9818b02ce16e4847835915460bb2153c69d054e1b5a176c0fb2052040a175c04915ae02d421485450152053429242e98e82139c16742e585ca35642dd8d5285cb16fc2de8d8685c32a7c6a2422f821a11aa048c00f2035010e0008043007a0244117881485bf3f1c1e68baa85af1e9c5ca838485ab00a481042c7871a2cf2156c7770f121dfa150cba1141d0a761e78a09190d0a3e08280fc851b07440568c0504061dc43bb873f0e760ce4046428b832a27b213bc7bf1611096e2728bdc8477138c11bc45717b908d62668b9082d70a5c0b5423387da2b5a0d9c1b3031d08c61ab8a7e84571b7c2f74221884e0b3a10fc425059d08561518bb083e707cc7b6850b1eb907ce28385091ec9073628982ce8373131482f8b71021a05de2bf80ba82df18742e5407780ee06ec0dc80e682d708b40c581be82af09ec0814137803a12448264135861e1e4a091c4cb0559005e572801680e70a14039411d86a6408208bc497157d04561448330822714d408e410786ae286a07fc311022d03961ab882a81c70bc453a40d98c4228ca061c4e9100502fe2b88ad8815f10bc1c0407989ce1fc203bc25b0dc629da03ac1b50d32172a02ac353015d014e22d80ca80a30774602403786420c6c07d402980520154028805309c61384016c5fb0b9100a602a807500a2014c27180370b2e045427080030b4e2a9c27284c900fe001c0168913128222344998293005224d41fc8403077601345b08867088e0884858402980a2014c26f802d127214dc270893306ba139444684e312820a4c03a862f0d3603fc0108029156e23f2016c05500ea16d4028805309c6137c32486dd005a139405f864d006e165c08a84e10006169c55384c90c5e01fc34f8077053a2adc1118021007e08e42e480e70bee0bfc06180d900f20c4c071891d11c226a44d68979042e0a3c389810681c7038c4ce89e501ca271a071c70f01c6237c48d899912ee0a3c10b810785260b5c81a40e381c623cc47380e585262eea071c70f0ada0a3c21f885313864104149868c81b302fc4428899113a297445481771135030e037840280f3030c084874d192e213441880790d1a2792061c285052625ba03bc05100a6138c09b405580a200b4029807509c616d426f864d0c921b7427085c90b9e2aa411d80e70e06181c566805480a7014c30d805300ee020c028807f059e) (q (ReplayFast.packedGroup 6 0xd1c337819680df001c06c80b3053602f42da807f005215cc292800308d200e418e82b70786076c58888d302f2387c6e5811b010a22cc22b806f018105e605e85b5016601fc01485730a4a000c14d846900720c7415b800701b20f0c5908381064e24cc1c681db162224e415f82ab1b4e021422b80c1047601bc12d8941116605e444642b780fe00a42b9852508d202fc2fe8349126a24e41ae8932853702cc03f80290ae6149406c85b5000e11c452f8327025a0f0c2fe893b03e60ddc49941f3800e1134174412d805202cc03f85250b6a11c452f832707d203640b283bb00f213f41b585ab025a20fc1be81f503ba18d2096c02902ca0dac2d5883f06fa07d432e40b381b202f401480330b6e16d40598a8703e604b44c0829b057e2dba14dc029006604b44c083e901b2001c1e283c7017a059c70f8e0d0536249415b89d70d4627642fe893d0852080c6d3412d817a03640598a8703e6053c0b3812d02ce14242df8ed4853700a40e881d306fa042c41f40b381b2001c05986ef03e502ce03f800701b21e8427284e3078e0d242bb8c7500062a9c0a780bd005200cc0b3812d0166260415f83da8167000c003850909f6140c7a38f0d057e25dc4c38897071202ca0f9c0d9029e02f401480331c660c9c7a985091301053e2da800711fe11d206cc0bd005200cc2da80d9029e07cc126829b10f60d9c71981991e110d9e2da847309be01fc171429b81b209340f9814f017a00a401983d913020c9c20c80bd03e60f6406c824d00fe0a6c0a78029006626041938413022216f41b38f6a8537053c014803301b209344c08327053601fc092429b81b209340f9814f017a00a401985b50aee11d41ec898108560c9a126c02900fe15c429341f3829e00a403f8f5103e6093429383f8829f0364202802900fe16d4001829b10f612842bb83490a4e11cc23b84df059e112c228836d029e3d143e0838d1cf634120a7c0d900fe16d4014829b10f615dc293814e853700a413581f3029f16fc20940d98052036413581f3082616fc0a741f3805209ac0198e35053607cc4c0414f817a00a4019807f07b226041938381070a13841ce86b081b302f401480330b6a0364239814f07f210744bd89810a160ecc7198979049a01e41c0441d8b6a11d423984df005201fc193824d09fe0e02209c0bd005200cc0b38e0d03322ab21fcc5b521323d420a7c0d90b6a053c14d85b716de02f4014803302ce0664096429b817a38d415f8f0a829f03640148033130216fc05e81671da6142c70640d9805201fc0b385270ae615bc12682a901b23b4c2df8f5081b302f40148033053627444bf83270d46273c1fc80d90b76053a14dc4130535105e01480331312266c1ba8326882702f4014803301b20fe420684170826262220bc029006602f420683791eae1b2434a8f5488270de4193440d92f626ec35189b887f300a403f86950dd10a6e05e80290066053c1fc897b13761a8c3328657137225944db829b01850fe60b383790b7a3b420a7c167029e3b6a1f9ced501aa38321f5c07f000641341b884e10fb90fa60148165030e3a121edc0d51e190f66282850b1c6d04b62df8e0c817b00a405e828d1ed902f6096802902ce3b7403f85b5017a149c84c85bf1eb502f60968029017a3dcc2da84b708ea21ec1e0c5730d2908ce2dd8f78825b00a405e8f73025a35e4003810b07da146411982cb867208de2da8b03095a212205ec029046e3d3c0968d7907823db40148f1502ca3a8c0e981671dba02f47b283d91bba331c3c48781193e3f8c0b88175180a06541228d0b021a293c50f82ca87b316d438c807f000e08841e183c70a3216aa05ec0291e2a059475181d302ce3b742da800303ee1de43928171180a331c0ca8d0b1bba043405e43c180520a3606a8e3e846f00a411b412d805204b47a782379c7e00a42da80d517023db2096c3d9079205940148ea30782059c76e8003046e11dc1b290970f761efc12287390ef20174602812d15ce342a11bc5b5005238fc06a8f6d0e32013478a81671dba0594751807f0006001c2388473120208dc05f80f5021a028c685828d1bb90f660148e3f006601fc2da800701aa3db438c83d908e60aa419c852687b316d401480d51eda1c641e0800708ee124c1ec83d5079e3dcc7b28ac5078a0f0c22781cc87b325e41b2811f13e10f5e314847315862f4a1e0c1651e2a0744751415d8afa05720c4c62903110e6e0b39090872f116416743478c5212ac28c8472868b0f0420a821e8443105c110434188ba029219cc3c3078a10540e64239866212442a2857120c903462a2854b08dd01ae16784e309d2208a018c23908ae01ac01880d0864f0c9c78486cf1c450c9e19c8327057e3d6a19cce3305763962198c49108dd0c9e15e82b91e550c9600c82308633072c5f74317859e122c1f94111897e044218ac3e907be2f743d043138052285217fc0d115fe0c9c1a28fcc85db1f9c09942e189620b3a13bca2f097a11dc4978bd283ef1f3c13b418989720d1c0c4417b8c522e02092cc7f06320e0a077c10f01aa108419c8a93062e0e042d783150b8a03bc1c284c108b205ec37787f718420d5c1de810f159e12c416783410b82001c2dc82ff1f9e07d43048387076204940fb8e03077e0b820fbc1f71a6e16f469341f7877e36c46768e17015a) (ReplayFast.packedGroup 6 0xa403c819f005a0aec0c381290fe60aa40708493129e092473a412981ae00b204ec08700520274193804f005a04a40a082bb1b6e102473141419b4a1024712412980520ae415e8f330812374a04ec5a100f300b406980790052013c043802d013a050415d8db70252398a0a0c04f010e00a46d28e250253102483e8326813b021c037c02d005201ba03cc07f0052013c29380871366027403c80b2813b01fc014804f0a4e02244d98087033e00b42da816708e611d458182cf013a38bc6db8e1d040624dc3ac807f0052013c29385b508ea12f4443409d8052000c00386a70d4a26ec4dc87a717ae1ecc11f894e811326cc0278087033e00b415c8129016608ec471404f800e0f1c1e1819f009e096c06c85730aea05e4081404f800e0f1c1e18087005201fc0b381650b320f8422a845707be114c29281f506fa0e04193860314aa17fc09f8887097a050c2f3804f049d021e0cf80290066001c0b2897b02820f0c1e38087126202740b780d907c20f7c04480c082df050400383c7010e05ba06cc02900fe16d42928b03059d02260e58385000e0f0c0b283e108ae0f7c229808902850276003816504b6139418a83e108ae07d44368919011302240764087800e05041e383c3005200cc4bd819f02ce059452a8abb1232021c2ff80d908aa096a043c007005200cc0018aa311ba01fc2da81650ae60c8c292809d160621b42d5836b010e03b206cc00702820f1c55180d8828300a403f81990282149c05e85730382036606c81028383050403f80290a4e05be2b98606828306640cf807f028213940b78579059e070403f84e50eba0b3a0e0c57900523ef444383230cde0704058416f833e00a4019897b000e000c0cc88dd0ad6262c30383111f7a03642ff895f0186215c3b5816e818700a40198981005a16d40b386fb201e1a8432982690cb226245238987018611ca0b7cfbd005200cc07f808710da23245108035149d05060cc810302f20a6c0cc810302ce19c41588423028205ba158c29b033e00a4019897b12fe16d423a8981070a10441ba897709de01fc3018707072d0a6e0cf819902060a640b382c904fa0c7c3034199805200cc0f98981033e08ec0598bad131625ec2da80f501e60e144bf868312be1044332826103322a047da42619b6a10247304199833214247d5423b8b6a03d423a419f832e067c30341f3805201fc2ba8526833f059c01b8464832f00a45d680fd0f4e03ea0bcc60701b3059c52a8fbd159a17fa05fc0d3005902f6014807f15ed02ce01480b3111238ba059cae300521f8203cc02d00520ae4037c0d70fe500e6014826b005a00cc0b38a47155a260415c8a2c805b00a403f800701b202cc01681fd007201bc1e186030c0e11542b982cf046e1492037c03901660364014807f000e15c405f82cb0a4900e601c80b300fe00a401681fd00de149406c807909fa088203cc039016601fc014802d03fa01bc29280d9000e0f0c052845709fa0b3a037c00716d500e606c80b300de0eec016807f005215bc292803908d207f42da800302ca180c303845504b62f741a3870b06660cd420d82610c92088c2f282b080df0364059807f005215bc2928179000e10541e14039800e138c19c807f0ade138c16781fd07761154301402d816603640148033000e0594037802d0ade00e41e1807909c60c542d5819e80f302cc016800701b200e41e18079032e2f7203cc0b3005a01fc014856f095a149201cc029006601bc059802d00fe15bc292846912fa16d4001803901b2059c05f8349082a25e44bb82cf06ba12a476785bf1e8500b601480b301b201fc2da802d00f215c420a85250d960b3a03cc079005a02f42e085fe833f07d448c819f1d0a3f8474e419f825a3c3c0ee8d5a825b074c0e88d72817b01bc014803312f6001c06c83c312fe02cc016819f017a16d44bb83751c663c241a78789193e04b423880d51ea504b61e4847709d203541b28f531e860f740e64079816600b40cf8029006601bc4bf893101b201fc2da800702ca15cc2fe8525078625ec238807909d225dc1b585ab06ea1d6c060c1f5123100b6014803300de24c405980d900fe16d4003802d0ae617f42fc8525078611c403c85c8805b00a4019806f12fe24c405980d900fe16d433d82dd018215c420a8525059e0f2c01640c182ce3b6c1c2858480df02cc06c85b5000e01bc06081f3078604b42ba823b05360aae33d82c88537001c06c83c3016602f401485ff0b820aac2f2874f05621a3c14d42ab870a00a4019840d00520c9c15586a3082e273a155c9d106ea267214dc0250006059432180c301e108ee01480c103e60e14193893706f224ea0f9c0c100de02cc05e802900fe16d42b880bf0a4a11c40f989450d46250c11d84e90c820b3c3a7844f158908ee060893b00de02f42da867b060e38f415f8f1283e700a405980d90ae216d403f852508e207cc20a82cf09d200b2060c0b301b200a403f856f0a4a030420a8179895a0b3a060c07f016615bc06c83e900de16d4014800707862c8406082cf09c60e0419383c90b6e17242e78609032a05e41f6883f0ee6074c5b7417980fe02cc2b782cf0b6a00a4292800308d200e45c784028183001c1e1808588aa17fa037c0b301b202f4014807f0b6a000c00385730a4a0a6c2348039063a0adc1e1806f110e))))) (q (q (q (ReplayFast.packedGroup 6 0xdc5a68029006601fc0b38525130202d45e5405f8de6008c3298037005200cc03f81fd061e0cac30384290862093416789810abe403c42990410d2600a4019803700fe10c416780230ca616d40018007130e19ec2728061112d008e01b802d005200cc03f85b502ca008c1bd898b00be24c4582832b0c0e0c3c1678429012e1324126886d1302056c10d806b12be03e4166897f10f609fc012829515b6261c16e8073129101ae014803300460dec4c5805f0c0e00dc214824d1302157c498807f160a0cac16784c9061e1804016806b04d209940c1900f1206214c2e190410d16261a035c0290066008c1bd898b00be181c01b8429049a26042af8931012e21b410d832b160a020c03f813500721964035898680bf00a40198023006e027c4bd809510da10f40418003000e017c12882cd04ba225c0128903130e0894120405f805200cc0118037013e25ec1bd898b010601fc4af806f010e0b3c3a1897700be25fc37e9053065d017e014803300460dec4c5830b0006001c07a805f112d021e014803300460dec4c5830b006e027c4bd809510da10f40ad85690bfe1c3c041800708b211544bb83c312f207cc4c08531056a08d426d897f01ea2252037c02300db053401b4023805200cc011898b00da221c2bc82c880db00a401980231316001c00188dd006e01fc49880a90142067421484310bee2ccc1268b930e1626142648981066a0cdc10e8561005200cc4af8931061a00dc041802d0006001c0b2814b0ece1da484d8791040e09940c18903006a413c45088968047001c01480330006237401b808300fe1bcc2b68311010e03fc3b4876b0f22215c37d8023126202a40ce8601085210c412682cf13021a844c481fb1232085c103806d12fe03f427882dc80db01fc01b8431059e00a40198429049a260421784ad178d008e00380290066000c46e80370106059c043806f12be03fc3b3909b0ed60c44387815502ca0c6c164820b04fa155407b833d004a0a544818897130e252426e8109022a1cc40118919117221b403681f080df001c014803300062374188856d0de600dc041807f0cca196407f897f130e1dac271802510ae01bc045815301320b3c2b783c70185021e00380290066000c46e83110ada00dc0418a3c80e71c4c1248247148101c601c8bc7130101be03f8007015206742bb82ce80bf00b4014803300fe059c26484b1096612b426f84e309c214941f5898712ee260432c805f00e201bc7258f910a123e1a038ce571f4e14247ce406f850a0e3405b405f80e63b941c68eee809f00b401487f305720af479d403f888a0cb201bc06f009e02fc027807f006e0d243908037009e15dc037807101f6054419b833500fe0d24167834d09c6022201bc04f0aee01bc03880fb02a20cdc19a807f069200dc0018165209e017c01f4071809e01fc1a4807100de000c04e8451089e021c01f84bd0b9a0a5c82583370aa90276027857700fe0d2416782370966138c04e82970b9d02760388007009e15dc03f80290a4a0f1416784e30692000c0b3827d06660cdc0448ad104450226037800302ce059401f81bf0b9d00de038806f009e01fc0b38fbd082a00dc2128151059e03f407d84b304f901c6037804f00e202242cc8ee901fa3ef40b3803701f609f433981628113013c03f809d009e01bc4d0804f00e217f4037808901760b22038c06f009e01fc038809d017f05dc07e409d8aee0b84219408980fe16d421981110cf6164c1c1407180de065c044804e80df013c037857f175a3ba4038809d0113113c300407180de2eb42da804f0afe03d40798683017e00b403f841501120b3c0a7812705e901be05f804f01b201c4037841500fe087c55684e509de0e0c2df8e2280e30364027807f0b6a17f420a8425059e139427882aa80df036405f804f00fe16d40a0807100de2c0c03c8415059d01c6014803300fe059c4988071040611440448425029e26041678e1509ca13ac06d4141817e013c0168029006601fc6db82bb084a105404482cf029e260427284eb1b5e036e4bf846312f9036605f804f005200cc03f85b50006001c12680d9028223744c0893102aa158418681431b5a36dc0a48bf70a0a13dc3cf8adf00f221ec06d809d069236ac21a8451089e25dc3d8886d130a0e3c05c4143828603640148033028224c402780710406114401c80790139050e0148033009e09340a0898101b202fc6d280b300e201e4228809c8283013c12680bf005216d408d806f2132038206cc0bf009e00a406c80db064e16fc08dc02d0052059c5168aac81c316fc19340db8856106404e40d9805200cc027824d1302001c00188dd01b225e4225809d00f210ac5e3803881b300a4019804f0bfa262c18881550bf6261412689810a62110406d80d910d9036e2fe898b02ce3ef452a84511192235404e897712be15dc11a897e81b300a4019804f0bf626142fe898b062202fc1148441005200cc027824d130215840a38c1b0ed1027603f82cf086613942778382811315c406c4087805201fc00385990a4a31d203cc5b51671013e014819f010e013c03c809d01c2022413581f30552238c08d80db117d038604e8079009e00a4070814104d602cc4d94141805238bc0b28df7005a00cc2da82a90252253c5eb840d096e2aaa094c249092638aa070c09d010e) (ReplayFast.packedGroup 6 0x38d473185bd1c261a7c13581eb0a86135c730800b0976091423886251cbe09245808dfe801716ec727869f03d6151c00585bb1c9e1a7c0f585490a8603ac00d8dff0caa3892005c0030b76393c2de8e1303d615242a183550362174c10a820d01ce00ec0058a8d01ba005401981f505f900ee2dd8e4f08ce00045a28e430e8e035c72d84bb20fa20a433c884b14060e0c5a68a9906860e1c07580f1053e09142de8e1314562d946ff901d121e0b1201cc47709e620a201bc4c520be06e404d8b70806b09ec541402d881232046d1402980062912013c3cd0311009606281af0079008e001800a800f15bc4314003804e00dc001809f007e008c014807f000e0d2407e84ef0b7e10b41934007806e000c01f8023005215340704003804600a401a8039007e008c01480030336009461083270b7e00fa001c003004e00dc0038165005a00ec0b5814d165500ee0168027045a00ec2cf800280770a8c01d402d800600b42cb803f004600a403f83d101c100b60268905000e0f0c4838039004600b401485b502ca013c15e8e250766242405e826b08e2212c5c0847702522b243c6404f805a00a40698e2e809b241400383c3120e000c2ac8023006e020c0168029055e0ae415d8e630766242405e81f30ae6233c488882d0e5e110a01cc023005a00a40b28a2510420aca012c023005a00a43448aa119cd000e01f8023005201fc00182cf08ce0382001c003004e00dc10880250052008c01ac03f07020382012c0290b6a059427685c5075a13842ff816b0b21000e011802d00fe000c01280b10b9e00e41674003804e00dc108820b03fa008c014807f0006001c0b280e7009a025402782cf0c361d845708453070e0d7c3be837d0bbe07d441f81cf03fe00d2027c027006e08440b3804f0b9e138c34984f11779013e2da84ed0e8613842e582cd0bf219ea026c027006e084403f8167000e028c02782cf009a09f4259869301fa13bc2e7404f88b61d82026c027009a138c34982c8809b01fc2e780c7020500d601f8023005a00a403f804f0336172c2e684ed059e0eac3448ce6804f00d4301802d00460134013404f804600b401481650b65013601f80230052038401b802900fe16d41de842d095221ea01cc3cb004d00d601c803500fe00a4011803f024a038201ac023006e01fc01a8039059e00b42568026807f008c0168aad0572046a01cc037004600b4003806d015201e40134035800e113c1a0402781ae013a011c037005201fc2da8023006a00fc3838709004e0cac16784b307a61642013c02d005200cc01a895f006e082c011803f0e121c1c2da805f0b22009407382d300d617e44c2871500c200e404a886d02b6020c037890305061ebc1338aad00fe0f4c1678165181a02e440d881d004e1f940d089770fa2114c02681d10bbe0302037c33b209501ae0148033006e018404a886d00fe008c01f87070b6a00d4384805f0b220f4c16780390bfa25ec4bf85630bf2261421d80830fb60d4419782c080c300a4019803f0bfa25ec02f897f0ac6008c38385b5006a1c242c8895f006e020c03f8003000e2374184814b0ed21f6c197897709da2d44167405f805200cc01f85fd12f617e44c2843b0e2a008c383803512be194c01b808300fe000c003866f130e0a1c02f88dd014605542b58309018e25dc0ef84d9104e20c43ec879f1002103c0a483b109f2149c4c0405f805200cc011803f0bfa1c1c01b807f000e076c5118525106601c201fc029006600d44af80230ca600dc2da8003000e262c341867d0e1e017c18580251262082c10880e705a600fc04a80f5013e21b444b897b0bfe40442e18903060a0a1442c822516b500fe01480331316017c49880350b6a008c33e868309c6257c1858653006e020c03f8003000e2374045856d0132403c4bd88570ed6224a01ac0230ca600dc04180290066000c0038035065201844c3803f0f4e03e44c588dd0ada28f2030c023005200cc3388061131500fe01a8023005200cc2da86850cf600fc2fe85f7126208744c2403f805200cc4bd80230b6a1a1433d870712fe133c01a8653006e020c03f800700de25dc01f803901fa2d4427782ce807f24c430182190b8a240a01cc037005200cc2fc8095130a08a443640358046194c01480330006001c035898b0f4e19c44bf8987006a03cc44b827300e60a4c0ac8713099e008c38487070ca600dc0418029006601fc498832b059e00fc4bd82d10ac6039c169806f12ee0f2c273852505d625f44c0803908c602cc252820116b61fba037c56306ea0cbc3f684a6807f056438980230ca600dc0148033085217dc04b824d130a21b44c08449007e048c4bb84e712f900d60148033004601ac4c58671130e1e9c4bf84cf006e001c03780fd010a02a405085f7006a172a042c0230ca600dc0148033000e17f42fc897b0146261401a843b120605b45c3406f800e00a4019800311ba008c035898b0ce2261c3d3897f0ca600dc041827f0532225c037830d126201ce2fe85f912f6261421d832c80df159c0a5870d0ecd01ae0118653006e020c01480330b6a000c00386f300c219ec07c88dd0ada01aa030c037005200cc01186530106000c003867312fe1594030814d11ba01ae1888a3c80c31bcc01b802900fe16d4003806108ea11c429384e904420f0c04281cc80c3)) (q (ReplayFast.packedGroup 6 0x2be0578a290b8a2f7a043c0870072009c005846106aa2fcc30a84670362030c106862d01ce1b8c2f685ef0792072c07b8bcd16ba0fec3bb859502e21c2c0ca81a50d2a29840fe8405070e07144f18d28810f00e4013800b0176021c05840bb804e2a3c05d8615036231545f9874701ce1a7436f8a6f04da17bc1c3819503961cd205dca8f0db500ee27a8039807202ec72280271c02002c0608e6b1c4e38dc445803b1ca202fc0808e64817f28fc05f8e66820309ec0f08c8117b207f46d781cb0812044201dce371c4e39ac1aa803b0492031c73340c18182389a00bc6270d1e005c36c864b0f161982060c6ff0c4e1dd413d8bd90a1e19f40e581d303a2130c25985c31cca34cc1f785f08177013c01c40938a2a1cb203cc6df01cd00e601c8101007201e472585bb1c8101e601c80c10126009c00580791cee02ec7378e2d079a074c71e8a3f0576046c73940bb804e002c73b8e5706b238b471e82bb073639cc08e80bb1fae0ed41e483cf17e608341c887491a6d02ee12480ba823b1014536826081771ddc3cd81731936090a03cc00b00f202ec05e85bb1c66394c1938a3f079a074c72a811b9626287203cc35902360e6c03c80c2823702f41ac819115062f640da81cb073618541c882a70b92114c3a183ae817b16ec71140bb8b76396201cc0c10126009c00580391c8a02f47358e271c6e222c05d82d70076092473387470c2a06942ff81fd080a0b8c7f683c90dc102ee0c98bd903fa072c85581091799013617183d080770aec01d826304861e543cb8fe31f8a05cc5d090aa807706440c9819503fa05cc7f890aa8073030404980391c9a02ec723803b1c9238c451f8e208073009c06080930176002c01d85d1022a119c0d8863f0b2a046c0268a0b1cda20fc124824320fa1eb43cd8405070e00e2026c263032601347df411b9c5e38a471586c9079a09244a887d71a52072c00a813b097603cc0688860822b38e45058e1e82233fb4084c3c9072100e664f8fd706c600e41dc407980de062c03c406d808a01b2060c0c10626040604a8e688183024c013800b01820204722810115aa389a080ce671c6e092430a8c5503622fcc3a3869d01ce09b436f81950bda05cc1e48a0881832a3c01340bd92d63992058ce4b1cde282c71640939c0e3804058808b004e37ec05d800b1c06024c7048e071bee18fc1e6875f17e612ec0198afd0d3a03445b6865b16cd02ee013863f016f06c430a8bf3041a12ec07380d10dce17b2058ce011c0e00ec04540939c0e0204045c5bb1bf9020e0e3807f90721aa2036c0150045009e0138083004e3854027807e807b0fd43ce4027804e01fc01e85bf00da177201ec02700fe16fc0bd806d1ca1009e0138bed004e02ec03f800b007a02f4049850520be416c202838707721f1c3db8b3d0db500f6230826b0016188401980930a0a041c2df83270289009e03f80271c8a03040454027801602ec01e807f004e38047358e651c4e074c0588e67147e38da013c03d017601fc0058027018216fc72c8e531c4638cc0e98a3f01623952013c027001500f603f80bb020200f40278966807b0d54083803d009e030c71b8e671116292c1248daf200213143c086791fc602da01ece270c5200f2083c355018d040670084d712a903063148b74817702ec06080bc8007000c19240ff8006424207ec00304610156001805481f7000c35940f98006041a07bc0030ec503d6001811c81e7000c54b40eb8006290a070c0030b390376001812e81b7000c62c40d9800618ea063c0031435031600190468187000c2dc40c1817201fa05fc1d3016102f62df85dc817701fc18989670173000c3138840816f058467540b3879a09da051c1d30406028a013ce03004e2552058c3cd05f611dc16f90970d8e091453b40a394323fc460240a180060d64810408b8b7e390203fc0a11c3601fc4df808a814301fc2de8e3d05ea16fc2368e56813f31bc1a984bb047241f204dc0d70b7638ca042c003160d01fe597807f0112021403f40998d2a18141c280cd110d025e3028b950349024e06b8e3e80ff01fc04b8e071c3639a40498e2d001639dc04f8e6f0136026204fc3cd03a638f415d8a3f143a39cc27987de813341f47df842f08563ba404c409d879a3b7a04ccfbf06f6069204bc00b00fe025c2de8df51c3a385470580990137000c1ac85b900f2189418d8a5b00dd025e00585bd1bea387470a8e0b012e026670b83cd03a6383415d8a3f143a2c4c70c4097811638747058df5007e386470680330576092430a809704862cec3ca871f15f5025e333866309763efc1bd8b76807f12ec01f403d807a389a04ac5bb1ca1024e2df8e56811716ec708408781ae38e40eb8e1e80ff01fc043808981ae38f2043c07f010b16f4041c0d71c1901fe001807f142a39a203fc0030b7a285470a4079834a0574302407381f62da40804071800627ec08687bd008a09d407d84c302a101be5308b0b04d901b61cc905a80d7000c1a98a1a806f000c01b8a7c80c300440de8c21101232a41cf8093159d002e00580d71c69017e2a883fa8017002c72d804f80062c6a026cb4f1dd1002e730800b0b76393a01fc62514ce1f7a01ec4bb14d1002e72d84bb1cb6002c26b8e608017396c31f80031082034424688290016151c1488e5c807718945ba400b8c56) (ReplayFast.packedGroup 6 0x6c40738749045501e60d08079062602c20d7c0d51c65047616a8f5881633f047a94079951e00fc0d081af076201e40888dd880f306bc1d8811d007e06840df81b302ce282c0928f671ae21d1c5f981b1041a01e405841b3807e0d545a282d500320a940d986151ecd06fe0d781b9876204420dac3b1006e34040928ce083670ec401b81d7130634246bb873b153506be01f81a1035e03bc7ae41af81de1c020d1c1b700de2a0a0d0c12301ae051406980e11ca1047608e8f09023a0546077803f02223c32097c0d702b50036086878500190476189811d01de035c0b5411d86260472074c00f021a1e1457680e881530f3c39b4045990200c60578313025e02bc01f80311d2e3c241078b4f17be025c0ca8f5503a60c9c83c403180620ec4097820f169e2f7c04b819502a2005c119850b034201140b6840501520dec30341a182de067615f812d20f105b61dc85bb1fae05b4789415182a204be097803083170d640364031815e00fc018818b0339067e2438316833b05f47a841679efa04bc7a340af815e059a0b9ce8502e63a620ccc1d30bc5059e0b3818b1ea632040cbc5bb1ed5062e0188122831316ec7d541878b763e1a0c1c1cb03ce07bc1388bd882fb16ec7b1417981aa38e20bbc5bb1ee105ce74e82551d4105be2dd8f1282db260c7b8416b9e1a04bc7964167806204420b2c5bb1c59058e2dd8e7682c304946b8415b82b63a6a0afcea31e2a35e40928f6482bb035c78a403194f20124214820f15ae0294018818e82b704bc759415986b2052a0abc4bd03c201a4551815681bf12f406f8a2e82ab16ec741401380261244086822f1202154c3ce415381a6035c70041518b763a820a7c0d71d0102de00e8137090e0e9405b82cf039a12dc198414b8092008a0a4c1cd09120d1a064cbbf0161017e30a805f0721027e82d809f20bd0136026839080c306c4064403780c200dc00b413b81ae3852060c2ad1fae2a9205dd0c51ed900de06980bb01aa00fc76a8037007e0302058c749016217ca006c275001a039a053c0a704f900fe01f84bb169903ee28582bf18e101f60e987aa807f0dfc03e803f09ae002c7b1403f8b7a00fa02fc05f0bdd00fe03e803f02760206769800b81a6002a01fc07d01de051474c8017097641f41c18081007e280c4248f651ec213bc1718f0b057e03ec7af848d03a620a42798082828b03bc091409f880a0e1c4f1407d8102135c01f80fb028a00fc0a480d300fa0ec42de809f1c95052607d807d01a616f43d6907d070e10145da83cd1cdd051e129817c81f741f43a384bb06aa185417180d107222b242f682f901f620a20a2c07d09761eb483e8b25070e10142de8f71176e3d320a1c6c905e505060738209036504f615f8b7c80fb01f409d8141010204f20a0c7ad07323b3c0698e0e827b213c03e813b097641f43a3803f05c6034409e8615159217b42a38828827b3b5c0698e16827706b426b818f0ebe2fcc83e803f0d3a17ec2e5406186aa0044030802280fb020403e413586b208e2098c621050101c613d8070804b089c0d1400d801a009207fc359073502de1f1886a810f0d6407f407d80fa021c0978ec4810f11b41d88017097618fc05b8087144e034c787407d80fa04be1d8812282530aec0e88204824f221c2ff407d897601f473c875f164a0e0c1c28e95070e10145da83cd1d3a02dc171407d8762005c25d87ad20fa0e1c2028127097631fc83e867916ca2fcc25d875f080a06c410682e301ce02dc068848d027a20a427983b91752072c03e812c824f3b74592850b057e43147678fdd0f9a07f45318ed6824b0f3c14e8bcd0541048e0698016823b035c791411b81ae3d1208ac0191689044606a8016821f2c9c7ce41059fa20ed2080c0d51e8d03f62de8f96812718ac04940f78b7a3e9206ec5bd1d6101460ee89f500a103062de8f6a817b043c791409b821e3d4a04ac0ef1c65022e1e48130811303bc756402d86ae0f94016408781a63c1a01dc5bb1bd900e60078040805f005407e402d8c2a177c06e40278b7638f200bc02f002e009c005877503c2013c0ca81fd007203d4016803b01ae39ac85587811fc601ac3358e66807703d40168e3704f6313c71c8e3f0a0a2dcc71981e103fa32046d384091662072c0e8839107ea34aa016cb7303c207f47048e011bfa37e40168a48807300bc0278ab51c4d00be01d8e3d01ae00ec71e8e2d007239dc15d802f1cae381c00b80271cd2021c7398a3f1cde002c248879d07920fd469b811d02bd021e00b80738c4a2e0201dc02f0136009c5f98017007200bc01d80bd011616ec7198e59064e394472a8491026e28fc3ce88911ca60fd41368d2f032a19a201dc02f0136005c0178055158e025201cc039005e026c0444039802e00e45938970807300bc00b8b271ca100be4df801780722fb4005801700720304043802701ae38fc3ba827b03c214140ca8b4f1b4e01cc2048a83020a0ee467487c9071a27a200bc03b0182021c01c8027002e035c70f88051c71005e640846101ae1dd413d81e1032a01cc082810d19d20e3401780170e661b6c3dc8b3c818300e4043802701ae2dcc71940878072021c2dd8088817f16ec7034087807200ec2ee8039010e2fb2058c3f70099021e01c8027010e02c400540bb836e2c8c1d18c210bf61732058c0d70229))) (q (q (ReplayFast.packedGroup 6 0x2632013c00f000e034c18980790c5218940b285bb1cee28fc7394007800e018c001800f004e017c01585bb006a3dc2015c02b03a6260c7eb809d007900ae01a816e804f009c7a38f671e1a00a46b883d5036e2c8c0fe81ff0e360e1c4d140278052035470f812d01aa27bc0134007801e018c001804301ae00ac20480070b7601ac5d980351f6501ae01a8f38800f3e0c78c81d3000d00ae0158f2c8087000c1ab834b005206dc591810d0085018e031800280c33c3423d8f1080a7014c783405f9e0e3d24029c5bb03a627bc7a6403d93de05f2015cfa9100a0622011c7370f8d001e5ec827b030d000e003800f0006005c0118357018e009a011c00f0006005c0038ce9012e38ec0118e31005638dc2dd81571c7900be393814907ad00ae16385bb0f7e38f43bc8775005e06546438d2a8047000c01180b7002d008e0038003012e005c02a80471a5607440118bd904f618b404240238006001c007801706ae0b540134003801e001c00180530249005602781768007000c043800f0006025c003801501aa341c7ae840900d604041c68bb513c600b41e48d71005616ec7b58183072100560018007001e0d5c06a80c7032d000e003800f0232000c04b8007001e008c00a80cb022a0c4c08585bb005a013c2048f791ee2142c86282bf0f9a07f4531402d88120e345db4015800e008c0018097001e03546838f5d1e8e10241c68bb5079e0f241e68d71005600542dd8f6b03c21dd40c181fd045a02ec31380c315de002403d40238006025c003800f005a2c9c027805f004610240308491007a0152030c0611ee5008e1a98f5f003a1244011803d807a012a02fc04f13063f5c2dd805e80c3142c0b6405f9ef2017c7b1402d8006025c003800f01aa3d74204802d1eda43142dd81fd03c23daa016c353001e428c0cb4003800e003c001802d00a7055c3a9402d805e003c0038097000600b4058806106ae0c4c0298129018618a409780f904660afc3d5907905de06541e4806f0c2a177c0c6412f83a203e2094c1570211014e0198f49025a35cc0fa883f071a02b45878053142103860ab817680c300bc0038097000600b400780b103a6174c0fa80e100c2055c07c4061815a018451b8fbb01910186019835f00c22842058c157016100b605b8003800e000c04b800f01aa341c7a3838d005e35c40e881291ece18540cb877503c206542ef83c916a9000e04b8007001e035400e800302523d9c1f28371005a2b22094cc4f04f6065a04bc007012e387a092c0d51bb1046606a8dd9009e1d4a08ac04f02f901ae03581968217013c084c5bb1e9903e62dd8d768197013c058c5bb1a11025e003800f01aa3c340ab816e805703547b34007801e001c0698da5002e035c6d7802b002e36cc12483131b6e28fc08a8db11a2e0fb40858615072217b40f781c280570d5c2dd80c71b69001e0918007010e00aa03cc357018500ae01580d3000e0d5c007807904920384061862902c6045401785bb1a6d01e60ab85bb1ce500ae0698007001e055c0b24007801e001c06980d71c8a025c675802b0b7603e4734402b9c4e399c1248bf3005e34cc056890f03a239940ba909504961dc41e484770e660e440d8802b15f240744fe400780f2034c0038521093a3fd43ce805307ca1d2c0fa80d71c4e34cc54280ad0066222c508400781ae399c7138249000634cc05681d102ea1dc43bb87330e762fbc1e4879d1f86126424a8387074a0d140158b170aea001c147407981a601e204bcceb071a391203cc0d719d5017e2048b34801f003c5dc805f001e00fc0e4405f807e003c077812e801f017c06580790162003c0178f5100ae3d0c04b8f5b1e1238cc193850b20f228740ca8157079a06447aa80ff00dd025e03c805f019602c4007802f1ea23c240e98f55039638cc193815702123d6c51887cf0e4a0d3c0928bce80af3c2403984911eae00f47aa81d31e123d6c71983270a16020a007c0cb00be3c246b681d100f23d6c02b8d03001e38cc3d58781021a08343c28fe30251015e02f80cb1ada375c0568f0903a201e47ad80b11c661eac3c1878902ae1cfc39d805703fa064c0c78097032a067202bc057011a0464719412982820cfc14581708163017c06580b0824b07f404b41158c7a07447f940cb824600bc02f80cb01ae034c0438e508197034c02f8d2f00be01e40698e591c4604a472a40c983ba0f5402d405f807e051402f81251bb1017e0a88145007e0d5403c80ef00be045406581251eba282c7b38b730e8e2fcc0d880c3041a0324316412581de0442065c03f02223d1a02fc0ef02a2051401f807902ce017c0b08f5c80bf0d6c0af803f06aa2dcc5f980cb0a0a04945058d7308ce06c410680c30c2a039c316805f0dc6072c2f683c9102d032e1ad817316e600dc6b781d1015a2f6416b84670196068430a81a503fa177c0e283c905dd06866b7835b07fa07d47af83d5142505ce01b81b51a09059e0a280ef02a201e401f8173137e059a0b9c173137e3d146b5850503a22dcc5ec8ba905ae0ee41db8405173e1a5440c4173937e3d3a0a8c14502a101e60d080791d2e36ec0df80ef038205cc0d98e9c838300dc67a8e991d2a00fc74d8d3f079e05cc74e8a8f1d3e11ec1b287bb08ce1ce418c805e82e7174c5b98172837f01e40d089bf1d2d06ce30a8c5517e6) (ReplayFast.packedGroup 6 0x7400d8a7b0b7a3eac3108a770d1e28e40988077022e0364537871700120312001c0030016015c7b4400b8016000c03180610076016400e802500ce00743758f670d9209ac0198e3707b204f2012c03b0086018403180030016009461681ed003a0152012c5bf0036034c7288e6501e60f346d78bcd0055002e001800b1eb9000e031803b00b2010c00e870100060094033c1ed149a185437685ee804b035c7b783cd15ea16f42df87c71eea3d5c3db86ab1691000e01285bf03da035c00181ae804b1414012807e80c700740318f6d003a0c02031c01d01ae0a32030c18500c6010c01d801d15e201b428280d700c23f547874063803a3cec00e815c80b3006c12c81e902fd010e01d801d00da01c42df85bd00b2019c01d801d0026010c7c28f831e8e3e1c7bd86c90576018c12c86eb15ba09ac0374063809a006c812817f00c6078a021c5bf0026006c28280d71e923d2c7a180f3002600746ea835f0085018e384806280e3004c00e8f8901ae3d3a033c01300ce3c62036c1ed00aa30b2033c01306d1018e262905b04f2171c34040598026046c7be4053857e142c50e403b8076014c36d8f6880a716fc01d805300b235c47a98f5d0b7a027c7b540598e02016406a8d2a80b311ec00e83cf162a041428284051eb616f482f8f78807700ec06b805781a6399a01dc0d70642014c2df805701ae002c02c800b003a034c73583cf1ca22f3403d842f144600ec7324059803a006c1e78063057601645e6807b0056071c6f581cb00aa05fa02cc2bb079e32fc65d8de3040600ac7f687830f12102c203873f0e76327c7eb836517062af423f847d0ff21fec80587c5072602b45f7808d00b2075408940639f3e16f404f8fb480af035c6b18f2d1e4616f404f8f3880ab185457d405380260e8400980d71b850076189801c80a3124c5c6401d80a200742de85bf1ed602e47a94051803a01441aa85bd01aa0b5471e4051803a16fc0d7404b94c22244136401d81ae00742de80b90073034c734402981de3df200ec5bf0039009e50381bd005100660f28ae90425004e00c8353002616fc2de89bf023900664df8018803b035c5d740198b7e006400985bd01ae043a00cc0f500270d4c00e806d00c6004c637801d09220dbc22983c902f600fc00c84b7066213cc2df8327004e0edc3e787250b7a01c48008de4804f018c637801d07ce014a00ec0630922004c1b78c6f08a6014405b804b02f601cc01f801d0302121c17f8027007216fc2de808501260b940388e5701f63e9a029c03f0111009e05b8053004d01460318013092231bc033822e8097018c05b804a80270d4c028806d00c6004c01f817b00f1004e009806300a2015c039801d030204dc24383a502f60bfc0488039059e014e248801d00aa053425b810300a6029a048c06302f604dc1d284910f3a00740288057007e0ffc2a980f1048a16f42df8071010a3e9c32a8f588027018c028835301b6004a02bc01d02b1015619e8901027e0a7c078405180c6025c028404b80960152028c02100c601cc248803f003a04dc3ce8bf9074a05ec1e480950b7e015c25b8019004e1d6c028855301e209143eb86c901ed015e031803f00e6008405b849102f602542df80910f3a04dc1d280d107fe015c2de80711f4a28fc7d3409181223c8204bc137074a00e401384910f3a00fc30a80cd066226bc1e04095807e0212028cd0f1f46379c0288d88812716fc07e40919ea23e6451f8f94804f0074013408980163d42042c5bd0b7e3e8203fc0d702f101ee15d89f280f306042de800f1d6100a601481f880eb03bc78540718b7a14b2037c03316f901ae06a809480c716fc03189bf1781018e4df8fc080bf00fc0b540198032067a029c13518dd01160228000806300c4000404d8376051a01ac0af0001009623d8fd48043008401a804d1d660094044404d806a00841d8815a808701fc8004035837200d201ec83516ad00ee30a809880730fc424c879c806b009406b8e9701de3a62015c203215500960128021000216fc0a74027962e0e9c16740258b7e000473c40218002013c01f800f01ba39f2007c5bf02a900360e580038b521d1c02640018002000c006800f0b76013c750400d80020724001c0030002003c0ab80d3017d000e0a9800180020094091800d0006001e31480788007000c00680070006009c000802b0042003c01480ed0b7637cc6918df11ba218f41ea81a88057000403180d31b51009e189800d80020034012c003001e00d43a9400d8006000400780d7006a00ea000c00300022a0c5918615001a0c6c03a81410dc617bc17880e8800f0d6407f80070185003601a81a2800f06dc54181a30cda09b2000c00f000e009c0708063004e001c1ac8003001e0004006802513061cec64f8fd7013a00ac6b7807102f900ae1ea80c906c202ac1c381b7007100967858409079a02745da87c9036e2c8c1c3873f03fa268c047400d9e0e3d140e9898308123f5c06083b91ad6005c090812b021a003407181388003018c0138007001e000c02980010052074c0108181164607f450c87811fc605d40b885bb051200944f78d76804b0f540ff8025115900060008f150056021c788402b8052356c3648b6312a211dc12280908003147c59b8001096e024c08681b7167d009e091800f000e009c06980790c52)) (q (ReplayFast.packedGroup 6 0x1cc020801900a1001e008801f007a00fc73e8081000e003a01ec01f004601cc020818b005200f402a808100a602d4279800701060afc0254055803e062c01180110762005c0698d4f01f6013e593802a8047062c00080488027007c01f8d271c1e008c70840118002007c0148ed70026062c0088048800b007c014803f1dd6355c77180051c2d012600f804e8027004c021c01f0086018a009c17b003e01540408ad70052062c05a85130806115c22a851916b210a40248013024e029202ac18b003e00a401f80551dd633ec6ab8ee3071a3f6c2dd84f300d23c0202ac01f0316013e7678045803e353c0118062807700ec000801f008500ee00f806c806f007c2df806c8067007c01f8c6d1dc900c600f8029007e2de4775402f803e00fc01d401f809e00c400e81ad03560c4c5ef8033005e007c0008029007e3d6c6b68f091a063d5c7aa80611e860f543648c630e7a294a019c02f0066007c0008108803f007c0184033800203e41ad85bb00523dc40118f4c805f00dc02c8030804f00047674023805e009c002803308fe0114630802313e501160ec83d50f121e0439d880719ba017452985e1181a1b342cd4023805e076401383d5000a0c0c02287390e761eec405836114a617841c486c90d9a08740118610808b0c0c0fe8027006611fc2df802f03b20f540028cdd00ba086c16c81330eae1e3c1038c63000233a45918044806700cc017402380462042022c00b1c19009e013802f800a000470f402787aa11840ec8033004e08f402e838b07121cec3c4880b18c2294c2f08539043a019a013c03307aa0014230802f14a6202c4068c9f0e4a0d844f9838b05b2009a017c2e703b20f5402a8cdd005e01141df405585ce0f5439c87bb06c201161c580278a76009a017c2e70a7600ba019c1d907aa00141b289f90f761ce43ff8cdd00ba294c1738541005f166c60640238f46000416140058b76001200ac0011dad0016002804f005200047b84005805e01140198023002a18ac017804f00aa1e244a380051a2101561ca8d0880470f540ec8022802b013c019801500523ee40ec83d500aa3454011ca37071a1eec11e8fc500450156017804583560112017c03300aa0054015805b005e26540008eda80b70054015862b00660f3c13b80291e023b6c0fb8725072900ce2df80011d8a317c00a80011e2900562308033057e00540ec83d513e61e243c0873b193e201c02d805d06c20d9452985e1088e14ec1c586c90452019e2418c1b0fc500560148001002900ce000804f02dd00a6014803300d900a6000806f007e00a4038803380ce189431480330089019e033804480df16fc0b480450b760004037407580023b12038c5bb00df013c76d406d8002018a035c00100a10196000800a80a702045ac802a8003000402980d300ca000c033862912b5019e1ac8c2880cb006c00040538002000c069803f00363842000c0d3007e005c02980651c2200c400080df01d5019601f800712c1014e0698045002e16fc029402d9da233e40168ed680c700fc023c0471e11018601f8dd680af050c015404b9c3616ec0778e10805700ac01f804a80ab034c0054037806e0112015c02b1dfd012e0158eff1de20d6406186290095014e2dd80071c35014601f8ed10b7605ec76d404d807e3b4416a8042809716ec782404780163b42021c5bb1db5010602080431dd9010676c80d71dfa013c02040439db200fc06b8efc808316ec781403d93d6074c12b401d86260072017c03f1dce00bc779804f0b763bda01dcec70b763b3200dc01b145500e62d6803f1b8a013c37a403797f60834073826f041a069c0c840058c562d640028000806706b41368ba3009500be06b8ed28057035c76e400d87e6034c09d400b8b7a002c01f800301de00340888f6a801b002c0778003022200bc019819b001600fc5118dd90406028c0158b1d1ece00346b84033801603bc01b803f1a0e0354674402f8016000c01085bd14463a82005c5bf1f8216fc0058f52805707445e440298b7e000c74b402785da120a012c047005d006636480188047047c4f94011963e00440de8a07075210043aa8040803300f403d4003800600fc00c85bd0b7e004c7ac401d80ca1634425805105ee15bc5c5854901ca149a00cc5bf0b7a034c001803f1cae004e1ac86291851002e2de85bf009e3d62001c0030762004c00580190b7e00a47bd40198016000c2df809b0b7e03bc05e83570036052c00e8f9f0576013400d81811bc6080c8008783004e1cfc686801901ca360a00ccde3015a033c0478f9b080a181438b8018801716fc00180d700d5002603a8f088007000c12f8065003a006c00481ed001616f401181311ed5008e00d801d0006097c00585bd00ca00240f681310071002e00180090b7a16fc005801d00ca07b40e5825f0036004c09880d71ef23dc40128f63079a014c71e400b803a01940f6825f003604c416d40098006002400585bd0b7e008c0158f6b020e3d4a015c0650396097c00e801b002600ac01982bb038e1e040548d97020e360a019cfb5020e3e7a015cf87020e3dea011cf39020e3c8a005c009000601940e5825f0036004c2de85bf0016141406b8025004635dc0838d6c80472af41e78022804b3d340838f42801716fc2de801d01ae3de40838f5a8013000c38089f704be) (q (ReplayFast.packedGroup 3 0x7c00280810166007c0088026800b003c003801f0026028401580870082001451f801100920094009400580260044002401380620064008801d0026034c022401d801e001c0e9801f010e01043a8802b0d92012c03e82bf0f02020c40384f30116066200cc0330023007c0354007803e001c010800300d6000c01d801f000600a40088014800b009400240118002000c00f801d0082001c01c8029007e0d640248ecf1da20094040809d005a1f1c4038a07009a072c02b400f803e01d2003c0070b7e003c01f80011e11003e0328007803e00a400a8007004605ec0174007803e008c008818b007a001c027801f1a76) (ReplayFast.packedGroup 2 0x10006006c01a4003801e001c002800b0006048a002c001001a0dcc00283b1017a035c0044005800e000c006800500bd003e077800d801a001c2df80d7008d003600080070b7e2f02003c0010019001606a8e0b0006005a000c0370002010c00f8029002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33274 : (runProg 6 (evenMask 217) (s33274,get4 s33274 0) p33274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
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
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h77 h85 h89 h114 h116 h117 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s33274 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1159,Z4775,Z1159,Z1159⟩,⟨Z1975,Z6132,Z1975,Z1975⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7404 u77 77),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z299,Z4042,Z299,Z299⟩,⟨(R u32 Z1414 32),Z5139,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2158 u10 10),(R Z6464 u85 85),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3050 u115 115),Z7494,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4266,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1573 32),Z5417,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2310,(R Z6829 u89 89),Z2310,Z2310⟩,⟨(R u119 Z3251 119),Z7625,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z936,Z4534,Z936,Z936⟩,⟨(R (R Z1814 u67 67) u115 115),Z5748,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2437 112),Z7000,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3517,Z7747,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3852,Z141,Z141⟩,⟨(R u32 Z1215 32),Z4848,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2015 119),(R Z6316 u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2921 113),(R (R Z7424 u77 77) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4102,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1452 96),Z5184,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,(R Z6526 u89 89),Z2189,Z2189⟩,⟨Z3108,(R Z7520 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u9 Z625 9),Z4342,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1606 96),Z5493,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,Z6896,Z2342,Z2342⟩,⟨Z3322,(R Z7652 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R Z1011 u52 52),Z4594,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 Z1852 116),Z5837,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2478 112),Z7035,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3572,Z7789,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3874,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u9 Z1260 9),Z4926,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2044 48),Z6364,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2984,(R Z7444 u77 77),Z2984,Z2984⟩⟩,⟨⟨Z386,Z4162,Z386,Z386⟩,⟨Z1488,Z5253,Z1488,Z1488⟩,⟨(R u75 Z2233 75),Z6576,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3155 u117 117),Z7560,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z738,Z4410,Z738,Z738⟩,⟨(R u96 Z1650 96),Z5606,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),Z6949,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,(R Z7686 u85 85),Z3392,Z3392⟩⟩,⟨⟨Z1044,Z4658,Z1044,Z1044⟩,⟨(R Z1918 u117 117),Z5902,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u116 Z2671 116),(R Z7096 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3642⟩⟩,⟨⟨⟨Z276,Z3984,Z276,Z276⟩,⟨(R Z1355 u89 89),Z5058,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨(R u51 Z3016 51),(R Z7466 u77 77),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u74 Z501 74),Z4218,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1532 32),Z5289,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),(R Z6720 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3201,Z7590,Z3201,Z3201⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4474,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5706,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R Z6974 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3458,(R Z7709 u89 89),Z3458,Z3458⟩⟩,⟨⟨Z1121,Z4720,Z1121,Z1121⟩,⟨Z1954,Z6048,Z1954,Z1954⟩,⟨(R (R Z2757 u50 50) u53 53),Z7132,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u119 Z1181 119),Z4781,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1990,Z6168,Z1990,Z1990⟩,⟨Z2840,(R Z7410 u77 77),Z2840,Z2840⟩⟩,⟨⟨Z310,Z4062,Z310,Z310⟩,⟨(R u32 Z1424 32),Z5145,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2166 74),(R Z6484 u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3075,(R Z7503 u85 85),Z3075,Z3075⟩⟩,⟨⟨(R Z590 u11 11),Z4294,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1578 32),Z5451,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2314,(R Z6837 u89 89),Z2314,Z2314⟩,⟨(R u119 Z3255 119),(R (R Z7634 u85 85) u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4546,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1819,Z5752,Z1819,Z1819⟩,⟨(R u48 Z2460 48),Z7008,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3524,Z7753,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨(R u32 Z1221 32),Z4855,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2019 119),(R Z6324 u77 77),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2933 113),(R (R Z7429 u77 77) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4118,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1466,Z5192,Z1466,Z1466⟩,⟨Z2217,(R Z6532 u89 89),Z2217,Z2217⟩,⟨(R (R Z3130 u53 53) u57 57),Z7526,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z634,Z4358,Z634,Z634⟩,⟨(R u32 Z1629 32),Z5507,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2346 u77 77),(R (R Z6934 u77 77) u85 85),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3333,(R Z7658 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z1017,Z4610,Z1017,Z1017⟩,⟨(R u116 Z1860 116),Z5859,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2482 112),(R Z7072 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3614,Z7798,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,Z4935,Z1316,Z1316⟩,⟨(R u48 Z2050 48),Z6384,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u114 114),(R Z7450 u77 77),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z400,Z4178,Z400,Z400⟩,⟨(R (R Z1514 u85 85) u89 89),Z5260,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2242,Z6612,Z2242,Z2242⟩,⟨Z3163,(R Z7571 u85 85),Z3163,Z3163⟩⟩,⟨⟨Z748,Z4426,Z748,Z748⟩,⟨(R u96 Z1654 96),Z5652,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),Z6954,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,(R Z7692 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4674,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1924,Z5960,Z1924,Z1924⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7105,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3663⟩⟩,⟨⟨⟨Z283,Z3998,Z283,Z283⟩,⟨Z1375,Z5065,Z1375,Z1375⟩,⟨Z2110,Z6421,Z2110,Z2110⟩,⟨(R Z3022 u57 57),(R Z7472 u77 77),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4230,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1546 96),Z5303,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R (R Z6782 u77 77) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3205,Z7598,Z3205,Z3205⟩⟩,⟨⟨Z883,Z4490,Z883,Z883⟩,⟨Z1751,Z5720,Z1751,Z1751⟩,⟨(R u48 Z2409 48),(R Z6981 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3464,(R Z7715 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z1138,Z4732,Z1138,Z1138⟩,⟨Z1958,(R Z6056 u85 85),Z1958,Z1958⟩,⟨Z2776,Z7145,Z2776,Z2776⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u119 Z1194 119),Z4802,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2002 u55 55),(R (R Z6301 u77 77) u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7414 u77 77),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z329,Z4070,Z329,Z329⟩,⟨(R u32 Z1431 32),Z5158,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2171 74),(R Z6492 u85 85),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3081,(R Z7509 u85 85),Z3081,Z3081⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4310,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1582 32),Z5455,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2319,Z6861,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7640 u85 85) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4562,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1831,Z5807,Z1831,Z1831⟩,⟨(R u48 Z2469 48),Z7015,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3540,Z7768,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z179,Z3863,Z179,Z179⟩,⟨(R u96 Z1236 96),Z4871,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2023 119),(R Z6340 u77 77),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2958,(R (R Z7434 u77 77) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z357,Z4130,Z357,Z357⟩,⟨Z1479,Z5217,Z1479,Z1479⟩,⟨(R u75 Z2224 75),Z6560,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3135,Z7537,Z3135,Z3135⟩⟩,⟨⟨(R Z693 u10 10),Z4378,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1642 32),Z5538,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),(R Z6938 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,(R Z7664 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u116 Z1022 116),Z4626,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1871,Z5866,Z1871,Z1871⟩,⟨(R u112 Z2487 112),(R Z7077 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3618,Z7824,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z262,Z3882,Z262,Z262⟩,⟨(R Z1333 u10 10),Z4968,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2065 112),Z6400,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2998 u114 114),(R Z7454 u77 77),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z405,Z4194,Z405,Z405⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5266,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z6644,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3180,(R Z7579 u89 89),Z3180,Z3180⟩⟩,⟨⟨(R Z774 u77 77),Z4442,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1658 96),Z5671,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2388 112),Z6961,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,(R Z7697 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z1101,Z4690,Z1101,Z1101⟩,⟨Z1934,Z6004,Z1934,Z1934⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7116 u85 85),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3672⟩⟩,⟨⟨⟨Z289,Z4014,Z289,Z289⟩,⟨Z1395,Z5071,Z1395,Z1395⟩,⟨(R Z2133 u73 73),Z6440,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3032,(R Z7482 u77 77),Z3032,Z3032⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4240,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1556 96),Z5307,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z6793,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3210,Z7604,Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4506,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1763 u114 114),Z5727,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2429 112),(R Z6985 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3489,(R Z7725 u89 89),Z3489,Z3489⟩⟩,⟨⟨(R Z1142 u85 85),Z4753,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1967,Z6092,Z1967,Z1967⟩,⟨(R (R Z2783 u114 114) u117 117),Z7165,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1206 32),Z4811,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2009 119),(R (R Z6307 u77 77) u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2870 119),(R Z7420 u77 77),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z336,Z4082,Z336,Z336⟩,⟨(R u96 Z1445 96),Z5167,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2180 74),(R Z6506 u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u116 Z3093 116),(R Z7514 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u9 Z619 9),Z4326,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1602 96),Z5476,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2332,Z6887,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7645 u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z991,Z4578,Z991,Z991⟩,⟨(R u116 Z1847 116),Z5814,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2474 112),Z7021,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3559,Z7775,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z186,Z3870,Z186,Z186⟩,⟨(R u96 Z1244 96),Z4903,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z6350,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7439 u77 77) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z378,Z4146,Z378,Z378⟩,⟨Z1483,Z5231,Z1483,Z1483⟩,⟨Z2229,Z6572,Z2229,Z2229⟩,⟨Z3147,Z7545,Z3147,Z3147⟩⟩,⟨⟨(R u74 Z714 74),Z4394,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1646 96),Z5586,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),(R Z6945 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3375,(R Z7671 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u116 Z1028 116),Z4642,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5872,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z7083 u85 85),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3633,Z7848,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3886,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u74 Z1350 74),Z5028,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2073 112),(R Z6407 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,(R Z7460 u77 77),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z497 74),Z4206,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1522 32),Z5280,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z6684,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3189,(R Z7585 u89 89),Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4458,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5692,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,Z6969,Z2401,Z2401⟩,⟨Z3452,(R Z7703 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z1105,Z4706,Z1105,Z1105⟩,⟨Z1948,Z6032,Z1948,Z1948⟩,⟨Z2750,(R Z7121 u89 89),Z2750,Z2750⟩,Z3680⟩⟩,⟨⟨⟨Z295,Z4030,Z295,Z295⟩,⟨(R u75 Z1405 75),Z5101,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2141,(R (R Z6450 u85 85) u89 89),Z2141,Z2141⟩,⟨Z3044,(R Z7490 u89 89),Z3044,Z3044⟩⟩,⟨⟨(R u75 Z557 75),Z4250,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1560 96),Z5312,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2304,(R Z6807 u89 89),Z2304,Z2304⟩,⟨Z3234,Z7611,Z3234,Z3234⟩⟩,⟨⟨Z923,Z4518,Z923,Z923⟩,⟨(R u51 Z1782 51),Z5743,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2433 112),(R Z6991 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3496,(R Z7732 u89 89),Z3496,Z3496⟩⟩,⟨⟨(R Z1146 u85 85),Z4766,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1971,(R Z6112 u77 77),Z1971,Z1971⟩,⟨(R u119 Z2822 119),(R (R Z7400 u77 77) u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1160,Z4776,Z1160,Z1160⟩,⟨Z1976,Z6144,Z1976,Z1976⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7406 u77 77),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z300,Z4050,Z300,Z300⟩,⟨(R u32 Z1418 32),Z5140,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2159 u10 10),(R Z6468 u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3051 u115 115),Z7499,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4270,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1574 32),Z5440,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2311,(R Z6830 u89 89),Z2311,Z2311⟩,⟨(R u119 Z3252 119),Z7630,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z941,Z4536,Z941,Z941⟩,⟨(R (R Z1815 u67 67) u115 115),Z5749,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2456 48),Z7002,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3519,Z7749,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z158,Z3854,Z158,Z158⟩,⟨(R u32 Z1216 32),Z4850,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,(R Z6318 u77 77),Z2016,Z2016⟩,⟨(R u113 Z2924 113),(R (R Z7425 u77 77) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4106,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1456 96),Z5185,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,(R Z6528 u89 89),Z2203,Z2203⟩,⟨Z3109,(R Z7521 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z628,Z4346,Z628,Z628⟩,⟨(R u96 Z1607 96),Z5501,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2343 u77 77),Z6899,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3326,(R Z7653 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R Z1014 u52 52),Z4596,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1854 116),Z5845,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2479 112),(R Z7068 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3589,Z7790,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3875,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1276 u17 17) u57 57),Z4929,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6368,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,(R Z7445 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z389,Z4166,Z389,Z389⟩,⟨Z1489,Z5254,Z1489,Z1489⟩,⟨(R u75 Z2234 75),Z6584,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3156 u117 117),Z7565,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z740,Z4414,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5624,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),Z6950,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,(R Z7688 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4662,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1920 u117 117),Z5934,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2672 116),Z7097,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3644⟩⟩,⟨⟨⟨Z277,Z3986,Z277,Z277⟩,⟨Z1360,Z5059,Z1360,Z1360⟩,⟨Z2084,Z6415,Z2084,Z2084⟩,⟨(R u51 Z3017 51),(R Z7467 u77 77),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u74 Z503 74),Z4222,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1533 32),Z5290,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z6726,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3202,Z7592,Z3202,Z3202⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4478,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5707,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R Z6975 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3460,(R Z7710 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1133,Z4722,Z1133,Z1133⟩,⟨Z1955,Z6052,Z1955,Z1955⟩,⟨(R (R Z2759 u50 50) u53 53),Z7138,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3816,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u119 Z1184 119),Z4782,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1992,(R Z6294 u77 77),Z1992,Z1992⟩,⟨(R (R Z2861 u52 52) u55 55),(R (R Z7411 u77 77) u85 85),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z320,Z4064,Z320,Z320⟩,⟨(R u32 Z1425 32),Z5146,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,(R Z6488 u85 85),Z2167,Z2167⟩,⟨(R Z3077 u52 52),(R Z7504 u85 85),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z591 u10 10),Z4298,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1579 32),Z5452,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2315,(R Z6838 u89 89),Z2315,Z2315⟩,⟨Z3260,(R (R Z7635 u85 85) u89 89),Z3260,Z3260⟩⟩,⟨⟨Z967,Z4550,Z967,Z967⟩,⟨Z1820,Z5785,Z1820,Z1820⟩,⟨(R u48 Z2461 48),Z7009,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3525,Z7760,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3860,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),Z4857,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2020 119),(R Z6330 u77 77),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2936 113),(R (R Z7431 u77 77) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,⟨Z1475,Z5203,Z1475,Z1475⟩,⟨Z2218,Z6536,Z2218,Z2218⟩,⟨(R (R Z3131 u53 53) u57 57),Z7531,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u9 Z637 9),Z4362,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1630 32),Z5508,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2347 u77 77),(R (R Z6935 u77 77) u89 89),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3335,(R Z7659 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z1018,Z4614,Z1018,Z1018⟩,⟨(R u116 Z1863 116),Z5862,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2483 112),(R Z7073 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3615,Z7801,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3879,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1322,Z4955,Z1322,Z1322⟩,⟨(R u112 Z2058 112),Z6392,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u114 114),(R Z7451 u77 77),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z401,Z4182,Z401,Z401⟩,⟨(R (R Z1515 u77 77) u89 89),Z5263,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2243 48),Z6624,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3166,(R Z7573 u85 85),Z3166,Z3166⟩⟩,⟨⟨(R Z749 u11 11),Z4430,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1655 96),Z5658,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),Z6958,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,(R Z7694 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z1095,Z4678,Z1095,Z1095⟩,⟨Z1925,(R Z5970 u77 77),Z1925,Z1925⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7107 u85 85) u89 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3665⟩⟩,⟨⟨⟨Z286,Z4002,Z286,Z286⟩,⟨(R Z1383 u11 11),Z5068,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2121,Z6422,Z2121,Z2121⟩,⟨Z3026,(R Z7473 u77 77),Z3026,Z3026⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4234,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1547 96),Z5304,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R Z6786 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3206,Z7600,Z3206,Z3206⟩⟩,⟨⟨Z894,Z4494,Z894,Z894⟩,⟨Z1760,Z5721,Z1760,Z1760⟩,⟨(R u48 Z2410 48),(R Z6982 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3465,(R Z7716 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z1139,Z4734,Z1139,Z1139⟩,⟨Z1959,(R Z6060 u89 89),Z1959,Z1959⟩,⟨Z2780,Z7153,Z2780,Z2780⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u85 85),Z4804,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2004,(R (R Z6302 u77 77) u85 85),Z2004,Z2004⟩,⟨(R Z2866 u52 52),(R Z7415 u77 77),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z330,Z4074,Z330,Z330⟩,⟨(R u32 Z1432 32),Z5160,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2172 74),(R Z6496 u89 89),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u116 Z3086 116),(R Z7511 u85 85),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u75 Z600 75),Z4314,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1599 96),Z5456,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2326,Z6868,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7641 u85 85) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4566,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1843 u52 52),Z5809,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2471 48),Z7017,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3543,Z7769,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z180,Z3864,Z180,Z180⟩,⟨(R u96 Z1238 96),Z4875,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,(R Z6342 u77 77),Z2025,Z2025⟩,⟨Z2959,(R (R Z7435 u77 77) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z359,Z4134,Z359,Z359⟩,⟨Z1480,Z5224,Z1480,Z1480⟩,⟨(R u75 Z2225 75),Z6561,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3137,Z7539,Z3137,Z3137⟩⟩,⟨⟨(R Z694 u10 10),Z4382,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1643 96),Z5539,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),(R Z6939 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,(R Z7666 u85 85),Z3352,Z3352⟩⟩,⟨⟨Z1023,Z4630,Z1023,Z1023⟩,⟨Z1873,Z5868,Z1873,Z1873⟩,⟨(R u113 Z2518 113),(R Z7079 u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,Z7825,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z263,Z3883,Z263,Z263⟩,⟨(R u74 Z1347 74),Z5001,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2067 112),(R Z6402 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,(R Z7456 u77 77),Z2999,Z2999⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4198,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1519,Z5267,Z1519,Z1519⟩,⟨(R u48 Z2253 48),Z6645,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3181,(R Z7580 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z777,Z4446,Z777,Z777⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5678,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2389 112),Z6962,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3436,(R Z7698 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z1102,Z4694,Z1102,Z1102⟩,⟨Z1937,Z6012,Z1937,Z1937⟩,⟨Z2734,(R Z7117 u85 85),Z2734,Z2734⟩,Z3674⟩⟩,⟨⟨⟨Z292,Z4018,Z292,Z292⟩,⟨(R u75 Z1396 75),Z5072,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2134 u73 73),Z6444,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3035,(R Z7486 u77 77),Z3035,Z3035⟩⟩,⟨⟨(R u75 Z544 75),Z4242,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1557 96),Z5308,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R Z6794 u85 85),Z2295,Z2295⟩,⟨Z3211,Z7605,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4510,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R Z6987 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3491,(R Z7726 u89 89),Z3491,Z3491⟩⟩,⟨⟨(R Z1143 u85 85),Z4757,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1968,Z6100,Z1968,Z1968⟩,⟨(R (R Z2785 u114 114) u117 117),Z7172,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3831,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1209 32),Z4812,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2010,(R (R Z6308 u77 77) u89 89),Z2010,Z2010⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7421 u77 77),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z341,Z4086,Z341,Z341⟩,⟨(R u96 Z1446 96),Z5176,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2181 74),(R Z6508 u89 89),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3094,(R Z7515 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z621,Z4330,Z621,Z621⟩,⟨(R u96 Z1603 96),Z5479,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2333,Z6888,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7647 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z992,Z4582,Z992,Z992⟩,⟨Z1848,Z5815,Z1848,Z1848⟩,⟨(R u112 Z2475 112),Z7028,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3560,Z7777,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z187,Z3871,Z187,Z187⟩,⟨(R u96 Z1245 96),Z4910,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z6352,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2978,(R (R Z7441 u77 77) u89 89),Z2978,Z2978⟩⟩,⟨⟨Z379,Z4150,Z379,Z379⟩,⟨Z1484,Z5232,Z1484,Z1484⟩,⟨(R u75 Z2230 75),Z6573,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3152 u117 117),Z7547,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u74 Z715 74),Z4398,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1647 96),Z5587,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2361 48),Z6946,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,(R Z7672 u85 85),Z3378,Z3378⟩⟩,⟨⟨(R u116 Z1030 116),Z4646,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1899,Z5879,Z1899,Z1899⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7084 u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3974,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1351,Z5053,Z1351,Z1351⟩,⟨(R u112 Z2074 112),Z6410,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u51 Z3007 51),(R Z7461 u77 77),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u74 Z498 74),Z4210,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1523 32),Z5284,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z6688,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3190,(R Z7586 u89 89),Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4462,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨(R u48 Z2402 48),(R (R Z6971 u85 85) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3454,(R Z7704 u89 89),Z3454,Z3454⟩⟩,⟨⟨Z1107,Z4710,Z1107,Z1107⟩,⟨Z1950,(R Z6042 u77 77),Z1950,Z1950⟩,⟨Z2754,(R Z7126 u89 89),Z2754,Z2754⟩,Z3684⟩⟩,⟨⟨⟨Z296,Z4032,Z296,Z296⟩,⟨(R u75 Z1406 75),Z5103,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2144,(R (R Z6452 u85 85) u89 89),Z2144,Z2144⟩,⟨(R Z3046 u115 115),Z7491,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4254,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1561 96),Z5362,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2305,Z6813,Z2305,Z2305⟩,⟨(R Z3235 u55 55),Z7613,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z932 u114 114),Z4522,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5744,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2434 112),Z6993,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3500,Z7734,Z3500,Z3500⟩⟩,⟨⟨Z1147,Z4767,Z1147,Z1147⟩,⟨Z1972,Z6116,Z1972,Z1972⟩,⟨(R u119 Z2823 119),(R Z7401 u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1172 u55 55),Z4779,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1977,Z6152,Z1977,Z1977⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7408 u77 77),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z308,Z4054,Z308,Z308⟩,⟨(R u32 Z1419 32),Z5143,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2162 u10 10),(R Z6474 u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3052,(R (R Z7501 u85 85) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z565,Z4278,Z565,Z565⟩,⟨(R u32 Z1575 32),Z5442,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2312,(R Z6831 u89 89),Z2312,Z2312⟩,⟨Z3253,Z7632,Z3253,Z3253⟩⟩,⟨⟨(R u51 Z945 51),Z4538,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5750,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),Z7004,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3521,Z7751,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z159,Z3855,Z159,Z159⟩,⟨(R u32 Z1218 32),Z4852,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2017 119),(R Z6320 u77 77),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2927 113),(R (R Z7426 u77 77) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4110,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1457 96),Z5186,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2212 u11 11),(R Z6529 u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3115,Z7523,Z3115,Z3115⟩⟩,⟨⟨(R u9 Z630 9),Z4350,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1608 96),Z5503,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2344 u77 77),(R Z6932 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3328,(R Z7655 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R Z1015 u52 52),Z4602,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1856 116),Z5849,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2480 112),(R (R Z7070 u77 77) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3591,Z7794,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z4932,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z6372,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,(R Z7446 u77 77),Z2988,Z2988⟩⟩,⟨⟨Z391,Z4170,Z391,Z391⟩,⟨Z1490,Z5256,Z1490,Z1490⟩,⟨(R u75 Z2235 75),Z6600,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3157 u117 117),(R (R Z7567 u85 85) u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z746 u11 11),Z4418,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1652 96),Z5645,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),Z6951,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,(R Z7689 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4666,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1922 u117 117),Z5951,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 Z2673 116),Z7098,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3654⟩⟩,⟨⟨⟨Z281,Z3990,Z281,Z281⟩,⟨Z1362,Z5060,Z1362,Z1362⟩,⟨(R u9 Z2090 9),Z6416,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3018,(R Z7469 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z504 74),Z4224,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1534 32),Z5293,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),Z6735,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3203,Z7595,Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4482,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5712,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R Z6977 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3462,(R Z7711 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z1134,Z4726,Z1134,Z1134⟩,⟨Z1956,(R Z6054 u85 85),Z1956,Z1956⟩,⟨Z2774,Z7143,Z2774,Z2774⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u119 Z1192 119),Z4784,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z1998 u55 55),(R Z6296 u77 77),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R (R Z2862 u52 52) u55 55),(R (R Z7412 u77 77) u89 89),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4066,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z5147,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2169 74),(R Z6489 u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3078 u52 52),(R Z7505 u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4302,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1580 32),Z5453,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2317,Z6849,Z2317,Z2317⟩,⟨Z3264,(R (R Z7636 u85 85) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z984 u115 115),Z4554,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1822,Z5800,Z1822,Z1822⟩,⟨(R u48 Z2462 48),Z7011,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3528,Z7762,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3861,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z4858,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2021,(R Z6332 u77 77),Z2021,Z2021⟩,⟨(R Z2942 u89 89),(R (R Z7432 u77 77) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z354,Z4124,Z354,Z354⟩,⟨Z1476,Z5211,Z1476,Z1476⟩,⟨(R u75 Z2219 75),Z6544,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3132,Z7532,Z3132,Z3132⟩⟩,⟨⟨Z671,Z4366,Z671,Z671⟩,⟨(R u32 Z1636 32),Z5534,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2348,(R Z6936 u77 77),Z2348,Z2348⟩,⟨Z3337,(R Z7660 u85 85),Z3337,Z3337⟩⟩,⟨⟨(R u116 Z1019 116),Z4618,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1864 116),Z5864,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2484 112),(R Z7074 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3616,Z7809,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1325,Z4961,Z1325,Z1325⟩,⟨(R u112 Z2061 112),Z6396,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u114 114),(R Z7452 u77 77),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z403,Z4186,Z403,Z403⟩,⟨(R (R Z1516 u77 77) u85 85),Z5264,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2247 48),Z6628,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3176,(R Z7576 u85 85),Z3176,Z3176⟩⟩,⟨⟨(R u75 Z768 75),Z4434,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1656 96),Z5661,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),(R Z6959 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3432,(R Z7695 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z1096,Z4682,Z1096,Z1096⟩,⟨Z1930,Z5980,Z1930,Z1930⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7110 u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3668⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,⟨(R Z1385 u11 11),Z5069,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2130,Z6424,Z2130,Z2130⟩,⟨Z3029,(R Z7480 u77 77),Z3029,Z3029⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4236,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1548 96),Z5305,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R Z6788 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,Z7602,Z3207,Z3207⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4498,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R Z1761 u114 114),Z5722,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2411 48),(R Z6983 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3467,(R Z7717 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1140,Z4740,Z1140,Z1140⟩,⟨Z1960,Z6064,Z1960,Z1960⟩,⟨(R (R Z2781 u114 114) u117 117),Z7156,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3828,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1201,Z4808,Z1201,Z1201⟩,⟨(R u119 Z2006 119),(R (R Z6304 u77 77) u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7416 u77 77),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z334,Z4078,Z334,Z334⟩,⟨(R u96 Z1440 96),Z5163,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2177 74),(R Z6498 u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u116 Z3087 116),(R Z7512 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u75 Z601 75),Z4318,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1600 96),Z5459,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2327,Z6883,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7642 u85 85) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z989,Z4570,Z989,Z989⟩,⟨Z1845,Z5812,Z1845,Z1845⟩,⟨(R u112 Z2472 112),Z7019,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3553,Z7773,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,⟨(R u96 Z1241 96),Z4889,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,(R Z6346 u77 77),Z2030,Z2030⟩,⟨Z2962,(R (R Z7436 u77 77) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z360,Z4138,Z360,Z360⟩,⟨Z1481,Z5227,Z1481,Z1481⟩,⟨Z2226,Z6564,Z2226,Z2226⟩,⟨Z3141,Z7541,Z3141,Z3141⟩⟩,⟨⟨Z695,Z4386,Z695,Z695⟩,⟨(R u96 Z1644 96),Z5557,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),(R Z6941 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3359,(R Z7668 u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u116 Z1024 116),Z4634,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5870,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2519 113),(R Z7080 u77 77),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,Z7832,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z267,Z3884,Z267,Z267⟩,⟨Z1348,Z5007,Z1348,Z1348⟩,⟨(R u112 Z2070 112),(R Z6404 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z3004 51),(R Z7458 u77 77),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4200,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1520 32),Z5272,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z6648,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,(R Z7581 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4450,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5679,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2390 112),Z6964,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,(R Z7700 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1103,Z4698,Z1103,Z1103⟩,⟨Z1943,Z6020,Z1943,Z1943⟩,⟨Z2748,(R Z7118 u89 89),Z2748,Z2748⟩,Z3675⟩⟩,⟨⟨⟨Z293,Z4022,Z293,Z293⟩,⟨(R u75 Z1403 75),Z5091,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2135 u73 73),Z6448,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3037,(R Z7487 u77 77),Z3037,Z3037⟩⟩,⟨⟨(R u75 Z545 75),Z4246,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1558 96),Z5309,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2300,(R Z6795 u89 89),Z2300,Z2300⟩,⟨Z3223,Z7609,Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4512,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5733,Z1770,Z1770⟩,⟨(R u112 Z2431 112),(R Z6989 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3493,(R Z7730 u89 89),Z3493,Z3493⟩⟩,⟨⟨(R Z1144 u85 85),Z4759,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1969,(R Z6110 u77 77),Z1969,Z1969⟩,⟨(R Z2786 u114 114),(R Z7398 u77 77),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3832,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u32 Z1210 32),Z4817,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2013 119),(R Z6310 u77 77),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7422 u77 77),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z342,Z4094,Z342,Z342⟩,⟨(R u96 Z1450 96),Z5178,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2182 74),(R Z6516 u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3101,(R Z7517 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z622,Z4334,Z622,Z622⟩,⟨(R u96 Z1604 96),Z5480,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2335,(R Z6889 u85 85),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7649 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z995,Z4586,Z995,Z995⟩,⟨(R u116 Z1850 116),Z5816,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2476 112),Z7029,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3564,Z7780,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3872,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1247 96),Z4916,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),(R Z6356 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2979,(R (R Z7442 u77 77) u89 89),Z2979,Z2979⟩⟩,⟨⟨Z380,Z4154,Z380,Z380⟩,⟨Z1485,Z5233,Z1485,Z1485⟩,⟨(R u75 Z2231 75),Z6574,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3153 u117 117),Z7549,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u74 Z716 74),Z4402,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1648 96),Z5597,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2362 48),(R Z6947 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3380,(R Z7679 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u116 Z1031 116),Z4650,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1901,Z5882,Z1901,Z1901⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7088,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3978,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u74 Z1352 74),Z5055,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2076 112),Z6412,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u51 Z3008 51),(R Z7463 u77 77),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u74 Z499 74),Z4212,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1530 32),Z5287,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),Z6708,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3191,(R Z7587 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4466,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1723,Z5701,Z1723,Z1723⟩,⟨(R u48 Z2403 48),(R Z6972 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3455,(R Z7705 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z1114,Z4714,Z1114,Z1114⟩,⟨Z1951,(R Z6044 u77 77),Z1951,Z1951⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7127 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3688⟩⟩,⟨⟨⟨Z297,Z4034,Z297,Z297⟩,⟨(R Z1408 u89 89),Z5104,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2150,(R Z6456 u85 85),Z2150,Z2150⟩,⟨(R Z3047 u115 115),Z7492,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4258,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1570,Z5368,Z1570,Z1570⟩,⟨Z2306,Z6815,Z2306,Z2306⟩,⟨(R Z3236 u55 55),Z7615,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z933 u114 114),Z4526,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1796,Z5745,Z1796,Z1796⟩,⟨(R u112 Z2435 112),Z6996,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3510,Z7741,Z3510,Z3510⟩⟩,⟨⟨Z1148,Z4770,Z1148,Z1148⟩,⟨Z1973,Z6120,Z1973,Z1973⟩,⟨(R u119 Z2833 119),(R Z7402 u77 77),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1173 u55 55),Z4780,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1981,Z6160,Z1981,Z1981⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7409 u77 77),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z309,Z4058,Z309,Z309⟩,⟨(R u32 Z1420 32),Z5144,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2164,(R Z6476 u85 85),Z2164,Z2164⟩,⟨(R Z3073 u52 52),(R Z7502 u85 85),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4282,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1576 32),Z5450,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2313,(R Z6832 u89 89),Z2313,Z2313⟩,⟨(R u119 Z3254 119),(R (R Z7633 u85 85) u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u51 Z954 51),Z4542,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1818,Z5751,Z1818,Z1818⟩,⟨(R u48 Z2458 48),Z7007,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3522,Z7752,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z160,Z3858,Z160,Z160⟩,⟨(R u32 Z1219 32),Z4854,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2018,(R Z6322 u77 77),Z2018,Z2018⟩,⟨(R u113 Z2930 113),(R (R Z7427 u77 77) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4114,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1458 96),Z5189,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2214 u11 11),(R Z6530 u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3121,Z7524,Z3121,Z3121⟩⟩,⟨⟨(R u9 Z631 9),Z4354,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1628 32),Z5505,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2345 u77 77),(R Z6933 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3331,(R Z7657 u85 85),Z3331,Z3331⟩⟩,⟨⟨Z1016,Z4606,Z1016,Z1016⟩,⟨(R u116 Z1858 116),Z5852,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2481 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3613,Z7796,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1312,Z4933,Z1312,Z1312⟩,⟨(R u48 Z2048 48),Z6376,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,(R Z7448 u77 77),Z2991,Z2991⟩⟩,⟨⟨Z392,Z4174,Z392,Z392⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5257,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2236,Z6604,Z2236,Z2236⟩,⟨Z3158,(R Z7569 u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z747 u11 11),Z4422,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1653 96),Z5649,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),Z6952,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,(R Z7690 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4670,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1923 u117 117),Z5956,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 Z2674 116),Z7100,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3661⟩⟩,⟨⟨⟨Z282,Z3994,Z282,Z282⟩,⟨Z1371,Z5062,Z1371,Z1371⟩,⟨(R u9 Z2096 9),Z6420,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u51 Z3019 51),(R Z7471 u77 77),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u74 Z505 74),Z4226,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1535 32),Z5298,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R (R Z6781 u77 77) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3204,Z7597,Z3204,Z3204⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4484,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z5719,Z1749,Z1749⟩,⟨(R u48 Z2408 48),(R Z6979 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3463,(R Z7713 u89 89),Z3463,Z3463⟩⟩,⟨⟨Z1137,Z4730,Z1137,Z1137⟩,⟨Z1957,(R Z6055 u85 85),Z1957,Z1957⟩,⟨Z2775,Z7144,Z2775,Z2775⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3823,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u119 Z1193 119),Z4801,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2001 u55 55),(R Z6298 u77 77),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2864 u55 55),(R Z7413 u77 77),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4068,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z5152,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,(R Z6490 u85 85),Z2170,Z2170⟩,⟨(R u116 Z3080 116),(R Z7507 u85 85),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4306,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1581 32),Z5454,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2318,Z6855,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7638 u85 85) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4556,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1827,Z5801,Z1827,Z1827⟩,⟨(R u48 Z2465 48),Z7013,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3536,Z7767,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3862,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z4868,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2022 119),(R Z6338 u77 77),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2946,(R (R Z7433 u77 77) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z356,Z4126,Z356,Z356⟩,⟨Z1477,Z5213,Z1477,Z1477⟩,⟨Z2223,Z6552,Z2223,Z2223⟩,⟨Z3134,Z7534,Z3134,Z3134⟩⟩,⟨⟨Z679,Z4370,Z679,Z679⟩,⟨(R u32 Z1639 32),Z5537,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2349 48),(R Z6937 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R Z7662 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z1021,Z4620,Z1021,Z1021⟩,⟨Z1866,Z5865,Z1866,Z1866⟩,⟨(R u112 Z2485 112),(R Z7075 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3617,Z7817,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z261,Z3881,Z261,Z261⟩,⟨Z1329,Z4963,Z1329,Z1329⟩,⟨(R u112 Z2064 112),Z6398,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u114 114),(R Z7453 u77 77),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z404,Z4190,Z404,Z404⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5265,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z6636,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3179,(R Z7578 u89 89),Z3179,Z3179⟩⟩,⟨⟨(R u75 Z769 75),Z4438,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1657 96),Z5662,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),(R Z6960 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,(R Z7696 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z1100,Z4686,Z1100,Z1100⟩,⟨Z1931,Z5992,Z1931,Z1931⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7113 u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3670⟩⟩,⟨⟨⟨Z288,Z4010,Z288,Z288⟩,⟨(R u75 Z1394 75),Z5070,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2131 u73 73),Z6432,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3031,(R Z7481 u77 77),Z3031,Z3031⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4238,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1549 96),Z5306,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),(R Z6792 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3208,Z7603,Z3208,Z3208⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4502,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1762 u114 114),Z5723,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2428 112),(R Z6984 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3488,(R Z7724 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z1141,Z4751,Z1141,Z1141⟩,⟨Z1966,Z6084,Z1966,Z1966⟩,⟨(R (R Z2782 u114 114) u117 117),Z7157,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1203 32),Z4810,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,(R (R Z6306 u77 77) u89 89),Z2007,Z2007⟩,⟨(R u119 Z2869 119),(R Z7418 u77 77),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z335,Z4080,Z335,Z335⟩,⟨(R u96 Z1444 96),Z5164,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2178 74),(R Z6504 u89 89),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u116 Z3092 116),(R Z7513 u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u74 Z606 74),Z4322,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1601 96),Z5468,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,(R Z6886 u77 77),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7644 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z990,Z4574,Z990,Z990⟩,⟨Z1846,Z5813,Z1846,Z1846⟩,⟨(R u112 Z2473 112),Z7020,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3557,Z7774,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,⟨(R u96 Z1242 96),Z4900,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),(R Z6348 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2965,(R (R Z7437 u77 77) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z377,Z4142,Z377,Z377⟩,⟨Z1482,Z5230,Z1482,Z1482⟩,⟨(R u75 Z2228 75),Z6568,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3143,Z7543,Z3143,Z3143⟩⟩,⟨⟨(R Z697 u10 10),Z4390,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1645 96),Z5583,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2359 48),(R Z6944 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3372,(R Z7670 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u116 Z1025 116),Z4638,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5871,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2520 113),(R Z7081 u77 77),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3632,Z7847,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3885,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u74 Z1349 74),Z5010,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2071 112),(R Z6405 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,(R Z7459 u77 77),Z3005,Z3005⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4202,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1521 32),Z5277,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z6680,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,(R Z7583 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4454,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5686,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2399,Z6966,Z2399,Z2399⟩,⟨Z3451,(R Z7702 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z1104,Z4702,Z1104,Z1104⟩,⟨Z1946,Z6024,Z1946,Z1946⟩,⟨Z2749,(R Z7119 u89 89),Z2749,Z2749⟩,Z3677⟩⟩,⟨⟨⟨Z294,Z4026,Z294,Z294⟩,⟨Z1404,Z5093,Z1404,Z1404⟩,⟨Z2136,(R (R Z6449 u85 85) u89 89),Z2136,Z2136⟩,⟨Z3038,(R Z7488 u77 77),Z3038,Z3038⟩⟩,⟨⟨(R u75 Z548 75),Z4248,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1559 96),Z5310,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2303,Z6799,Z2303,Z2303⟩,⟨(R Z3233 u55 55),Z7610,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z920,Z4514,Z920,Z920⟩,⟨(R u51 Z1773 51),Z5742,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2432 112),(R Z6990 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3495,(R Z7731 u89 89),Z3495,Z3495⟩⟩,⟨⟨(R Z1145 u85 85),Z4763,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1970,(R Z6111 u77 77),Z1970,Z1970⟩,⟨(R u119 Z2821 119),(R (R Z7399 u77 77) u85 85),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3847,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1212 32),Z4827,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2014,(R Z6314 u77 77),Z2014,Z2014⟩,⟨(R u116 Z2878 116),(R (R (R Z7423 u77 77) u85 85) u89 89),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z346,Z4098,Z346,Z346⟩,⟨(R u96 Z1451 96),Z5183,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,(R Z6524 u89 89),Z2183,Z2183⟩,⟨Z3105,(R Z7519 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u9 Z624 9),Z4338,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1605 96),Z5483,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2338,(R Z6890 u89 89),Z2338,Z2338⟩,⟨Z3318,(R Z7651 u85 85),Z3318,Z3318⟩⟩,⟨⟨Z997,Z4590,Z997,Z997⟩,⟨Z1851,Z5834,Z1851,Z1851⟩,⟨(R u112 Z2477 112),Z7030,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3566,Z7781,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3873,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1255,Z4923,Z1255,Z1255⟩,⟨(R u48 Z2041 48),(R Z6360 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2982,(R (R Z7443 u77 77) u89 89),Z2982,Z2982⟩⟩,⟨⟨Z383,Z4158,Z383,Z383⟩,⟨Z1486,Z5242,Z1486,Z1486⟩,⟨Z2232,Z6575,Z2232,Z2232⟩,⟨Z3154,Z7551,Z3154,Z3154⟩⟩,⟨⟨(R Z721 u77 77),Z4406,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1649 96),Z5603,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),(R Z6948 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,(R Z7681 u85 85),Z3384,Z3384⟩⟩,⟨⟨Z1036,Z4654,Z1036,Z1036⟩,⟨Z1906,(R Z5895 u77 77),Z1906,Z1906⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7090,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3641⟩⟩,⟨⟨⟨Z275,Z3982,Z275,Z275⟩,⟨(R u74 Z1353 74),Z5056,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2079,Z6413,Z2079,Z2079⟩,⟨Z3009,(R Z7465 u77 77),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z500 74),Z4214,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1531 32),Z5288,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),Z6712,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3193,Z7588,Z3193,Z3193⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4470,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5704,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2404 48),(R Z6973 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,(R Z7707 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z1119,Z4718,Z1119,Z1119⟩,⟨Z1953,Z6046,Z1953,Z1953⟩,⟨(R (R Z2756 u50 50) u53 53),Z7130,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3708⟩⟩,⟨⟨⟨Z298,Z4038,Z298,Z298⟩,⟨Z1413,Z5137,Z1413,Z1413⟩,⟨Z2153,(R Z6460 u85 85),Z2153,Z2153⟩,⟨(R Z3049 u115 115),Z7493,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4262,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1572,Z5414,Z1572,Z1572⟩,⟨Z2307,(R Z6828 u85 85),Z2307,Z2307⟩,⟨(R u119 Z3248 119),Z7617,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z934 u114 114),Z4530,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R Z1812 u115 115),Z5746,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2436 112),Z6998,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3515,Z7745,Z3515,Z3515⟩⟩,⟨⟨Z1151,Z4773,Z1151,Z1151⟩,⟨Z1974,(R Z6124 u85 85),Z1974,Z1974⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7403 u77 77),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33274 ok33274)
