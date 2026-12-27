import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s39962 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3359023) (lf 9076491715581447454732) (lf 286731)) (node (lf 100617059377319) (lf 7379508356586416799760) (lf 747682208726433818) (lf 100617059377319)) (node (lf 116561924366468) (lf 8043708253324154880046) (lf 116561924366468) (lf 116561924366468)) (node (lf 761945) (lf 882794047717539862) (lf 761945) (lf 761945))) (node (node (lf 112709673787525) (lf 3539297) (lf 6051225688587089690638) (lf 112709673787525)) (node (lf 12684992677) (lf 8043699234030272217112) (lf 9076743930354720194596) (lf 12684992677)) (node (lf 114362968211596) (lf 8855419042361449857082) (lf 114362968211596) (lf 114362968211596)) (node (lf 140753663492304) (lf 1044926383820439590) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 47832447000599) (lf 954842291477176336) (lf 1107963581846962190) (lf 47832447000599)) (node (lf 12416639143) (lf 7822338307344378200092) (lf 9002956972751445442630) (lf 12416639143)) (node (lf 64327672045589) (lf 9150666044325327929434) (lf 64327672045589) (lf 64327672045589)) (node (lf 1702429936701104218) (lf 6124949611188743929864) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 103914386186381) (lf 981896874993221667) (lf 135247849963540) (lf 103914386186381)) (node (lf 12685058205) (lf 7379517376979811090472) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 141296640294924) (lf 14564368537) (lf 14564368537)) (node (lf 3178765) (lf 7305793433487435923464) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188972293469110281) (lf 3440961) (lf 747674511205515276) (lf 1188972293469110281)) (node (lf 26940786647049) (lf 8043708236831480463376) (lf 8560235090792355086362) (lf 26940786647049)) (node (lf 48933166964805) (lf 9371864822732938641460) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777873) (lf 738675003700289562) (lf 1777873) (lf 1777873))) (node (node (lf 25839664226315) (lf 3244399) (lf 738668411462385678) (lf 25839664226315)) (node (lf 12819226791) (lf 9372080980121890029592) (lf 882796793812254758) (lf 12819226791)) (node (lf 122609439662223) (lf 8855419050058031251528) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104664330421) (lf 1157559257807093828) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13745439023113) (lf 1144000075715076124) (lf 1107970178647539732) (lf 13745439023113)) (node (lf 3825655861) (lf 9298140883638609985564) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587207) (lf 141303619682337) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754468700348) (lf 8559928836122088685576) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 52228882882575) (lf 1080983764853276707) (lf 7305649325995941199894) (lf 52228882882575)) (node (lf 12819325103) (lf 9371864816135868874792) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867162) (lf 738678859104550926) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293461) (lf 9076743914961557405704) (lf 3293461) (lf 3293461)))) (node (node (node (lf 900812294652502148) (lf 3342663) (lf 8560235083095773691916) (lf 900812294652502148)) (node (lf 128104984289445) (lf 7600770210677578252312) (lf 84670583521306) (lf 128104984289445)) (node (lf 114912455614601) (lf 9371864823832450269238) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 1098966830100152346) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927837190414786698) (lf 3309943) (lf 8560172033800502018062) (lf 927837190414786698)) (node (lf 11879702697) (lf 6862945485923151052828) (lf 1044926380263669798) (lf 11879702697)) (node (lf 5436416017) (lf 9372026965513663807564) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 1157552661676752978) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 32437673631771) (lf 927836086473162787) (lf 1098969576328445972) (lf 32437673631771)) (node (lf 16711622837) (lf 7822230222052832739358) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 1157533965012746248) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754602934462) (lf 5682272789415183171592) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1318945) (lf 9371630615761105649680) (lf 882787998524538902) (lf 1318945)) (node (lf 401441) (lf 9150404810258172526636) (lf 401441) (lf 401441)) (node (lf 14832853197) (lf 141296774529038) (lf 14832853197) (lf 14832853197)) (node (lf 3326235) (lf 639588120282644492) (lf 3326235) (lf 3326235)))) (node (node (node (lf 24740152582155) (lf 3162451) (lf 78072707710990) (lf 24740152582155)) (node (lf 12550791307) (lf 7527082313574408159256) (lf 882795694166409252) (lf 12550791307)) (node (lf 181424653697034) (lf 8855337977568157040698) (lf 181424653697034) (lf 181424653697034)) (node (lf 1639378441399271468) (lf 141298250907684) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114908697043081) (lf 3416479) (lf 9076743918260092289038) (lf 114908697043081)) (node (lf 64324987297813) (lf 8043600157037493141532) (lf 891820486546735172) (lf 64324987297813)) (node (lf 185823505580115) (lf 9372062995410194464846) (lf 185823505580115) (lf 185823505580115)) (node (lf 113643749955258445145505848) (lf 141303753916524) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073901723) (lf 1135006070465789987) (lf 108859839004692) (lf 120409073901723)) (node (lf 1548349) (lf 8043708244528061857822) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061472918) (lf 725162012774154252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3252619) (lf 7231862342004387381256) (lf 3252619) (lf 3252619))) (node (node (lf 1315079681447600162) (lf 7600770206279531741200) (lf 7231862351899992031258) (lf 1315079681447600162)) (node (lf 2105505) (lf 8855419034664868462636) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 141300532297748) (lf 8523604047) (lf 8523604047)) (node (lf 3326245) (lf 76974001389580) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 9463472261) (lf 3506479) (lf 7305649320498383061004) (lf 9463472261)) (node (lf 12215189671) (lf 7379535378184181071888) (lf 882790196608270362) (lf 12215189671)) (node (lf 1468220762757857351) (lf 9150548926545760272430) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729121) (lf 1157540563022135318) (lf 729121) (lf 729121))) (node (node (lf 95118293049477) (lf 3260771) (lf 7748326143371455447054) (lf 95118293049477)) (node (lf 103915460010125) (lf 9371864807339775852568) (lf 90167336337444) (lf 103915460010125)) (node (lf 1695823) (lf 9150666026733141884986) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 91266847391777) (lf 2007157) (lf 2007157))) (node (node (lf 1252047979033067543) (lf 702645107102547992) (lf 945838390622994452) (lf 1252047979033067543)) (node (lf 135802102669479) (lf 9298077833243826683932) (lf 108859839316038) (lf 135802102669479)) (node (lf 119311307530437) (lf 9372063002007264231514) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072701) (lf 630578722004631560) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084556) (lf 1144026463994478627) (lf 6051225692985136201750) (lf 990879889489084556)) (node (lf 16980091037) (lf 9371765736944066543656) (lf 16980091037) (lf 16980091037)) (node (lf 1794139) (lf 1098966829160628236) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 882780301137838088) (lf 3244303) (lf 3244303)))) (node (node (node (lf 92918464454789) (lf 3547567) (lf 747674512145039372) (lf 92918464454789)) (node (lf 89464347826477860678582280) (lf 9372062961325334003728) (lf 9076743924857162055706) (lf 89464347826477860678582280)) (node (lf 48933166964745) (lf 9298113875234985246772) (lf 48933166964745) (lf 48933166964745)) (node (lf 1712289) (lf 1157516374034399258) (lf 1712289) (lf 1712289))) (node (node (lf 25840603750411) (lf 3408241) (lf 738668412401909774) (lf 25840603750411)) (node (lf 1450033) (lf 6715326497336932417564) (lf 7748524314949199642662) (lf 1450033)) (node (lf 122059751022734) (lf 9372062992111659581512) (lf 122059751022734) (lf 122059751022734)) (node (lf 138554908508340) (lf 141300398506052) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 48929945329673) (lf 837756396002107422) (lf 891802890870751252) (lf 48929945329673)) (node (lf 3825639465) (lf 9298275991627431346204) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907539) (lf 1157502079175065608) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827243728991) (lf 639585922064695304) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 86441664369572614550798358) (lf 1117024657037197347) (lf 9002749780780306956310) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 8855401018067335692328) (lf 12819292319) (lf 12819292319)) (node (lf 122060489244826) (lf 747675612126429198) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277079) (lf 74774978854920) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1812045835) (lf 3490121) (lf 9076842996352382992396) (lf 1812045835)) (node (lf 6789194545579406164104) (lf 7379454317788934766616) (lf 7231871364596804927524) (lf 6789194545579406164104)) (node (lf 114912455598217) (lf 9371900852629469298742) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355549880520) (lf 88521021800474) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 9346855575561) (lf 3424633) (lf 882783600478027790) (lf 9346855575561)) (node (lf 11879686289) (lf 6862963500321660567580) (lf 91266847965222) (lf 11879686289)) (node (lf 16174948559) (lf 8043744299713359953998) (lf 16174948559) (lf 16174948559)) (node (lf 139654621749430) (lf 1108000967859552338) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 32437673615371) (lf 1135001672419213347) (lf 945863679390810132) (lf 32437673615371)) (node (lf 1531963) (lf 7527109338470707314718) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 141296371859464) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056893) (lf 6051225685288554807304) (lf 1056893) (lf 1056893))) (node (node (lf 270353) (lf 6641530507245635469328) (lf 1044917584304865302) (lf 270353)) (node (lf 1564849) (lf 9371846803936382615596) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 88520216494094) (lf 16980353237) (lf 16980353237)) (node (lf 3473693) (lf 675616911396077580) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42334217805837) (lf 3293523) (lf 5682272792713718054926) (lf 42334217805837)) (node (lf 102266259734666) (lf 7379517368183718068248) (lf 882795695105933348) (lf 102266259734666)) (node (lf 5436448837) (lf 9371864826031473524794) (lf 5436448837) (lf 5436448837)) (node (lf 69826438094895) (lf 1107975679092113444) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252833928) (lf 3359103) (lf 9003056021156922195982) (lf 7674638256168252833928)) (node (lf 12416622757) (lf 8043618171436002656284) (lf 9076743947946906239044) (lf 12416622757)) (node (lf 119861130461395) (lf 9371927890719907987540) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905775456473) (lf 141303753916526) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 981886983818403978) (lf 1135007169977434147) (lf 1098993765584617492) (lf 981886983818403978)) (node (lf 8389107771) (lf 9371900839435329765406) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 738678858970333196) (lf 5973401625) (lf 5973401625)) (node (lf 3326211) (lf 738665112927502344) (lf 3326211) (lf 3326211))) (node (node (lf 99517413499013) (lf 7527028265980833103888) (lf 738675008532152346) (lf 99517413499013)) (node (lf 1459212463857270853) (lf 9150666019036560490540) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 17247862804) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 8559964867118130970636) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 13221601413) (lf 3408183) (lf 738667312084975628) (lf 13221601413)) (node (lf 31338833174565) (lf 8043681215233716191248) (lf 882790197547794458) (lf 31338833174565)) (node (lf 118211393167559) (lf 9372026949020989390894) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 141297311383574) (lf 1827033) (lf 1827033))) (node (node (lf 6346382602072256233604) (lf 3211625) (lf 9002704740385986658318) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 9150539907251877609496) (lf 1107975676206366756) (lf 61026049777679)) (node (lf 7449731143) (lf 8855355999663247949896) (lf 7449731143) (lf 7449731143)) (node (lf 68727329169461) (lf 141298385240102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782161559) (lf 711654505380560924) (lf 738675003700232212) (lf 118209782161559)) (node (lf 12282290327) (lf 8043735265026314502172) (lf 9003056058540317540434) (lf 12282290327)) (node (lf 134704470319301) (lf 9372081028500401651824) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329366109) (lf 639585915219591176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1302559) (lf 1135020364117164067) (lf 8559982887014198624278) (lf 1302559)) (node (lf 8523341883) (lf 9150422822457658785832) (lf 8523341883) (lf 8523341883)) (node (lf 8255135827) (lf 88520082276364) (lf 8255135827) (lf 8255135827)) (node (lf 3440913) (lf 7748524298456525225992) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261111941) (lf 3260741) (lf 882782500161093644) (lf 110512261111941)) (node (lf 92919941079177) (lf 6862891440528599253016) (lf 9003056027753991962650) (lf 92919941079177)) (node (lf 57729796874249) (lf 9372026952319524274228) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 1157533966220705818) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431691) (lf 3506545) (lf 8560036925811680657422) (lf 113809185431691)) (node (lf 7583703087) (lf 7600770212876601507868) (lf 9076689888258703278118) (lf 7583703087)) (node (lf 5436465229) (lf 9371873843126332932172) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 108862456561734) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119307280507017) (lf 981871586225446942) (lf 1107975676205760532) (lf 119307280507017)) (node (lf 8120639529) (lf 7895963155152276619294) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 141296371138568) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975227999) (lf 891787497707831304) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 122606218076311) (lf 1144050653250650147) (lf 7305658333195195957270) (lf 122606218076311)) (node (lf 17114325151) (lf 9298239969427482083368) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 891801246435426318) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 5534662810227242549260) (lf 3424537) (lf 3424537)))) (node (node (node (lf 221195) (lf 3244363) (lf 693632409685622798) (lf 221195)) (node (lf 8560118009301034123400) (lf 8855193843688383250456) (lf 747687705345048612) (lf 8560118009301034123400)) (node (lf 7969930299079227113608) (lf 9371927874227233570870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621220008) (lf 747687706754334756) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82208726765350394861289480) (lf 3539321) (lf 891790798927478798) (lf 82208726765350394861289480)) (node (lf 16174686353) (lf 7379481341585722294300) (lf 1098969576329035814) (lf 16174686353)) (node (lf 14027432081) (lf 9371909873022863589454) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 141302814310504) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426366930954) (lf 963865983540641827) (lf 1098986069003108372) (lf 10404369013426366930954)) (node (lf 1414197357364871227) (lf 9371783745845017919518) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 135804653068487) (lf 1107974028146950152) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105597) (lf 7748326140072920563720) (lf 2105597) (lf 2105597))) (node (node (lf 1319057) (lf 7822122127965194256400) (lf 1107967979624955926) (lf 1319057)) (node (lf 1548465) (lf 9150503889449974857772) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 88521021014036) (lf 16980353181) (lf 16980353181)) (node (lf 3440927) (lf 882782497342128140) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9887797121271134789642) (lf 3359067) (lf 7305586271203111387150) (lf 9887797121271134789642)) (node (lf 59926403915789) (lf 8043618169236979400728) (lf 891802893555384356) (lf 59926403915789)) (node (lf 6241755149) (lf 9298086856935755857978) (lf 6241755149) (lf 6241755149)) (node (lf 1648386740299874350) (lf 90168611520548) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46732801187861) (lf 3506559) (lf 1098956382189486094) (lf 46732801187861)) (node (lf 16443154597) (lf 9371783744745506291740) (lf 1107993268392394820) (lf 16443154597)) (node (lf 1744981) (lf 9150566962934502342742) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360888) (lf 141303619731572) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025429) (lf 1080966172666970147) (lf 127550731649044) (lf 33537051025429)) (node (lf 4094009373) (lf 9298140884738121613342) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 747674512614801420) (lf 5973286937) (lf 5973286937)) (node (lf 3482023) (lf 7231871349203642138632) (lf 3482023) (lf 3482023))) (node (node (lf 98967322140804) (lf 7527046280379342618640) (lf 738675009471676442) (lf 98967322140804)) (node (lf 117111747322053) (lf 7379508373079091216430) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 135250735710228) (lf 17114587351) (lf 17114587351)) (node (lf 3424553) (lf 6125012663782550487052) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 22541666230281) (lf 3391803) (lf 7231871351402665394188) (lf 22541666230281)) (node (lf 57727649128487) (lf 7600977371862391160848) (lf 891797395997245466) (lf 57727649128487)) (node (lf 14362935495) (lf 8043618184630142189620) (lf 14362935495) (lf 14362935495)) (node (lf 1810649) (lf 1107974029086474262) (lf 1810649) (lf 1810649))) (node (node (lf 7527046286980775231620) (lf 3195245) (lf 7231862345302922264590) (lf 7527046286980775231620)) (node (lf 91277957943850287122137102) (lf 9150666008041444212760) (lf 7305793449980110340134) (lf 91277957943850287122137102)) (node (lf 52232104501263) (lf 8855365006862502707272) (lf 52232104501263) (lf 52232104501263)) (node (lf 1675407238955171892) (lf 1157540566109143108) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 117659959230615) (lf 954848888546943004) (lf 945840589646282772) (lf 117659959230615)) (node (lf 135802505322663) (lf 8043744272225569259548) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679573217476) (lf 10805583892) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 114852675792886373586534460) (lf 6124958618387998687240) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696870927) (lf 981902372551442467) (lf 9076491721079005593622) (lf 34636696870927)) (node (lf 4228243487) (lf 8043681228427855724584) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357961242) (lf 725162012908371982) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 8560235080896750436360) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110512261243017) (lf 3211591) (lf 7748524300655548481548) (lf 110512261243017)) (node (lf 101716168335497) (lf 6198817661073102192664) (lf 1107970178648211482) (lf 101716168335497)) (node (lf 119310502125765) (lf 9150485880549023481910) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068098120) (lf 88521021685786) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113811198697611) (lf 3309941) (lf 9076545759876487626766) (lf 113811198697611)) (node (lf 3288670225) (lf 8855148809891132719132) (lf 945847188595556390) (lf 3288670225)) (node (lf 5436448841) (lf 9298140910026889052236) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537923153974) (lf 1157559257941311558) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7969822190145161576584) (lf 918826688060915747) (lf 945847186716147732) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 8043555122140730982430) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 747686057956655112) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711701987074490430) (lf 74774172827656) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191075032088930599054) (lf 6862873421732043227152) (lf 9002758787979561713686) (lf 8191075032088930599054)) (node (lf 516129) (lf 9372080988917983051816) (lf 516129) (lf 516129)) (node (lf 8389369933) (lf 1157552657113350158) (lf 8389369933) (lf 8389369933)) (node (lf 3195163) (lf 7231763265011608305676) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10403045515) (lf 3391821) (lf 891790796242714638) (lf 10403045515)) (node (lf 1433773) (lf 9371720692151699734552) (lf 747687706284572708) (lf 1433773)) (node (lf 6107537419) (lf 9298276005921082507318) (lf 6107537419) (lf 6107537419)) (node (lf 68726792233005) (lf 945846092506480676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 3277179) (lf 8560235084195285319694) (lf 79724190736521)) (node (lf 1491124) (lf 8043591149838238384156) (lf 1107976775986495526) (lf 1491124)) (node (lf 1728595) (lf 9371927887421373104206) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 127554154348648) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 102814874558603) (lf 1135002771930857507) (lf 1044943972181000212) (lf 102814874558603)) (node (lf 1564859) (lf 8043699237328807100446) (lf 1564859) (lf 1564859)) (node (lf 9076798002144061571270) (lf 725157614727577612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 9002704737087451774984) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 6346391609265000529936) (lf 82471560265750) (lf 29140078370853)) (node (lf 1515681) (lf 8043735273822407524396) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 141298384551956) (lf 8523604059) (lf 8523604059)) (node (lf 3195173) (lf 76973061865484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112710479093899) (lf 3440993) (lf 675618016813301774) (lf 112710479093899)) (node (lf 11068532865974057410572) (lf 8043681219631762702360) (lf 8560235096289913225252) (lf 11068532865974057410572)) (node (lf 114912724033677) (lf 8043744288718243676218) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722499121) (lf 891803996489564198) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1243039680132513813) (lf 711647908310794256) (lf 1107963581578461198) (lf 1243039680132513813)) (node (lf 34638307581975) (lf 8043681221830785957916) (lf 1107993268660912196) (lf 34638307581975)) (node (lf 64327135158293) (lf 9298239994716249522262) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979483) (lf 630578715964833800) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127537679366701088780) (lf 981894675969933347) (lf 7382859796) (lf 85837127537679366701088780)) (node (lf 12685107373) (lf 9372080983420424912926) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 945844441829752844) (lf 16711885015) (lf 16711885015)) (node (lf 3178761) (lf 747672312316477448) (lf 3178761) (lf 3178761))) (node (node (lf 10846928735012546469922) (lf 7379481334988652527632) (lf 8560036932408750424090) (lf 10846928735012546469922)) (node (lf 116561924391109) (lf 8043699246124900122670) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587295) (lf 725164212468531222) (lf 17114587295) (lf 17114587295)) (node (lf 3375405) (lf 8559982881516640485388) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 17314365450) (lf 3408175) (lf 693631316616495116) (lf 17314365450)) (node (lf 100067236446375) (lf 7822230214356251344912) (lf 7305793443383040573466) (lf 100067236446375)) (node (lf 1630279) (lf 9150512897748741242926) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 891801246972297238) (lf 761937) (lf 761937))) (node (node (lf 95118293082253) (lf 3162467) (lf 6125012664882062114830) (lf 95118293082253)) (node (lf 11611185293) (lf 8855355973274968883224) (lf 945846089889234980) (lf 11611185293)) (node (lf 120960239378572) (lf 9150566947541339553850) (lf 120960239378572) (lf 120960239378572)) (node (lf 140753663492272) (lf 1157552658723962918) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 47832447049751) (lf 981863889644052496) (lf 693636807732150292) (lf 47832447049751)) (node (lf 12416639127) (lf 7896125283639350624284) (lf 945864781586907206) (lf 12416639127)) (node (lf 64327135043605) (lf 9298239996915272777818) (lf 64327135043605) (lf 64327135043605)) (node (lf 1702429936701104186) (lf 7305541231908302716936) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 121506572230797) (lf 1080976068271767587) (lf 8188182548) (lf 121506572230797)) (node (lf 16980091061) (lf 7896026211044618059816) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 76973196189708) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 7748515291257270468616) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188989886728896521) (lf 3473729) (lf 747674511339733004) (lf 1188989886728896521)) (node (lf 57727112224777) (lf 9371873810140984098832) (lf 945840591391571994) (lf 57727112224777)) (node (lf 57729259987013) (lf 7822347327737772490804) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 738678859909857306) (lf 2105561) (lf 2105561))) (node (node (lf 25840603766799) (lf 3285391) (lf 738668411596603406) (lf 25840603766799)) (node (lf 11745419407) (lf 6346391615862070296604) (lf 9002893904764476096550) (lf 11745419407)) (node (lf 122059751022790) (lf 9150566955237920948296) (lf 122059751022790) (lf 122059751022790)) (node (lf 138555110105300) (lf 1107993271278157892) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 48929945346069) (lf 774706000279396382) (lf 84670582833172) (lf 48929945346069)) (node (lf 3825655849) (lf 9371927859933582409756) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587159) (lf 17247977505) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609204125884) (lf 639585921259388936) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 52231030431767) (lf 1117012562409111587) (lf 7748371183765775745046) (lf 52231030431767)) (node (lf 12819325087) (lf 7896134297435675148328) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867162) (lf 738668412871671822) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326229) (lf 945830696726446088) (lf 3326229) (lf 3326229)))) (node (node (node (lf 900812294652559497) (lf 3375433) (lf 945832894944395276) (lf 900812294652559497)) (node (lf 101716168319113) (lf 8043492068447412797464) (lf 9076897047244492931098) (lf 101716168319113)) (node (lf 128107668906183) (lf 7896134305132256542774) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 1157559254988521498) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927837191354318991) (lf 3342711) (lf 882783599672721422) (lf 927837191354318991)) (node (lf 11879702673) (lf 7379454319987958022172) (lf 1044926380397887526) (lf 11879702673)) (node (lf 7583965201) (lf 9298276018015710412876) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 141301337915474) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50029859676187) (lf 954857684640038947) (lf 1107976775717404692) (lf 50029859676187)) (node (lf 12416524441) (lf 8043591150937750011934) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415255) (lf 945844441561317384) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061708849987774) (lf 7305586267904576503816) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 270367) (lf 5829873768000938803216) (lf 7748524306153106620438) (lf 270367)) (node (lf 96718788214909369626001440) (lf 9371765739143089799212) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 1098956383061966862) (lf 16980353243) (lf 16980353243)) (node (lf 3375389) (lf 9002650696090946486284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 24740957921293) (lf 3195219) (lf 1098956382188765198) (lf 24740957921293)) (node (lf 1532079) (lf 7822230218754297856024) (lf 882795694300626980) (lf 1532079)) (node (lf 181425459003402) (lf 8043699252721969889338) (lf 181425459003402) (lf 181425459003402)) (node (lf 69826572574799) (lf 90168611422244) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6493974569610265067656) (lf 3473789) (lf 945833995261329422) (lf 6493974569610265067656)) (node (lf 11363464596172608667668) (lf 9371765730346996776988) (lf 945863681135755332) (lf 11363464596172608667668)) (node (lf 185823505596499) (lf 9372081009808703979598) (lf 185823505596499) (lf 185823505596499)) (node (lf 113643749955257345633878072) (lf 10805526636) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 837756402579759242) (lf 1144013269854748707) (lf 1044950569250865172) (lf 837756402579759242)) (node (lf 4094124085) (lf 8855364983772758523934) (lf 4094124085) (lf 4094124085)) (node (lf 9076798001593970114710) (lf 1157507577001721868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 7305649318299359805448) (lf 3260675) (lf 3260675))) (node (node (lf 99517413531813) (lf 8043492064049366286352) (lf 7305649328194964455450) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 9150566939844758159404) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 115459526115348) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 5682272791614206427148) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 11074084997) (lf 3391797) (lf 7748371178268217606156) (lf 11074084997)) (node (lf 12215238823) (lf 8043618164838932889616) (lf 882790196742488090) (lf 12215238823)) (node (lf 179225630408775) (lf 9371909855430677545006) (lf 179225630408775) (lf 179225630408775)) (node (lf 663585) (lf 1044923634303172630) (lf 663585) (lf 663585))) (node (node (lf 112710479093893) (lf 3309923) (lf 8559982882616152113166) (lf 112710479093893)) (node (lf 846773498580074636) (lf 7822347312344609701912) (lf 1107975676206350372) (lf 846773498580074636)) (node (lf 5436465223) (lf 9298239979323086733370) (lf 5436465223) (lf 5436465223)) (node (lf 68727597867093) (lf 141298385141798) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047979033116695) (lf 711652306357305368) (lf 1044917583901540372) (lf 1252047979033116695)) (node (lf 12819292327) (lf 9371864809538799108124) (lf 1098987168917782598) (lf 12819292327)) (node (lf 134704738771155) (lf 9372081016405773746266) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727732084845) (lf 9002641686692668473352) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990895282853224602) (lf 963883575726948387) (lf 7231817313704694988822) (lf 990895282853224602)) (node (lf 4228341815) (lf 7379535391378320605224) (lf 4228341815) (lf 4228341815)) (node (lf 8255152219) (lf 1157559254048997388) (lf 8255152219) (lf 8255152219)) (node (lf 3293455) (lf 9002893888271801679880) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110510650499205) (lf 3178821) (lf 7305793435686459179020) (lf 110510650499205)) (node (lf 89464347826477860678565896) (lf 9372080975723843518480) (lf 945840592331096090) (lf 89464347826477860678565896)) (node (lf 57729259986953) (lf 9371900851529957670964) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 882794047985975322) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3441009) (lf 7231871352502177021966) (lf 43433863667727)) (node (lf 3288719405) (lf 6862900449926877265948) (lf 891803992932794406) (lf 3288719405)) (node (lf 999913480378695822) (lf 9372081006510169096264) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135043461982617780) (lf 945864784204152902) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 84628054252200188107210772) (lf 918821190502735902) (lf 945846087204503572) (lf 84628054252200188107210772)) (node (lf 3825639449) (lf 9372080982320913285148) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 725157614459142152) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827243728959) (lf 693629111150739464) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 86441664369572614550798350) (lf 1135039055815114787) (lf 9076536757075279380502) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 9150548923247225389096) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 1157516373229092878) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 74774978871304) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106507) (lf 3539273) (lf 1107962482066817036) (lf 106507)) (node (lf 8560118009301034123428) (lf 7527028270378879615000) (lf 7305658340891777351716) (lf 8560118009301034123428)) (node (lf 119310502109321) (lf 8043744286519220420662) (lf 119310502109321) (lf 119310502109321)) (node (lf 136355549880488) (lf 141297579933722) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 26939175854093) (lf 3449251) (lf 7748524301755060109326) (lf 26939175854093)) (node (lf 16174686381) (lf 8043555121041219354652) (lf 1098969576329019430) (lf 16174686381)) (node (lf 14027448465) (lf 8855401038958056620110) (lf 14027448465) (lf 14027448465)) (node (lf 1144050661371592886) (lf 1157560358258262098) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 50031738740763) (lf 1144008871808172067) (lf 1044942872669356052) (lf 50031738740763)) (node (lf 67624059232283) (lf 8043618172535514284062) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164807) (lf 88519813742600) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056889) (lf 6125012661583527231496) (lf 1056889) (lf 1056889))) (node (node (lf 1319071) (lf 6862891436130552741904) (lf 9076843001849941131286) (lf 1319071)) (node (lf 1564833) (lf 7600977387255553949740) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 141296774627342) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 693631310173995020) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9887652997286160605194) (lf 3342675) (lf 6051207674188580175886) (lf 9887652997286160605194)) (node (lf 1417261) (lf 9371765728147973521432) (lf 7748524313849688014884) (lf 1417261)) (node (lf 6241755205) (lf 7896134307331279798330) (lf 6241755205) (lf 6241755205)) (node (lf 1648386740367253582) (lf 1157560355171254308) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 29139004497941) (lf 3383707) (lf 9076842997451894620174) (lf 29139004497941)) (node (lf 16443187381) (lf 8855274910680699322396) (lf 945863682075279428) (lf 16443187381)) (node (lf 14363033811) (lf 9372026969911710318676) (lf 14363033811) (lf 14363033811)) (node (lf 136905775456441) (lf 10805526638) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981886983952621706) (lf 1144014369366392867) (lf 1108000964973576212) (lf 981886983952621706)) (node (lf 4094074925) (lf 8043744273325080887326) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 1157515273583230988) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 738665113061720072) (lf 3350935) (lf 3350935))) (node (node (lf 810742502202318980) (lf 8043537100045640073232) (lf 738675008666370074) (lf 810742502202318980)) (node (lf 178125984563269) (lf 9298239971626505338924) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587355) (lf 10805428244) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 9002686724887965515788) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 13221798021) (lf 3424567) (lf 9002749775282748817420) (lf 13221798021)) (node (lf 22542605918217) (lf 9150485859658302554128) (lf 7748524308352129875994) (lf 22542605918217)) (node (lf 117661570236615) (lf 9372062977818008420398) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 88520753266710) (lf 1827025) (lf 1827025))) (node (node (lf 7526974222789667537028) (lf 3309929) (lf 9076491716680959082510) (lf 7526974222789667537028)) (node (lf 11142112670088899641358) (lf 9298113859841822457880) (lf 90168141660196) (lf 11142112670088899641358)) (node (lf 5302181903) (lf 9150503904843137646664) (lf 5302181903) (lf 5302181903)) (node (lf 1675407239156768852) (lf 891820489163980868) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118209782210711) (lf 900805692213190684) (lf 747682203089190932) (lf 118209782210711)) (node (lf 16577388711) (lf 9150539909450900865052) (lf 1044950570459005010) (lf 16577388711)) (node (lf 134704738771141) (lf 9372081032898448162936) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329366077) (lf 5534662808028219293704) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 17044242358287) (lf 1144027563506122787) (lf 693636813235109910) (lf 17044242358287)) (node (lf 4228309039) (lf 7527172394363048755240) (lf 4228309039) (lf 4228309039)) (node (lf 6107586587) (lf 141296640409612) (lf 6107586587) (lf 6107586587)) (node (lf 3457297) (lf 891787500258377736) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92919001391241) (lf 3293509) (lf 9002893890470824935436) (lf 92919001391241)) (node (lf 128104447402149) (lf 7379400274593406222360) (lf 9076843004048964386842) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 9372080995515052818484) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 945844442769276954) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938927759) (lf 3539313) (lf 747675610717143054) (lf 96217938927759)) (node (lf 3288703017) (lf 7822131141761518780444) (lf 891803993872318502) (lf 3288703017)) (node (lf 5436465225) (lf 8043735291414593568844) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 141300532609094) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 828750302635278472) (lf 1080950779503992862) (lf 90168141053972) (lf 828750302635278472)) (node (lf 8120639513) (lf 8043537107742221467678) (lf 8120639513) (lf 8120639513)) (node (lf 52232641372183) (lf 725162012505718792) (lf 52232641372183) (lf 52232641372183)) (node (lf 115457138711704186634747966) (lf 945830694041583624) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 105014032031887) (lf 1144052852273938467) (lf 7748380190965030502422) (lf 105014032031887)) (node (lf 516157) (lf 9372026945722454507560) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 1157533965415399438) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 5682236762817187397644) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597722763) (lf 3260747) (lf 738668406630416398) (lf 9597722763)) (node (lf 8560118009301034107016) (lf 9297915701458217795608) (lf 747687705479266340) (lf 8560118009301034107016)) (node (lf 8560262142083443769480) (lf 9150666024534118629430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 882795697723179044) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 9002902898769591320590) (lf 82209907429036952849072140)) (node (lf 12550856885) (lf 7527055294175667142684) (lf 91267653287974) (lf 12550856885)) (node (lf 16174948553) (lf 8855419053356566134862) (lf 16174948553) (lf 16174948553)) (node (lf 66528440393833) (lf 141302814326888) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10404369013426501148682) (lf 981880382318559267) (lf 1107993268392067092) (lf 10404369013426501148682)) (node (lf 1548475) (lf 8043681222930297585694) (lf 1548475) (lf 1548475)) (node (lf 122609976533143) (lf 1157560353292206088) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105593) (lf 8559982879317617229832) (lf 2105593) (lf 2105593))) (node (node (lf 303139) (lf 8043483056850111528976) (lf 82471560249366) (lf 303139)) (node (lf 1548449) (lf 9371864818334892130348) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 90170758299668) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 891789696731086860) (lf 3490079) (lf 3490079)))) (node (node (node (lf 95117487743115) (lf 3318163) (lf 7748308128972945932302) (lf 95117487743115)) (node (lf 59927477723149) (lf 7527172385566955733016) (lf 9002902910864219226148) (lf 59927477723149)) (node (lf 7315496973) (lf 9371873833230728282170) (lf 7315496973) (lf 7315496973)) (node (lf 1974385) (lf 141298251022372) (lf 1974385) (lf 1974385))) (node (node (lf 1243022086335823893) (lf 3539327) (lf 1107963581578444814) (lf 1243022086335823893)) (node (lf 134702859460773) (lf 7527172387765978988572) (lf 1107993268392411204) (lf 134702859460773)) (node (lf 51132995625029) (lf 9298140915524447191126) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302812229816) (lf 135250735743094) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129237069845) (lf 1135009369000722467) (lf 1099005860212703252) (lf 51129237069845)) (node (lf 8389107757) (lf 9371927861033094037534) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 882794047046451212) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 7305658325498614562824) (lf 3514795) (lf 3514795))) (node (node (lf 98967590576260) (lf 7600833256674315042832) (lf 7231871359099246788634) (lf 98967590576260)) (node (lf 112713432342661) (lf 7896026214343152943150) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 141303753916436) (lf 14967038111) (lf 14967038111)) (node (lf 3457321) (lf 7231817308207136849932) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 40133852274697) (lf 3350935) (lf 7305658327697637818380) (lf 40133852274697)) (node (lf 31338833174537) (lf 8855355968876922372112) (lf 9002902905366661087258) (lf 31338833174537)) (node (lf 14362984647) (lf 7822320306140008218676) (lf 14362984647) (lf 14362984647)) (node (lf 1810641) (lf 1157560354231730198) (lf 1810641) (lf 1810641))) (node (node (lf 7527046286980976582788) (lf 3244397) (lf 7305649321597894688782) (lf 7527046286980976582788)) (node (lf 11879702695) (lf 9298239960631389061144) (lf 7748515307749944885286) (lf 11879702695)) (node (lf 61028197523471) (lf 9371873840927309676616) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028053) (lf 1157552660737228868) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963870386419859607) (lf 981870486713819164) (lf 1044919782924828692) (lf 963870386419859607)) (node (lf 135801968320663) (lf 8855401011470265925660) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854716114) (lf 141300398063649) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140754468896988) (lf 7231763262812585050120) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 52228882915343) (lf 1117010363385823267) (lf 693636814174634006) (lf 52228882915343)) (node (lf 8523341871) (lf 9371846801737359360040) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439131) (lf 725164211931660302) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195157) (lf 945830695786921992) (lf 3195157) (lf 3195157)))) (node (node (node (lf 756688309946753156) (lf 3227975) (lf 891789699281633292) (lf 756688309946753156)) (node (lf 128105521160359) (lf 6420178589958019465240) (lf 84670583504922) (lf 128105521160359)) (node (lf 128106595147973) (lf 9371846809433940754486) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361844068098088) (lf 141297579819034) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 113811198828687) (lf 3211639) (lf 747675611656667150) (lf 113811198828687)) (node (lf 7583703081) (lf 9150296715071022415900) (lf 9002956955159259398182) (lf 7583703081)) (node (lf 7583965261) (lf 9371927886321861476428) (lf 7583965261) (lf 7583965261)) (node (lf 1684412239320891446) (lf 1107994370789785670) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 972878685320454280) (lf 981877083783626787) (lf 1044926379994693652) (lf 972878685320454280)) (node (lf 16711622839) (lf 9371720695450234617886) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 882794046778015752) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754603131102) (lf 1098953083653881864) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 8191210140627843104918) (lf 7379382255796850196496) (lf 7748515298953851863062) (lf 8191210140627843104918)) (node (lf 499769) (lf 7527055302971760164908) (lf 499769) (lf 499769)) (node (lf 6241755165) (lf 88520216379406) (lf 6241755165) (lf 6241755165)) (node (lf 3244315) (lf 7305550241306580729868) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1171595) (lf 3457357) (lf 945833992576466958) (lf 1171595)) (node (lf 12550774923) (lf 7379481339386699038744) (lf 7305793448880598712356) (lf 12550774923)) (node (lf 6107553803) (lf 9372062982216054931510) (lf 6107553803) (lf 6107553803)) (node (lf 1639378441600868428) (lf 945846090358997028) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 114908697059469) (lf 3309947) (lf 945833994321805326) (lf 114908697059469)) (node (lf 1523892) (lf 9150395794262824747036) (lf 7748524331441874059332) (lf 1523892)) (node (lf 50033618231379) (lf 9150666037728258162766) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943320) (lf 141302814425192) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 120409073885339) (lf 1144009971319816227) (lf 108858899480596) (lf 120409073885339)) (node (lf 12819325083) (lf 8855355976573503766558) (lf 12819325083) (lf 12819325083)) (node (lf 8191327264458147414166) (lf 1157503178955145228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 9076491713382424199176) (lf 3195139) (lf 3195139))) (node (node (lf 10773132750418941878306) (lf 6641539514444890226704) (lf 1098960780638715926) (lf 10773132750418941878306)) (node (lf 2105529) (lf 9371900847131911159852) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 107762944606228) (lf 6376087583) (lf 6376087583)) (node (lf 3227941) (lf 76973196083212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112711552835723) (lf 3473761) (lf 9002686725987477143566) (lf 112711552835723)) (node (lf 90673421238059478307602444) (lf 9298059816646293913624) (lf 945846088949710884) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 8855401027962940342330) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279995991998988336) (lf 1157533967026012198) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 783705503086960656) (lf 78073513754638) (lf 1237015)) (node (lf 65424633159703) (lf 9150485866255372320796) (lf 8560235114981610897478) (lf 65424633159703)) (node (lf 48933972254741) (lf 9372026971011221946454) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827377979451) (lf 5534653800828964536328) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736280084) (lf 1080973869248479267) (lf 135247849947156) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 7527046293573482151976) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 1157540562351046668) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 9002758780282980319240) (lf 3211529) (lf 3211529))) (node (node (lf 1324083581899038754) (lf 7527055287578597376016) (lf 747682207786909722) (lf 1324083581899038754)) (node (lf 954875284611965060) (lf 9298077843139431333934) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778333) (lf 738678859641421846) (lf 778333) (lf 778333)) (node (lf 3391789) (lf 693631315676971020) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1138821) (lf 3440943) (lf 6125057699778824273932) (lf 1138821)) (node (lf 100067236446375) (lf 7379517363785671557136) (lf 7748515301152875118618) (lf 100067236446375)) (node (lf 47834058006599) (lf 9371873826633658515502) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 1157533965952270358) (lf 729169) (lf 729169))) (node (node (lf 112710479126669) (lf 3195235) (lf 7231817309306648477710) (lf 112710479126669)) (node (lf 12684992653) (lf 9150503878454858579992) (lf 1044925280886259748) (lf 12684992653)) (node (lf 120960037978252) (lf 9298140900131284402234) (lf 120960037978252) (lf 120960037978252)) (node (lf 140753663295664) (lf 91270270517286) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1252030385236410391) (lf 1134986279256350736) (lf 738672804676943892) (lf 1252030385236410391)) (node (lf 16577405111) (lf 8043699236229295472668) (lf 1044943972583931974) (lf 16577405111)) (node (lf 102762974726248130400632852) (lf 9372026973210245202010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1702428837122097210) (lf 7748263089678137262088) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 121508719730843) (lf 1117004865827602467) (lf 134148606820372) (lf 121508719730843)) (node (lf 12684992669) (lf 8855256902879259574312) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 88520082178060) (lf 14564270233) (lf 14564270233)) (node (lf 3326221) (lf 8560172030501967134728) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188989886728962057) (lf 3506497) (lf 9002758782482003574796) (lf 1188989886728962057)) (node (lf 89462576903014139050622984) (lf 9298239956233342550032) (lf 945840591525789722) (lf 89462576903014139050622984)) (node (lf 40136939708425) (lf 8855392017465150701620) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 738675009941438490) (lf 1777825) (lf 1777825))) (node (node (lf 43432789811215) (lf 3309935) (lf 9002749776382260445198) (lf 43432789811215)) (node (lf 12819226767) (lf 6420178592157042720796) (lf 9076680881059448520742) (lf 12819226767)) (node (lf 999913480378695822) (lf 9298239987019668127816) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 138555110105268) (lf 1157560357318737988) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 31337759301641) (lf 783713199668355102) (lf 747687700647411732) (lf 31337759301641)) (node (lf 3825655833) (lf 9298239962830412316700) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254295) (lf 10805583994) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089087) (lf 9002650693891923230728) (lf 2089087) (lf 2089087))) (node (node (lf 86440483642843358226989070) (lf 1135026961187029027) (lf 738672809508896790) (lf 86440483642843358226989070)) (node (lf 17114325179) (lf 9371873823335123632168) (lf 17114325179) (lf 17114325179)) (node (lf 122060556427418) (lf 1157515273717448718) (lf 122060556427418) (lf 122060556427418)) (node (lf 3211543) (lf 74774173548552) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3424585) (lf 9076743917160580661260) (lf 1138699)) (node (lf 128105521160357) (lf 9371657641756916432920) (lf 1098962979661971482) (lf 128105521160357)) (node (lf 128106595147913) (lf 9150512902146787754038) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 1107974029354909722) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354310794) (lf 3375481) (lf 9002893891570336563214) (lf 927837191354310794)) (node (lf 16174686383) (lf 8043537106642709839900) (lf 9076843010646034153510) (lf 16174686383)) (node (lf 14027448525) (lf 9372062994310682837068) (lf 14027448525) (lf 14027448525)) (node (lf 140204310192311) (lf 141301337931858) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50029725442059) (lf 981879282806915107) (lf 91267652698132) (lf 50029725442059)) (node (lf 16711622825) (lf 8043600158137004769310) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631495) (lf 1044923633363648520) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105473) (lf 7748308125674411048968) (lf 2105473) (lf 2105473))) (node (node (lf 270365) (lf 6198808649475800924176) (lf 945838392368316438) (lf 270365)) (node (lf 1564861) (lf 8043618180232095678508) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 1157559254183215118) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 9076437672385918910476) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42333143965709) (lf 3227987) (lf 1107963581577723918) (lf 42333143965709)) (node (lf 1433739) (lf 9150395792063801491480) (lf 9002893903664964468772) (lf 1433739)) (node (lf 181425459019786) (lf 8855355991966666555450) (lf 181425459019786) (lf 181425459019786)) (node (lf 69826572574767) (lf 141298250924068) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252850316) (lf 3506557) (lf 1044913186124136462) (lf 7674638256168252850316)) (node (lf 11363716799950966136868) (lf 7379535384781250838556) (lf 945863681269973060) (lf 11363716799950966136868)) (node (lf 120410953392339) (lf 8855419056655101018196) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554793) (lf 17247977580) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 981871590655615114) (lf 981884780365135907) (lf 115455969345556) (lf 981871590655615114)) (node (lf 4094124077) (lf 9371873817837565493278) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 725164211797442572) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 7748371176069194350600) (lf 3293443) (lf 3293443))) (node (node (lf 95119098552453) (lf 9371657637358869921808) (lf 7748371185964799000602) (lf 95119098552453)) (node (lf 1613893) (lf 9298140892434703007788) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 141301337702420) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 6051207673089068548108) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 13221568645) (lf 3424565) (lf 8560027917512914272268) (lf 13221568645)) (node (lf 1384489) (lf 7822320286348798918672) (lf 9002893898167406329882) (lf 1384489)) (node (lf 179226167279687) (lf 8855419035764380090414) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 1157552657650221078) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112711552835717) (lf 3342691) (lf 693632415188598798) (lf 112711552835717)) (node (lf 1433647) (lf 9298086838244058185752) (lf 90168141643812) (lf 1433647)) (node (lf 7449747535) (lf 9372026955618059157562) (lf 7449747535) (lf 7449747535)) (node (lf 68727597867061) (lf 1157559255793827878) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100615985504407) (lf 981868287690563608) (lf 82470754238484) (lf 100615985504407)) (node (lf 12819292311) (lf 7822347314543632957468) (lf 1044950569519480914) (lf 12819292311)) (node (lf 121510330785989) (lf 9298276037806919712880) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727732019293) (lf 9076428662987640897544) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8117414157133615939724) (lf 981897974504865827) (lf 7305604289999667413014) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 8043618178033072422952) (lf 4228341807) (lf 4228341807)) (node (lf 6376087635) (lf 1107974028415385612) (lf 6376087635) (lf 6376087635)) (node (lf 3375377) (lf 9076680864566774104072) (lf 3375377) (lf 3375377)))) (node (node (node (lf 92919001325701) (lf 3195205) (lf 7748515293456293724172) (lf 92919001325701)) (node (lf 97318121824421) (lf 5829873772398985314328) (lf 1044919783193903130) (lf 97318121824421)) (node (lf 57730333745221) (lf 8043744285419708792884) (lf 57730333745221) (lf 57730333745221)) (node (lf 2900002) (lf 1157532866709061658) (lf 2900002) (lf 2900002))) (node (node (lf 9961593097067841052682) (lf 3457393) (lf 7305658328797149446158) (lf 9961593097067841052682)) (node (lf 3288719401) (lf 7379409283991684235292) (lf 891803993067012134) (lf 3288719401)) (node (lf 122059683840142) (lf 8043708269816829296716) (lf 122059683840142) (lf 122059683840142)) (node (lf 2023543) (lf 1157540566243360838) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210760) (lf 927828389891694622) (lf 90167335747604) (lf 84628054252200188107210760)) (node (lf 8120639541) (lf 6715371534432717832222) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 1157503178686709768) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243663455) (lf 738665108095533064) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 86441664369572614550765582) (lf 1144046255204073507) (lf 738672810448420886) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 8855419032465845207080) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 882794047180668942) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 1107960283312078856) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1812062219) (lf 3162443) (lf 9076897039547911536652) (lf 1812062219)) (node (lf 8560081976655523119240) (lf 7895963151853741735960) (lf 7748380198661611896868) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 9371909859828724056118) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033337000) (lf 747687700647411745) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 44531361898509) (lf 3473785) (lf 8560181040999756775438) (lf 44531361898509)) (node (lf 11879653521) (lf 9297933718055750565916) (lf 1107976775717978150) (lf 11879653521)) (node (lf 14027432137) (lf 9150548944137946316878) (lf 14027432137) (lf 14027432137)) (node (lf 136356019486902) (lf 115459526443090) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10404224882845128286218) (lf 918829986595848227) (lf 107759387836436) (lf 10404224882845128286218)) (node (lf 67624193450011) (lf 9150422816960100646942) (lf 67624193450011) (lf 67624193450011)) (node (lf 118211661586583) (lf 141296371875848) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056881) (lf 7231817306008113594376) (lf 1056881) (lf 1056881))) (node (node (lf 1319069) (lf 7379400270195359711248) (lf 1044917585110171670) (lf 1319069)) (node (lf 2105535) (lf 8043699245025388494892) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 88520752545812) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 738667307118788620) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9887797112474236461066) (lf 3391829) (lf 6124994650483552600078) (lf 9887797112474236461066)) (node (lf 59926672416805) (lf 7379535382582227583000) (lf 8560181053094384680996) (lf 59926672416805)) (node (lf 7315497029) (lf 8043708259921224646714) (lf 7315497029) (lf 7315497029)) (node (lf 1648386740367253550) (lf 90168141053985) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 46731190542357) (lf 3408255) (lf 1044913187063660558) (lf 46731190542357)) (node (lf 12685058213) (lf 9150422815860589019164) (lf 9076843027138708570180) (lf 12685058213)) (node (lf 14631469267) (lf 9372081013107238862932) (lf 14631469267) (lf 14631469267)) (node (lf 136905641238713) (lf 17247977582) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 918836583665713187) (lf 115456908869652) (lf 1286173)) (node (lf 4094074909) (lf 8855419026968287068190) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 747674506507853836) (lf 5973385241) (lf 5973385241)) (node (lf 3416479) (lf 9002749773083725561864) (lf 3416479) (lf 3416479))) (node (node (lf 98967590600869) (lf 8855193839290336739344) (lf 9002749782979330211866) (lf 98967590600869)) (node (lf 178126521434181) (lf 9372026947921477763116) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070879) (lf 17247879188) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 675616918106980364) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 882795696314450053) (lf 3473719) (lf 9076536751577721241612) (lf 882795696314450053)) (node (lf 57727112241189) (lf 9298059812248247402512) (lf 8560181047596826542106) (lf 57727112241189)) (node (lf 117661570236615) (lf 9372080992216517935150) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105567) (lf 141297311399958) (lf 2105567) (lf 2105567))) (node (node (lf 7527046280383705464964) (lf 3342697) (lf 693632416128122894) (lf 7527046280383705464964)) (node (lf 11142328850567662002214) (lf 8043744270026546003992) (lf 9076897052742051069988) (lf 11142328850567662002214)) (node (lf 7449862223) (lf 9298077857433082495048) (lf 7449862223) (lf 7449862223)) (node (lf 1675407239156768820) (lf 1157533969039278148) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 100066162573463) (lf 918820090991108124) (lf 882790193923571732) (lf 100066162573463)) (node (lf 16577388695) (lf 9298113862040845713436) (lf 1108000964973789266) (lf 16577388695)) (node (lf 134705007206597) (lf 141296371245064) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658288700) (lf 5682236760618164142088) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696870935) (lf 1135023662652096547) (lf 693636813369327638) (lf 34636696870935)) (node (lf 4228309023) (lf 7822320299542938452008) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694811) (lf 88520215658510) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490065) (lf 9002902895471056437256) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110511187435657) (lf 3342661) (lf 9076680866765797359628) (lf 110511187435657)) (node (lf 97318121824393) (lf 8043483061248158040088) (lf 1044919784133427226) (lf 97318121824393)) (node (lf 99135754527527676485861384) (lf 8043618185729653817398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 1157540563290570778) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198713999) (lf 3178869) (lf 747675610851360782) (lf 113811198713999)) (node (lf 3288702993) (lf 7895918118056491204636) (lf 8560235097389424853030) (lf 3288702993)) (node (lf 7583965263) (lf 9298122895628379537484) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 108862456578118) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972865490711134344) (lf 1134993975837745182) (lf 882796790993436692) (lf 972865490711134344)) (node (lf 12416639157) (lf 6862963501421172195358) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907479) (lf 725164211529007112) (lf 65427317907479) (lf 65427317907479)) (node (lf 115457138711704186634616894) (lf 1044909887320129544) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218076303) (lf 5756068777307456864272) (lf 747680008763654166) (lf 122606218076303)) (node (lf 516153) (lf 9298275998224501112872) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 945844441963970574) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 6051171644292049518604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10403029131) (lf 3293515) (lf 747675606019375118) (lf 10403029131)) (node (lf 12550791341) (lf 7379472332187444281368) (lf 9002758795676143108132) (lf 12550791341)) (node (lf 8560262142083443753096) (lf 9298239977124063477814) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930605) (lf 891802896977936420) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 9076689875064563744782) (lf 82209907429036952849072136)) (node (lf 12483739828) (lf 7600842270470639566876) (lf 9076897053841562697766) (lf 12483739828)) (node (lf 14027399313) (lf 9150566958536455831630) (lf 14027399313) (lf 14027399313)) (node (lf 66528440393817) (lf 1157559260223012968) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 102815008792731) (lf 1080959575597105187) (lf 107760327360532) (lf 102815008792731)) (node (lf 12685107355) (lf 9371846796239801221150) (lf 12685107355) (lf 12685107355)) (node (lf 135804653068439) (lf 88519813840904) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105585) (lf 693629116653715464) (lf 2105585) (lf 2105585))) (node (node (lf 319523) (lf 9371648630159615164432) (lf 1098960780236013590) (lf 319523)) (node (lf 2105533) (lf 8855364991469339918380) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 141298250317844) (lf 6376087639) (lf 6376087639)) (node (lf 3522847) (lf 945832893064839180) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112709673787531) (lf 3375457) (lf 8559964868217642598414) (lf 112709673787531)) (node (lf 11068316686594672459788) (lf 7822320290746845429784) (lf 9076689887159191650340) (lf 11068316686594672459788)) (node (lf 59928551661581) (lf 8043735281518988918842) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 882796797234806822) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039678521868309) (lf 684626310546522128) (lf 78073513738254) (lf 1243039678521868309)) (node (lf 1098981675520925860) (lf 7822320292945868685340) (lf 107760327704644) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 9371927891819419615318) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302006923448) (lf 141303753949302) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129237020685) (lf 1144016568389681187) (lf 1108013059601661972) (lf 51129237020685)) (node (lf 8389107741) (lf 9298239963929923944478) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 1157532865769537548) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 7748380183268449107976) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 8043555114444149587984) (lf 7305658335394219212826) (lf 1368103)) (node (lf 117111478853765) (lf 9150404811357684154414) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587343) (lf 10805526548) (lf 17114587343) (lf 17114587343)) (node (lf 3506473) (lf 7305604284502109274124) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 40134926016521) (lf 3375425) (lf 7748380185467472363532) (lf 40134926016521)) (node (lf 57728185999399) (lf 9150503874056812068880) (lf 9076689881661633511450) (lf 57728185999399)) (node (lf 1646665) (lf 7822338320538517733428) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 88520753365014) (lf 2105565) (lf 2105565))) (node (node (lf 1171471) (lf 3309933) (lf 7748371179367729233934) (lf 1171471)) (node (lf 11879702671) (lf 9372026936926361485336) (lf 8560172046994641551398) (lf 11879702671)) (node (lf 100949364644900102929432590) (lf 8855401035659521736776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028021) (lf 141300398391364) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959279767) (lf 1116978477548199964) (lf 84669643309076) (lf 117659959279767)) (node (lf 9076653869361651826838) (lf 8855419025868775440412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269854716100) (lf 141302814277665) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140754468896956) (lf 7305550239107557474312) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 52231030431771) (lf 1135024762163740707) (lf 6125057705276382412822) (lf 52231030431771)) (node (lf 8523341855) (lf 8855355982071061905448) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066907) (lf 1157509776159227918) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 945830695921139720) (lf 3227925) (lf 3227925)))) (node (node (node (lf 900803498022609028) (lf 3260743) (lf 9002902897670079692812) (lf 900803498022609028)) (node (lf 128104447402121) (lf 6862900447727854010392) (lf 1098962979259269146) (lf 128104447402121)) (node (lf 110514274869385) (lf 9150503894947532996662) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621357445551554600) (lf 88521021702170) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 783713206245908618) (lf 3252619) (lf 7305793436785970806798) (lf 783713206245908618)) (node (lf 7583703057) (lf 9297870667660967264284) (lf 9076743931454231822374) (lf 7583703057)) (node (lf 5436448785) (lf 9150666036628746534988) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537855774774) (lf 1157560357452955718) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1269787) (lf 1134999473395925027) (lf 91266713174036) (lf 1269787)) (node (lf 12416622761) (lf 8043564129339985739806) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 1157532865501102088) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754603131070) (lf 1107960283042840584) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 8191210140627843104910) (lf 7822104113566684741648) (lf 882787997719232534) (lf 8191210140627843104910)) (node (lf 499761) (lf 7527082324569524437036) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 141296774512654) (lf 8389369885) (lf 8389369885)) (node (lf 3277083) (lf 8559928838321111941132) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1269899) (lf 3490125) (lf 1044913185855012878) (lf 1269899)) (node (lf 1532077) (lf 7600842268271616311320) (lf 7748515306650433257508) (lf 1532077)) (node (lf 181425459019852) (lf 9372080996614564446262) (lf 181425459019852) (lf 181425459019852)) (node (lf 1639378441600868396) (lf 1044925284308811812) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 97316511015049) (lf 3375485) (lf 945833994456023054) (lf 97316511015049)) (node (lf 1523894) (lf 9297969746852769595420) (lf 891820485607211076) (lf 1523894)) (node (lf 1522266157846528083) (lf 9298239990318203011150) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 113643749955258445950943288) (lf 17247879276) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 102815008776331) (lf 918833285130780707) (lf 108859033698324) (lf 102815008776331)) (node (lf 12819325083) (lf 9298077834343338311710) (lf 12819325083) (lf 12819325083)) (node (lf 9076798002144061571222) (lf 88520081440780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 693629117593239560) (lf 3219847) (lf 3219847))) (node (node (lf 1315075283132653602) (lf 7379409277394614468624) (lf 1107967979893473302) (lf 1315075283132653602)) (node (lf 1450145) (lf 8043744281021662281772) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 141300398063636) (lf 8523604055) (lf 8523604055)) (node (lf 3260709) (lf 1098955282677137420) (lf 3260709) (lf 3260709)))) (node (node (node (lf 86321394720901) (lf 3490145) (lf 9076473702282449567758) (lf 86321394720901)) (node (lf 11879686309) (lf 9371846792941266337816) (lf 945846089083928612) (lf 11879686309)) (node (lf 120960239378628) (lf 9298122885732774887482) (lf 120960239378628) (lf 120960239378628)) (node (lf 111225898279995991730552880) (lf 945847192018108454) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 30238650343447) (lf 918813493921341456) (lf 9076897040647423164430) (lf 30238650343447)) (node (lf 11437260579666835849238) (lf 9371846795140289593372) (lf 945864780647383110) (lf 11437260579666835849238)) (node (lf 64327672045637) (lf 9298276023513268551766) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727731871803) (lf 5682227753418909384712) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85837127663781805736280076) (lf 1135017065582231587) (lf 8188166164) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 8855211866882985787432) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 1044923633632083980) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 9076545756577952743432) (lf 3293449) (lf 3293449))) (node (node (lf 1324087979945549858) (lf 7600842263873569800208) (lf 747682207921127450) (lf 1324087979945549858)) (node (lf 112163609419908) (lf 9371864819434403758126) (lf 112163609419908) (lf 112163609419908)) (node (lf 778329) (lf 1157515274254319638) (lf 778329) (lf 778329)) (node (lf 3457325) (lf 693631315811188748) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1130628) (lf 3457327) (lf 7231862344203410636812) (lf 1130628)) (node (lf 11678318759) (lf 9371765723749927010320) (lf 8560172040397571784730) (lf 11678318759)) (node (lf 1468220762757857351) (lf 8043744282121173909550) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056857) (lf 945844442500841494) (lf 1056857) (lf 1056857))) (node (node (lf 112711552868493) (lf 3228003) (lf 7305604285601620901902) (lf 112711552868493)) (node (lf 97318390243469) (lf 9298077831044803428376) (lf 1044925281691566116) (lf 97318390243469)) (node (lf 990906280989720716) (lf 9371927876426256826426) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1153054011328954544) (lf 141298385125414) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1252047977422454807) (lf 1143993478645309456) (lf 747680004065902612) (lf 1252047977422454807)) (node (lf 101717107859607) (lf 8855355975473992138780) (lf 1098987168515063878) (lf 101717107859607)) (node (lf 102762974726248130400518164) (lf 9298276025712291807322) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1702429936633724986) (lf 8559919828922833928200) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 846764701413228684) (lf 1135019264605519907) (lf 135248118464532) (lf 846764701413228684)) (node (lf 16980091053) (lf 9150404808059149271080) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 141296640311308) (lf 16711884953) (lf 16711884953)) (node (lf 3211535) (lf 882780301003620360) (lf 3211535) (lf 3211535)))) (node (node (node (lf 84122371432581) (lf 3522881) (lf 9076545758776975998988) (lf 84122371432581)) (node (lf 89464347826477860678582308) (lf 9372026932528314974224) (lf 9002956948562189631514) (lf 89464347826477860678582308)) (node (lf 44535120453641) (lf 9150539922645040398388) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105553) (lf 747686059164614682) (lf 2105553) (lf 2105553))) (node (node (lf 43433863553039) (lf 3375473) (lf 9076536752677232869390) (lf 43433863553039)) (node (lf 855780697969049742) (lf 6641539521041959993372) (lf 882796794617561126) (lf 855780697969049742)) (node (lf 114363102445710) (lf 9372026963314640552008) (lf 114363102445710) (lf 114363102445710)) (node (lf 136355885252788) (lf 107762945048644) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 31337759285257) (lf 810734797835231262) (lf 882795691481792532) (lf 31337759285257)) (node (lf 8120639543) (lf 9372026939125384740892) (lf 8120639543) (lf 8120639543)) (node (lf 52232641470535) (lf 725156514947497992) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827243729007) (lf 9076437670186895654920) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 86441664234464075638292494) (lf 1144034160575987747) (lf 738672809643114518) (lf 86441664234464075638292494)) (node (lf 12819292335) (lf 8043744278822639026216) (lf 12819292335) (lf 12819292335)) (node (lf 120960977617050) (lf 747686058359308302) (lf 120960977617050) (lf 120960977617050)) (node (lf 3227927) (lf 1107960283043561480) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1006739467) (lf 3457353) (lf 945832895749701644) (lf 1006739467)) (node (lf 128104447385737) (lf 6715371531134182948888) (lf 1107970178916728858) (lf 128104447385737)) (node (lf 128107132035269) (lf 9371873831031705026614) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 1157560354500165658) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1187857) (lf 3408249) (lf 9076680867865308987406) (lf 1187857)) (node (lf 11879686313) (lf 8855193845887406506012) (lf 1044926381203193894) (lf 11879686313)) (node (lf 14027448521) (lf 9372081008709192351820) (lf 14027448521) (lf 14027448521)) (node (lf 139654621749462) (lf 1157559258746617938) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 50031738724379) (lf 1080958476085461027) (lf 891820483057057812) (lf 50031738724379)) (node (lf 16711622809) (lf 9371765731446508404766) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068499) (lf 1157552656710696968) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056895) (lf 675614719083724808) (lf 1056895) (lf 1056895))) (node (node (lf 270361) (lf 6420169578360718196752) (lf 945838392502534166) (lf 270361)) (node (lf 1564857) (lf 7527172396562072010796) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 1157560353694859278) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 639588121087950860) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42334217707533) (lf 3277139) (lf 78073513017358) (lf 42334217707533)) (node (lf 1532043) (lf 9297969744653746339864) (lf 9076680879959936892964) (lf 1532043)) (node (lf 1679437) (lf 9298077849736501100602) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 1157559255659610148) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252850312) (lf 3539325) (lf 1044913186258354190) (lf 7674638256168252850312)) (node (lf 93091568025198314593222676) (lf 7527109337371195686940) (lf 9002956971651933814852) (lf 93091568025198314593222676)) (node (lf 119861130461395) (lf 9298140914424935563348) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905775554777) (lf 141303619682414) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 981886983952629915) (lf 1116992771199516707) (lf 115456103563284) (lf 981886983952629915)) (node (lf 4094124061) (lf 8043735266125826129950) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 1157509776025010188) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 8560027915313891016712) (lf 3318163) (lf 3318163))) (node (node (lf 99517145063557) (lf 7379454313390888255504) (lf 8560027925209495666714) (lf 99517145063557)) (node (lf 46734412161093) (lf 9371927868729675431980) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 141302814277652) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 7748308127873434304524) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 11074117765) (lf 3359031) (lf 738667311950757900) (lf 11074117765)) (node (lf 26940786663461) (lf 7896107262643771342864) (lf 9076680874462378754074) (lf 26940786663461)) (node (lf 179226167328839) (lf 9371927869829187059758) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 88520753250326) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 3178857) (lf 693632415322816526) (lf 112711552966797)) (node (lf 61027123585063) (lf 9371873814539030609944) (lf 1098968476817408036) (lf 61027123585063)) (node (lf 6375989319) (lf 9372080998813587701818) (lf 6375989319) (lf 6375989319)) (node (lf 66528305913909) (lf 1157560355305472038) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118208171548823) (lf 1143997876691820568) (lf 82471559544852) (lf 118208171548823)) (node (lf 16577454263) (lf 9371873816738053865500) (lf 1044950569653698642) (lf 16577454263)) (node (lf 134705007206611) (lf 9372063014101892137072) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727732019261) (lf 630578722809937928) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 990895282853224588) (lf 1080977167783411747) (lf 7748326147769501958166) (lf 990895282853224588)) (node (lf 4228341791) (lf 8855274917277769089064) (lf 4228341791) (lf 4228341791)) (node (lf 6376087579) (lf 1157560353560641548) (lf 6376087579) (lf 6376087579)) (node (lf 3408145) (lf 882780301943144456) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110511187370117) (lf 3227973) (lf 8560172032700990390284) (lf 110511187370117)) (node (lf 101716168335525) (lf 6198808653873847435288) (lf 1044919783328120858) (lf 101716168335525)) (node (lf 57729259970569) (lf 8855419039062914973748) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 891801247240732698) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105864873598986) (lf 3482023) (lf 7748380186566983991310) (lf 9961593105864873598986)) (node (lf 3288719377) (lf 7526983236581629083676) (lf 9002902911963730853926) (lf 3288719377)) (node (lf 1712209) (lf 9298086866831360507980) (lf 1712209) (lf 1712209)) (node (lf 69827109511255) (lf 1157552660871446598) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107194376) (lf 963857187447529502) (lf 1098968476816801812) (lf 84628054252200188107194376)) (node (lf 3825541145) (lf 7379454321087469649950) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 88519813005320) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243663423) (lf 882780298318872584) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 87421577519247) (lf 1135043453861691427) (lf 7231871356900223533078) (lf 87421577519247)) (node (lf 17114325167) (lf 9150566937645734903848) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 1157532865903755278) (lf 8389369947) (lf 8389369947)) (node (lf 3408153) (lf 639588114242846732) (lf 3408153) (lf 3408153)))) (node (node (node (lf 122891) (lf 3195211) (lf 675618010907705358) (lf 122891)) (node (lf 8560118005452542083208) (lf 8043537104443686584344) (lf 8560036937906308562980) (lf 8560118005452542083208)) (node (lf 8560262142083443769540) (lf 8855419040162426601526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355079848104) (lf 747687708901818404) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 26939175854089) (lf 3506553) (lf 891790798793261070) (lf 26939175854089)) (node (lf 16174686377) (lf 9371720694350722990108) (lf 91267653271590) (lf 16174686377)) (node (lf 16174948557) (lf 9298122896727891165262) (lf 16174948557) (lf 16174948557)) (node (lf 139654554370230) (lf 141301338030162) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10404368998033204142090) (lf 927837185984806947) (lf 107759522054164) (lf 10404368998033204142090)) (node (lf 1414164371881811994) (lf 9297996769550045495326) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 135804116164759) (lf 1157559253780561928) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105599) (lf 7305604282303086018568) (lf 2105599) (lf 2105599))) (node (node (lf 1319065) (lf 7600761199080276983824) (lf 82470754942998) (lf 1319065)) (node (lf 1548473) (lf 8855355984270085161004) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 141297310679060) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 747674506507747340) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9887797121270329483274) (lf 3424597) (lf 7231799294908138962958) (lf 9887797121270329483274)) (node (lf 59927477723173) (lf 7600896311467144855576) (lf 891802893421166628) (lf 59927477723173)) (node (lf 5167947789) (lf 8855364999165921312826) (lf 5167947789) (lf 5167947789)) (node (lf 1648379043718479918) (lf 90170759004196) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 46732801155093) (lf 3473791) (lf 78072708431886) (lf 46732801155093)) (node (lf 16443220149) (lf 9297996768450533867548) (lf 1044942873877610564) (lf 16443220149)) (node (lf 14631485651) (lf 8855419057754612645974) (lf 14631485651) (lf 14631485651)) (node (lf 9445854497302812360920) (lf 1157560360539963508) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15944730714125) (lf 981886979388424227) (lf 127550597431316) (lf 15944730714125)) (node (lf 8389107765) (lf 9150566932148176764958) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 747686058225090572) (lf 8120901705) (lf 8120901705)) (node (lf 3449251) (lf 738665113867026440) (lf 3449251) (lf 3449251))) (node (node (lf 94569275629700) (lf 6420241635954756255760) (lf 9076536759274302636058) (lf 94569275629700)) (node (lf 178126521466949) (lf 9372080991117006307372) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038159) (lf 141303619682324) (lf 14967038159) (lf 14967038159)) (node (lf 3375401) (lf 6051225687487578062860) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1122313) (lf 3359035) (lf 738667312890281996) (lf 1122313)) (node (lf 26940786663433) (lf 9371846788543219826704) (lf 891797395863027738) (lf 26940786663433)) (node (lf 13826064583) (lf 9371765743541136310324) (lf 13826064583) (lf 13826064583)) (node (lf 1826977) (lf 1098966829831716886) (lf 1826977) (lf 1826977))) (node (node (lf 7527046286980976582794) (lf 3178861) (lf 6125057700878335901710) (lf 7527046286980976582794)) (node (lf 11142328850567662002190) (lf 9371927857734559154200) (lf 1107975676474867748) (lf 11142328850567662002190)) (node (lf 7449731087) (lf 9371864833728054919240) (lf 7449731087) (lf 7449731087)) (node (lf 1675405039931916340) (lf 945863684692525124) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 117658348617879) (lf 927827290380066844) (lf 891797393312530452) (lf 117658348617879)) (node (lf 105015642742935) (lf 9371900838335818137628) (lf 115456909099090) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 88519813898248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 114852675792889672121417788) (lf 6051171642093026263048) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882915351) (lf 1144030862041055267) (lf 9002704744784033169430) (lf 52228882915351)) (node (lf 8523341879) (lf 7896107275837910876200) (lf 8523341879) (lf 8523341879)) (node (lf 8255135771) (lf 141296773791758) (lf 8255135771) (lf 8255135771)) (node (lf 3522833) (lf 891787501197901832) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261177481) (lf 3162439) (lf 882782500966400012) (lf 110512261177481)) (node (lf 128104984289447) (lf 9371648634557661675544) (lf 84669778198554) (lf 128104984289447)) (node (lf 114912455614661) (lf 8855337975369133785142) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 1157552657918656538) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938911371) (lf 3277173) (lf 9002758783581515202574) (lf 96217938911371)) (node (lf 7583703085) (lf 8043492070646436053020) (lf 945847188461338662) (lf 7583703085)) (node (lf 5436465169) (lf 8855419052257054507084) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923154006) (lf 141300532625478) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 972878685320454294) (lf 1144001175226703902) (lf 891803990382395412) (lf 972878685320454294)) (node (lf 12416639145) (lf 7527046288075924013086) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 738678858701897736) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186097745982) (lf 74774038609928) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7010483411371519295630) (lf 5829855753602429288464) (lf 747680008897871894) (lf 7010483411371519295630)) (node (lf 516145) (lf 9372062974519473537064) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1044923633766301710) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 6124958620587021942796) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1155211) (lf 3342667) (lf 882783596853755918) (lf 1155211)) (node (lf 11745468555) (lf 7527046284777389129752) (lf 9076545771971115532324) (lf 11745468555)) (node (lf 5302231051) (lf 9372026953419035902006) (lf 5302231051) (lf 5302231051)) (node (lf 62129722466349) (lf 945846087204503585) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849055752) (lf 3244411) (lf 891790799732785166) (lf 82209907429036952849055752)) (node (lf 12483739828) (lf 7379508363183486566428) (lf 1098969576731738150) (lf 12483739828)) (node (lf 16174948497) (lf 9298140911126400680014) (lf 16174948497) (lf 16174948497)) (node (lf 66528440393785) (lf 1157560359734657128) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 120407194837147) (lf 1116988373152940067) (lf 945864778902454292) (lf 120407194837147)) (node (lf 12685107355) (lf 7600977379558972555294) (lf 12685107355) (lf 12685107355)) (node (lf 135804116066455) (lf 141296371974152) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 693629116787933192) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 6198817656675055681552) (lf 1107967979624972310) (lf 1351717)) (node (lf 1515697) (lf 9371873825534146887724) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 91270269943828) (lf 6376087631) (lf 6376087631)) (node (lf 3178789) (lf 1044912086343385100) (lf 3178789) (lf 3178789)))) (node (node (node (lf 95118293049483) (lf 3408225) (lf 675618016679084046) (lf 95118293049483)) (node (lf 11068532865974057410596) (lf 7896107267041817853976) (lf 891802894360690724) (lf 11068532865974057410596)) (node (lf 100344827939109294114897932) (lf 8855392020763685584954) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946257) (lf 1157532867514368038) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243039680132481045) (lf 702640709056036880) (lf 1098956382189502478) (lf 1243039680132481045)) (node (lf 1499191) (lf 7896107269240841109532) (lf 1098986069406154820) (lf 1499191)) (node (lf 46734814781461) (lf 9150666042126304673878) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854496202495295672) (lf 5239505895649074839560) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51131384569877) (lf 918844280247222307) (lf 127551536955412) (lf 51131384569877)) (node (lf 12685107381) (lf 9372026940224896368670) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 891801246301208588) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 747672312182259720) (lf 3383707) (lf 3383707))) (node (node (lf 30239724216359) (lf 9371720687753653223440) (lf 7748380193164053757978) (lf 30239724216359)) (node (lf 117111747289221) (lf 9371783754641110941742) (lf 117111747289221) (lf 117111747289221)) (node (lf 14966972575) (lf 17247977492) (lf 14966972575) (lf 14966972575)) (node (lf 3522857) (lf 7748326142271943819276) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 40134926082057) (lf 3408193) (lf 8560036924712169029644) (lf 40134926082057)) (node (lf 57727112241161) (lf 9371864802941729341456) (lf 891797396802551834) (lf 57727112241161)) (node (lf 44535120453701) (lf 8855355988668131672116) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810593) (lf 141297311498262) (lf 1810593) (lf 1810593))) (node (node (lf 17043571204107) (lf 3211631) (lf 8560027918612425900046) (lf 17043571204107)) (node (lf 97318524477583) (lf 9298275989428408090648) (lf 882796793678037030) (lf 97318524477583)) (node (lf 114912858267791) (lf 9150548940839411433544) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641074869) (lf 141300398407748) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1253401) (lf 1134992876326117404) (lf 1098962979258581012) (lf 1253401)) (node (lf 1515577) (lf 9150566931048665137180) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 17247862817) (lf 1761367) (lf 1761367)) (node (lf 1153060609204125884) (lf 7748272096877392019464) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 34636696838159) (lf 1144031961552699427) (lf 7231862349700968775702) (lf 34636696838159)) (node (lf 12819325111) (lf 9298077839840896450600) (lf 12819325111) (lf 12819325111)) (node (lf 122060556427474) (lf 738668406630522894) (lf 122060556427474) (lf 122060556427474)) (node (lf 3277077) (lf 9002956938666584981512) (lf 3277077) (lf 3277077)))) (node (node (node (lf 900812294115631236) (lf 3293511) (lf 891789700221157388) (lf 900812294115631236)) (node (lf 97318121808009) (lf 7379409281792660979736) (lf 1107970178648227866) (lf 97318121808009)) (node (lf 128107132035271) (lf 9298077847537477845046) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361843598065704) (lf 141297579835418) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 927828394321764490) (lf 3277175) (lf 7748515294555805351950) (lf 927828394321764490)) (node (lf 11879702701) (lf 9371657643955939688476) (lf 945847189400862758) (lf 11879702701)) (node (lf 7583965257) (lf 9298239989218691383372) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 141300532723782) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 17044376608779) (lf 918828887084204067) (lf 91266847391764) (lf 17044376608779)) (node (lf 12416622745) (lf 7379508364282998194206) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 891801246032773128) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061708849987774) (lf 74774978134024) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8191210140627843072142) (lf 8043465042451602014224) (lf 9076680872263355498518) (lf 8191210140627843072142)) (node (lf 466993) (lf 8855247897879028072492) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 88520216395790) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 639588120148426764) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1155085) (lf 3490127) (lf 78072573493262) (lf 1155085)) (node (lf 1417355) (lf 7379508360984463310872) (lf 8560172045895129923620) (lf 1417355)) (node (lf 1486237360290627594) (lf 8043681238323460374586) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1639371844329504812) (lf 1157552658589745188) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114908697059465) (lf 3391869) (lf 9002956941965119864846) (lf 114908697059465)) (node (lf 1482805) (lf 7379517370382741323804) (lf 9076689904751377694788) (lf 1482805)) (node (lf 185823237144659) (lf 9372026966613175435342) (lf 185823237144659) (lf 185823237144659)) (node (lf 113643749955258445950812216) (lf 141303619682412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120407194820747) (lf 981883680853491747) (lf 1098987168514752532) (lf 120407194820747)) (node (lf 1532059) (lf 9371864810638310735902) (lf 1532059) (lf 1532059)) (node (lf 9076770979996205891734) (lf 141296639574028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 6125057697579801018376) (lf 3227907) (lf 3227907))) (node (node (lf 1315079681179164706) (lf 7526983229984559317008) (lf 6125057707475405668378) (lf 1315079681179164706)) (node (lf 2105521) (lf 9371909854331165917228) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 108862456250388) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 1107962482066096140) (lf 3309861) (lf 3309861)))) (node (node (node (lf 95117487743109) (lf 3514795) (lf 675618017618608142) (lf 95117487743109)) (node (lf 11879686285) (lf 7822338305145354944536) (lf 9002956954059747770404) (lf 11879686285)) (node (lf 990906280989720716) (lf 9371909862027747311674) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 111225898279994892218925104) (lf 1157540564095877158) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47830836387863) (lf 927820693310300176) (lf 1098956382592204814) (lf 47830836387863)) (node (lf 11437512784544570728486) (lf 7600977378459460927516) (lf 945864780781600838) (lf 11437512784544570728486)) (node (lf 51132995510293) (lf 9372081014206750490710) (lf 51132995510293) (lf 51132995510293)) (node (lf 69827243499579) (lf 6051162634893771505672) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736230924) (lf 954875276826345507) (lf 134148204118036) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 7379508369780556333096) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 1157552656979132428) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 747672313121783816) (lf 3326217) (lf 3326217))) (node (node (lf 1324087980348203042) (lf 8043564121643404345360) (lf 9002758790178584969242) (lf 1324087980348203042)) (node (lf 116561655931012) (lf 7896134300734210031662) (lf 116561655931012) (lf 116561655931012)) (node (lf 778321) (lf 747686058896179222) (lf 778321) (lf 778321)) (node (lf 3506477) (lf 9002704739286475030540) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p39962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5f41e181a3027a06ec5a3543b8e9e1d5462b875118ba189c30e94450ca63104a28943b287e11f2a28c74f0ea6316c31183e107b60ccca25942ca89301ec003543b8e9e1d4c62d8c490ea23174345943b0d46353aa1dc74f0ea6316c624856b0ea2317434587450dc623343b887f311921dbc3c8875518ae51143298c410caa2f0c313861d07be0f54a21943b090e0a2c22681d71daa08ac35581e3171150ee02f8087140e0724a1d54458e9e1d4c62d875518ae1d4462e87451a923b44222844d28865114455876f1192512ca248c490d1615ac37154498e9e1d4c62d8d4928963b44222844d1d3a3acc20e84f12892159ca27c40d07da51369a58836a8970cc41998b89007229aaa24cd491da21114226874f0eaa315ca21944511561dbc464875318b61d14311861d0dc6511e344851ca88b1d3c3aa8c570e8a189c30e86150cfe12ec25a84c31882311c503848701b212aaa21c2bb057a2e2401b8a06a883188c1f083db027550fe3a7875518ae1d4462e83f11882194c6a4844d1da150f615e943b8986035aa1ccae3011e063aa1bc3750b7a1b8c38c9435918e50ce47088dea863096c16e542f8ed6281c00c942d827629aa3b5c62707c20f7c04380e883b7397c74d876b03b550ae3ef942790e620ca3f0d427182d1dae3f0876b07dd50a63a8874f18ba1d4c62d8c490d16390aa13c1e305e950960188006a84716f41ba817c98a33b6c3a7861d0c2a167c760859118a150866f986d31bcd507e62385e3168d50761f5941b8c5a20aca0cc8d31105504e1af82dc9c871d3c30e83e107b60f54721805d000e37bc0c78ae328260bd4a0a54178c3a0f841ea818e9c87390c6c5874f0c3a0f541f0818d15c605bc6f7541586be0b52a09c74f0c460f841ed936b0016312409d80ed14d5504602e8006a81f013c230540d9d7e1244776486780b205aa3b1c00310ce228c3b1540b835e0592a04c6270c4600440048454a73f1f8c3bcc8d30ef107fe9ba81fe8fdb1fb49cf840ca80f153420d540580b2001aa01c2e103c105761d1815d0379500616381e3049117563a585670baa18329ffc5670e960c9c1c986b307861b849ef8820a7eb13349fa53fd879a18540de53fb839a062a9fbc60d27ee1cd29fcc60d277e4fde47488749477029c0528a3aa7eb0fc422846878eaa134c3434d759ae635d41f153f38c2a185c1f153f18eaa1a1a9f7c5bf0b8210026eacdd51ba60f8a520ca41014629729f6c81f07854fae33a866ea7cb131c9f2862aa7d3082c12453d5a7aa0f0a9f3c1e304a54f9621c84a4a7c7015404853e18eea22029efc76f11914f7630687c511c221da9edc3c304ea207c9ecc8e10ff521f63b9887d0c194f5e2dc865904f611dc3ff885d90fe21729eac81d11d323ac47447a591aa1e929e9c59325054f46470880a8f7722f43dd53cf8c8e1bda6b5c2c706fe078c6b4cd6b1ad20f8a737ce6f1ce60f8a9e6c1cf278a188c1f1480d82fe0b9c3e388cb10194f2e1bf82c707c504ce0e78132836f072c0db4dd99bae37641f147238b9a1c8a9e4c1cb039e28e29e3c1cf0b0a04e29e2c1cf02714f0e0e583a3036d1e1e3c388d5109d21964288864a7831c143df878990e6236a295c8bd0f11148e29585230c19205e47588168e731d1c2f08738a77f1d1c39c53bd91c21f129ddc8e111514ee643293b7917a235a9dac0570506024244bc8d3112d4ece3ac88970cb54ec69ba81faa75f1d749d6c8850c591ea645187a8a7571d543a8874f19c6199466e53a98eaa1d443a78c151822194c5fe53a78012121a5c8c3df07aa004c008828a971f1d543a98b91171618c45c7483f90e620fa3afc75f0f754e96029936e99ef1d543a98cf68ed71dac41a53a38ed61fb29d0c7ed081e4e7e3b588408f73064c0a980af0f724e7646a8786a737153408e4d53841a087c10a8d531cd64e6600581eea72f124c9ab539583aa1d543a986490c961074106840b03f620fc43987eaa7271d8c0015391801a001a9c7c7550ea618d431b8c5299ef18d431b8cf6a71b14b49c5c40f09c6218e41c88d510c5214645e8850a71301249c3c3ef270b20ac3ac87578eae000a9c1c76b0fc14e069a5886080e30124038534580064d140f0479991a61e629bfc04902de05429b9c1d526e518ee106863a90d321cc4344889911218b29bec62d09c22226444937b9146219a9bcc43b0c914dde0fc93758c5a1f9446a8884a6e70a440ff5371842a07f29b7c011000d4db60778deea6d7188c30e80130a394da6003825b03e54d9e0b780f8a6cb2224316536391a61f5a3c0c8d30f014d8699188508ebf22f43af535f80a60302609c6b518254d7635a935b8d6633829acc7530ea20bc43525357a6a211929aac87310a91d8623188510ec24d4e3af8002a6a34cbc428534fa666213a9a6c84d2697234c41553498ea61d3c2a586c6a6734ce43f253478c5a222c3b2c7670eca000a9a2c7d711a61d5a9a1c05104e211cc038c16f00e14d06004933f80a6001a99ec6490c961134124533b881e20e499cc75d0eb71d6c00153378c5a103c99ac8852667235441c53319c7e164c762532f8ec24cb6443862ca65733643328cd2a6531b1c18a855aa64f153427753258cae19646815323917a221a990c8d50fc94c7e0ea81fea63b0c4c364531b897e0aec31a867ca633189c3118411089d) (ReplayFast.packedGroup 6 0x3a29ffc18f16154ea63a98d218eaa192a3acd3a90e9e1d4c3aa861d07c20f540c78b0b0c961d3c3ac8c2127521d4466387551982189c1f083df03c6079c1238bd301d22f0c50f475d8eaa1d4c119864a8eb31d4c3a882df0d4a1d3c4c4862d110a1d7441c87e511061d6441587530e9e33143a88cc70d1a34841b793a913121d54660862707c20f7c3258649041a091c119841d01d23a3450f81fb03fa0af41f593ff1d42103421d8eb8a7534ea46bf542d910618b2a14c5670dc54ea63a7875519821d446638ed10caa2f4c4c4825927523b4c333941f80964d86316936108c1399e3a9874f198a1d4466383db07aa1a243468e4385ea308265dc7c511c21eba62dc7711159315e09d8a8898a331a437e8cba989b0f6c1ea82f498770f7c1ea8c3b03d23126004828a9877189c1f083df000e305c0f1803f00e6016c0724c1787be0f5402b828a978705b4135865500c6026c6c04b898eaa1d4c32580390c912b8e3aa87531daa399c123865094d7350469e84231a8d281e3718435119a22bc42348a9801e001a42dc01310b3003412945b987be0f6c125825103b7002c00341a38eaa1d4c3a8874f0e8a188c30e8c5d18ae316c0d18c3b097e15bc31885b903b6216c5e182b70caa19fc455876f108a2164571843490b322a402f874f10b229ac0d18c3b0c4e0f841ef8017003603a450348a98e9e1d5462b81a3187612fc3a98c5b0c621d4462e885b178619543a282b70cfe22a43b687fb03b63b7c3468c1706e60f6c1ea827b168f075c17a4ae387ca147242cc85910b7076c2dc86230c3a14745c89431000d21660ed85b90e9e1d5462b875318b6068c61d86310ea23174311861d07c20f6c1ea8bc30caa3b4476f868d182e147417a813b001a1f8612381ee83b71d543a981a30c921a242dc84f10e9e1d5462b875318b6068c61d86310ade25ac3a88c5d0c4e187476886550ca62f0c62087e1090e017c043808f140e2b8ca1c8331065a2e2460b81e303b51f863a7875518ae1d4c62d81a3187618c42dc851118a11dae313861d090516e63a7875318b6068c3a88c5d18921a2c2dc83ff0022510c72145b98e9e312430e86270e9e1d4462e875518ae068c61d85b908fa31022dcc65307ce3a720d1c74f0ea6316c3aa8c570ea231743b58c410ca6068c624868b0d463b7a0d1c6270346005c3118b4708a618bc62683e50e9e1d5462b876b188212ec3a88c5d0ca616e43a98c5b0e8a0f6c1ea942900be11dc42c885b0eda1dc445488e30cfe0ef415b82bb0e322f0c5c486890d1a1f825a3cc4d07ea0f943a7875518ae1d4462e876b1882194c68f84bb0b72068c00b875318b61d141ef83db08763b443198b8904a60944105942900be2d1c23b942d10b21db443b860d283e50be1418094a83f1d3c31383e107be039c05a80b3283d50a63a7876b1882068c00b862707c20f7c0749429140d31360d180170c46189c228874f0eaa315c3a88c5d0ed63104329861d07c20f6c6f4813b0a3229ac0908e11188f153408c4b478e9e1d5462b875118ba1dac62086530346005c31383e107be015402993fd1c76039c6de8b47140e064c0528e11188e104408e476b8346005c3aa87530c4e188c3b58c4d07e2192c22a4c4d8e9e1d5462b876b1712068c00b875118ba188c1f083db189a1954a178bc2989b1d443a78c5d0ea6316c624868b28863b7a3b5c76b189a3b7ca1f94438ea61d44351543f8c4e1874a1dc3f108f931363a7875318b61d4462e86230c3a1a243458c4907e214723b5c1a3002e1d3c3aa8c570ea2317431386230c3a1954a288bc30ed6281c626848708aa017c047862f15c650ec624942d288e50e2a16c1a3002e1d3c3a98c5b0c460f841ed8573285950e63a8874f18ba0dd42de875518ae130c15e81c90ea6316c3a283e1287150ee3a8874f18ba0dd42de875518ae130c15e81c90ea6316c3a283e10d1615aca1cc6e3118e23243b6876f0f8a1e4443c817d01a6183409e819b013a4ff45a34c4d8e9e1d5462b875118ba19545e194510346005c3a98c5b0e8a188c30e83e107b60f541f283f118921a2c2b585b5189a18bc37188c70eda21b4283813b14d603b4a1c4c4d8ea21d3c62e83f118921d4c62d868b0eaa315c0d180170caa2f0c1ef83db04a6078c3558ed50cea3b9a0d1c74f0ea6316c3aa8c570ea23174313862307be0f6ca1d862f0c662e240d18d4908aa094c32a8653178631040f183f1182e1aac3468d4e83471d3c3aa8c570ea6316ca1d8633171218bc3a88c5d0e8a510ca258039006e29ac50381c70ae6130c0d18c410b72194ca14805f01ae1e3c3c887930f2a1db43b787710ee621643d8887b116211dc096860d0cf60f9424a8c472632313436585351dc150a63a7875518ae1d4462e86531b020194a2241a38e9e1d5462b875318b650ec3198b89006e281c01c8a6b2896510c313861d0346121c1f8943f28522f0c0319445a82e2b8aa14c74f0eaa315c3a98c5b0c662e243a883df07aa0a2ca1481e30d5550fe3a8874f18ba1d4c62d8c490d161d5462b83df07aa36046c586550d562f0c13cc1e30515068e3a7875518ae130c3a98c5b0ae6071c3a88c5d00be035c3c787910f261db43b787710f8a1fec3d8882310f604b40d18ae3011e2f0c32a837304f1068e07d87510e9e31743a2861507c20f342de83750c1a)) (q (ReplayFast.packedGroup 6 0x1f14410946d05ba508c62381baa8471d3c3aa9467153a071c02f87511a2204f40aa9423164d51b6a37874f0ea61d546879467153a0ccc0e387511a221d141698201191a30441b4838d07860abc1558a2700fe2fb2a2bc00928ce1d543a9946c9d73515c75c547190420f0aa22c3e100a65112a37c057000e1d54a33875307be0f6c0078009049251b668a864b28112f4e28e82f519d62f4c618546b838e04bc06b87b111961e42a34c5971a09519ea318b0aa8cb23ac40754638c460f841ed8009027551861f083db0c4604da9eed3dd02f9517e313861d08fd5176467945b90fe1ed2a2cc2b10cfd515e6a784251d4150be31a942ea87f3abc2488ed29a430dd40bf4a6b9a4229ac74a842b1d352e6e3aa874f173618c4a1f4b9b8eaa1d3c5cd8ca6a7cf0f7c1ed93e6a87318cca1c54558c1a034c3b8887aa8a7512c43a54518f62232c43c47718ee21e4aa25c8eb0f99511e0978cbb02fd22ee46a88baa88b01549fe4c17982e3302690ca6b085e3482721ceb31d8614b47704cc18eaa1d443a78cc11c863442a1fc63717653316313862308aa1d4c3a8874f1a2a50fc3298d1319562a845dc8631198950fe313862308aa1d4c3a78ed11d3a35242178b9b195150de2368ea4973718cc5cd542f803a351a9b6c7510e9e1d4c68987551a22189c3118455195618c400d8d46a66b1d4c3a8874f1a261acc67f4e678ea21d3c30a83cd07c206fc5bc87531a261d143138623089e36e474d8eaf1c1a32ac0d084210c1a1b8c9ef88789c87195c5f74cc18eaa1d3c6604d21884a3aba68ac7550ea619443a78d0f153a2ecc6538637198b007c6a34cc18ca619645f64c978eaa1d4c313862308a219225e9c68d26d92f0e22683fc8ecf0b9c3b38b0b80ae001a50fc7550ea608f432542e78ece0b9c3aa874f19821d4466383d507be0a2c5e98c97143e2f0ca0b8b0a992f0f7c3b3862707c230860728ba180b6001a3b3cc9705ce1d3c3a88cc70eaa33043a9861d07c20f7c1ea876717420a2c5e986551b0235240c78b0b00c6287c014802b0ca12e863b38c970c5e0b9c3a9874f198a1d44663875519821d1431183e107b6017c0048e671a92345409d865515122f4c2b9833300fe1b8c50f88d1057a130c06b88338eea1e5a3b3cc970c5e0b9c3a9874f198a1d44663875519821d1431183e107b60f5400b8ba102762a242b983330ece287c03f807d17a62c2c32a8de9286e03ac3448e428ecf1d4c3a78cc507c20f6c00b8623174204ec54483330ae6071c008805f192e348431789890ea2331c3aa8cc1057a130c00d876717a602245858375106630843fd8c698d1a03ac6f7483387aa0b9c64b862f0e9e1d4c662874507b60bd434486e31192096412e876f17fa31a4410838d07851d9e3a2865504f619fc74e88ab07d61dbc41988c90ece1b8c3ef868d03bd2e8600b83db07be0b9c3a78d21174209240028751198e1d5466086270c3a0f841ea828b01d22f4c50f86551b02018c0648b0b1b7a0634151826902aa02f2690c753041a348464bc2e70ea61d3c662875519820f7c1ea9335051650bc5d08633287e5024004807f192e351c00e8a1ea87f0b9c99a8c17982e001aa1cc0191a8d50be1739335182e0f541ef828b07b6094c9ffc009000d4eee0c98db8a66b0b9c3a78753198a1d44663875519820f7c1ed8bd30caa3b443188633192e2e8412980370062287c5e18b0b282e1d6602b809485cf1d6400782e703de0a0c3ac4407880e315e99a862c85cf1d6402f81d70e9e1d4c6628751198e1d54660874505ce325c25f863104f62f4c0f18c210d1a1fec3248ed48ff71d4c3a886a484f70adc32a837304f619fc2fdd3bb0ff50b9e3ac805f03ae1d3c3a88cc70eaa33042fd8017006e287c0e482bd0986035c3c7876d0ff60b9c61081e317a619541b9827a85cf1d3c2fd8039151200dc50f8753198a1d44663868d05cd17ee3ac800f0e9e1d4c6628751198e18741f083d50bf61a3461081e310162d7e0c5880d80aa001a405c62707c20f7c04d809900a6039a2fdc759001e017c0eb87530e9e33143a88cc70c4e188c1f083df07b6202c50f80e700a617ec58580990b7a0dd40f18c21065a20340758c56901b071440645fb8c4e0f7c1f080e7013a1d6402f81d70e9e1d44663875519821d14311861d07b60f540418bd3056e19541b98d1f1a9209ec3fc87fd0eee1dc43e688e3027637a40c587191512048409e85fb1c22069c0d78b5e90171d64007861d07c20f54063880b03c6026c04a80550315202e3a7862307c20f6c6108c5705cf1d3c0638759001e18741f083d505ce03ac585818b00aa50ba173c7530e9e33142b9832d0ea2331c1b787551982130c15e81c90eb2017c0eb87450c2a0f841e682e710161db43c787af103e034c09583c3013a03ec0cf81bf16bd1d660eb87530e9e33143a88cc70eaa3304311861d07c20f6c1ea87590c6218cc64b8ba12862287ca1c81c927fe078c610836f031e2c2ca1f813b151203ac6f686751bd150fe196801700722a242b980eb025e0b9c9e887aea7ff1d3c3a98cc50eaa33043ac8631192e18cc5d09431143e1d44663861d07c20f545e986551b02018c9ff54398e9e1d4c662875519821d643188c970c662e84a188a1f0ea2331c30e83e107aa1a3461081e303ce2f4c5e193fea863189c1f083df006e) (q (ReplayFast.packedGroup 6 0x343b78773034e36023b9c74f0eaa1d4468880170baa33ac311861d0d121474006876f0e16069c6c9415d8f961dcc472874f0eaa1d4468885bd06ea1dbc3a286270c3a0f7c1ea871909061d9c660828b02ba1dbc30e862709061d9c1ea83df19820a2c00581a6903f11cc6b347c5838a1f12067c0b701f61d543a7861d0c2a0f841e680ce8bab02dc07d874f0eaa187430a83e1079a1754067c13d03762ddc0a180ce8bab1d3c3a987551a1e1d4468880b701f60dd42de862307c20f6c2ea856b038a0ccc07687c5825e32ec0bd47af814a36f23c7c6230c2a105c2ad476d8c4618741fa85188ed702dc07d94608bab04dc54e450786ea16f438a94350dbd0b9e2728518816f02dc05cc76f0ed502de05b876f0eaa1d3c1ef83d50ece0a2c5f68cc100d2360205bc76f0c4e187424180b90ece002c3b787550e9e1d4468880b7034e36043858d92834f1dbc3aa874f0c4e0f841ef806502bf308451340b7816e1db43b388df0ea21d3c3aa8d1106ea16f43a2871908e61dbc0aed3591b15033e2d28d04819b120c17340cb8eaa1d3c063806317da002c0f1803e81731d543a780b70eda032c67587c5019a02e43a7875507c20f6c311813b153a03ac618862707be1dbc0748a27194e345406781e300c62fb2066c74f0eaa189c1ef83e10ede03a451387511a2216f40e2861d1a420194173848707e2329c3a787550c4e0f7c1f0876f01d2289c31183db027634c400d8a9c81971d3c3aa862707be0f843b780e9144e21b43e287511a2216f40e287531a1e1874345856b019a3484283806507ca032a066c7550e9e188c1f083db01da0332067c74f0eaa189c1ef83e10ede03a4513862307b634a400d80cd82762a7205cc74f0eaa189c1ef83e10ede03a451380b70eda1f143a88d1106ea16f40e2861d0c2a02e41f8876700ca05f409e8d930b4a51a2065c48705cd02e6311861d26b2147205bc7510e9e1d546888375038a1dbc3a98d0f0e8a189c311861d07c20f7c3d788c7019630c405b8a9d0ae60ccc096812b002e03b40748ceb144e006400d8bb3194e03340eb81e317da018c067845501721472067c2b507ca0fc43b384bd27ad03363a283df07b60f5417a825301731a2431786e2816f188c1f083db026e231c3b7874f0ea61d5468787450c4e0f841ef80cf19f6159c05b8a2701d2515c0198035176619441988d7f1bce1b840b780cc816f1d3c3a987551a1e033c67d81a7016e0cc40af8bb2816f1d3c3aa80cb1862033c67d881f038a1d443a787551a220dd43a288c70ea6343c2b381a7078621dc31183e107b60f5409d815f016e002ca1182f50d121b8a05bc3e107b6188c09d80c7007e001c3a787530eaa343c2b387511a2216f40e2876f0e8a189c30a80b716ee177c1cc860d182212f425b82e719be517c05c843d094902de3aa874f0c2a0f8408681a307160e4c6468c11016e05720afc3e107b6188c09d80170e9e1d4c3aa8d0f0ace21dc3c787511a2216f40e28745007200b465384c10c1a175406a85df1a0a02745bb93fd02be001a0d3c7550e9e188c1f083db05720ad41578bb317da304412b81a5827600b400340cf8e9e1d5440f87511a220dd40e287531a1e1d14087811116ee068c193839507861d3c3aa87cf038a1dbc3a98d0f0c4e188c1f083df07b604ec06781a7144e00cc07294570ca202746f38d7f02de06920d3c7550e9e0ae415a82af17662fb4608802d04ae001a067c7550e9e00d401c8a2705722eca065c81f0f9e1ebc3a8874f0eaa34441ba81c50ede1d4c68787450c4e0f841ef832d28422a740d385fd0ace15bc67d8ca728c2043c0888b7703460e541e181ad013a039451380cf0eaa1d3c31183db076e0ae40658bb3035a00e45bb810f2789033e3a787550ea6343c0d3856f194e159c67d85fd0f5e508454e832d103e1f3c3a88d1106ea07143b787451ac6043c0888b7703460e541e181ad0572033c5d980391a51069e3a787550ea6343c3d79421153a0cb43a88d110d1a231c3c781c50e8a188c1f083db0dc6511c078813b19d6005ca118007034e515c513946d28ce035aa36c76f0eaa1d3c25e84c105ce329c1f8945ea8cf1d543a782b5055e2fb412b8c10a8af00cc01a8b9a834f0f841ed874f0eaa1d4c68787af28422a743119447026e0cb43a88d110d1a1d1446386df103e1f3c1ba81c50ede189c1ef816f019a33ec087811116ee068c1ca81a5078602740659456819b21dc3e787510e9e1d5468885bd038a1dbc3a98d0f0e8a189c1f083df0d66068c0868b770bbe18340d3809d019a515e0728a26a88f1d3c3a987551a1e1d44688868d05be1fec6f75423805e00b45cd5421865a07142b980eb02551dbe3b78b0a988f50846f74bd38ea61d3c98e47f3915e1fca462c1c7288d203e3a987510a221a8a3bbc8cb0f611dbe3a787530eaa343ca338a9d001e00445e98689066615cc3a283df00120f6ca2b82530c5e1b8c464876f104223143bb880f0ff6311c5bb946f03ea51b40d180fd072a0bf25e9c7510e9e1d5468887531a1e188c30e83db07aa2f4a623d4450e9e1d540038011001e519c54e87511a221d4c68786230c3a0f6c1ea8bd30ff64d64344874f0ea61d546879467153a0ccc2b987510e8a188c30e861507c20f7c1ed83cd00120044a2b82530c5e1b8c3518c97118e232428c876d0ede) (ReplayFast.packedGroup 6 0x1d4c3a786c68a471d4c03983bf8eaa1922039c7510e9e1d4c68980b707c2188c30e83db07aa01cc0c5818f00aa0efc09d8aa10a4632ac3188d47003628ac03e80068a470f841ea861d00e6063c0c580552812001a1dfc3d50c3a0f84039818f03160a6602a93fe82eb50e45dc40738e9e1d443e28c330ea6344c05b83e10c4e188c1ef83db077e01cc09d8455154232ac9b6863114d628ac6a3802701ce007c0298bb904a6079c0034073877e1d3c3a88b2b038a1a243a98d13016e1d14313862307b60f3400b8523066615cc03986310c6632ac5dc844f006200dc0138a2b00be0af426180d70f1a1e543c988eb10fe22bc40088cf0f661b7c09686ad01f6001ca228b7901fe03f467f8c5d26320c741008ce303ea305405283990cce0a62039c7510e9e1d4c68985230ae60ccc00b8b2b038a1a243a286e3119e21fc3da812d00e6002400387510e9e511402a805316f24eec71b407380e61d443a787531a26148c2b98333002e2cac0e286890e8a1b8c467887f0f6a04b407d88c9119621e41df8e9b1bce189c3118615004e1dd46bf844f1d5e05d4655841f0c1a399c29980590b7233fc98e856080e71d443a787531a261a2429183330ae61d1437188c9119622ac1df8e9b023e02dc31386230c3a2ee415d8073004e35fc2278eaf1956107c33f852988ea121c66340738ea21d3c004803b000e01cc03a876f17dd148e00b83bf0ea21d3c59581c50d121d4c68980b70e8a0f84313862307b62a8409b8529089e00d401c802714562ee402f82bd098618cc19880d70a461e542a6887f19fe233ca1445298e9e1d441df87c518662cac34487531a2602dc3a286270c3a32ac25f86310ade14a45dc82bb06621b8c46488cb115619fc61d8cc108fa331a294c74f0ea22a84016800700ba015c3ba45238ea21d3c311861d0a32069c67643bf8e9e1d4459581c50d121d4c68980b70e8a0f8431183db07ca203c2918cab097e18c42b78de71d82281c00b88c7086a0ed41df832706620ccc4218849108a31745dc8aa111d621fc4658033026e1f344678791145603ec088810d0db6035c67f8b7902de14a40d44a07816e1d443a787531a2618c41f086270c460f7c1ed813b1a8e2a8400d8a2b01d24e9407345238e9e1d443e28c3316561d4c68980b707c2189c31183db0a4604ec2298aa1004e0044503880b27ce2ee4a1c8a2b00e6001a503c7530ea20fc435145238ea21d3c3a98d130a461b761988333177200e45504523887a005c40786890ea21d3c3a98d13016e1d1431186150dba2a842b985230c662ee401b8a2b057a130c54e86df0d5a156467f8af1198e0fc467680ed1bca281c6f04af1838a16ec03280d70f2e1e4c41488af11021ecc306853502592a7605b84c3057a1d443a787531a2615cc0e288c9119e232c43f87910f6a035c097806501da331c1f88cec8a471d443a787531a261b745508573087a005c40781c50d1202dc3a286230c2a379c76086e301da23244678ced119621fc1f888790f6a331c09684bb0b7603ec291855b19fd1b7621e8017101e071434487510e9e1d4c68980b70e8a00d401c8a2b17720af426186331d823abc50386dd11921a8c46583f10f22331c03280d6940f1d443a786230c2a1ab4296855919fd231e25f86310ade281a3e2c7530ea20b7c352476f84d61d443a787531a2602dc663880b0136195c76886310c6632ac01b8bb8834f379c74d84f71d81032ea178caa817316f469088c70e31009e0d387c50ede1d3c313861d07c20f7c1ea818f01722a743b380cf0196039407481af000e1d3c065800d004e2bc45b9c54d022d2a765a8945e819f033c3b340b98c3a189c0d38a9d090602e25a8c7530ea21a8c1fb800681730f841ed8623026e0f5430e818f0e9e189c1ef8767198237a47088d8101722bc459380e91a9204844e04b27801a10f41fe4af199823b0c6f4874f0c46187428c8e9d09ee2c5c0348bda953b069c407945f0ece3304513cd8108de3a723eac7510e9e4cd43ea8cfe91bf071c19985730256517437148c791ca1f2e43f87ca90db10f402047d58202386a13cc27916462bc40a58abe84f309e45a88143190d1f163e2861d07aa0f840c6874f0c4e120c3b381a7198238ec3b58ee50b2e2c8a0d3c3d507be069a3e2c61d0c2a16923bacd7f1c6e05bc6f3476f80b61dba3b9c7750fa91dbe02e825f0c4e0f7c1f080e50c3a0f540c6874f09061d9c660876b1b0202e44ea476b9c7636040b78de88bab10f401f4279828e05045b9415d816e1d3c33a86671c763b942cb8cd8819702e44ea806913ed02e60328067159d02de3aa874f0c3a0f841ea876f016e063c59340b78ede1d3c3aa862707c20f7c1ed83d5079a02dc07d80cb01d24f345138a9d01721d9c0328d290242357a067ccc11b0103361ef83d504f1032e3b786270c3a033406581c50ea21d3c3aa8d110b7a0dd4067815d02fa1dbc1ef83d500d22fb40d3d3590515057e1518206819707143a8874f0eaa34442de8375002e175467580cf02ba05f4311861d0a3a003406581a70ecd032e3a8874f0eaa34442de8375002e175467580cf0ed62a743a98d0f0ae60ccc3e286230c3a03ac61883db07aa147400682f5038a05740be876f0c4e0f841ef83f10196057a0aec76f0c4e1874066874f0eaa005c2ea8ceb0c4618740ae86890a3a)))) (q (q (ReplayFast.packedGroup 6 0x8a40fa85008b631d3c3a88035145600cc1df8499002e1d4c68987f50a0207d411e8bb9066208a201ac033077e113424c8017005a1d443a787531a260f8431383df01ca00dc01a805f17722a8419881c70ae616c436d8ced108e2fbc0418b2b01da180c097836d0f6a30cc43f8c4d0fea075c11548478e9e1d44663802d016e195c76f8e9d0ca237a236dc02d0c46187428e45b18ea21d3c3a98d130ae6017c01686230c3a021c0428bef16560dc42d8860381da16dc46244bb802e00b43a8874f0ea6344c05b83e10c4e188c30e83df0c0a180c26184bb1456331c0728037006a021c042805f17722a845f78b2b06620dc446280ed0b610efe0198499016e1d443a787450c4e18546dc8eaf0f6e0efc33e84b50db50efe019802d1daa126400b87510e9e1d4c68983db07aa22b445988af10521fdc1df8aa100722ee4198822b03ae163e6f382f505c230ca1dfc7b3119a347475787510e9e1d4c68987450c46185419985730dc204b4356853701f60efa24cc0b70ea21d3c15d82bd177200dc5154033802e00b43a8874f0ea6344c05b8745195612fc2b784991542163c76a8db91d5e379c3288435109221fc45887b70cfa4c6c15e8bb9006628aa3dbc7510e9e189c30a849b0db5194601687510e9e188c30e83e50a0616c22c7c74f0ea2126455087530eaa194411e803314561406313861507be0f342c744998a0203ec3a8874f0ea6344c655856f016e12fc00b87550e8a071c199812d0f6a1edc43f8829119e212c371843507ca12643288247108b00b43a8874f0ea6344c311861d07b60f5417a851d0fab30cc3478cec89331d443a787531a261d141998cab0ade005c28080fb038e04b405b84bf0f6e20a442584331102189c30a8db90faa183424c86da8fab02dc3a8874f195612fc00b87531a2615bc07d81c7066604b43db8829109610d41f287450f6a21fc46786e3005a188c30e84fd0b6114063a8874f1956005c01683e10c2a0f340df8b7928c22a843ea8ed51b72140470647d58e9e1d44a308aa11956005c3aa87530ca2091c42287510e9e1d4c6898333005a02dc3a286230c3a0f6c1ea82f518661f544638def07ca03bc2d848458e9e1d44a308aa10c2a0f341f081bf16f232ac00b802d15c637f42808da48fab1d443a78615079a0f840df8b7905c2373c6cb8501834214023b6cedf1cc20b846f446db8956338a280c1c30ea21d3c3a98d130ade02dc31884bf005a1d14311861d0c2a0ccc07f8cff0ac21ab437088c9119a233c46588af10fe21e442387b50c1a10d4097850107ca16c628e8cec8b1f12ac15387510e9e338c05b8c150cce1d443a78ce3182a029c6e0452390fe1e52066c2bd0986034a039c1bf03422de2016c0730c5e1a243a8874f0ea6344c3aa874507c218741ea80cd005a148c2d8818f16561b6c55083330ae61b8c46488cb0f22163ca18864a8b1f071400b80b70ea21d3c1ef83d5145600ec15e84c3048e163a36dc073171203322d8c073019a1d443a785b117122a822d8c05f019a005c039862f0d121d443a787531a2602dc3a281c7066615cc37188c911961e442d8943d145516c63a980cd00e6148c3aa80370c950efe2b08cfe805f1d4c1df402d819a005c039862f0d121d443a787531a2602dc3aa874507c218741ea80090ff6063c59581c5005e32ac32884bf0ade00b40148aa114560ccc15e86e31192232c3c880d700c630ec5f7402f8ea21d3c1ea861d07c200240c78b2b038a002c00b80730c5e1a243a98d13016e1d141ef802f00562a8451583330ae60af426186e31192232c3c8858f81ae018c1458bee819b01cc31786890ea21d3c3a98d130e8a0f8431386230c3a0f7c1ed813b1542148c2d880fb11be0334228802727521634007824906221a8c08c854d0a3116363a7875115420f84311861d07aa20340c58b2b01da33b428c854d000e511408b40cd8ea21d3c3a98d1307c20f6c311813b154215cc199868900e618bc3a286e3119e21fc3da81c70b6203ec09685231192232c43c86270c3a0f7c1ea880f0bae1b6c1f88cc70b1a063c0748b2b1456508400c806518662ee406680ce8b1b02dc25d87510e9e1d141f0861d0c2a0f54406818b165616ec30685a11a1616342c78e348db71d443a785230bae1d1434480730c5e0f841ed862302762a843a98d130b6203ec46f861d07aa33b420080ed1656063c03c8b508b63148c31386230db616c422885d787ea510a2d8c6db0a461d443a787531a261a241f083db0c4604ec550833300e618bc3a285730dc62324465882110f2071c05b83df004e4ea400787fb04922f4c351876d0b621f5462e82d30402323c60a82b1071a0f0c1b38365165602245f745b1816e1d443a78745082213946718d0b096a175c30685b10b5a2cac0458cc68db7148c3a8874f0ea6344c34483e107b6188c09d8aa1066601cc31787450ae61b8c46488cb10f2071c05b861d07aa1b6c013843b108a104467184b50d4614642728d0b000e175c02a860d031616c4595484580e61b6c291843b004e1d4431187530c3a18543518519000e13bc3b7c0550b491b6e29187510e9e1d4c689868907c20f6c311813b15420ccc039862f0e8a15cc37188c9119622ac05b87550c4e18541e68451101e156c9ac86a307e2331c25d85330faa317418e864b0402305460b94588a67) (ReplayFast.packedGroup 6 0x11de307861309050efe2bb85ef098e18aa114c3e7097211da0bac60d28a606b209cc4c5011e120a03bc0030ebe053201ac3330ae61834a28812a805f15ec09b402d87aa0f6c30e862307c21d3c3a8802d005e08a402d80350a3a05d403b8ced031e2cac0788c3303b60bd203bc02f006a016c114802d1bde001c0058844806b08a401687510e9e1d4c68983e10c4e188c30e83df07aa05d40748a2b039204e407d944115420ccc2b9807711961ec4095851d031e00d209cc74f0ea20f841ed862302722a8431383df02ea03a4515822926da1d4c3aa864b0e9e1d4431383df07c205d40748a2b04520f6c311813915424db401787531a261d142b983330c5e01dc46588c90dc6016c24383bf000d121e31383df07c203a402d861507b60f541e68249054602f40dd835f08670a2c13443bf805a1d443a787531a26079c9b587d480ef1d3c3a8862707be0f840ba80e9145608a405b81c9005e02743c88077019905d60ba933f005d05d61148009001e05d2114c02f174200b43a8874f0ea6344c1f086270c4618741ef83db07aa00340088013031e03a417a813b165628ac6198aa101d637bc698868f003633b41fa8caa82ef1fb40fe40cb8026001a01acced01da2caa019c7550ea64de2017c035006600bc0658445087605d601687510e9e0f84311861d07b60f5417a813b108a14746198aa102ea37ba065c02f006a00cc01687510e9e1d4c68980b70c4618741ef83db07aa0bd40658c330c662ee4129824b087a00e4114851d154205d60778cec805f00d43a8874f0ea6344c05b8cab0c6200bc065c02d1daa397c3a8874f07b60f542c7407780be1d443a786270c3a505c2438b2b00ca331a039c331045500d60eb8033005a1d443a787531a2602dc3aa83e10c4e0f7c01a8a2b01ce03940058073195618c457180770c92032a03bc3fd00eb01d40034073805a1d443a787531a2602dc21e8445006e032c5dc86331da900d6019802d0ea21d3c3a98d13016e0f84311861d07aa00d40058073031e2cac03b843d088a14740658ced1daa37bc6c580f10c66018c6198bb903c62fba03bc7510e9e0f5430e83e1006a002c039818f165602dc06387531a2632ac01f8631048e50443ba4073802e02dc26182bd039200cc20187510e9e1d4c689805f01ae1e5c3c98829115e220442587b300e632ac318856f086501ce00b8033005a1d443a787531a2602dc3a283e10c46187430a83cd087a111428e8ced0ad601dc0658dc51daa3a8431984ff1772183401c8aa10b1a0ccc039812c81971d443a787531a2600b4311861d0a3a33b403b84f90ca23a6474d86d326923a9203bcdef1bba311c27a93491bc900d6019802d0ea21d3c1f086230c3a18541ed813b154200d402f800f00ee32ac0658d311bde00645dc8175087614746ee8ced09ea3794003876f09d905d601687510e9e1d4c68983df07b6311c5e9825081971d443a7805f00ee32ac1f083db0c4604ec55080c7006600b43a98d13016e18740bb8b2b01da33b428e843b097605d203bc74f0ea20f841ed862302762a8401687531a2602dc00d85b11a9e194469840358e9e1d441f083db0c4604ec55081d7005a02dc30e83d5031e0efc59580ed01d633b4619851d006a018c0328bef198e078c1f88bb92752032a01ac3e50ea21d3c3a98d13016e0f6c1e68d290b6200646558bb907e235ac06740338ea21d3c1f086270c460f7c1ed803301ce28ac03b813b15420efc01a85010932114a280c0770e9e1d4431383df07c200cc0738a2b0ea6344c05b8cab0c6214046dc8d47019235fa280c74f0ea2189c1ef83e10066039c51584998eba14021dfcd5f1a6203246cb40778ea21d3c03b8b2b00be189c1ef83e10066039c51587531a2602dc31183db02762a8424c852907ca16c4655860300322ee425d83be8c0700cc6968d410f6e35322d8c57309860af40e486310036035c21a87971052212a294c74f0ea20f841ed862302762a8401686270c3a114428e8cab19da006c0768d30893300b43a8874f0c4e188c008800f08a2211475c8caa80ef1d443a7852916f201dc24c80068a531d443a783e10c2a0f340de880d093300440458089108e2fba03bc74f0ea2189c1ef83e10066039c51580b70c2a01dc03c84a517de331c67186570f5d0efe6cb8de10f6e37b20bbc3e10c3a0f545af40338ea21d3c3a98d13016e0f8431386230c3a0f5400b80330c5e18c43198cab177212642278039006e00c45508a2b038e0ccc2b984c3077e035ca3587950f2e1e4c43f8829115e209444087b3025a05dc5af84bb805a1d443a783db07aa2cac07680eb19da30cc1f882f503c6026a0bbc7510e9e18541e683e101f606fc5bc87450c3a0f546ad818f033e068459583c302ee18321dfc74f0ea202dc3a98d13006618c46558633177200dc51583bf046214021dfc05f016e1d3c3a887531a2600cc3188cab0c662ee401c8aa10c5e0f7c1ed824b006a08a601687510e9e1d4c6898bd3188d00d601687510e9e0f8430e83db07aa063c17a8b2b01d630ca019c7510e9e1d4c68980330dba00cc24c83bf089a12ec3a78751006a28ac0e480170b6221fc3ca80d501ae14a445988290fee22b445788cd0ea6344c3a28229177200e41238aa10ae62114371452980be02dc3a8874f0e8a189c30e867d0cfe1edc2948e948453)) (q (ReplayFast.packedGroup 6 0x18742d284ef0ac213b4443862709461d4c3a888c70102212406781a305a6001c35280110a39212630e86150b4a189c2518e471b8e310c14885971801068e313861509461c9c0d188491b72318414889fa909302dc30e86150b4a189c251815d0cea212460140818c3a18542d281f50eaa16e400380c50182043c0408e471dae354c770859715e319d45d640818e4e033c9a093a5010233143b348c784ba099c30e86150b4a189c251888703ea07543a986231da63ba471f80cf0f5e01449cb8dc1268216e42298d4d170e087c5cc43f383ea187430a859f07e6063e02e83e10c3a0f7c1ed83d5079a0d7c16e816b02d20c740d78007054e09a4044818e87e70fcc443ceb71d7a3abc75f8c870cfb1c9c05b43f38c3a18542cf86230ab22ecc60883f31156302c62e8c4d0cea390a1f9c1f5176630443138615094618742cf86230ab207543a987510692099c131825d1736033c1f982d30d4a19f42968e43110e3b1a33ec8cd180e1ec463843f38c4e18542518bb30c3a167c5cd86230ab21d4c3a883e107be0f6c1ea8af10cfa1a8c9ac8c3903161464125943f0022231c04c83f3000d2bc630a861d0b46188c2ac87530c4e128c5d98c11173619f461c943f0f622bc477386d319e100c61ef83db07aa092414580311019323e17a82da991b1d4c3a786c90d8e0bdc28f8bee8f1721cc3c54c1383a6304a63ec537081d2d9699486c8918f231c50341a5834a0452511cb650146288a622c7530e9e31149ad81a2988b1abc35a8c4493f73b4c757872718fa27ea643ceb70cea3aca63fcb5f0a6e19d47084c7d8346229441f87530e9e4d742074c738da61aea463cc73118d300e3a9874f180a1ac460148bf914622fa0f0c1d303c1236645188d898e71ad45354c718ea61d447748ed31dce3b743698cfd0e163bb2630ceaf09363b4a5d1c7550ea61d443a78c6b199633446668ccf174618cc37d8eda96f32de46684c5d95e23ba21f9c6270c460fcc2274c398c2a18742d186230ab21d543a9874f051a233461b8c1119aa334c66c86af0cca3ba2466c8cd18723bb261bcebf186e3bd25cbcb971d1d31367578ed70a5a3b02623ce7b09363a2a621c49709263ada61dc6331db52e665d78631173130e63a8874f0c3a18546688ccf17da1bec2d1835f18d52e5e73d852d1cfd231e3a988c7172d30de2968ece98673a4417d8e1e98631854313809d09563bb475b8af109262fb2578ceb70a5a3b12463c75315e233dc4634c2187c2188c1ed81370085305e46a88390815305603f828a972f2bc464f8633172d304e0f087d78c5a50643eb4c118b22165c71a4c0f8ea61d3c39386b31a11302e3aa8751016e340c37d8c8098131d543a880b70df233725fbc01303dd221e385862d0e0a4edc4434bf583aa4cda5f9ce8b1d8a38fc99881d509c601443b14befa7424c7a5f6c7510e9e333c66886f9199122ae3a8874f11561bf463f86f918f92f0e45e88a09773164c6644b0f85ea0b62067c74f07c2189c30e83d5031a120c5d4872709222f5c58780cf00d21d9a5dbc8d30fae07725cdc7550e9e3ba476584910b222e6a5d9d40d1dea3b3c725859327192eae39387069753187430a85a50eaa1d4476e87af0faa1d0a5cdd32b180122ae3a8874f115631e246bc707265e235a5c4d463282d2e1e3aa87531942340431b8bac96ef07540ff4b5f9dd214dc70a4b2b96562ddc75e4b2b96be2caa466c7550e9e23345ff4b85851a07fa5bccc430d6233325bbcead0a6238125afc52d0a6e3822578c75515e12d46188811c967b281c3aa875310f21bec5c78c890c6e318243cc7550ea61d4443c4b2b9d9614bc70d4af1975233dc64e4a078ea61d3c05b8b9b140e18d46544ae38e0e4ee42714aa1835e047254ec7b10eaa1d3c637866518e5222644484e294d71d543a98a6b271e30dc3198c3894d71d543a98b85170e18c45c04a2ba6ea07f2503c7530e9e2e6c5db49ff87c2188c1ed8215043e39946a6800b026e01024fdced3287e19c639386708cfb1d4c3a7867c93bf14dc70648df8c2a188c2b087550e9e3bb477a8ebf281a387c29b88cd99a21994665467d8cfa233435886af17e523363a787530cfa068c3598c0a919306bc062489f91aa227a463c631175523160f48006915b3bbc765880f1d4922ae67986fb19e92236446862c90f334345d8863719491bf637f86fd0059212e4228cd90df6335a424cedd09223aca423c7b10e9e4eac37d8cd8908b1d443a78c6d18e61be4638481f8ea21d9c63386f918c51fde2368e2c8fdb1d3c0168c0f0dfa2fda3e6c7cd0b2e1ed23eacd8708e63b723e6c81f1c751ede5e286fb17c91ed66c984731dc91ec63348667016d1ebe71f85971dd91e5e4fd8a190156277a3cac1d527611e4e75f8ee5092611cc6568aff02862d5a3c6c6270c3a120c30a85a50eaa1d446ad8d9d1b9636f42cb84730e851dd63ba89e3015627fa3bac0a5014e2cf23b7c0b70cce303a3afc5970e4e33623a1ccb9196e19545e64717838a03b4197812e8dbb0e1427f46db8592039233fc5eb0e8519f65fa8c131811194626b82d101cd180e1c48720877b06ac3e688eb0f1a1f0c06983bd02f9133626685c10c55163e3a6867c8b1b135407245298d42172438f45018ea20d0434e86f289ff07340c744bb86ea1c5a24cc00d1785121e0888339005d) (q (ReplayFast.packedGroup 6 0x3012018c75301021d5432586490c3a18541ef83cd07ea0a9c06785a500ba0d7c16d826903c600c2067c3f502ba1d4c04087550c960834324841d0c4e1854251874f09de063c28f80cf05ee05dc7478e911d1638a46d58c470ebd033e1fa8615079a0f840ae818f037a188c27683df054e1d4c04087550c96192431384a30c3a0f6c1ea82dd05b2099c12e942504924fd40f3818b01321e345d48789019e212474747899c961e4c6c943f58ea602043aa864b0c92187430a83df07b6016c1fa85a506be0b6ca12800703ce09221fac05b0ea602043aa864b0c920574313862309da509400383f508a11dbe475880083ff098c600415d909607fc0ae8ebf1d6e3af43938ead0e9e189c30e86150946167c4ef85911b663364151876e83ff057473d81d51d7e3adc75e87270c4618542ac8ead0e9e189c30e84a30b3e164467a8cd9181e1ec40ff820d26ed07fe9d4808082bb212c0ae417783aa05da0aec1ff0f1205720ffc6270c2a128c3a980810eaa192c324874f0c46016c0ff86c70d92156c0899425017e001c2288011286107fe02d86270c2a128c3a980810eaa192c324815d143e0a8c64b80c1274a50c20aec6150c3a167c31384a3031e05743f68845092207fa3c4c6150c4e12ac311855907c218741e6859f110e1f542488ef50fda1e2402e835f062206fc0b548878c3a18542cf86230ab23ba46188dc08f5f0f8430a83cd0f5d07fe31386150946020461c939482bb187430a859f0c4615647768c5d11560d7c0ff408182ba020473d8bd3110d277e75f8ead0e9e187430a859f1886164466c47af86be0c440dd415d8102189c30a815d09461eba46fc3e10c4e0f7c1ed805b0546081c06080070052094c00780e88f5f1d5430e861517a63a2c7418e911d0e19d424887af18120d7c2d28cd291af016c15180c4919b124442ac5912715212e3a9874f0c4618545b247ed8c4e1854251940d10950576040815d1d22189c30a84a30c463bd43f6940d034a0b7418885611c3e237c29b8bff04022e8a3f6c15d1dea1fb40408e910c4e185425186230ab2124461b88cd10961e24100835f1745212e30a861d0b42188c2ac8ecf186e2ee472547ed82ba3bb23c4cc450ea61d3c5bc45b988ca1c1c227c78910a90576040815d0b72189c30a84a3089e188c0d282dd0622158424887af0fda212c4ef8ed6909719d463f8ee08fdb1d443a78ccf18d61bec668444f8ea61d3c31386231d063a3c3938491016e338436986311d1a326c407844e8b7305740408e8b0c4e188c30e86150946069416e83110ac213bc2c485a500ba16e46e08c4316be013c4c593968b730f8431383df054603041348207000e01fc01480e8834b0f84311861d0c2a0f6c1e6835f0b4a13bc2b083110fca082410581bd04c206920aec6270c46187430a85590fda128c2cf85b9189a390c0ae867504c602dc3938b9a908f4d3c23245b98c4e185425185b8908b187430a859f0c4615645cb85b88fdb187430a859f0c4615643aa87511d8a317476e88ab0b2209746778cf30caa2f723f2c2a304151f5631186150ab20f8431384a30faa2cac188820b023a0a8ca0993fc8fab187430a859f0b7312445f643f38e4e235a0ffcc5d17e5057630e86150b3e189c2518491108a1bf43f64081810207543a9874f0d8e147c0ae8ebf281a4cda0aec0810ea61d3c36386150d920c5431384a30a3e0bdc0ea815d00ba0d7c1f985b91d5e321c0ff87af816e1d543a88a9c8b731d4c040874f0d920bdc18a86c70a3e057402e83f30f5e1d4c3a786c70a3e2fd21f9c62703ea188c30e8eb71da62fd46218dc10b720fcc9a080070faa120c005800d1cca113c74f821508462e4a1f9ced31d6e0754313862308a635344ff842b02ed057631386150102128c3aa861d0b4a0fcc0ae8eaf1c62321c2cb8cd318161ec41318c0c82bb187430a85a50c4e128c31187530e9e1b1c36483150ab607d43a883df07b61f94352880f26b20b4c227824b02ba38dca1f85970fd905760ae8a070cc62cf23f2c7530e9e1b2417b87af191a05749d58ed10e163b523d7c1d503ff1ec40ff415d8c3a18542d28755191a4eac0ae86650df2334a1f9c0810ea61d3c36386150d9218742d2851f05ee075475b8ed31c7e1ebc02883f318164ebc0ea88390fca103431a81fc8fdb1d443a7884a87e73b743aa87530ea2097416986a51dce1c2c3b08be50cae340a040c6270c2a128c44383f3010201740fa87550ea61d441af818f05ba0b6c2c482f70fda3bb477a8edb1dca5034423867519b61abc3698ccb1de2139435147ed8c4e185425187550ea21fb44fd8ed71dc2124433a80b7153b31bc37d8cdc93f7189c30a84a303ea0754393802d016e211c316943f1da2222c329887310aa1172423c0b70ea61d3c1ef83db0cea124467086d30c663b7c5d2935904951fb60ea8ed30c5a221446a87e5263e07f4146821504d22314732408187e61d5431386230c3a185425185a509de158404082dd05ee044c3f68e4b1dda3b6c772940d0cea31bc669814b16c51fb60ea8b850c3a18542d286270946221c0ea81a313f6212439387ed153a1bf442349fb9c7e37043d788c780a24e5a0d1c05b018902063138615094607543aa875104ba02047258eed1db63b94a0680510cea4d445ea8cdd0cb21182040c3f304ba098c13386150c46) (ReplayFast.packedGroup 6 0x104a6e7c513087200441ff4dc78cea36e6646865e9b5f36b46d7862a9b6710743264dab818a02fc6d2c2c301d1367624884609b2f383470583e29af71e1442b448d891a1e226b5c71528664fb2653c46d194d359e278858909d9335e123844519ae07bc20b82cb18c1358e17d81fc9ab7147c6a9c4f109d5353e2008d4d89e21a626a3c2f7263d35060dd80c49a630dfc15f83e29a5b147c35b4d299af635e41f14d219c6a38cc1f14d1d88da22ba68ac6d30d29344627a91409a1f11cc23690189a170b2c3424d05a10a109478a4cff83660c7267ec2f703f933ee2128f5299ef14b42064cf38b8e120a678c4c9082d33be11982068e6f4f5439b4ced885e21ca675c33d04a1338e17882d899c323544374cdfa70a23aa66ec00f267d336e281888a99af091c222864c99ab137c20e8cd38a3e1062667c6d10d45333628f840e999710ec45a4cc98a3e300a602c44d180933169a98c7110a2221a04dc09b000a025a660c3830e3d32b619d86f299570faca1581dc9103124c440840a9953108c1f54ca788c6162427684f107dd327e10f81fc993b10ec1fe4887883a221a64dc011001a3c2264bc43b191f00441fe4c8d912e50b2643c51109d531fe9a583ea98e34e141f54c6f907e103a635c23b060e0822630c4c90d09317620e83f898af20fc2064c4d8c421572623c6750c79311611b82069887483427c9114987313e426f48cb8b26232a61bc00d087a0ffa618c437082d303e21d8416981b132c2514c0984260772603cc571805301600683fe980712442074bff85f64c7a5fac43b08312fce62b840c97db119c278840097bb11b49b04bd5a83621ca5dcc01107fe0ff42ba85c70c552ede3268649068a2ece2bc86f2975b4d342304ba9883a2e9627883fe9747084c3ca4b9b884610325cbc42b08192e4e1068208970f10bc7a74b858da61a5a442c8850c592de60908b6582121ea49c94b6380b206bc05e4b5f89a2039a59ec5d1071213fa595c22d040d2a7623d840094830ea40df406f819201ba51dc4932675287e212840c93ff14b429891a0910f221c20b49fb89ea13e489349dfa4ca13dc89748eb88da13dc1f748e18446077246ac51f0912106a469c593082e1064244851f11971194432886e919321a43ef48bd882e10741f548b7883a22d62448416915f13dc43f478381924d4c3c1806e91574d341f548a3905e20ac33048a180aa4dba44dc87d11e1224638486730cb5223e0098400911711b41f7488789121182442c86909bd220e00981f29103118420e846707f921fe26f938107dd21ee21e803c90ef11cc2304875801e2032439c46d07d521c616f81e090df164c271486d8926103a1dec1c50779141e3a48506806b071c01a40b9838a02e213dc74904f5217e51d8a408e2f15b438b45d5801a21b22d9c00d0ba904e62e78138845316cc11444bb8e9212ea42ac33d2795212e3a993ce8dc71d2c37146e18e961b820bec1c502f905ee0e2817a82f307140bc417f838a05fa39ac7470e691cde3a387368e671d1c39940d18392034236fc74b0dbd07760e981dc83bf074c0ef40d78392035a069c1c901a504be0e3812e8257071c095412d838e04b238ac7490e291c663a487188cf71d3433d481b90fe217a3e9c87f0fa5000e40d80028f83206c3e047ad90361eb23d1c81b0f451e1640d87848eff206c3bf47bf90e61efa3d5c8730f551e8643987a08efb21cc3be4807915e201a3fec8af0ff92126465886e9027232c409481991c22062422c8eb10e120e645188b68f7b228c3de479f91461e7a415c8bd11351e0e45e878290532354448477b91aa1dea413c8d311692096469888e8c5b222c316460d91021832411c87b0c19208643b860c903b21d430643c3904a0f0a3b4c8230785000e3b480028353070c0d441ab838606aa06ac1c901a907f60ea81fc83f307540fc41fb83aa07ea0d6c1c303591b7604486dc8cff1d3c33f45298ea214a2301c7510c051b6e0e886da8b1b07442c6402f839e00ba400c01307fd03360e480cc8fe3074ca0147ed867a50023eac00f27691c8e3a8872281d3074407440e383a2038a073c1d101cd03960e880e4831307340c44187839a061a0c6c1cd031906fe0e581be8377072c0dd46858eaa1a12341c7550d051a063aa86808277073c09d4135839e04d209bc1cf026d1bde3a986f68deb1d4c37a46f38ea61bca378c7530de11bbe3a986ee8373072c0dc41bd839606f23a0c74f0e811cfe3a7873e8e7b1d3c39e473b8e9e1cea390c7510e411c7e3a8871e8e3b1d4438e471b8ea21c6a328c1d10ca1121e0e784868f270f0c410878d91961fc23c4c3c30c1a4f84413475f8c5a2edc4414533903a0f0a256c3c31052209a253c1af017d0fd60d7886687c307549b841a580b223220c7c52d10a905763169323114102062568613094d00c60188bd302ba1d4c018874f0d920bdc04087551cf60754325820d145505760188bd30c4e1854251875300621d3c0ae86c905ee0204299851f0eaa1d44324864b083a08340bb8e911d163a1c248840f106e20e446988d5105622140c78e8d101e1a8c73b84f107d9063e316870b1321062e2368760819f013c9cb4031810200c43ae815d07b60f5450f8c97034a203c64740318e9e189c30a83df079a00c475b8ebf1d7a39ec39383f5094636cc1538c430522))))) (q (q (q (ReplayFast.packedGroup 6 0xf5425f86dd0e5612a4103820b00b61fdc0048029051602f43d782688fef189c20b86150952106425f8489007a03643da932a8f1f1ac439a46dd883a00c420b86dd04161cae3138615054612a236ec41d0062121c20c44bf897208c424382088973002c1188040864f002c994415982aa3b94318841d0c5e1d543a8815910f226aca1688970cb6119c997822882b318dc318841d0c5e056423386590dba08a60aa815b88da3aa20acc631083a1d54313861d0c2a05643b08983064e26820acc0010fed055620e87550e8a189c30e8615045202dc25f81550df61be4386870f0e16056425c856f0e5611f465b898318ca1694316815b02c204f49aa8b0716b617940e2876108ba012c25993dc8e571d543c7872b13421fde316935508ba122420b80308e570f9430e86150b3e203c395478f8c4e18741ff83f90022120a395c61d0c2a167c26c80b70ea61d3c98d86c7115a1c9c77344b98eaa1d4c313861d0c2a340465e83278b4a120c450847c82b312fc0aa8229016e1bec3aa87530cb20564644825d17d105660aa84bf0cb208a405b86f90eaa187430a8159027a1694605825d17c10566317841d0452119c0aa84bf0cb218dc36e80b702b21cb474f846d097d056625f862f083a08a423381550cb218dc36e87f70e5615bc25c870d0e8a20840ac93bd064d1cae2368d1a8dbb1d541fe8b91265e2df2193c229097e02dc0aa86f90e1a1c3c193870b08da02dc3aa87530ea21d3c75084730d4605f498d86c716361abca1b43278eaa2c74239817c82b312fc0aa870d0ade1d1425c887d0e1608a405b86f9064e055425f8659045202dc37c87550c3a1cac0ac815b17c21b74003472b8c6e119c25f81550e1608a405b86f90df6107431787550ea61d445c78c0b265e50dc3578c7b26361a8c63b83e71d410c9e467861d0c2a1ab436f8327065a1cac99f859e8e571d546058c4f05a630ba0aac4bf045202dc20e862f0eaa1d4c3a8874f0e8a187430a88791a1a26ac2b788590b3e340c37e85d9182250b4645813d112e196c32e8467097216b4997872b144a2c940aa8b750f1e1b1a512c1c506e201a49ee478f8e8a189c30a81c3073a2074a2581ab0352027407d84a90f1d1cae3aa87510c3a18542cf8d030b5a304409e80b70bb21d4c68687450c4650dc39586b10d5e315467c855d01f604440898a9b16ea071c0d487738ee6183242cc2290c5e107443c933f00621d443aa80b70c4e187430a83df07b6289412984170952016c003800f03ca120c6c780e910b1289601887510eaa02dc313861d0c2a0f7c1ea841709522e849a0802900160a2c2418d8f10b328945f58067197d12fe11487550ea22f8c42c8d030b223b0c25f935b016d21663a887530eaa08a45f18d0d083a21e405b88591dc21b4c3578edf19f24c6c35148598c3a18542cf841d0c5e1d4c3a793491d661b1c211931b10b23a725f1c229016e1d543a9874f0c3a185437c80311dba1c9c77093491d86167c4d0936526f61b1c394c51f09c508a620e86350c621ca41144957801a0ff2394c7290cea1954329803112ae3ba45f18d071d1607549d6862d11764d5420b848908ba1be469684189a0f082c20c841705ee147c24486bb118222fc9aa9365000211825f1c0310c4e1854146841709521e541518e8a92af00c430e86152692167c01893490ea61d3c762859117c6342412e91268e5300c431386151dba105c25484190a3e1ca49d6936511764dec35b8ee1269239ec76146b78e4e1ada394c1d50e520a8c74347298ea61d3c4ab8665136108a6318841d0c5e1d4c3a886270c3a18545da9331045219d432b8cc308fa2164394859f1a0e21762c88ec48e5313c4313861d0ea21d4c661847d135e203ca1688270d263b9a114c631266e08a425fd33f1dc108a6317841d0c622ed49ae805f266e4cc415b87530ea226bc3a78d13097e189c30e87290e4e4d9433d8839116208a4661847d10b2203c27886931dbd08a642e8d1f0e8a08a43498edf101e3a74216846b10f94d763a987510c4e18742418d81198611bc9978e9ca6631d4c3a8874f1a264cc499b933f1dc24d6e3938edca67f4d2401853378ea61d4430e86151d86167c2c88d06a6631d4c3a889af0c5e19d49989335991a1982998c46708da3a7c997c3fd10b70f7c1ed885aa6570f7c1ed83d5079a39bc6c981d3283d2ed620e87530ea221e431a863117694ca611881eea6470b840ef531d89122fba98dc61d0c2a13942cf4895a746225298cc2f7225f0b7c16c51278ea61d4468386fb19053c260e98eac9d971b4c35b4ec7a856078275fd38303c13af613581dc9b1f361c3938d8e9d7323643834eb7852207ea757c46f115d3ab6a0d83ec83d307a416d4e95805603a2746d433104101f602c816300fa02f273fd3a3263d39ee2c884e29cef1d4c3a786d30e4e1ae44d888bf26c9399e02584609cbf0754996485987be0f6c400885907fd01be023806e8f07011c3c14e47817a12a26f9cdf70e4e37ca721cedb0e4e3b5a71fc48908b938de3ec8e35a64207f2718d33903f933f69908cfc982f118460b884e9c5b1dfc4204e2998b623ba70dc231040d38562118e0c9c2351342054e0d881631fc41b4e0988465072702c33b0de937f62df85a49bdf004c1fe4ded888610642bc86489bcb0b143424de1875a06f26eec57d0aea) (ReplayFast.packedGroup 6 0x75451545b38df230fa0d3c1d71d86164430e86150b3e00c401380331d3a189c23e87550c5e1d443118edf0a2e13d46598ce719ca11bc2348a2704f60a0c5ec40278b663b7401881a7269216cc77086fd02aa1d4c3a786270c3a0f7c393865d0906009c6c087671dbe289c3698e77164e222417b80e91a924eb45148829019218fc6de821f0fca3a1a32ec057000e003c50345b38062069c9a486fd02aa13643aa87530ea2189c30e865d0cfa22b477783e508da1a8c23e84f107d216cca138675130618b233ec6fd10b219d433e485990b219740d386fd02aa1d4c3a886270c3a3b9c40786a308fa3a7c278846d07d21d9c41794270df22144316800108c5216632e8031034e4d2437e81550eaa1d4c3a8861507b60f34016872710b226ac4be89af0d5e1ac4319899d12d224f42a68411063a237c4c882011b8206fc4ac80ab1269216642c846d10ba3a7a596c21f03f52166316942710b221764078ee690b305541f58e9e8cbb1c2c0168031034e4d2437e81550eaa1d4431383df10b219d43938ca513561974996826b1056196c2338473286e2c9c6c793a501ce015ca04809490b300c40d386fd09b21d4c3a8861d0c2a16cc36989af26ca20e468a869305be13c45ba82da8dfb00c40d393491da23b5c42c8ed50e161bf401648598062069c9a48ed71da2189c30e880f08fa3a6c23687670dfb1c9c76941a780621d3c30e86150b3e1bf47688ec10b2221640d38bd31c861f344d38728834f2f0437e8ec110ba164474181d51d8200c4394937d08ce13c420081a690bb3b4401894090022106474d8de70a3e347242cced30dfb1bf476e88590dfa2172394d32d10a24d949bd872908b921660aa8bc10c3a18542cf862707be0f6c0088009001e2cb4503847d04a6164437c8b9910b1217630e86150b3e2174762875117c6074c4d28e650e164d647734be380624d94996937d26f6214427884e30a3e106c244845d08ce11b42008e9e8dfb1d543a88be30b221bf46088ec30cea02dc37c835f19152f8e0aa8bc10c3a18542cf8b2d16152f463a78c0a9783187430a859f0e9e189c2418bc117c62f4476e8be9181707544d38e870e4e2fae5e98ee097d34df427894431dbe13e46f44bd18c4e18742418be917a235fa5f4c6270c3a120c3aa875117d211cc5f5937d134a194c4d04beb89e2510c6c584f91abd2fa63aa8981196e1d8433a804b1b0d2f8e1ef83db07aa0f347618d2917a3012c239846313024d425e0c6270c3a120c3aa875107be0f6c1ea83cd0b223b047618d2908e61d9c37c8cbf0cea3b125cccec308da3a625c1c4650e531224394841a965b1d543a983df07b65024004800f194632841298633173122ae23688ab08c5291e5968b8301fe291a253c059094d2ed6313861d0116120a5c7cc8502822c825bec05d02d52dd61af8b1b8b4a13b2503c3df07b60024a048253140d2b8e4068e3a82b7056c7724a1b943632f240fc7510ece32e437d881e8e871d543a88742944f0f7c1ed83d5079a289c2398d7508da289a563c311022929ae0e9868d144b1f5c0ef4a1b8ea61d44661865517a127b6028846492f74d4422e415d82ba19c24bbc41d07d922d627a83ec91131d4c3a789b10e4e3b9243cd42707d921663aa87530ea232fc5cf863319851fde2038bc68c6b18d40ee465d8eaa1d4476b86750cba26ac64647cd816e194c01647b985be13c435547af84d621c23c7c1d526ea4dca3b5c72715c51cae29888888c7701343dc45b39dd24d24762456f8cea124464c44bf8eaa1d444be897b0ca625da203c7550ea2324432a8c9482b31abc2034155806204e60aa813926923bd4772810f083a0f6c1e685b3097e501c18e8c3302b112fe0aa85b31d22075420e84bf021e12249a8856e8b67055420e84bf1dca043c20b84890ade213c414872b1dda081c33a863a8273107445a841d08320554087841d097e105c2b7885326f63b3c30e86150b3e147c09c886f1c9504e6313861500ba0d7c0b5816909523b943aa875301763bb41348675027232f22b7cee50eaa1d4c313861d08c2012c0288d931c963bb433a88a108fa32f225fcee508ce056c64787b484530a0c00781ee82b318bc3aa87530ea2189c30e83df07b631646298a6b0caa194c1258bc1187a0a0c241410f82aa3b940aa810f097e00c40ac862f0c6218dc20e83df07b63a440ea942d0c5a225c9aa8229082e094424484310cbe1e54230826b051a0114028826906be392a218c467164e056a114c1d5285a225c6918631016e17643a28bb50b5e08a46ab800b03de504413582830f9a197a114c1d5111a4e8c2b78637086221f43ca81fd11e20e6c3c7410f897e18c4317863702aa1d5431383df07b6092c3d7810f1dca08a4a208a511aae006c4f693a501d1043e018841d0f5e106402d84bf0c5e0f7c1ed824b02b2162431b86310eaa1fdc021803f0b662e24a318c2104522b1c08781650ed51fde01887af02aa189c30e80d909062c9c1148ee48f5f1ebc0184229897e18bc1ef83db049618dc31887550c4e187423e822917391ebe20e86270c2a12a420b46dd85221e5225fc4bf0062107420b86310c5e0554313861507be0f6c39584a9040e016c12980070eaa189c30e83df07aa003c0f2848301d213fc3da8d93160e2f3c0318a1a897f00c420e841708320554313861507be)) (q (ReplayFast.packedGroup 6 0x203c77a815b0d461abc98d8b02811303ec30a83cd037e06ec02c800700f2069c01387550c3a0f545c484ff274a00240448df702b6355c0908a830caa295a03cc6270c3a01e205bc0fb0c2a0f340dd81bf00b2009c00381a700621d543a986270c3a0f7c1ed83d51de21a2c0bd93491dea1b4c76d864b0c9200cc106841d08fa3aa453583ed1cde509c9b5862d016e24620bdc0271de2069c07d8615079a06ec0df8059000e18742cf835f02d22ed405bc61d07aa13fc0078089016d01d607d862307b604dc2de80fb0c2a0f340dd813d034e009c3aa87530c4e18741ef83d500ea120c0d0868b0e2a23943e5817b02fa03b407884731506298432a8a570516078c3258c3b1495068607d8615079a06ec0df80750c4e18742418623034209eca0280130ff6289c28e8c1d18d229fa13dc1a101f618541e681bb037e016403a86270c3a120c2b388c504f516c629888848acf009c6c9427b834e1d543a986270c4611cc283801303ce002c13d864b1bce11540aa87f68a0f03ec30a83cd037650140df427b834e11cc02582df00621d543a986270c46004c0f3800b0c96115420b848908c221343cc934b01ee04841f78d3c834303ec30a83cd037606fc02c80750c4e187424185bd027a069c01383df07aa0a2c05b871511ca1f2c0bd817d03420b7c00381a708e6009c739827103c2295c3ef8121284e355c1f7800d1d5106863a987510d4a009c77840b78eaa0f6c1ea86890d1a0bd405b8bbf0cb2307a05bc6530caa2ef203ac5bd01f618541e681bb027a009c02f817d0f96239438a86890d161a3407d8615079a06ec0df8059034e1d54311861d07b60f5403a80070022003c28e82f5183a194c61240758c4e187403a402d81f618541e69461005a06fc313861d034e217403cc48300eb4e9423e402d8c4e18740d3885d0906017c05b802d0caa009c3a7874504f601e403a8a45146e29640e183750b7a05f404387c90f964ef44e0877111ca0af426180cd0e2a067c0d083c30db2208203ac07904f6189c30e81a710ba120c02f847d016e00b432a80270e9e1d140e383330ae601d4283819f0342159c2d883750b7a05f43e593bd078619e441045b1959e021c4ea45678342067c02785730666071c313861d034e217423e83e50906017c3e6802d016e1d3c3a282bd098616c4052846110ae159c3c483751242000a2b3c5bd0b6a2bf41f88b168a0f0f9402f8b3b157e021c1ba85bd13ca05f42d887cb16aa23941f887150d162da203ac07904f601d2042c7710f9101d6313861d034e2174241807500f6189c30e81a710ba11f49b7848280eb189c30e81a710ba11f4241801100be02dc01686550e9e2b3c1ba85bd02fa1f243b880cd00ea27da03cc6270c3a069c42e847d07ca120c02f80b7005a195401887530ea21d3c03c808f010a2cec52c89f701fe16c45ef8bc908220fc43518bd7017e2f6c052868b1b8909ee30e83d5027a4fec313861d034e217423e802704f6203c28385670da63bc22b3c0310c4e18740d3885d08fa00cc0138eda8a0f00c49a480271de909ee09e802d0c3a18542d085670a0e1a2c13d80510c4e18740d3885d08fa00c43a788d30b260fc4674456780a203ec01886230c2a1ab42ae841b091209ec29888ca8a0f187409e86150b4200b4013874f0a0e164c13d450796462a5c19985730a0d09ee0138ece834f3b94013c0310c4e1874013803308fa19f42b3827b0ece1c9c7709349034e3b0c730859103a61ca213dc031004e00cc2b38e9d0eaa1d4c324841d0c9608343a8861d0c2a289c13d85a5101a003c73081d30c5a50b4a13936307da077c27882df0d561db213dc031004e00cc513856704f6165c22c8ae3001e39842c5c1d3268d09ee01880270066159c74e87550ea6192433e841d0c96083413d875d1cc22fac5e887530ea21d3c393862d285a00b4684942726c629ac1f681df0f723b7a13dc031004e00cc51385671d3a11a4237867d0eaa1d4c32484450c9618bc3a783df07b609240eb81a71dc21c9c05b802d04f60a0c5f341a78ace00c49a49359034d159e33e86270c3a00c4013803308fa1d543a98649088a0f7c1ed864b0c2a2174393881f0492159ca1b8a272692167c5cc8591050621622b3c81f0cfa189c30e8031004e00cc23e885d0e4e1d543a98649083a192c10686150ace1d0c2cf93491d4a3a3c1f5882d105e4c8442881fb0f6211722b3c81f0cfa189c30e8031004e00cc23e885d0e5e1cb43aa87530c921d443a283df079a162c2cb86f9197e330c33286770cc62fec65782a70176104404e8b5d196a070c0d585670ee5207e33e86270c3a00c4013803308fa2174393875d103e2f4c735485d8f9a1d9a42cc7550ea221645e68be50ca62f8240fc889004e19f4313861d006200cc23e885d0e862f4ca1b47438eaa1d9c3a1881f196e09543328bf89113074c018802700661d543a98649083a1644444934917aa3a62444c1d30062009c01987550ea6192420e9437283a3a9242ec67d0c4e18740188027006611f43aa87530c921074325820d0c2a167c9a494371d4a1d9c1f58df3106a4e0c0ef932305be1fec777485984d61d543a893250e8519f6013803100663a7c0138edd0ea61d54324867d083a399443986fd83a6506a33ecedd0062009c01987550ea6192420e875d1d3e3a2c0ea8bd48cbb) (q (ReplayFast.packedGroup 6 0x1d463d688408e9f004421e8b2707fe106420b847b098a15d42f783d48e8b0e8c2f6816103751d0e2cb84648e5f0b2460a472d85e20b5a394c6c3195919f632a867c8dfb15e437a46d98aea13942ae46098c02181c30486fb072235aa36bc54f09d51b561a2884a8cfb0adc33d46778be20eac362873e8c570e1c39046278b0e0d1c09d46238aee161408c461d85de0b5a30ac587026d175e2ab841a8acf32ec09544cd8b82171c27644bf8132024c16480e6886308ec1848208804f009c6984407804e2ee21f1c02709990efe01383be87bf009c42a43db804e4f921eac0270c550f3601383e284f74e141f641a7971e2dc20adcc2914ce03b456e415582862bba09cc0470ec9043ea1388b8806300c439c407989e20b7c34c4075801e0262019c69909c221a445c40319c52163a016c3ed2856077a013c6270c3a009c33e8482804f009c01880750f6a00cc43a802d034e10c430e83d5050619da019c031004e01d40ad8033034e3b6c2188d5707be0f6c739825300f2074c08787d711c1043e3aa875102a901d601380751d5204e4087827b1d220754a0e427b8272043c01380751d5200b401887550ea618741ea827b1db61924222875d079a09ac36a85d684f704e4087802700ea3aa43aa862f097e0fac9a5827b004e39cc09c810f00ea3aa401681a707be0f6c1068253195609ac2eb8407006e1d6225fc62f0272043c0d3802700ea3aa431386230ace08c422a8873097e506a2b3c0270272043c03a8ea90eaa31fc13d43cd804e1d543a9864b0eba08346558e72827304e43a9898500ea009c20e941d1d5101d6013803100ea00b41fe841d00663b6c0d387550ace09ac0f7820d079a260c30a46d5901a19de9fd880a8c2b06847764567834e1d541e689831b710f360138031034e00cc30a427b84f618cc4c1942c84f724e4a164075834e009c0188033164e1d543a883df07b639cc129807903a62e745cf86550ebd00b60d380270062189c31183df07b61b5436b802d1d5200cc5938b91002609ec07486770276159a016c0270dae364c02586d5034e1d543a983df07b60f541e680751cde002c6fb8d57005a1224230884d26960fac676841d0df900b601680271c3e00c420d94070a3e22bc7674075804e1b5c6c986d5034e00c43aa83df07aa075c138828b00ea2f3c0878cab178e1b6431984451db51b5e36a8027002200240078ea91bee39cc36b86d9021e0fac41a93832646077c3e28ef0821f009c3aa8753083a043c37ec6491db51b6601387550ea6083432580788daf009c0078e730012355c0088ea928c61b540d387550ea61d446618cbd150a19dc09c865500fe107450e801919551b56013815b00221ed2355c01108f919de3aa87531435055632c8657176102262f2839d27ed00b6044802d01f6069c01380310eaa1d4c3a8862307b610c49e28d571bee048454c8653153d022601680270ea6189c30e808908fa3aa44c28139083a507209cc02700621d543a98649192604e476d4089804e00c40198edb005a069c3aa87530c4e18740aa8483011232f20aac031004e00cc76d81550cee00b40d387550ea608a41068eed034219d44d44677805a01d433b867d8c4e187423e867980222c2a33bc02d034e009c01887550ea61d4465e8cc30caa39cc33b864b0c9200cc106841d19563aa233bc027034e00b43aa8753197a18560448eda80f33b6c6ab82231ce501d60d387550ea6189c30e83df07aa120c1458a1a805b03ec01886270c4618741ef83db00f200b40198b9100220034009827b026e120c07480750acf159c2ebc1a7004e364c1388e728acf1d5452b89f1179e50e45bd407580f200b400880270f6900b6016856700624d243a787530d8e147c0138ef11d52056c76784f510fd00b601680750ace189c30e847d034e009c01887550ea61d443a28d231dea3bc4754815b0da61b5c36a8edb0c961924222820d083a355c1f5882d284e1dec3168023130e24ac4c182bd09861c4c38885998bca0e743c445678ea61d449ac86a309e2009c754815b1ce6141e37e83ee84f700cc42d41a1a75a20a4623407980f2001a0bdcb0516b20504631407980f201d402b86270c3a120c0d380270eaa1d4430a805d1c9616943da805b1b96064c5578b5916b62d740a386551692096c59b40b795462ce40a38b3480f318741ea941127f501d607d8615079a06fc0dd805900ea01e400380270ea218741ea8bb5171202dc0ad8a8709fe37dc09080091aad02de30e83d5002213fa03cc07900ea03ec013862307b604dc6fb80b70242355c0068506816f00c401980271db6069c3aa87511536022633a8eec80f301e407d8615079a06ec0df8059000e189c30e847d00ea03ec0d380270ea2188c1ed815b1d5204dc6fb8a8701da04841f78d57105e0024005882b1b2639cc138866080f301d401387510c4e187403c847d02b62c2203cc07501f618541e681bb037e01643aa8751164a069c003807917222c2432b8acc80eb03ec30a83cd037606fc02c802d00ea0dd405b808900f205ec1af816880eb03ec30a83cd037606fc02c802d00ea001c03c80b701121a24013803102f6068401980110bae3b6c3da815515e5068609e80270c4618740ad8ea9160a17642d7871511ba21142cc84d91bee146427b8b0082f7009c01887530ea2187430a859f2692) (ReplayFast.packedGroup 6 0x18941ec81cb07a6187c1ee83cb039e03b4075802d1ad2002c0f38d271836048428c8d61022e147c2a681771aed21e600b8bb91ae60f640e881cd07ba073c4e68a3300322b0c5de828d177e0bdc10082491ade079c0fc8d5d15ae1fac0778878977f073c0e68a3303962ab408a8adf01fa35825dec1cd03962ab40e889cd000a02f45e08ad0977300340088d2707960f741ec83d3002635a45de820d04262ee46b74bbd801a00446938d5d177a04845df4bc1814635625dfc1cf039600446b0811505ee00341f281db0ff621545d88e30977b00340088d27002600140ed83d903a2072c1ee81cf1376292451f8249004a1dec3ad809f0f6235625dcc01107960f741ec83d3002635a40fa86291772088c6be86850c992ee66ae81cf14922ed60908854976301141ec81cb039a0f4c1ee83cb039e2ec400980111ad209246ae8d271ade084c5618b2f149204fc09080eb1aca35845bf816305a604525d8c0450c4a0f640e581cd07a6187c1ee83cb039e35d473a8d3b001e394c1248ddb04262b0c5978a49027e04840768e2b1c022e540b282e7022d23fe19e88fe975b16542714b9f86aa0f325cec059035e0fd45ccc1631723171427f4b89888a105a5bdc03b0082135436d4563857a130c2c7455f8ac618442af4b758aee15625b4c3330dbd2d762fc81be96b72d6c16e8b55a7860e8c0de854916a92d6e1d4885d037a2d562f684ee9693082c10482d905ba0e84160833d05de0f3259dc57d0aea106259cc5a70b4a17a42a2841a8513183c30d84a8850f0a1c14483cc966f137c9c083ec966b127c2508abf07aa10e420c4529870614a255fc411157e37bc2e38800964b15e43774317862e082a591c52f09bd2c5e3d18834961317449fd4b0589921a023a8c5370ea12c0e118800b19de07c41938209074e0cd401344b98016287419f803b0b1a12e257ec25903d917362e6872095e70ec42fc81bc95df0ea41e6489392e2224c571c5c30e412b760f38206950f1094706494f845e07b447fc335041123ee47d892d150e23e247dc94f11f602ac47f494f81462a1c4a74acf85420f324d6c233067608224d5c25519dd25c64b889ad0df626aa566c4f50f69263e37d86ff134925565668acf12aa19a44c74acf8cca198c4a74acd932626b4333895a933b264c49b80a5120d25a64ce86b312d12b1e1d5873e957f0efc2f788010aea0f521f1c5e707c52a7e33a865e953711bc1f54a998be63782543c0a7014a249252bc00f050608a45038a5703e52a16746871494d716442704a678ce61932530c00b19ad295e1bb8a5694b300042378bad07dd295e16083cc948b173c27f4a37905a0fb2515c5cb09fd28a60f9833d03dd289e005824303dd2876005824303e1286e21783ea940f0a0c0078229067a07ca4fbc5750ac127c63e088569307002c118898293cb1c2c482c949123e018c48249b1906e209462349a98b8e0f524c1c1ef06fe07c24a0c233041112164a0898f0caa2642240c4850c3612024a3c947130624fc32a898693370a043ea800f070207ca4a3c9470cae194c4a44947928e19644d5497d8d921b3c4b3c5790ded250e2fa8740927b1dfc41a4919898a12a204bc2850302025a48bc42507d5244e2f587409217259c4cd86b513612426051890692030d0c08a48fd824200923aec6d30eba18fa456c591115923de19b82068ea3103c3a8810891eb074c0ea8019065e1e4e3c9822491c308f410348df89ae237616886848a57064c08580af0a561e9a469c6c50cfd0f8e2bb83e2918b0004457c49708c922b6232886509c5224e4d089ad0dfe25c2444c9350df624da43fc33706f121761d481130be606fa42dc001092e1e1e2328787015d21669e882e486f30b1c1bc83cc9097165c383481f8a060fb2407c2330c9d1ee619c820883b7076c40787fb03a6075402d805d00ae1ee442a8d991096202a3dcc3d9039607341e983dd0796074c3dc87cd1ba6388c6d08d69032605bc488480f800a185c0e881cb039a18a40e781d51bae016c02e80571b4e389c6b7816f11ee24440648193014a34e46ff8917007a045c20884a4901737ec69987cd83a2073c3e641db83a207340ea87f710161f5440f880f10aa212c42c81db1a7121660e881cf0ff61f3469948559ade1fec6b0484b83a207340ea80c911ee21143fd8dcd02de37e2422ce2702de375a407c7f7101607340e887d5103e18940e58629039e07544228e271bae35bc6ff8da7101e05bc08b80bf002e242447b801b000e244c009841108a121163e2882f8ff6366240fc1cd03a21f540e581cf03aa207c7138dd71ade05bc48489110242064c407481f839a07443ea81cf0f8a1ee43e6c00b0f99203e0ea8da71a7220360058ba08f7307440e787b91ba234d46cd8d650242032447a47b9839a073c3dc8d591a5636540b7812112111ee60e581cd032624443dc8d2702de34ba3dcc1cb039e064c48587b902423572405c00703a61fdc7118dd303aa393c1ec81cb039a0f4c1ee83cb039e1f146d087fb1bf6064c488890b02de04846b480091a6d1fee0e581cf158d1fde0e581cd0faf0d7c0b147cd846200ea3e2c1d103961ec23dcc1d10396064c06488f88f6b1d9c1f747b1854602f23b9c06311f91db64a1806712011d9e9c084e08ebf07440e580bc8ebb20fc449475589a61a023a9c10b081e)))) (q (q (ReplayFast.packedGroup 6 0x524740408587da20b441a877b0f46009407b82b906da076452a808d14e616ec25e817d010a034a091c1cf0396028451f81cd14662ee40f380d1027e027c00281d11b36048c12583ed105a1dec01282130f62389a125c1d1000a072c0e780a1147e07345198bb903ce034409f809f1b3602f405f85b701e2297c1698a69072a092c0be837104aa2952125c1cf039628fc1e587c3289606ac2f2894314f9048e0e781cb147e07345198a6d071e0d9c09184f10b6e13dc0be8e330f8613aca2582dd0356179433b8a7c82470fb441a87a301ee0b7c16d40d1839e072c51f81cd14660024007800501a2048c0b18a6d0282092a091c005001e002406881cf039628fc0e68a330246059453c81430497388c0ed827b0fc5048e06881cf039a28cc0ed824b024609ee078827a82470f641ee81cf14be0b4c0918dfb1a6620bc13193e8905f073c5248213041237fa091c1cf14d2076c3ab877926c6048c10687e31a6e0824727821f05f639740a48e688fc7076c3ab936303a2073463881e108ce0be6135809a824700940ef8d3681a3076c69d8e5301a2048c1258e010eae1de4012820d042639d410482f716f2147c20c8e930a6e0c4c751424b839e073451981cb022e04541738a7501e20b4c52f4123839e072c51f81cd1466058c53681411c5503460e781cb147e0734519816514f2050c71540a183ce00240078bb90396073c0508d3b024200647008117022a0bdc3fd851f1a760484700862507b2073430f83dd1cea09240bb8ac31d2603b42a685191729028600281e7001e002412581cb039e1f8c00c812301da0fb4416932101a234cc08a82f710aa028417c931f1a7103460f38005001e002412587e30032034469c885505f307440e588790396073417c40d1824600140f3800f0012092c07580ed07da20d49c181e106e220b499087e30572006419781cb039a215405080d105f301343eb8d3481a3345c0e080d10a460f0c17c931e814307440e5828d014202f4695414987b20f4c16c82f50dca193a091c00503ce003c00487e305720064197824b17720f640e581cd07962ab441781491a66282407f81231a720c7442a8af7042a1ab4361809f15f603443708a37a7be1e420a4c82f0c4a072c0e6861f039e045c28f814905a62b5c0778af507da1464416854d2666103469f414983960734556816315ca34d40a48854941307340e58aad03a2215404f88798f6234aa42ac1db03a20734001875718e220d49b1846707da026c077826b03c120be0e681cb155a073c08a8adf01fa34ca3f1c24b03b60f640e581cd07ba073c0168b93155a2b0c12487e30402045456f80fd0eae027c3f28d988fc707340e58aad03a202f456880a31a560484417424b87b207440e581cd07ba073c69b8121003237ec08a824b155a2b0c1248201017a1b64568424b839e072c69b81211bf6045400c83d903a20f74075824b16fe2cfc1248201017a2fc436cc0a31b41092e0e781cb022a0f640e683dd0ff60b4c124816317162cbc0a08e2283cf2ee41ec81d1039607341e983dd079635cc36c824b13ba2ab453b8b2f1aba03ac0168b3f03ce35a2125c6d9177235cc00281db07b207440e581cd07a60f741e58d5d04960d2442a8163139a21e46b28a771a4e05240058bbd0ead092e6ae86d903a2073412589cd141228dc0758a0505a62802125cd5d0db22ee46b983d907a60f741e58b8114ee2ed46b7824b177e21e417b8d2703f2002c3f18bbd972635a25dac6d914ee35745dc8d7307b207441e983dd0796073c5da8d270f9a010c6b4802d177a08045df4bb583ea35745da86d897274d2c9b183ed01de077a53bc1d1039e083400c80431a4d1b660e781cd0db228ca42ac005039607341a4814102c6359236cc24b146e073c5348bd103ea185c3fd88550626363453b86d9172529de0e78a77083214dc6bb4b9383a2073c1258a3714d226ec0e58a3f1702296c1008043177235cc53a8d5d0a0603c45e98014946f092c17b8b93039e072c17b81151ac22f041258bb91ae62f2411881e71a4e3574090802514be1dec0788a369793073c0e582f7022a35841258bb91ae6076c1ec81d107a60f741e58d691aba00b44dd8a3f17a2040c53b82e714ea03c40ef87df0eca027c5e48d58805b03b4075802c979300143e24bc18396073c59780fd1491092e1258d5c970300140e881cb1791092e0e881cf0496010c6938d6f177235cc31283d90c3e0f2c00a8bcd17022f3c524821f1afa2f5c18e864f0dca2f025ebcbcf17a2092c0e881cf00862ee400a8d730396045c1738a750a0603c45e9cd8905e2297a173c6250c3e0b9a5e8c1cf039628fc00281cd02ca29e40a18d64979f092c0e881cf0086349c6b78bb9002a2f3431281cb0c3e03b407581211ac2045c28f8bcf00322e540bb85190a9a35da5e7c62503a2187c5068a0105e214725c0c1d1039e2e04534801914092f365dc8d730c4a072c30f81cf05ee04546b0812105b20bc45e0c51d1b12140c53a424b9ade185c1ec81cb07a60f741e581cf1aba2f0417b81151ac20bec6c682d903ce092c17a86e5178f1d043644bc1841a00140e881cb039e2f044dd8a3f178e2f2614680a3017a35625e3cbb91ae60f641e983dd07962f1c693800b1ad207e43f587e3284e4d8c1f680f103bd2f1e012939f03f12f061068bb91ae6) (q (ReplayFast.packedGroup 6 0x4fc431781591906190462f84c10ae21e220acc1cd15d2187c1e98721190a16f40e58b4b0bca073c53881d114161d1c0ed81c10d5e15cc63c887d0dc6130425b870b18be056463684111d61163e0e084ad1166073c53881d1141618941ec84c30ac61e2431785730dea320a2b2c1cb169617941ce81cf14e2074450587470c4a0f640e0832f064a0ccc1958b8d186a320c60c86431902130c2c786f50f961ab43618c75277e31e42b2889a8b1f18bc323858f18be22c42b8887c8c8718a41ee864327e1049630f83d30e42072c0e68279034e27745748c850b7a0dd45a585e5073a073c53881d114161d1c30b81c10c520f743428c81057a130c3318c6d094612a404e89df104620743c487712896035409281ac93bf15a42b88c790822317a0d3c1cb039a1bfc37d81a693bb072c0e686f902ab05545a749bb83a207341e983dd0516015c008809291a735942398e3891970cd418e487f8b8a4fea43cc9fb13bd1d8e3b184e090ab47a40c990a090930d5416d482f88462fca3f1c33f0b0204ea3ecc56b0d161b7a3ebc5c503191f3e08985f30375023e0478a448f970d0434f86f68f93013400145158a2614541ea47c783aa000a3e2c0511195181602786048f0f125c14887868f871064263841a8f6b1c7c1be87a385da0b6a355c09b0122170435546a1887a1062302c49726ad17fe002940a8b7720c49bd82f88acf17e439f450585e21aa2043c087017912f6152829d07990ef60088a9c87770b6c19a82dc876f0e7c0f9887f03e10ece028849118064d3c3a142f989ee1382173d32d17864faa13dc43b0c99092e13881dc84430884023804d1ac908866ac80491b35079e28f811683b313dc3da40338e1600ca0d5c41d033f0834327417d8e16140c170869882f338bc2128d3481a303440228051009e1fdc6cd40d181a207440e58045017a1f14025805102f21fdc6b2417987b207440e581cd07ba073c3ea809b012609ac12a80090022058c69a82491c56389c7118e39042611b44f48a4b003632aa068c1d1008a072c05f848908ce162406841498396073c5b941238dca1a92068c00112f502a6428845c813f1c2c99a40858c4a185c314861f1b5e13dc6da402d8c4a07440e581cd0c3e073c0028bb903ce003c0048085139a26ec4ee809f01da03ac5068a010a3a1a7c350868914262854199857306ea16f405482e702ca28440a1817d1c5634d471187c7005a4f7c11186e2815307440e589dd039e26ec0e689cd07b20f4c1ee83cb022e283c07f8dfb1a663804016820d0446193c6cb409f83a2072c04289dd039e26ec0e689cd03ce00240078bb9000a0f641e983dd079634bc68c8ddb1baa027c06882e7015228346e685b70ada04540918179029206a42f288d3142d05260e881cb13ba073c4dd81cd139a070409f81490fc60cbc110836d025605fe3bb947082f31f3c3e893bd0eee05fc1dd812a82470ecc1da856702fd03460e881cb13ba07344e681651422050c6e840a987b2079c1e983cb07ba003c6ea80091a5e00140428bb91bb602a41098dd9044207440e589dd039e26ec092809f1a3207344e681c105ce28342db80d10fc60db40bf87cb0786067c0ec40d1839a074404289cd1772027c1738a0d0b6e0f2c0e589dd039e26ec07e8a05027e05e43e1944b009e234c50b85e5073a06aa054c1d1039627740e789bb01fa28141e983d907ba0f2c6ea89e70292092410080bd13f202a46ca409f83a2072c4ee81cf1376045c50780ff1b99021600281e7001e002404280d1013e34bc00c83d9039607341ee81cf155a2b0c12481230402045456f80fd1b99048e0e681cb155a074405e812315a1027e0f38009010a34bc068801907a60f6400783dd079637545dc8ddb000a072c04f8b2f049205240e881cb009e07663d88d94813f376c1e983d907ba0f2c6ea81d103960734314861f0292027c09f8d951ba202f40b181d9195609ac23e809a83b307440e6846704aa026a0a4c1db03a207343ab8c7126c6119c17c81dc81a3079c0428bb91bb6073c0e68a33039628fc068813f028229b4002814903b6074412a809b08ce31c20a4c1cf039628fc0e880bd14b6048e0518d9481a3073c0e68a3307a6079c1ec800f07ba0f2c0428dd5001234bc5dc8005024616dc0684123839e072c51f8ddb03b60f641e983dd07960fb4416934b0ef61d5c012809f042636543e28dd881a3079c00783d907a6187c0e780d10d120bd438f8a5f0d2229ea068c085039e073451981790f921dc43e388490f86512c06884d91ba2072c51f80050a0a17f4302812303560edc0694123839607340b28589039e28fc0ed809f014a4d5a068c005039a072c0428dd102ca028630b861f0b3d02160f3800917720014312861703a2072c314861f039e028451f80d1013e02145d887b11b5d02160e781cb014228fc0e68a331772079c068813f001e001404287d71c4502160e781cb014228fc0e68a331772079c068813f0012001404287f71a6902160e781cb014228fc0e68a331772079c068813f013e0014091816502c602142db80f114be0b4c534839502920dc415a817d0f861f24a258771035617fc0694149839e072c0508a3f14be079c00782d314d20e545dc81cd1466034409f809f079629540f0808d0fb229cc3bd84bd004a0ef410682230426179453e82090cfe) (ReplayFast.packedGroup 6 0x26c3ea89bb1c5500d604481cd006a01cc0a581d10396051c4e183f11572130c15e874d039e28b409283d30c52187c05b871f157a16bc1b4871104f20e447718653155e04ac2b68571156650ec556412b8396073c0e68a2d0c4a070440e878911d20c94199873515522aec3568cac816f02240e6803500e6052c0e881cb028e270c1f88ab909860af43a681cf145a04940e086890dc22af42d783690e2a239443e856d0ad215cc5598ab515761a7c0978aa704f20cac3044089806a07340e58617079617643a0827880e700d40e581cd00e62aac0a281db268d01ce30f83d30e4207440e680350286272c1f88aeb09860af40e5871104f21d1c03985db0b1e04940e081550b5e3b8c77586550ca619d45648ae71db2022435783330ae61e2443e8713119e1b8a044c1d1039a272c4118d55003600645728647158101ce0e681cb073a1cca01ac0730c520f7401a8685190100d60e7807314e20224641812b039a2ba40e88a0b03962d2c0e083d30c3e00d43908b8e806b0af42b9833306ea00d40ce819b032e0f0c291945b0ac900d61ba85bd09860af42b983330f1218340cc8195106603340b78034811304ac03981cf14e2073457481d11416072c5a581250c4a0f640e083d30c3e05fc05b832f064a0cac5c68c351832190c3608c8104f2130c2f281590e3e1bcc36a8b8f0d5a317c2de8571011105660e78a71039a2ba40e58b4b03821a2434f869d18ea2e3c2db856d150904ae0928d24816f01cc0d3817f016e073c53881cd15d2074450581cb1696049431283d903820f4c30f83dd07864fb4a38852328b605eca19878d18be04ac5c680190e2e31d40ac871f0dee2e3c31786410b7a12ec1158c8103ae130c32a80d7178a017c145412b80e6069c0bf80b703a2282c09286430256130c64041a783962d2c0e6839d072a09e43608c3482ff07340398ae903962d2c1e9861f06da0dd460c8731171d04ae0e78a71039a2ba40e88a0b03962d2c31281c107864fb4a2d943302f6317c36a815918ea16dc2b680ed0f12065c095417ba8b6148c2b884c082b31a2434d8b8f0b7a1c5205bc1d114160ae415e8b8d0c863202039c12503a2072c0e081cd02b205ec0a0836713c601cc2fe86070c0215b42b485710ae62d9c5b58b5316de02dc097827902fe069c25682b9057a2ccc3188b6c834f18940e5832f06562ccc5a1869f0da905fe31283d9039623cc47387350d5a1bcc344869b0dbd04be30b83cb0d7e1cfa05bc1cb039a0e2c1c88b450d8209e2039c1cb02f605040e889e306ce05641ec81c1039a0f4c0d38b3300320ae4197838f04f20fc45b6874d098605fc1c58b450d822dbc31980b728d6035c075879116864f7c3c686e300e61a245a340b7865e0ae400c81cb039a0f4c1ee805f00c605bc05b812f05161ecc0eb87f300e505fe19782b900320f0c0bf85230b690e3e0ac832f03a2072c0a089e3057200641b381c10c520f743a3839102fe0f0c0b7852301ae130c1c741a7839605ec0a081d113c6056409281c1039a0f4c30f85170d8a0ed4192833306562d145b78b430c862db426186c104f2158c35686c316d6177439a88f110fa069c398c69d0e3d158e0e581cd02821b0413c81d113c6130c1b3862507b2070428086f5195a069c5b8862f0d123bcc38a88e311ca316c43e87310ac51b0630b83cb0d821cfa362c1cb039a1b141c8873384f21c4630b83cb0e811b861e9861f0e411b160bd814103a2072c4f1862907ba1b1415e838e8dbf1c545b846c582f605040e0851706ce14cc40b817b06ce04941a846318c520f7432293f08983006c260812f0b6b05bc06b451783961d343a58b6d0c862dba1c7c68516d905fe00c82b902fe04ba0bdc61f07a607340bd8721164105ee0e581cd156e0e3c0ac83690b6a2c7c19985730e9207340e889d303962adc0928617038218a41ee83cb1dc605ec39f82790bca145c31793f1163a0af433a87368a2f072c0e68ab70bca1d240e889d303820fc458e82bd098612b43c488d10e221b8a1f8c62907ba1a120bdc749039a07444e981c10c521ab40bd862f0dc2234425682b5057a2b2c6858b1c82f71ab40928ee30e9207340e889d30c4a072c0e086290c3e0f749f88ed9163a19d415e86310ca612b457c817b11e6234439986df0fb209e43448b1107e2145c16e86c509dd16d61b487490396073455b838f03a2274c0ac81250c4a0f640e0862907ba1dc413c8ee30f6e4fc437a86f71db22c7435686890cea0af439988ed11e650cc2568715065616d456c869f16211ede0928ee3039a07444e981cb0f6e2c74329865502f62b2c4118d550036006457c86471589208e0e886290c3e073c4118647089a4e9c01d482383a20f4c1ee81cf008600f41238c488f6f07340e889d3039e190c3208ac5008600646aa47718c2e0f2c39f81cb039a2adc0ac8125039e1b0435f8ae1023603f470e41258c2e0f2c3a081248d5f072c0e68b4d02862bb20aac1cb039a05522c7c1cb039a073c518814314791596066816f0255069e0a085bd16e105660e581cd039e290c0a08a34824b187c1e9872103a2072c0e6862904f2069c4ee8a0b024a056415a82bd0f6e342c6404159839a2ba430f83d30e4232142de837503962d2c2f2839d039e29c40e88a0b0e8e070431483dd0aca0f0c25688f311a24efc356858f1902))) (q (ReplayFast.packedGroup 6 0x7ba5b4c19302a52d9e027909096c308341144b5f89ea4df232fc65f03b92be657c865a80670b840194b5d8be21d025a9cebd04d12c1e17b8b06969f1b9425f86a50b921462512c1d314491ea602681930f524e4a5a6c94308352b2e026819315964e4a4a1cb4b0dca10444a186c694eb0b7c53a4b4b8dca04ac32782cf18c11ea63d4810a968f4d945a2c8bf02cd2d0e0258ff096231f3458848eb809e012c7db45bb91d616442dd44bf8dca1a9a0c1c183097d03de09082df01ed24f6217821f0aca24f447e4b3f850607ca599c6e50d8d2cbe2cb846289771a9c25d86a4964710fc3424b21879a12f41aec35d04d12c7e1ab828504d12c760c98b178e4e24da588c9831c3608c4193820903e20afc1d388ff07992c1e28f8166960723fc013453f8d9a1b1c29f841a95f7165c9e94af98e12333a57bc497281d2bd635486a306821bf2538c1d514e12abe0ed8aae95b3074c10a8ad895db17dc254463588ea09c431a4aeb83aa4e1a541c121150502be14880ae95d310bc6384a3f88de28fa4fcc50305c2074c4fc4ae7824203da572c46d09f52b862a5841a95bf05bc5834ad9a6723ada56bc4a1093e0f52443c4a1083513eea139355110e0faa216c42d09f60fb238ad42710d21c52524c12114912b460278cde959f1fac0fe4acb8f7a054a564c86911812b16a13886919aa0fb24a1c6cd0a7f0eac4a14443888614fc20c478384e21e0a561c4f909c11bde19d86f695830e8c0dd4abd8926211c4364abb8a5e18b441f8869142e138c22d93469573215c6ce4a3f947e4d9a50aca15018121be281886e956f09c475f4ab58bee06ea559c48919992abe28b8562955b1e649b34aab88ea4e22554c2710fe1163601d858d00812a9e41387b0954b13dc27a8fdc953b13e45914a8580921d92056d39d015929f6385925894f7140c17086e094f3084c53bce3703bd29d6384866094e71b4431f4a718f922232536c21503bd23de47b820a94d30b7c0ef4a5f823e03da52dc4231ecd295e103820b066e094a4d8c21526451f6e4d8840a8c6b18b4996942d284e20ac9b1863507d5197e3ed865e8f670dd43d947438a5e1d0a52ac42508151d8e2c980510ec5292e307861b09452926170850301ee28fe58b83ee947b284401d4a3b842a088c7ba4a3386261f9231ac6350cbd28c618986cc942f14bc2074a15817e0eb40dd4a138a5e1032508c133026e161401f4095812202542e793fa941f17a46fe4a0d8a9a1062505c21504263c82504c09116be0262502c3410ded28060e681d1012121f6211887c93f715d428e49f990de50b24fac313040927a62c880328b33070c2cc49e78e161c12330c1e10cc21f6e41587da93bf0f344eec3a705b9272e2118eac92033b1c1f748f590821032479c3af0d9123c61cf83cc91db0df458448e98a6e429a183c30712020822473c60f0c221472472c61b0c421472471d08f0922421a469d0d50da64332468c339026d22ce27588b309dd233e1d681be916716fc28e48b18a72110c20c489b906a0fba440c5c30e3521f62128f2090e320e434b486fa6c64d2c41381df07da18dc34b486386260b62419d41b11d5208e11e8040903b0c4416c481785860a9a3fbc051268d1f6621283ec8f9f14b444247cb8c5a2234a13937d07de116400147b78886150420c47b38fbe077a3d8c6d10d2d1e4616282a68ee311b422e47438e6e21ac437473780a2000a336c6ff2165191e336864721bd19b627a866c8e6b047c01242978ede0a5a399ce1107d91cc614681fa8e53111420c47178b2601443b0471587de1164270471386be0b6a388c55708311bfe23685068dc70d4c1e646e183a64d94446850710724e0c34c865903c11b7e38586608dab1f1c44646c588da2b32360c1d50d7f16449be46af90c6102a34dc5a3006919b6281905a8c8f13d427b90628c87013c44045998e8e1662320c39f173d021e0278a3a80f701ec0434631839223d2097c349025d12e611884b88c2b0e8452b460d83a64d921bac1d30ec902e61ba80b8878713141e1409780aa025a304c2a1040d093e14d8b2a811f0e04047424d849e0f5c12646078ae62da2301c2bf0d09180602887428bfb016c3d845dd86be2df22edc3a5122517661d487ce8b7b15fc3e545678762159a2dbc3b116b916d63e68b028b5f01743fb45a98af21ca22d3c3470c29163e1d2867e8ae3174430145698b12147c2774565885e0fb22b1c209041608bc1168ace8a2f0d4c17682d68983132c07244bb870e12b62e4872087e30bcc0f643c3898e0ff21dac49b05222fba1c7c35309790e2e2d4860f0b4d0c9627c937c857b14dc2064279862a0b62115c5c30e3d069e866849121cd06760fa81cb039a0f741e5809d05220a9c552419b84020a9a0ccc8270d31065e0e581cf022d05fe0e881cd13ea0194565417b83a2072c5b08a21014630020bcc54b09dd059e39386bc82b30bc428d41559c56189431481790297114401640898986035201ac1cb039a059c01a8e49039607340b38035011201cc30b83d30c3e0f2c390814b0e8204be0978cb90dfe331a0a5c6170796319c3a0812f98a21be437d8c6282571b9432441258dca192a05bc89f0cd9022630f862908fa0734241801103a2015c048826b0396059c01a87d51c46076ca16936310e20b6a039ce3903a2073423388d308da) (q (ReplayFast.packedGroup 6 0xd649e183cd037a03ec18f83030bee25944c682fd014e2054403829281af0e6c1c68399134e25bc498835f15e5031e06b895303aa031c14a418d81220d3a06bc091031a254a063c95301221dbc45380c700ae1304072898d095e134426b89811342199c33d865701ae2512063c9530122031c0c6c18d13420d3e26b8684818f1dbc453880327b2024406380d701ce4ffc07242b982820d9c1a740d78c3612bc26884d71302268433d86530c562692063c09103b6074c4a28bef04d20d241a98359079a031c07280e30c36134426b8a270e42251c94440c783a6000402f8a0704ea47ac949837306e24f040a8409183a607541e482a907a202444a980c712060b4416482cd17de24ec15c84b7126206dc5798111134e0e6c9298e89052a035c2dbc057115112de5f7894512a6074c0ea81c307320a5440180d727b2017c13a837306e22694198c57112350ae6063890305a226840488953031b199433389a7131a132c2fa84a881af26843a6894503a6200c3b793d901a6246c1b8853304ea09dc194833100d219544af89a31302269434e872281a725140e9818d0b9e17444d2894706e609da063c09112a60f4415481d5018e24ec16382cf128a2fbc4d080d31262028c1cc82931012148c066805f00c6019c48d89810b9e0632063c0910792035c06381b7037e16dc02e8bef134e09fc25b40c7841a02444a981d303aa24c405180c7040e425a0d4c01911de2432063c09112a60754154893101460e64149876f0bba08340e483d104fa25140d48da9018e259419187ef0a6506a613e8b4a818f2514048895303aa0aa449880a307320a4c3b780d7041a07240638da903520b4c4af836b03d70ca429941a9928a02444a98931073225bc1348365000a0ae206bc20d0122254c1e882a903a6075408881a903d6425c13e894517de034c4988da901ad07ae0488953014e028c4c689310bee044c25487c3010106a607d809112a60f5c15481d303aa25941c9832305fa20543f98225002e006400e890d12f2188c09d41118622080a06bc7ef01ad034e048895307922d6c57981bd134e174c2fb85f3103626344cc80d31235035e07d81c903aa028c1cc8293065e20243b7890d0fa614cc0d683230bbe2594088899881230f2404880d70e82269a06bc3c901220afc1618903058224ec16289a10e9a035c0de8931128a0a6c0e981d5073a1fe4002805704c225bc1b282b901f606a413c81eb1423495c92c872724a506a61e882a903521ffe0c3891a8573240c49d82b9121a0f5c50847f98792024415f82c312060b0449d82c513421d3406b81bd12620e744a287f901f62c2448680fd057225941b583650ffe257a584c2bf07920b0c48182c112760b144d0874d0122035c0e4894507ae0f4415487ef11de1e4c19885a713451e4e0e981d50f2523be00b801d278e25e23fcc5e5073a240c0e4894507a20aa40e981d50fde1fe44af83290a661da4a2587f30ffa06b411280c904e91fe61e889450552240c1ce832f121a1fbc1eb81a912364fec0c38619012a002409d41a98bca0e740e481d300c609d43fc93d928964fb40d48323028225943ffc2d312dd1fbe1b98371134a2c2448d432f83a6075400c832f057208941b583650fde257c4b7946505a61ce617e896481af25141af85dd12de06fc3a08365134e0b741c8810d05722432048c60f012217742fb87388123184430782c312060b144d084c3058224ec15f829b07ae0f4406b93fb00ae240c0e981d50faa024400488ef1ebd035e308860f128a24ec1eb83d10552074c0c6891b00c60dc413a87ff0a46035c00b88ef803204ec486449d920607543ea849d1235206e30783d127f51ce64c68bf1058201741148bf2896f0f440ea860f0ba617dc2f9898d09de26645f9818d1236034c4a9829b058a0afc4d089450cc61276031902281a712dc15481d303aa029c1cd8669052a20244038523103623bc069849d0e72018c296894504fa42725f9c3d106be13fc0b44bf183a6075414d9097092e494a5f7c35f00ba09a25f5c2d101c92fa61ac873e876f0edc16d4b938ef2084c5c9802497cf0e9c16283cc8c0708cc0f6860319dd2f962c186ee8a83150409d81149397074c4e54be38b7e15d42f383d487c70f8c1ff4be1809611bc2314bdf8b221c025edc33506761a921f1c40107c613b25ecc5ef095126a61ff83fd0aea26a25ebc43f19e21922590c21314d12af602c8b208f07074c3c14787809e2af2318c04f0f0d0ae615c863089730f5c25c40b98e9202e258fc055163d21ee006887a807f002406c803e97a70cf41244bd18b1205aa5e7c4f7222d2df60148a5696e7134c6854b4b83da2b740f74af9847a0822123c247001607c24c1cb89088a2d2a3e6cb7326664c842058b7d03f518264c187cd04620c9c13e86088c7319d457c8638979b1aec5e4c41d178b1b4432747678b221d9a5dfc4cf177d182630483cc9783193c5dfc2cf0d091d9e3b3888a977b05bc8994bb985be03e238cd4330e312ed637286a2919b14bc46647c58a5a12443e24bb18922063a5cfc7270e012e062988b80972b07540e99250971f07540e991de971b0b340734b8b8be21cea5c0c2fb159127b62c9886b10ae33844f64b7f8b220be25bec20d1b652dce339866e959316440b38ac909c52dc6090810896df11bc8104b6d8466) (ReplayFast.packedGroup 6 0xf341958387050a246c4c7901703a61c4c15b419b81220a8c063831106020c2c519805b03b6074c1af8353079a066c8d39291044e176405e8243859a057a113c1d309de2664298927c8337031c185830103b60d4c1e6835f012228cc151873d134e254c18886690cca26344d082d1156a17f2063c0910fca066c06382d706b2089c069c6ad03aa074c92c92530e7a034a113c965044e254c1c980c712be0c84048809d03aa0bfc40a880705260aac12e8944844f031c13182d683c7495c92c80d38e4e269a063c19b12ca02440e981d501a60a8c7268e51018e0b7206bc38324aa494453e89a4818f02440ed835301ae0e3c12a831f067e0bac19e8945121a24ec06382b328ca14cc1b98371134a095c48d40d381221f94048819b03c60cf44a980d305520aac1578249128a240c1bf80d90515034e0cd81d50122078c19e896512a60e4c04e82931012200c29193d9044e034c1ac82dc81a70cf4048805b03b6074c1ef894517de09a413a835300be0f3416782cd01a6240c031891a844f066c048809d03b6074c0ea836105ba0d641bc83cd128a0b3c16692511342240c13980cc83c725944a98393013a074c0ea893b055a0c8c14988050f1a204c11282fd0406089c19f81e2844f03ec00b81d303aa04cc0f1d125024224320cdc965012202740ed81d303aa066c17682e905e212f44a9839304860a4c40288030f1a204c9ec81e312760c8c112822705fa0bfc00b862f01f61ab409986f1121a268c07e82b084b30a5449841e38122076c17682e9097a254c121805b05e2074c0f1894504d20d641e6871d059e26944d083730caa09da121c2ad055624ec0f1894483372594048809d03b6145c16b835901ae090c4868259100a066c4a984bd04aa0d0c0f6419b83b60754149819b05520f3212cc243121a259416b80d712be0c840ea881305fe1ab412c83470572268c158c9310d620a562b389a684b3259416b80d703aa257c190881305fa03ec121890d06b2145c0ed83cd04fa07b411f81328487259416b80d706b2257c1908517012202740ed81d5038e090c25e83cd12a60aa413e8293128a07b43b7836b059e14cc3a689a08487259416b80d706be257c1908091013a074c06388151022201c9e8819b12a609544a281ed06d60d1417182e5134603ac346891b11da26920cdc3d703aa0a4c15682b1055e24ec4d08903048a135c9f840e38ace17e413c81ba81af0d641cb8395134e24c42fc8740818f0d641af81d505720bf449880fb020206ec2f989988123035c0cd851703360b7406b80c70122076c1ac8255079a0ba40f6822f0686243404881db06b20f3406b80c704aa0ba40f6824312be25141af81d50c2a038c48181871236018c0758fce8337024406383a703b6035c0c683cd032b0ba419b8afc831b0e9c176819b15f9035e0e981d504b2425c06b829510ba0c4418984ef133241ac85385312139035e0e981d504b2425c0c6809103b6035c835831105ba0d4c18383cc81af09640e985dd210224c46d181d5212e367c0c680d7018e02440ed819505760f3418f830112ca03f44868347067e0d0c4d1895f12760cc41b1836b12de09544a2433183a607543b493ed28e21fcc9e88813044e0b9436982fe865f074c1b7868d10b24fb215dc25903a61774840893106a625bc0a0832b123509660c680c7051a02440ed81d304b20aec180831106260f341a9896f065e0e0c39e89a7131e4a4c8d6885b032606442ee91f0865f02440c681db04b20aec18083cd06a60b6a15dc259031a035c063809103b6074c4b282950bba24c40e1839505ba0d4c12a83cd128a0c7c15c8815102251943f987fd27a20aec4af836b0a6609d41718e2500be05bc3ff42bb863e0e540e981d5067e0d0419e890d134624ec07e874b044a089c19780170c66240c32889a0852b0a5416e42b7977a47c214ac18d12ca031c04881db03a60d7c1a993c31532378457983cd18d6266430985f7134e04649f8898d0d6a0d1c4d086cb0cc64a4212cc18d018e024415342578ba21c7a0c6c0c703a607541ac83ad05420ebc4b785dd12622e3c4d38141123615c44c79258821b172c9fd40d781ae240c15a894504b2031a06bc0c7031a268415b82bb128a24ec12b80d703ca001a06bc0c704aa076c06b820105420f7c16b40d7818e095c04881d303aa035c07182490fda020c1a1895f12362434075912481af00a400340c792a6031c15882af1342063448140c792a6035c04881db03a607540638903021a24c40518293100a1e34409829506a60d641e6831f0572259419b83391276243400c822485730c7c0ea82fd05fe040c07e86ad133224341a389a30d62269c2f88be8852b254c0ea80d7018e240c086893101460a4c40188190ede072404881db12de0ae448d832b0ae226943a483690a660c7c14a83cc86570e0416d429585ba25bc4a980d7018e240c0868931014617740ea83ab0616269c84190bb02820cc44c7410d92a6035c0638903039202440ed834f021a01740b48bef070a0b741dd8aee821b075457989a7021a0a543328669134226342648aec821b2bcc4d3874712de076c40288030ede204c40c836705ba0ea40db81bd079a043418a861106c22434299835106660cac4c789a30a02257a1b3c1d5078e0c7c0db80fb06061ce21a7c0d70122076c0ea835f06a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x495c158c84f113e19c2145c0890122055c13980d303a6075492c826581220a8414d81db04ca0f3447f82b084cb0b7404882a10112055c13980d3051a074c18883130cfe0b6c1c082ef070609940b182bb05920b2c17182b905150b8e8518193234d0b2e0e982b7031a26ca164c88912510aee0e990a923e246b4949819310b50ae60e982b705721c2c85291a9163a4a5215cc1d3234a4a2c42a8b16856f47a438591ec831b47bc39391ea81a7076c06982a105360adc1e6818d0a2d0ade17482b186020b5a069c2db05da0bc411580d305b90abe14a929b254613e489a4295852a344489c42958a0613dc95d40d385e20ba417682df03b607541d38be7079a009c1608265045207bc5c8801302c612044a392cb227a4a7c28180d2852724dc48780ff133d09ce04881570546016c0ed81d303aa0b6c139925905ba0cd425e838105de0e0c928816324aa1c2c5c78935051725cc0a0891e84b30a94489825884e7076c3d182e90979096649b82a303b6074c0ea925904e612f419a833f12d6243c07e8259233909ce0e981d505de0e0c92892550e1626ca12cc303067e04520cac1d303aa28420abc0910112076c0ca81570f4609620abc1db02ae09661dd84bc83d7157c2ae8577082d055e16e83cf03a607541519253016602ec02d83ad0bda076c0f581bb02ae0b6c5ca802705de0e0c92a874124b21c2c48289b31322401433180970d56133c4b841eb8bda06bc08981ea832b02441d680890bda06fc6f0825702ae064414681d5054e06541e8827d058a0b0c16087d503de2b8c0098481128e42cc42d92c884af0c4416e41958122064414681d303aa494c42d9096812302240ed81d303aa02440ca8bef05b60b741dd837f04ae17b41d483cd0e8209fc1658259037e0c4418a925924a2494c802925712aa11cc39384a9098a262212cc19517de0eec04482db06fe076c16e825707520f34165827f0bda1d041ef826b0122074c00081d5035e057c18e925924a2494c802889308e619d4231924f109a049444b86df24a9095e5f782db06fe0eec16e805d0122058c12c80bd04ad096616480830515095e12b81d303aa0eac185830f24b2494c84b92570e4e256c484893684af0dfc0ed83cd04fe2e420cac1950111089e0e981d511f6428c84b895506261cfa112c1d304e506560ca822701220b6c149805b00ae0e2c0e981d504be08942d287410c36170c2e0828904ae0a5447d82cd17d6081c4a3925084af169430d80e50d0a0962112c1d30c2617a42f585e709d614a411280e50d0a095a112c5eb0bd2184c14a88fb059a2fac1038224852b074c0ea90a3212e2554167820685270b7416d8335032a089c04881db03a609a41bf83cd05920b2c05e825904e717a42f5825684b3074c2d287410512095e47d89552145089e16e85ed0bb207ae1c58dfd09d5065616e83a9078a02440e981d505ba0eac185830f171e496492992570e4e24dc4ba814110fe2482048c1eb0122017416d82e905da015c002819503b607541e6827d03de2b8c167822d044a1d042d285c10512078a112c1d508ee17a42f581e283d70f241e2809100ae01740ca81d504be0b7457183ab061608942d2861b0b820a240f5422583aa184c23b85e903d71a140f1c94712aa4b22048c19503b6075413487a304fa0a0c04883cd172206a41c58b5b05ba0eac18581eb0b4a184c2f481e283d7075430d828903c7039468581c791f6255485a41a982c6066e1d482dc832b016c13480d583d2001a069c1d523f644f451f9020818f4a9c385929e81230ba416d40898122016c063808901a6065413480d505d20cdc0f481f0832b024404480d30f46031c0ed819509790356069896f01220224063805b03b607544a9826904fa0a0414183cd07520eac18585dd1262269c0d1818718c2246c4d081410cca47f2069c089018e02440ed835306b2066c06980d5097a2cac1e6419b85a60d641a9835f00b6076c18a8305097a0f3413e81ed01c70b3406bc0bd156a030206ac0c705a60d641a9835f0112024402d81db01a612f41e6895304fa2514003800f03da1cf40c382cf059a269c4d086650939034e131895301a60e6c1cc825881a7031c19b893b04c6254c1568339121a071c19d89a30e960c7c169895f012202740ea8293065e1dbc4d285330ae20db448d4089818e02440ed81d303aa066c044835901aa0e3c069830524ad0356063808905a6257c1ac835306be066c048805b013a076c0e981d501ae0c5418283cd055203544a2836b24a206a44d082d1059e038c49d41a98caa195c4d285cd1301038e481895312be074c0ea8e511c9a0ca40d48793073602f407189a681ab0aa40ed81d303aa0de416482cb1276240c4d083290352130c11280d50a461fd206bc08906b2066c0e981d501a6495a044c19b018e074c0ea925301120eac18781e281130b6c044819b018e02440ed81d303aa0cd425e82ef01ad02264b7809103a607540cd8e511c9a031c02d809d03b6254c134838d01a6495c18a8305044e24ec156829310121dbc29181eb12be0dfc1e682c90596240c4d081a9011107ae1b181ea844f031c0cd81d503a6024402d80d324ae0c1413481db07be0b1c38983cd171e44941958285123605bc802419b818e024402d81db03a628cc185830105461cf44d3819b12de09a40af83df058e) (ReplayFast.packedGroup 6 0x4a9c23a816f1229031e0ea859723f63fc438582e280eb015c03a40b981724afc2cb91f6817316442c99200812302240ea92d70b2e47fa044c1db03aa0224048835f06a60d6411280b9032a0b143eb8277018e0ab412c83cd04fa0b9417e902525964a8c23a894705a20afa17ec2e501720244112835f011237f428242e5812208941af80890577170c2d2425984b20242156c1951bfa223a0e2c987122a25744a68989127226144958749038a0e74156832e84ef02e4048835906a6076c12783cd04570ba40abc30105b1031e048835301121a24115835f058a1f5c112819503aa055c13b80c705c61c2c900847305762452171c91f130e01a44a440c782ae09dc05c808901220d7c112819506a61a2411582c50fae0d640ed827d079a0ba46fe888f05b2031c19d8961132a1a3c4d740c783aa1c2c0638475122a480415dc16f2289055e0488157058a12241a4800103aa40a481082bb13cd0b262648de4858b0224048835f044a065405c835300ae0a0c007887f013109de044809106be08940ab868904ee0b146fe838b0b4a292c27586190a961bca162c27701720ba4145c33b05b109de048835f06a6022405c822502ae0654344822b09120a2c13b42bf927e1dcc48a428b83aa37f4447929f14b211bc345898684ef02441af83530112017c3eb891d03aa47ec0b7913c82af02441ac835303b6055c1e6825981720ba416c833704ba07b20abc0b9049e09f41eb8157011202441ac835304ee0b24145831d05b20bc411582588557075485d90b7216627947db428b844a02441af80890b4a02441ac835f044a09dc0de80b9049e09f404481570b1e0e2c0ea85bf0b861704275851f0a9a078c46f88fb210642ec85a83b32159078e0ea81e284ef02e4127827d011202440ab858f06be08941a981d500b60a742d28ae30b82030416881e282af0224048835f044a0e2c05c835906a6076c0ea8277079a09f41278157071e37f42d28ae30bb61b5c30d85c10e8a0b8c0f14157817202441ac835303b609dc1e6827d02ad09de174830505b1055e044809106a62b8c048834906be0d6411281bd01120e2c13985db059209dc0ab80b904b20bc40918227059e1a0a13bc0b901220d641a981db049e0c4c364886306820f3212cc08901220d7c11282c90bb60d640de834903aa055c46f88fb217642dc85a90b30e1625644d98669132106562e085a482af07544aa90b5032a248c0ab82ab1249089e17881ec832b47f40c991b682af074c00081d5125a055c491893325a647f425a81530f7e236c382865506e619f42fd827681730894048835906be02240e981d5044e2e3c05c9097037a09641c585db24a60a2c0ca8273233a064c49681570cd21e44492428b926e264c4ce80ab102e256a12cc09106be089405c82270692096404442738a9e0a2a12cc48903a6075484b8b8f000237f41c585a509d6186c23284a510a615343de8b69233902e6044809106be0e2c0e981d5044e0afc92980890122176c12a827324b20d7c5c782251bfa169427585c50b86170428f83b32496152c0ca8259131224844d989971296258c32c80690d2203c405c42bf84e607540e98091044e49641af8b8f044a0d24044800124a637f41c584eb0a3e0ecc925854b0346065424485b88577113c232427381220d240ea81d3044e49641af8b8f000206440a987bf11b61c1c0448745044a37f41c586d70329089e112809106b20d7c04482270e8a06f4121c3110fc9089e048835906a6076c11385fd04e60c0412183cc84e71f94113c09104c60894048835906a60d7c04481db04160c042d28207079a0a2416782cd044d099630c85a4844b02441ac835306be02240ed81d30c1e17a42f585ed0bce0aec15f822505b2099446b8b3916a20ae418083cd053609cc149895511be23ec84d88e920d50a4e8d392910a6e49c2132c091011217a42f585ed0bce0aec15f861306b20d7c1a481db171e0b14149838f04c90a4e04880890bd217ac2f685e705760afc11282d903a607541818305067246740ca8292858b074c0ea82c505c6425c46e88fa85c723740614225857602242f384eb012214a416985e90bd617b415f81d303aa08941a082eb067a1b2c164820524b2495492b890b12d21c2c92842c984c60242112c091011217a42f585ed0bce0aec15f835906a60d7c1a481db079a0894164838f053609945c742c983a6075410282c505a2030c47d9096858b074c0ea895524a508962f685e905820b3416780c304490afe308835906a6076c0ea82bf05d20bc41e688b304fa093c0e3c01303de0b0416682cf0186071a15fc35906a6076c0ea82d904ba07b419b83cd05820b3416780c311f6255411690b485770224048835f07150ae618986ce84e7074c497898b133e254433480ab214509960e981d5212e494c14682a7058a0b0c132919d02ae09cc4c9819505170c5408e427383a60754929849b014a492c48385d70329055e49b8157125909960c9863b126e055e331893281a70b7446582da81230994044809102ae09cc06981d303aa0a2c8ce9253212e0a344ee82a707a20b1415f8bf110b6064c8ef805d02c617149288721090a251c2f4891885170224048815704e6034c0e981d504ca494c14589dd054d0a2e14580890122055c13980d303a607541329097051a0b745f88315118a)) (q (ReplayFast.packedGroup 6 0x1cda2c7c0010e8515ee00088328acb0004417432580020c9204fc001013d158e00093348a9300049a340878002021a299c0010c0914ae000937c85cf0004173452980024d5a0d0c0010341148e000888482bb00040ae45178002371a1f9c00107e514160008cc48a0300049b044d780022f72268c00116c9130e0008b78896f00043ad44b580021d5a257c00126a512760009392890b0004446444f80024d921dbc00128590ebe000932c875b0004316439b80024eb2001c00100050e66000933a80ef000403b40cf8002033a1cbc0010ec10e560e881cb017d0e4e0008aca871f0f94314861f08f90e36111821f1c9d0e1e0008c70870b00043b2437380024e1a1b8c86926aa2e0a1b7c00112f50db62b2810f17090da6163825086cf10f421d8250805f0d0c01743638b0204d21b0c5c70a350d4630d8452869f17bc2ae433b883a193a198c46310a21e72197c2f10d4d066e1d1819a865b0b4409b432982421d42191c5eb09dd0c8618f88630b7a0bc44b384ea863f1bd437e83178afe13aa17fc2090582082a17ec71d15c6074c39042e58e7e19fc2f884ee85c70cfc16c42d18af6160427542b98d920ae4165c57914090b1618882d4857f0b3407442ad8aea17241ea41b9875204640dc42a985524c0c2cb92128553164c2c8921e85170e7c18e4105820a1e6a13bc057050609a213ac27d047e07ba112c139159d078e17883b6820b1e9408241db870213fa0eac3811455074e28784ec830f0cd4478414d853e2caa0a3c31b0411042e281893c81ef2de49c982f70f3e03dc16c40918b7e17ac1ea408fa112165c871407580ea02262c9859725d501d690885912409000604880010416000413182dc8003074c0448075011e06dc2c484ef09da15d40c3809103b6000402d82a3034617f400385ef038a132c25183d502be104428782cd005216a43248a568003074c0478075000242048f881d5011206dc2c484ef0cee02441898187025e063424b893712b6264c05185ef0952132c48340018112165c0ea81d3011201d404781b70b1213bc33b809106260c44185830105ee147c0c381db000239b47389297235a42a40c9810b126e24943d387ab07361eec46086bb040e051c1a4835305a60de40a683cd124e248c1b882a9059a0cb49f688f927b2018c13a4147811216240e98075011e06dc276818703b60b6c49483df028e09a448880570b9606220eac09106220bdc0e9808900ea023c0db858909de147c000828d025e07542cb91ad2152125c29541d581220c2c18081db05360f341a981d3011201d404781b705b60bbc2c484ed0a520c4c39e82cb23e106de57d91f10b2247920c3c091011e061c0ea830b062206da0eac08f0122061c0ea85f303c60a8414d81b70232076c40e82dd067e1b8a0f1c20b012107560de8de1062e06e20c3c091011e01d404481d31466159c09781870bee1f940e3c30b062206ea0e2c4c902be1a1411b8680830f0a8c02d895511be0302097d2930b2e47aa06ac9ff0a5e49d2048c08f00ea02240e981d5171e165c92c408f80ea02242c481db03a607541af85dd00ba05a4389838101aa504c0c3808f097a21742778090811f07540e98075030e49641af80890b1201740b48713070203540ed85dd28260ea41e68bef24a209fc0488571200a13bc2398677011e04bc4b6418786be02242c4805d02d21c4c1c080d503b61774a0983a9079a0a6c5f782c7040d024692c8591249901d603a809101ab0d7c1dd409180ea0ba406a809105161a92048c07505d202440ab833705b1024603a822b012202242c481d5017213bc4fd84ec82af004c0f8409181aa01d4174831f079e02242c481d50122055c14181c709de13b416d82d9099a16a433b81870a1a095419b85d9038a343c8fd8597259d071e04481d50171055e11280d580ea0ba41e7872102ae078a03ac1db00ea03540e3835306b20f34127872103c702242c481d50b92078a0e3c075055a071a0f1c4ed0171071e3d1871c81ab02242c4835f00ba15c40b44075811216240ed81d500ea0d7c2ee805d02d21e8c0e3941307520f3413e8bef01aa12f45f382c30582217411481ef09de13fc52280130b96251c15790210eda25fa0e3c35f0f4609da03ac2bf00ea071c0f1824f155e0c2c3d193f283c702240ea80b9038e0afc03a86130112162427782dd0bde17c416283c9074e078c68581d512aa031a0f1c61304d2015c342847703c5071e15f80750112076c0ea835306b20f3412780b901121624276835903b60d4c1e6824f04fa184430781d509de17bc2f885f3038e1472162c4ef0a92151c18e42bf811216240ed81d50a0a0bc4352857f055a0d4c1ac83cd04fa093c113824101721bd416c86c309dd0ab617882da81ab0bc416d80d503b60d4c12a83cd0582089a06ac359074e1cb203ac1db00ea09f414083cd06b2097c06a407580ea0aae1a987a280eb01d413bc1db049e0f34185856280eb02242c481db03aa024405c84ef09da08942ba83d500ea131426884cf27f61f54240801303de09dc02d8b5b055623ec13082ac84ef07bc0ea808903b6031c13b8263055b0b044ef427784d2255412cc3590e81031e969859723f901d611293fb0112075403a80c7259e40a44a3847309ae0afa112c0890b12075405c84ed099a172c2868075018e40a49679201228a) (q (ReplayFast.packedGroup 6 0x1922042c1d1039a0f743fd83d9002e09243ea85af014a088400086170c5212940428797080a1f1c4358bad092637220bbc5af0e7d052e09485af0c2e07440e581cd0c3e052c00081d1039607340e7801b145e28e409f81770faa1db409f80a7014a028c6ac816f1b2905de72a80a7014a1b620a2c0d103a207344e2814513d504a6000821307ba1fec1ec801703ae09242d7861703a2072c0e6861f0252006c0a5c9c513ae050c2d289ea825316bc30b81cb039a187c0e78a2f024f28e40a185a5149d02960e581cf0f91021630b861f1b6a16846bc849301921e5a032c77d159d00b633d87ea80031fec2d781cb039e00b40328149022e147c0008085044236d46cd8da70f8e21ac5d68dc8810b019402d8225000d00060e581cf00ca045417b81170a3e1b540a4802d0ff616bc04e82210002389c7198e451ba21f1c3b0886b1186162426f86bb006a13c427c86d105a61a9c7204001805a16bc04e8221039e072c03281170a3e05240008de30ec216546fa4001805a16bc04e82210396073c03281170a3e05243c880010396073c08a81170daa05242d7861703a2073430f80c902de270c4da89cd096a049c09484110ef21e044e7802300d601b425882b30b4200d44e98be905a616b44ea872306d61662032c02d02ee35dc6ef81770b5e38bc0b780650f2636c2032c7fb02ee0274052402d8002005c02b802d000e017c31286290022052a01dc2df0ba500b602b80070022073c0e581170a3e05242d7802d0dfa38ca016c057039e072c08b805f000e00b420883950022045417b851f029207440e687d500021fec1ec83d307ba0f2c01d8d951bb201940f3403b807636b473a8e5300cb01343ba403b807639646d084f709be0134395403b8076021427b804d1cfa2e4c25a403b87da20d4418937b09be39f436b8db4800305dc0008b0b032e0024008851f1a7e34bc69d814904c2350a000c1770ff607440e581cf00ca35dc73c8d3f022a0bdc1c3800d174200ec6d8820d00010e1e0bb8d77070e05dc0e781cb06923a4c31286170daa045c2ac8ddf076a13b4278871d87da1bc6a1383ac876b16bc71780490b121d6a1c3c6170b5e187c2d2803480cb16bc0e881cb039e052408b851f00ca089411083b510f61bc474b8d7908de0e1a378c5af0de21bf66e882611c551bc637885950ec11bc66fa8ea704c313dc59b4225800a072c0a481d1017a098c3784065839e072c08b851f029216bc30b81d10c52187c00385a100b6089401a82610dfa1d4443d841108fe01943b98d5880cb0f641e983dd079601940bd8d290b22364237ec007008a073c0e581170a3e05241dac5af1a6a1e346a141e783a207346ae87d51ba505de0e581cf0f4e1fec0bb83b503ce369c2e788410dfa102a0f3c4030f2505de0e581cf03ce05da36bc04d0f8d05de38e81770426103442086d70b5e07440e687a91b421f5411087c68e3b1efc3fd81cb039e1c746958d390f93079c36b471d88061fec0e581cf022e147c38e80090f921e4c6d347c98b5e1b5c11087168e3b073c0e581170a3e1fec5d0871d1b4d1efe0e581cf03ce1ea620688410b9e0ed60e581cf03ce1ea42d787fb1c4e1b5c6cd83b51c791ea60e581cf0f4d1b5e0e581cf00b61b5c3d3c2f702291e7610981de814f029c0fd479b83a2073400480928f2f07440e581cd139e27840a18a208f27185c314805b09460e523c8cd651af21e362c987608eeb084c0ce47739b2a36b47578db48edf0294717876d9bbe05bc6bb438d8eda0e34740476d8426087c72e4769a6ce1e6425a40a7870a1faa032c1d1039607340328797014e2eec0318ad2814f028c0538b568ecb4dec22746d783a2072c05e86d7017d1d8e999839a8ec31cac271475ba6fe1d5e3dd84ae8ea307440e7803c8e9b1d0436347498c2e187c02e85a48e8b072c0e6805d02c91d0e0b185a48e7f185c30f85a488bf124c436934f08bd0fde1fb84ec8e73084c3d947378922305a0cece35096d029673c8eb50c2e07440e6862907ba0f2c6d884ab054e0a440ce89c7014a2b52396c43b07fd138627080d10e57000c435472383a20734064816f139103b656d80ed14c91c760e881cf007600f4106841d02ed1c5e00188f48de3001430b81cb039a187c01a81630b411b560e581cf0de102ae239850080cf11cc1cb406583a2072c36a806500ce01a44ec80ab13dd019e0e881cb039a271c05589c280cb072c0e68067014a019455146d58e2e019436a471783a207344f98069139d15be31483dd27e218942298617094634ac6db8dbf1b7636c4215856e8e0f14bc29b8ec88e0b08cc10246fd8926369a378c31502291b8e63986df917e113a34dc4930d363ad236bc28d26391b560e581cd15aa028c55846cb8816000c42046bf90a212ba0bdc1d103961dd40bd469b8922125c6d8425b870a1f7a112c6170c3e096c02e869a811b0234a2440018002089209cc001027103de00080f6831700040c546ab80022f5234ec0010f9d1a0e0008c068cff00043e5467d80022d1a33dc0011509199600086d48cb3000435f465180021fda31dc00115d116c600085b08c6b00045af462d80021caa315c0010f51188e0008aaa8c2b00044634605800218d22fdc0011575177e0008ad08baf000470445d380024d122e7c0010f91173600087168b8300043b145b98002) (ReplayFast.packedGroup 6 0x12c00c82df01da16242c98e0709da13c405240ed800216bc6fc804b1b9a1a241ec801907a60bd402f82df0c52187c707848308e6223c23184f1155a2132053c5af1bf1029600080ed1b9901ae2368e0e8033029400080190d121894314861f00d6017c6e6851d014e11fc0e681cf183a2c040758a7e814f000400c8e0100d611d470740a58002006470085031b9901ae0008d611b9a02946fd82e100d5028e1c7809280d7000400c86891b9a189430f851d039a0f4c0e78e1d0e3e056c3858e0e803300040e881cd1b9a01ac6cc80191ac2004402980a5012628046fd846704d60b847078e1d0e16198200cc04b0b5e00040518dcd003213c407640a3800237341708dfb00ef0b6c009936880d700046e6809d00da029c1708dfb05b60b640ab801303e602941a482f7041a09ac6b085af1bf205bc0008385096a01dc3f5878100d60324051880b03f237fa053c09d00da006427880011b9a029c6b085af01db1da46fc40a7800202946fd8011013a01b42e9826b00ae2802052c1cd03a21f5200cc001014a381c6e680190d12073416c84eb0b52029c076868f01e21a4459440ed839a073c0ad868b01d9029e1e9861f0e3d00660008dcd027e073c53181cb168204a405380a51c0e1a2416c84eb09da19dc2d4858901a230ac61385e5073a0ccc2b981ad0fa21ddc0968019096a000c9b18857264637ec447846708c504fe00080a51c0e373434481cd0c3e073c1708dfb05b213ac2d487b5027e03ac548868d152504fe589868d162904a600080a51c0e13b42c485331c25049e28f84ea814b00046e686890c4a074430f81cf09b213e428d80a5014e049c699887b0002380c04e8617039a18a40e784a509262a2c58680eb1845049e04e84f9000207440e680c91ac200442e0806d1bf212d49f1936304d61fc43ea8dfa814f07440e681cf1406274407589bc814b00046e684f9039607346cc85c11bf201640b2858909c102163ea8d6080db00040278d98805b00047158dad07263802010c46d0a09007602583848037012c43b40018daa065c28f801d0036000420e85af03a2072c0e7811505ee00b47228d510ea2010c004820d00423632016c1cb039e045417b802d0396073c08a82f70036000420e85af010a1fa445f81671aaa1d44004806d1b2102160e581cf022a0bdc00e801b000210740e881fd26e64c7c106828d008634ac02d80bc80db1fac3f488bf02ce19ec724402d803a006c000841d0b5e07440e78e3d1a961d440218009041a3614010c02d03f9007600d8001083a1fec2d781d1039e34e4713875100860024005820d1ade393c02483850fbe07741388e84803700043fd85af0c2e07440e581cd0c3e073c0108e270036007400f89b5136e050c2d289be803700041ee87fb07b2005c0368249028216bc0108e271c9e375c042801b01d605143d94085800205043fd85af1c4e185c0e5861f039e049a036c7fb0b5e00847138017000210740e881cd0faa35bc6eb88450092050409f8e79084a12d473a87810f3237bc400846709e201b400d80f4804300042d7862503a2187c0e78021014a38cc042820d003a007c1098e231ba2029c715851909ee26f2053c001083a189430f815702b22002052c0010ff616bc30b81d10c520f741e581cf029238bc0528d9b1c7a12ac153849b0522297400d89fc810b00842d781cb039e029c71780a51b3604a4042811b0a3e01cc027845e810b16bc71982f7062a07f472287eb0a5a21a404241298b5e38cc2c88e48814f16bc000841d0396073c3888117022a391428f82f703fa1fa445f86bd1c921c9c71e40858b5e138c7194021802e00040e581cf010a052408a82f7014e04fc0a08021003604a451c414183a207340e789c5003628ba09fc1cb039e04540a48001083a1fec2d7861707b20744314861f07ba092420b85a3006a0b4c9b4800504c6391a010c0850292029c0e581cf022a0bdc2d7861703a2187c01081290b4600d44f182d313b603ac2c98de2825304fc0ce402183a2072c0e78021136e1dec09f84b6814f00042d7861703a2072c0e6861f039e007400f89b5136e050c2d189be810b00042d7861703a2072c0e6861f039e04a4042801d0436007c10b89b5136e050c0a089bf1372168c1398be9138217941ce80a71caa1f543b640a78e8e00040e08429084e029c0e582731bea37ac3938df0814f05cc0b88788810b005c00087fb0b5e185c1ec81d10396073431483dd039e052c12487d5010a006c0bb876d014a0884130816f014e356414684a510bd05de000808500360f743fd83d9002e052c12481d1039a1f5420e85af02ee10940528221044909866ae80c91b2908960e781cd039628b405384b501461e646ca8dad01ea13c44004177810a0f743fd83d9002e052c12481d1039a1f540e58d77009203241c28db10fd6016c39880bc810b0f743fd83d9002e052c12481d1039a1f54000841d02ee02146ef8d7700920e1425a87eb0f021e64036846703fa37bc17b8e9305b20f9c5dc408587ba1fec1ec80170296092412885af0c2e187c04282250b4102161ec80170ff60f740a58251010a09220bbc3dd0ff60f6400b814b049207440e687d504a21db40bb8085810a08960e5827303a207343ea85af014a0884000841d0c4a0f6431483dd070a1fac0fe82f705b20bc437981e78d0a)))) (q (q (ReplayFast.packedGroup 6 0x151c27743cd86ee0e8407f43cb8622056a1dfc27108e619d432f41d18026081c104815703de0e9c0e843b58ec633da153c3d1078a0a9c134439d9d72113a1cacf6314b63d821c9c76308150e3e1cd93330cca115c205438d887e04b210dc21304364f6a0dcc1b903790e2643c925d24fe140c895438788da401a099c33f0265018e08b811d0b02018a082cae7024204121bcc2730a9e03b40b084ee86d7501c993854d0f6e17a413087c30b3604b21b3c5ed0be613ba199c5f907621d02158c27f053609a211cc4970562119205bc675016e0e6a11ac235047203fa15cc5d107124fea159c4c5055b111c1fe42878da21ada130c4eb141e13ba12ac51103b1052e1fe8479029508962ba85588443164429441f989ae49ea0f3c42307d1078e2c484e883b3076427540018002078a0ecc00107c507460008b02839f00044d441cd80020ab20e5c00117cd02460008090838300045f141878002061a0d6c0011579065e0008ad682ff000428a417b80022cd20bbc001050d05ce000864082e3000425e415b80022d220acc001157d0556000837882a300043a740278002009a0a5c001080d052600083be828700041ef414180020f6a096c00107a903fe00083cc81fb013c00140ed862a0b72075c059036a36aa068c6f107dd02860d78aa1011b045c031c339027500d621e8a0c805b10741ff40198926503a000c5af0032000431286170c3e018c01685610b4a13bc01a8ebb1c5e0aa47558051025100d600c86170c3e16940318625000200b42b0803509de0d24383808d1c92391471985910ed638f2046c6170c3e16940318625000200b42b0803509de00643838349025a023401686170c3e169403186250002158401a84ef069204b43c980fe811b0f2c30b861f0b4a00d40318625000200b42b0801907b207440e581cd039e2a545b58b1901fa312c18e82d30bfa30b40758d94805b00b439f8034805b00b40468013039e074443d80630c4a0f6431483dd04ba220c0f782f10de602841b381e704a10286046802d04ba220c1698263041502360e7802d03a221ec03180010c4a185c1ec83dd011a15740a0824901a203b405080188283185c000862500c602342ae81d1039618a42fe84a90835034630b80010c4a15740e7802d03a221ec1ec83dd07960c7412480d101db2fd41c68d451a6e085469c40d18032072c0e78a468143028408181012791028600c81cb039e293407e8b30811b00b40e781d110f6018c00086250c2e0f641e986290c3e0f741e586850b4a00d427682630a221bcc17a937905b2094c103831c80d72ea426e40638032185c314806301420d2413182670ebe0234254806b025a36d42c78db1000627b2035ce491c6601ac6cd40738ec6285a034c4910c01018e30b83cb0e7e1d0401a802d09da144406884ef0a96147c00c86170c520f7412e826304ce128c3af868501da0bdc16986c3110605040a1856f000e01a4315869b07ee01cc0318d64828700b400687511402107411087170edd050601683d907ba4cf2076c02d07b20f4c16c80cb05e903461ec83d30626218c17a82b904c61c12051c59108c50236028804f1b3501a6016801100ae280404680688137002c3f0406d8b220762016c6290c3e11f4016406983a2073402b8092805b185c0e881cb039a187c076802d00d201b409e85a5006a028c04d805704aa02f430b861f027a169406880ff009a04b427684f106e611b42cb8ee281ff165c6e440d180320e4c6dd80510315028e00c81d1039636442cb83931ab2016c2dc88570c02122405f406d80d200b406885af1aca015c051806d00e614140aa40d18396073402280d102ca034401a804503a2072c0e68d650136013c12a80bd1b3501a602586170c3e16bc2d2802d01da07440e581410bfa01a47248e2708de0e5c2c88e3309da13c457540698b5e00b40e586170c3e169400c81cf08de01a409f8ecd0b261d845ac80ff1501050623783d907a60f741e581410286392469081458b220e5a0a1c143025b00640a2812d1d99051600c85930725050e2e68db48283185c30f85a500d104fe2cb8396825b165c1c9406989da13c41b9402d81da16bc0968d731c560124753861703a2072c30f85a50b2e00d40168003095e215c3dd846508c605442448069018609540bf412d8b5e38ac75380ed0c2e07440e581cd0c3e026c02b85a50b2e00d40168255017904a6298876080c707440e68a191796018c57f40ed869200d43a486170c3e0d2401a81cb039a1d0a050c0a10069029639582f8810b1224294406b8c2e187c26c85910b3e05ea00cc085000200640358e00810b000400c846703a207340528e0f137611cc04240a58002006423381d1039a026c6b084731c1d028e0e881cd014501b61c7879a8033000400c8d99014a380c249940f10ae01b400140a5800203b40528e1c81db00640368463109e227c0008e1d1b32185c31483cb1c2612a43a08129092e03b470c41298c2e187c20d854b0b3e00d4131817a81db07440e58727144619c200cc0011c1e006470b81d10396016c70e80a50f2602fc05e8e1309120a3422e884f113e19c49f58e191286382a052c0010b12165c3a28df8803300041ec81d1039a0f4c3448019014a35843ea82f4814f4e0c24240a58002373400c82df014a38042818a3f014d029600085af1bf2) (q (ReplayFast.packedGroup 6 0x318420b43fb801a112406f803c81c32bd42e18690805f14e42a68545087a0fec09680e1005e21ea1fdc0110a1a0fea409c12d077b14341de481191821eac5b844c58c361884262480b912a1ff2262c51b086f10dc1fc84c51861202621d857e900f1124096480588760fda3ffca1501d236941e48d4085c7234417181368587501402c81a5017e0b0c74a452389e20b7c07880ef0d4e1aa43138b3d145d0ed62918ba907691e1e281819983320eda35cc8570d711db629787868e0f1db438387ff04464a72401c2dd06ee0b62400c50301a11ffe10987068ffb087c31e4433874e0e7c1e483c5086508b6116822f01fd1fee47e8121083a334c08444bf897e29d45da428b85e20cbc67182db097e1bb414547f9954e0eda1b0c3ff06c20ff23fbd2a70b224a6a3fac36715811fce028804f1f651fb607f81710fd91fbe10a87e08fdb016c06e80d68fd30a6c1a980fe816f1c9c05b47e78a6e0eca2a9c5530bd2106a3f0c3b7090a4d8c3efd3a303be4c640fe47d785b60b7406983350fab0f1417a47cfa63e12243e747d38dd60bd23e8c04f09261b2a3e7c28d03491f2e445846d11451e6e1d584ee8dbf147c55041d589da0b6c0ea8168831f124c0c74629990e1a4428f862884b7096c6044189831217140e946b9906a329a142c28500ae0a9a015c02b09aa03a219ec337067a0b62350c3370f35038e1e480e28bab1b4c36f86b88a17124463e44078ace058c0b585c5080d139e285853b09cd10e621c853908310686104820b041a0a340d042b58d42147c2ea406180c20ad4a2a47b980a2420a2eac4f905c230e41a18861041a1e6452f85d486874c8c4648c3885cf0d0c3dc40fd81fa12120d0c2e7116e06821fdc47b07f51f26027858a8f7f1d5458284168f77227c33747b589f2148a3d4c37107591e9e02884c28f4b16e44f64769893a1e7c57346638b220e8a305c64f177e19222bfcbc10c911506236888b07d613c420e876887571b9459986cd0756244a1e0c6a50d5215fc70243b98a820472018c60b07820ee433180308f370b041008248839f0034350843d0f36073c20b479b878630c231dc04b08de18ea0f3c42303ce356c20647978446077a09fc051027d138602784e08c3f013c30f4239809e08e2075c61301d5035607d80d486b7014459741a986b606a2190c22b06410ac602b82b086570d4c19547938bd2065213ac00b04e91e460058b1087071b943518383097d17c636685f10d911e3626a803717191dde07f817704822fda2adc3110231133e297856482570ff4267812b0dca184c5e041c18ab607023bac6ed01fd1dce1388c088edf11cc3b2c04b02890e8e3b284e2874317b41d181610379009e1d080268edb1c1c7c282151ee11da65da889102551d7e2a584128eb7315c1d647518d1a1674096474f862a03b42a785db8bb61b3a1e6c86306260f322c2c491108e300a132c5e704ca158218cc3150b0a03b2184c319061203fa3a4c2eb05de03fa3a3c41d03411d161db86752765185e06c82830c2d1d0e2378acc872710ac1c9473f8846311a280c04b08de1402398c49b1d6e0a443f38bc30cdd0ace21d82b28e5b16440674723800a0952037c27108e601ba38fc6110c32167a388c74727f11c1e7b0925f043e492237ac7630579161e1d480fe868f161c1a386f48e0b0c4434b455b8c2618842ad46fd80960e5a36cc04b0a91052e008814a8daf085453b46d5800a17a42f680c48d6f1b94095864f059e092234dc29105cd1a5e16c83cd879a0b72348c51109d91a3e6718e05065d0e9636686c9074a2d721e6c2ff041623fc1e640638a9a018c275468d89de13b4345c5450d0f143409644dd89ba2e1233bc0490eb500ce27c80328aab004c39644cf87fe04ac267817e8a871b9436685430aaa04b2330c3ad093631ba274c4230ae62e6a159c419082e0acc0e7440988320d3c20b40bb8bee02ec46743f78a220fe41fb83fe87db109420484650a3e16241f684f109d10dee1ea83f506f613fa1e9c59d07a5197e1c081db05324fea083c4b70f4a041a322c4f50cb119062368f548c5316243c346258bce169230fc46d09c1185e4cd80948bff16440c545f9834a2acc55045f385d2009a2f2c04f0709032602788ae815b011c06480ad096d178e2a585d189de1726275841b0f8617a42df8b3b0259161620d86cf0bea09622c0c54b116511fe2c285810c4218641ff847e830f0ddc0c345838b061bca2e3c64f1646192a0e7c5ef039d16ce0068729180a2c9c5c485750b8e17bc159812c8b5f10ec2a584188b5b1b9425f85c90d4905561cf81f303e20cdc0aa45a9865a160446882e28b47113c46c89e682cb05ac0b2837b1489168624b846f281d056620b8419098a05622ccc4251ea916562ca842319f516565c392148b1f11d4138866087b705941ed81688ae7147c6a983ec8adf16cc620451d88da175a28cc4910725145624884d689c3124c28044df8d2e137641383b6897b012424e427386f22d6c13944ab8622082a1ecc473013d0ec61d883d881cb0b0c07244a58bd212a223ec50d09d9117e02885970a510d169bc827b068a10a65d98bf4884f15dc09644078bd6167a000c00119c50f7e16783de87c7013c29443df8c8a1a1a1eec13b025a0ce42f7811c82eb178c0ba43db874606fa1ecc5f903750f562ff940487a7) (ReplayFast.packedGroup 6 0x7e00f91ef24520874143921c85cb108c1c785d6850f47bc91c846d24520edc1d6934b26aa245c00c8f5b2126229c9a09000843b48e423683b7075a1bfc9a59355043907de24488bc803f007c8fb81f723be0bdc900828723f507de00f81f723ed0a1e37f84f109d6147c33e91fc83ef477c8fd920105ba0d2437f84f109da16241f991fc803f07dc17b801f23ca48ac44088791ea20eb49aa83b726960e6c45d848527460a1c90981fd041a488c236801907d6422420e803f1fee140437e8271080a158c37c86bc803f007c172848d05ee0e6c1d68879114e4c8432a88951126001c32e8009042a3fe2292d34121150b9600f82e5091b0e6c99082f7114e149498f828d09191aee276826509d519067fd9193268214dc436908c891b229c1d69355076e4d2c40b8ffb08da1bfc65384f1008a12343f9456fa42e23144514535a43e48ec801846d2682006484a4525875a4d541db934b07364c8417b88791e9e3d543208efd263e006437f83eb00ae0a3468284f1091b13b427585890bb2117424480c485cb0bdc43c82e50e52147c22286ba85cb0eb49aa83b726963d5432086ff043b13c427685891c7e22f20b3d23b1eba236c801401fa3e2007c8f381670433478c211851923d5059e24293a305ee0e6c45d889f1c4a38842e4918923d22ffc6b1846d23d6063410e82190cea1d140b3828f0cd61c3438785250a6a123200fd1f1075a4d541db934b003e049e8f1856f23d1007e1db934b090a1eb417b91e9024e3d2432e85c9003e4622093c7290213147c33e91ea803f1aac445801f09e2049c08441f783ee0b948f29221090a4e0c8978a6c85cb0b94242938305b20b7c4538a6d0f3a3fe440b8f528cab0f847a942e5890a0edc1d693a326964d548f482dd06a60bf417291e30adf187c46042e585ba47c445b85c923121fd45ff828d0ade42049b991ea83ef231c0fb922b090a0edc1d6938326964d541439213244611b41f58917003210747a8908905b21f8416f820d03c200fc1388ff6850f0edc9a5922308da0fac20e839b11760eb420b841915ca147c0279089093e4894143857e83ef231c46581f684c7109435541f7890a4e0c16c82df0f3a229c1d69355076e4d2c0fb804f194e3fec40b8f5483ef12149c182d905be077c0f0879d114e0b741ac8349089e23641cd889f1146098c13382e5115e07dc32a800700123fec24090031ffa11b43938c408cab3d747aa8f570e4e124433586550e0522be457800700123fec24090031ffa11b43938bfc915f3d744578f5691ab3d6453d8f2a91970eb424293830b920b6416e82df0fea1e742f288a70b920eb446588d5211a3ecc78a88db91264ffa46ac39b26422ffc14682fb0346098428f84110d75232e8348fe326823d02463d1e5076e0eb49a59355118e478c8f4846d119300648f288c1a3d223047f7804b194d231e8f891e9116e0eb49aa83b7269612149d185c905ba200c8c487f505fa2ffc146856f210223160278ca68adf11b40d1848904c220c43b88b8b099a15ba461c51f0dc5220644092209183478c8f4908108da4d0448b8f48916f0bec2e49188915f12440ae48a788de1bf46b385069147421c7a793411fe922561f0922c91270114572489189ea19fa446d22714f64462430c8610831222633f84f7224122168f4857b2221220610a865c8e6b29b488d4551958a0eb2218c2df14f10c6e08a8a99023105660ac8dee8613051c18d8119041a1cd2164c6e517ea0b245eb84310aa208dc184817f070521fe00683b58a5a0ed241ecb451079204640881668593303c10382c904f50c2618480ff11e6082a438c20704120a3417b815d11aa19f23e9c74905b5049609286e516e6193a04fc09f0e16119c6a7413182620d8235bc213090a19749c182f7225e1e5a2f8c6e50d6e193c1e383370be22f1a2abc3a50dca1f4a18cc55706311f7610f865c8ebb14b4215875d172d1ace9b482d4868713e41709323068629dc3ee86b310e121ee37283a490f3084c32e444388862d3a23ac47501a121de109839b076e4c849b181fd26321e7242fc23305e2089c4d582da8ff31fe432745db89de176c16e474f8e9e13ba370c4ef10be13aa364c4f10dc10b2e1188327004e080a12cc2cb04b106ae0d581fc84b30b7412c86c885772ed415d84ec8d77113c3f088bf041a2f1435d48658a96151429c851101c210dc09648619062105a2e4c54d0b924c9a42fc8e71bf9139e30c86110b4a139a42dc5110d22321c35485e70575055616c815505b52166022854890ab136488881b70649135e24b84d6885f10bc35548078a3e14bc27591e48897112c40347fb86be03b23d5c1fd0fd61df43d587fa90a703fc11b831c834f069c24b84932609109e2f38426908f124428041378c4204da422cb9902d520ce2f78621093e1582418c539032d17d62fa873a905f124c849481b883a3c220dcc1b9022d2066231886514d51c6e220812c85a30b4409a45eb8bd637f237bc71b110211f2363c6c70dee1b3a2f9c9dd0be515de2a6808c867304ec09a8339273512b67ba8f99042a3d921bec37d095905262888c8702920fe204cc0110131146e2be857709d5047630786110a350236046811c902f00245854815801a5012343c19b037515d686e90e30e4e4382224d15b22c21c2c8af43df8aea1a1a167c2cf07be))) (q (ReplayFast.packedGroup 6 0x488c1d683b7284e225c2a0888c8063007c018812688431f1c55c40318ba600c220fd341200500c6354846d0c5e1ab41d683b710ee113c37f88a7107e509c9aa889711b213c429a856f07d6329c2a084eb09da107c210851f0a8e1624601840f0b4a123c2d588d50d62168c38587010cb600c41c887108d633ffc9a08b668d53485c1d68877114e20fc9aa8f551ff64d04846804f092621b42b484648ba7152c2e9412784c20edc1d7934b10a2049a130c54b04c22b82349c0030d7114d629a8f5c85cb0b9490945d781da0c541d245d389d60984278881b0ebd133613885d2897f0ad41cd439d842a29b498c865c868f1b4434943438de2222a19fc54f0e9d0b5e41688990a810ae623684bf09e21f2c480870905be048a15ac89f0f99067e192911281e3477c8fc844f26f612149c185231e96088c8fd824b1fe200448fd91f923fa19643a38ba481df10ec035c44f26f6198a00fc06b003e0eb424280030bca012c3dc93a51fe101ae03591ef003e03bc92180f12466085439540f1a2420b8443b8f5b089a3014278848509be4e0c368819f03bd03be92382b524520e2c2c882d72466448410a8659090a13c49c181df05be03c407786a70d520d1c15c8a3485af21dc7ad8c0509e21b0215ac255032a03843488c87002210ec2c4851f200248740258585247d01e620e866280d70cfc26c838b00f2007c3fa806b056a0b5c1a184850b220e6c9d188bb073a003400380450cc90e761268f4f1eb219547a9852d042a175c7654343a46a08541a142d7802e084c12684cd090a164443c938305ee077c16f85d7073a0d2416b44cda48a487c3ae9234856b01e43fa801f067e01ac26682b5090a113c9c1937b0a46192215acf5d248a0ad48914523887a198a266c0790fea007c19f84d9071601ac00b8213049a0d0c2428591089e21e49c1937b05ee077c16f82d50cc60d245f2839d0d622eba035c44f26f6148c43b84cd0b221ad4006806a8eb705145f6865880d7113c9bd806b0fde485235ac6b51e9d148e2429383039e093443b8f531eba3cac10a81df0cb20b7c278852305b21a9c6e78e048df31be4602406b8a5a01ac3ad4343a48a0d0c89147f5803e0cfc03c83f7089e4dec43b84cd0cb239ec278852d180a3d3a266cf5d10fe487a1fbc5b30876113c43b937b0cc63d7219fc079003e13341fb833e8da748849138485042a219219fc39b090a21dc99093830c92003419f83e10b1b00341d68ba10bca422a19fc2f705b2200c17a83d7067a0cfc5d088170b1919267a98f5913623caa1fbc01f00f2133407087ef2441065628883f7190e0fe42f38194899b1b4c3fa84cd0ff2489c242844f076e4e0c41c889724461c2c4028f51089a301424c84f108ce1a4c32d86d10ce61922402c21310091fe6242839b089e0eb443b9383266620e49aa87f9111200342268c050932190c2788ba10c16414484886d105c2137a444cf591e563d5455482e10e163bf434c8011110313c40ec47f9a42e445c7a7921b0e160b846a68c04899b1fd4266921310ee3d44006839b075a4ccc9aa864317424222266c5110d22321c60285e70a3e169426683f9083a21dc3ad8f4e8feb1b4c3fa87f9068921969c18805a64644623fcc6730b6612141db88772706225c7aa8f591e561c2c554865b1dfa119c64b47f58b661e4c3d6c8771ea11e4e21d8511100a303c3c983f88da748ac89186d30f5a4914170848510ee4e0c7ae9323089a301410684f10ff11eb690f82550d22321c00885890a3e400c025858524811b4e2d985c91eba466c10982fb0f5501e600f91f100f213641c586d30b221eb48f381cf1e92093410f91e90f7e2bc48f547ada3c62ec48f5476ba1024e947f74703a3da0c9488846d3a3e216448f58bb123c61b4c564851f17e91b4e17b82dd06921dac28f852d17ea478a312c52d0ec101e600f91e500f2479c8f880e123da1b4c2278839056e345434982df09e20b6427582f7118503862888c870d2203843124079a3ca01e400f418d8a6e204203cd1f10e8a47b415b844f107223648f5818d173e1c0c2c4834909da01e416d47458a22095464386910022147c2c485e70b4a3fbc266804b07f210ec8f1858523d51cae242938326464482329c8771ea50a1e4328c86803f007c907921123c247cc1438653240e113c9bd872b076e0854227937b104a198c20e863d241619d49044653a422164490783b7089e4d8c9bd86531e9a1234395c6b52405194e109887903be0bdc16f82d506920fcc9054287803e483c8f991e1240a0a1c9019205241e48441cd93332412194c2c484ef0a3e300c9054653875a4d5422788d90736227c905872709222e7c335865308b90a1e1439207042a12149d18d630b92462a143c5c923160bec90888791e9a1ca428f867d2415007e00f828711111af60279092850f007c26c828701721af2387c7290a3e1c363958e7a8d7b113c9bd82f922250a1e00f82870d7a0e3a37cc4f10cb11af62c8844f26f60be410e91168d6b14b473d456389ee19fa143c287003e158c0b38591089e4dec17c83b72696198c20e83eb08da4472331c4050831175e35886b5175e2c945d34167a46a48ec1db83ad08da18149a58a1b02cd158e1c78591089e4dec17c848d10ee3caa246c729080b147c73d438fa47615ec8914287910a007a10ec52d0cc5) (q (ReplayFast.packedGroup 6 0x142c9054031801200c400f80e5243a48e4236834709c2424a1a3c46d054648fc4708491150e3d6a19fc23d11c2057c14688e302ba423a0bec04f06e9039638286bb09e203941d686ff114e3c2441f86410b31039637f92168013007c0049229240a48ac911846d244a0eb4a1384fb07d6013c20e90890832049c3f24009803e00c41a3920f2472491c0728ae511720024921817d2241039634b830b060217442ec8705008a013c025800721260cfc800400986d646642e8815b0a3e0bdc1809121065a130c7ad823d11c211145c480431046132c05a800901c90d1e00f834706c748442e886970a3e03c49054347803e0dac34b85d105ee0c0418585d90a3e0d1c33e92370d260114027804b000e423c19f8ffc868f174434b85d906160c0491d8693008a013c0258007212a400c19fc2a302be17f442982bb80fe0d4c13441ab809e1a4a0cfc04f004100c601891e0824f147c0784031a3e2479401891e323d211b41d6942726aa2322018d1ef003e174428f8031009e42043f291eb01e30bdc33e40318d2647a2016c12d087e218200fc01f00624804093802d035603c40cf920081e347e42c880f100963fc400891fb23fa0edc2958825112e13c41ff8401083a119c31c40f181e247d413091fc835748040d5819fa3fe16440cf41aba4020cfc8ef402d824e00c490091df003e47dc01691f9035647fc15d91f507360eb42278485075e4ccc41c9383105647ec385911305c24c8c34a86370c66102c32d845707090aee018801f024e477c8fb802d068d06ae01891df003e049c0168287032a47d420e851923f900b690082bb0b5e47fc8fa911305c247ec38591fd09220eb4227883f26aa20e400d86991fe213c420580110059049e0188127035647ca130c491044106ae90091fb0ece13dc8894127806247cc00f91f723f6098409391f4821f222c0878698824f1a4c027804b21063fc49a082631e95040e2a58b4c819b16443b6403186c600c4066800d003e06ac09383b107ee0854229839b089e1974414937b05ee14ec32c8e7b09e2147c1ff81030d9914ee90f919b00e64902229c0ed04cf099c00343f7801a13648f181b7019e2e8484043b1a42a48d42c8922d0ede033c2928ff886c700c40e780cd803e06ac093824d06c60ec435691e723c63d2442a821f085603321b1c36307631fbc32940cd87360eb42a4877b105217940258025004618f431f8607146e03321b1c4d923ce3d2410f838b036e1c0c7a48319231244440908a4f0c4e04cc1b186a684b3029c99141ab824e00c400f83b103560fdc3698127003e00c4229858d042a197417b85db05b2151c12c453585ee1972229c1270ca61adc1db93630c91107e215841e88630bdc21843f787ee488490982152446114c9129213042a19d41df87311fee4d0484444539ea210ac912841f89221f6a1fbc2550d22321c00681950a8e14ec229861b0b4906ae00f8031024e0ec41fb86d30a9606ac0bc43f7850e0c640e79221049a28ec9128287231e073c7a89119024248849118675077e3fdc0088dcf026a29443aa868108f20ff21d8d1e523ce0d1c8f191eb23d2397c42884910d36006c3b543478a9605e414381ab89d617ac28486c6824f06ac018801f024e0d1c227937b07ee0b941d885911cf6107c297921b064a445a20fd197064a440a1d8d21f2246466c54e9244871f39ec891434789b206dc3814127803e00c40d586e5056e0b940938347089e17ec9bd88d90a6a466a1a3d21f067f18349bd88d90a6901ce2488072824f049c8f142b78b6610ec2f841ab803e00c415b83b103560cfc9159213244e0e6c1db83ad2666209c9aa92230e164894248840b003610747fb801107fe0ff427883470c150cfe19f838f05ee0c1419683b7075a21dc32e9363104e08342a485e50096107c444844d0086237c326441fa12a107c7ae41ab856e0aec90982e5231e44643729223244a124424782f70356213c25b801b009e3fdc8448011268204ac7a8841d0426102c71688fc83574ccc99081ab0815123e1d282dc85cb09e4076831505c90aee2888691190e179c15d43b18b6616bc3d642b7a3ca16bc8f191f1067e1d141c7918923da0bdc15b91eb089e0eb424888390cba20fc207840b041a201c20e84f1068e193a1c7c2d905ba0b96401855682071074539403185ca00c426c838b003e0e3c8f080752422481c10a83b726c6040c53482788207113c9bd839b2642462c1f08e7b05ee0404081851f0d9e1b341d885a714850e3e1728031003e22141c7859110ee0edc1cd844f075a4d8c990937b05f2123c13c82d905b60bdc182830f0fc2179432a821521160d4c3f6448f85be1cd21c7c7ef24690b9601884d9003e0b9403a848f071e4832247c56f24210e3e192911485cb00c400f838f05ca16441d6886905f2123a1c7c38f0adf0eb41d78869276e14d632c8e7b09e2147c5da8b330e121c945ef448f8c6a447a172c8912489049e8f891eb0bae23348c440318062007c90291e1241209849018877075e0eb47a68851107e482c2488c030036147c7f984ef268216240679084806300c409391e52442488c17283ad10ee181410cc8931ea24ffc7fb41278062007c09382190bc611b41d687e110ee229ca139355042a3d4c7fc856f0032149210cc5e30d51049e8f385e3043100c600f803123ca) (ReplayFast.packedGroup 6 0x4b421f84128993166c2ee447da0fe41e433e907c8827105c25484c908fa2eda1c6c4eb09de104c2be859d0b360e321edc59b07b613b22e1d1cd0c5643b20e6c5c3039a13b230ecf290986419a306d1d90c5643ea303cf2709864192302d06f20ae130c78d45fd9f12453c26191bc88fb0c2c180847c8bd721441d745cb8ea2166c346447d8c9a214c1778848828300d421c85770bee050211dc6f3195a08ec10443db8b960f6a0e9c59b03a505060a0859b08f910de5fa8c0f0a22151421b84a882932fd460785450512246425484c902920d12283c4f10a0d176e24f8c3084b7012c12d45d7a6823cc21b1c3631fa117062e0902e8ba73c0c9d28f808b834d047c245ab8a562fb41cb45a7858607aa2ccc5cd17da17022c6c0510ec116062c980510a5112fe24884be805b1514016437380960dca1eac3d50b960dea161c1af05850dce001885708de2f846b3837282571134006812a8adf01443e389ec8aaf0a343ca453b9e2216cc82c452fa7fe3c42292c19117a114762c98051092214a228cc42500061c5c41a851f1aa61f6226bd07520fa1b8c83d44cb9f4e1a4c7c644a58a9605e42c084eb0c4212946ee44c18a3e1742204c4671b39101681a88171f190e8e1d183ac87c7014433243b18b26185215ac49b05220ad21c9c2f705be29da1c7c42b0ff90d9e1e381bc86c74d0479742ff814e0772173c8771e390b3e0268ad8853f09c454f4253809614a211cc53505b9082e148823882fb012c80041318856146206fc2df05ee1b5a066c00d04a900e61488670805f012c7f9402b8ec62952014c4eb053e13b200fc3ad076e088c434882500f2311a004c01f079a00bc0158009003e05f40148039019a0d8c90e40cd8072033420240398622082c10482ff05420c6c17387e904a603fc30e800d007204c2014c15f0fca0a8c02d83110616038c06b8a57005200dc06c80df07fa33cc1ff417d801205f40068859000d05f6015802f003e0b3c1b383ad081205f48458f1511c60e4a1b3cf4923c642041f191e6859f1f941ba8367038d00be0158009039e007c004802f00820e3c1d880fd059d0ec6923923f24520fdc84942cfa12a41a41679088871f12ac188829b0636082411bc2e704a500be00f8009008203842e886970a3e0bdc1d8838f046e1af40174237806219f437192348083057c151805b039e295c25580e28057007c004802b046e007c0208405098203341b1d093247e4664914852f0cc103361cd933306c649049129195019a423a1b1c49106c6300a260cc6b0622082c15087e905b9101690e921f0552484c843804f02524634188820b24320a3411c436398fa14b48c740418012007c1b180410e0a14242048453080a48fc8ca80b1211d114e3798cad06820b62204c0fd210d1016248839b2666102c207841d0a3e15fc27786131bf90ec607e9080846f007c0af87e5047608dc02d82a306160d1e07f835304d20dfc16d41c582be1f9424f82bf0bb217f2015cc0f17ea17bc015834709520ec401e8c4c8057303c0e2802b007a0d121f1c42b0fa10e8e41f93550c850e3e5b3858a868f0d145fa8c0f09922f6214fc51f0b121612058c537010d01fe1708768808314441b1402f8e0a174434b9199005e448428f82f709863d6a01ec793050d00be34b85d10872003421e800711a2105c01e8041059a02c401784c08013007c1e6800909b201fc14f920f0a5a01d41d1429f803e0a7c9238591071e48e428e834724650e3e849882f07c50a7e29683ad0d3a21a427b838e84330a7c62241678a5a1a0a03fc009043201fc0b39202867f11bc37e4167a43e2f3c32c407f8012136400f807f241e01d490882f9009e059c84242c5809e1ea20b3c2a300b6057c905820d033d01fe004801f00fe10142298167067e16441628408880b1f941ba85d9110e071a17cc221075a1224434840508350b162c883ad10e20fcc31683b710d208341a4936305f2077c88182df058901fe004807f003d067e1f983b706924d8c5a9407f89b200ac03f9239033e424a03fc4d900560ec403f804f212a41a4167c5910c5901fe26c802b076201fc2c882ce8813062c91b42cf8c5a062c8c9407f804248ea015c2a300b6057c3f288f70956001c11b82cf0616214c6f680d706a61024134807f0055115e237850488a7491c849923f07ef164429943b198d61edc18884ab15f204ec18d433f809e42342bd90508433002444291e0801300241e6801e81cb15a429440098012039490291e524420eb4a1392230a3a1814676821924250396004801f01ca483c919833f243a48e4236861f1952424c416815f105248fc106873e86c71c1435d433fa41e007c91c923f0212424c1ba87e50bb21742084c04f09ad039600f8109075a20fc19f80e524050cfe1b1801e8213002400f810907621c1435d84f1067e1bfc4e592168763002400f86970ba20bdc2ec851f06ea0ec433e83ad246e423c0278ae4876348ec0d5909486eb17f4151805b02be0b345be8006821347a48f8846d23ce0eb4a13883f0212079c8f141098d2e0bdc08485d0867f464490a8537289e0eb42ca88a7107e3fe4436852481b7036c50a4031a45e1b8c91e4009803e00240189229240a484c91583ad284e4d54911846d122e006419f8f508063002400f8031241e480c1cd933301cb0394382918a81cb))))) (q (q (q (ReplayFast.packedGroup 6 0x7d42f1828501fa081c2f1854900a203c40fa828900260acc0ec815509e20b7c0bc8b6721161374849428980960eb4242942727460ce41b4836b19b6431c1448fb886d743cc1448fbe86d341941448fae867343f47e1828996c2358a142cce305e20b6c1cf831d079e04d617e8bda822f07c41b481f280c74c9c1d080628213153427588b30afa283201ac0350a9a1f0ca03810908720a242fb8135022d02be0278497015d081e2f180fd01e2081c14290a7214642a484f83ad090a4d549d1833920d6153499384eb0b1213c41f9834905b60b7416f82f709ba327c8528f17190e42642838be1008a4ffc7da4339a746429c07881f501f60bec2dc8c9f00123c5c40b8602850b03f4103828501e21fbc8754285840e03f414285c901e21fbc83a4285840e03f4078865100120bec07d81f50cba282c14c8338840f03f4078836b040e429c85190a920d60bec260867c840f0a1421b80fd040e431c1b98fc501e2205c8798f270d26014400484318e2610c4a094207850a10dc1b580fd01e211f48378877114e081c789447d81e20e6c2429321270616e45ff8009051a1c4c3d78bee850b0dac07881f5090a16e4004871306be01742bb828506cf0eec17a433980ba15da0dcc46d027d06268df869323a105e62e4854a8283012c7da4109a80e28342a68035087205040dc833906ce04ea078c0f102f2178c2e886970a72381426b810905e21a3c16d837d0d4904260bc85e30b9203c426b828708fa174425285fd02121efc34b885d06020bdc28f8413102e002410b81890c0904268df91d723a2042483e46058902181c30e860d221e47043028fec8c3b19f401091bc8bfb03c40bc87bf094a11f426b82870bc6174434b885d06020bdc28f8413102e002410b8189090218ac2fe90f3218e43e48328fc50c0b19d42368ade8bfb12042fe86050cfa43d47e3867508e62b7a302d0c3004243ba2fed0670cfa418223ec17901e2178c2e8869710ba0c0423e8413001111f60bc80f109ae0a1c2f1869705ee174428f85c90c0a11f42fe91bf23ae04248e845fd80a2181c2fe86932381181e8e9867d239d1816028817901e2135c14385e30d2e0bdc2e8851f0b9218ac30286070c4e19f430e46498d2e190618583010c79135e0bc869706160c0426b863d849e0aac07f45fd8cfa00842fe45c386be01742ee82ab1731135e0bc869705ee174428f85c90bc603c4252863d0012170c26b864123ba17ac8eb46418dc6475433e91da8b87129402881790d2e0bdc2e8851f0bc618ac2e1858b214d18f60bc85d10d2e217418085e301e2104a2e1c6e321ee19f487f45bd8f4603fa0bcc5c902f1141e29483b709124d2c4bb841482f305e431f854882f303c40bc85068a970d7c38994130c06034c1dd83a704ee170a283c50701e20d7c38994130c06034c1dd83a704ee170c32045078a0e03c40bcc54b02f213ac2ce8713282616f4187874c8a0f180c078835f0e26504c06983bb050a0bf41d3831f04ee0bd431e80fd0d4611b428390968c070d7c389805d0aee034c0ea82ed172206a22bbc35f282610cc069423b902e3f1a103c8171f61078e27881e281e303c42bb82331162250410385e310be08ac11d8bd70c96180c17681ca8c8303f4855463d81fa42ca2bbc0f10c7a15dc2e482b3235d15de07885770096013c7db88750f7115de349800310ae18f40788577236a4b3c8fd9407091218022bbd0b314c246d47bb94070f6e21d424485772042064405642b380260aca31fc04f0f7118f60788a610a920114025804f1e323edc0078283045207cc12082df141205b482a812101e618e63d083ac8c6f11bc1ad462b8ba21a5c28f82f70c550f6e30783da8be70cdc42942c985c221ba071c2c101c5073630781cc847708ec37742b785920ada272c5f305b50f7615087e884371424345421780961fca0e0c4e5038104d61ee81348387085c10d4175838605d231ac1d30ba200b629c802c8b5f0d144048c6107ae1bca087c5030e16043a0a4c5af029115c613883d8894b03c425290b1258e15c400485970a664b0a2b8d0b106be017438983bb258615c494e82870c670bd41bf82a68b87172414387d501a515c6081846d2581129634b830105ee174442e85e30e0a147c20980090b86129431590eb0cfa439a252d1c90cfa472a209c35f00ba1c4c2ee816309ca15c41c08af505e903c60788413094a18be32880088bd7165c29945cf99961802252c5af06d60d7c02e941301a6228421940f1882603c484b924924a6042492841038bd62bda078c0f102061292264ca4102c503c620980f10012014426490bb254e173c35c92ce899301442cb862f0992062c85944c98b2e0e3406485cf10ad0e3602884c881e303c427584ef071a1624278862f010a013c336462fa54214cc85540f18a3e03f485d90b901e242d230fc2f72825132634992c881e303c4a0944138bc60524209800900a2132430f90c90d2643d230fc69705ee174428f85e30c3e189c33e869321e5189e34990ee8c3f430c33e90c689931a5c17b85d10a3e0dac31584c9082e12241448b3909da13c422f860d2382474c236888b269a2bda264c5d10a3e1a5c17b862b00a2178c1b5841d0992470434991d2899301442cb84c91156473c33e91d0899346f433e91be88271a5c2e8885d0a8a22c42f1836b0992) (ReplayFast.packedGroup 6 0x33c8d684910b22094c7f2801106ea119c1b7437588020ff4278841d0d5e29aa067c0cf062a504c1e740cf86ea0e842018167252e12442c883ed019e429a1f6c16505090f7e946801b202d05961af93a5035e05940b185c503b60b6a1d0c05d074107ae21581ea87ab1d8c5cb43cf8a3a00221d8c71f01410e8602d80090f8a0ec4853437586ea468a1cfc04b07310dd68d58bb123590da6248845e86b7210442b883507d90d5e0018ab886ab10941a5c39b266610346ad871c867313b44fb84ee818b122406242e38702058a163c74905b10b0e248802a857f0bdc36f40c5800a1b5434380c48577000c42b860125250a7e22383de8517153c27742898322147c5a8428780a20022142c581001105961ea81af00b205941bd83f90c36292c161412b801a113424c812b0c1608d637483608073126c01c421b860a0a7a0f3c3ad107e509c0f341eb9016327a0e3c42b0e2d071625a8717269615ca0cbc7a50011060e008805508f6060a0c4c4730f0505e61fa81af0aa605e20c2c0fd213905f6a138cdb227105e62cf85c502c50536025858a8293012c05685250a5105161ab82688217125c280410989ee154207bc05d272103a62b1913281b73f345bf9016817f1b6481640b588e60512042c271256d018e27b86588087115c805403d88ae3f5201ac0590042129c20d80bf036a07aa010c5c9004100b66878b6e8043178c010803500b6001c009803d005a010c0bc800900a20a1c3eb835306b204241eb93a50872176c2e8868d01d215142c480851429010e16385d08063403410f8efe805b00d40108c37087a143428485a9032e0fec10d8414804300d405a88b10ba21514016861b00b6010c0108cdd029a0d2a010c0b5006a1744016861b0a8a010c0c282bb001200c428f805100c600840c480510ba2147c25a8693099614143bc928b22f6084c47e83e701ed008601092cc80c7499c9528f8d00c64c6439c4043816a298401a93410086016c2bb8009171212240188017038a101497c859704a502d60188035016a016c2e885390a8a0b8c08581c703ea08d430181490ffe2c14142817d01b60622142d1bf25da0da49794235806a071c0fa805b000e17440078374838f042c2e880b5006200d411a8cdd029a071a11ac5d1058e495c8a192a5258a27e496a410b806a016c00385d10062002c11a8355006a4d0426b40db86e641247868fdf0216413205ac035016a016c2e88007050a0b1c00a835501b6186c28781cd15e90a160d18284838f4a949628f7d0c76409a0d1c2f105b6338c1cf828880c7018c8df40b5806200d49a083230ba208d41aa80b5034607160be869306e6412a0d1d267206a4bb49798215077e4bc205ac009254a495c8a1902725b211bc1ad884d0f024d0c9664031806a02d466e81a303ea016c40685d10a72151430181c5006a02d466e81a303ea174428f82bf050a0a2c0d182fb006a174405a8cdd03ea180c142851f101a071c028804b006219f480141c7857e00d405a8cdd03460bec1b984870986071a145c3731fd23f247f5854b0a064c6426e41c79fae1b8c7ee41a3857e00d405a8cdd00b620342e885390a8a053430181a3038b00b430d828b06721ffa0d1c60300b60a140a487ff09120ebc5e183ad26aa0f3c1d087270c0219ac8fc867523f505362a28035101a33741518697029a07140e381a28517143c14543cf86e6408a1d0c37320510d2e30187ff050a0ce620884530afd0afe15f81f5006a02d466e8603016a00d466e82bf0cca00be028802e857f02d43248035016a337436c9018829b08ac34b814d02e60c2c2de40b58ba202d401a802d0c5e061601a835f0e260e840c28366857700d402d800705461a5c0af81c7017a0c2c2f982bb057d02ae02580aa816b104c05a42c986e6405a14fc2eb05b102d619c80b5058e0dd205ac03500b64d0411a857700120a7c92c80b520090a7e01a934100a20a7c2cb813f075a0ebc1db88a70a52062c2358469284e4edc80f90231f9e35b46b88495085a0f3c5cf82c910420d2c38c429f80a200d49a092c725a640a423784fb259e227414f433986721744209c1f506eb18bc1aac35f01a60eec0cd84128673174419c851f058e4a9c95084850cfa16e417b941323e50b1e01a82a30d2e057c1ba8a570bb20b1c5f743398ba200d402d9341046a15dc80c83ad0cf6002211ac0350d2e057c1ba8339061608d42ec818580b2166c1aa818502d1152e7f486e31fd5036e01a80530a72151441880db0259121e78586e31e0d111617d867c808711145c48729006a1a5c11e88e1090e010a22bc04b08ad141e10f879489af05f42a444c18016016c30b417d80a205f2252c00f167d11f60259006807b00d445885db0b9600f401a88b10bb616bc6074437971617d420d43cf8e4e212a11fc23f27310e8631a803486730ce42e8436b841a1d1a1b4c48125e240d48a98f8d0cea11cc54143398a8a14e401a871b10c102d6237813e808702d4021432380160002144c22b0c79081e5c583230e75064e2c1864a8293186c4728b1a82130c7458740f18326165c31840639f1a130c8a940358bc6081c078803502120004178800b00c60b6a078c0fd01e2081c144907d209e0ce4837801303b200040aa84f120f6052416f84dd20e90ce60fa9077050a41ec1d6942719b50a2607d820701e2)) (q (ReplayFast.packedGroup 6 0x52602587a882834e9440a90171ede012c3e3838510ae1faca0982f707be327c2448c0f250d03e602e835f035e2e740b18381109102d604f80b5028203e492c414183aa0f340b28141226649a494b80d5235902d60a49259016a0fdc84b40b5a4b24e94802804b016905261af809f03aa22840a48591025d05961af8256829301749c888a121523dbc80b84970291035627b85b0813f020c9359277013e09342c8808322520a4c92d816501a90a4e2bd926e82cb020c894835f0b22059416d941307760c3c937876f20120c94939827f85de1d240b8827f17dd059602e8083249649d40b28b812341027e041926b24ee164404f80d58a66426a04fd26b24ee164451992750e4e07548f1838b00a20a4c07d80d50abe027c4564293848646820ffc59703fd042e010829927224024085925a849b19448f141ff97c227c49bf40b5816a40120dbc485051a39fa0bac57b214103e692480f90ece49420b7d105170244c20a7d2670af64a2a0a5d19f0af646920a0c591058a426482984f70ece4282074c0e924d102d605a9250825f05043d441258bd2167a07cd12509ee4922072c591058902462e2859e810700a415680290106498c01c837320224d041aa8f6a810700a401c80830122428c31480292146124c027818d057647aa048c02905f600a402d803927223dac8968091234e0484168808324a64a4ca098713067a0bdc16f928901e6012c8088011077a039412a9285049a4a3c660821f0e16294a079c12109a2356c3b44091805200e404e808324a64a4c73180fb274a0c1c80891eb025e012c33b816f0f8e0d241a6849d0a52215c16d879f0f7a122c23182df01e6053c23880f90ada05d2041c0290072100c1e68083214602ac027849305260e62041c0290806016c9c881d50e0a3dac18191eb234e0a4c89682f70f4d00a601c80910052020c24882c7009e050440b81fe815b16742644083a132013c1634029812200e4014814b015a124404880390e260b7c1648083036e012c092835b2682403c809810f1f990d6e1aa8f6d1ed21c2c3c38f2c824b504c187835f07761c4c09282ef0e9205c45f7827f201e0e1c70a900c810700e40ea835f0776016c20180d30aee0f141e4819b054a06a49a08249035a1774041859d0186128c63084c71066193427584f10e6610941ca42c98072075438982df28260bdc1af83bb092202448cf924924c202bc933830f058e11f49a082c9024a499422783ad0e16197441c883f0d2a08345e4840a85933d84383841f24bd052e248926902964d041644029812200e401480ad060f016c003835f0e2606bc1dd83f502c6166c0ed8381028705c403e40298e0a1244934925902860024028802909e21f1c1ad889b1ede11bc9a090168287016c1af8713035e0fd40b1859b0cbe052a092c2ef02e22fbc0a1812484a70f1c12941d58546504c3898bef0616050c0af4091812206dc027805102822284840418d80ba0d7c38983bb0c6502ae40e831105ba504c4018b5516a20c1c08a853d05ea033409d40918072016c9c880ab092206dc0258051031a00241af94130e260bdc19e80911f9a0b7c7f281d51dfe166c0ed8163032204146ad8752867b0d7c3eb85770653004412a41b7858e00e20c6c40300b6059400440ab80b64e4451993a504860c0c17b8491015606dc2a4804b1dfe40540c68fcc815712447f280ab23490c0e151805b2826080c19e80e327d10bee32891ea855b03f485141ffa14207fc78b429f884a11bc025873682974a340ff8f6e8123004412a849103b2142407283ad107e300c205851f083a13bc36383fd08f20242072c01103b2142407284ef0b3a204c23c82ac81cb151c14f814a810f03940434141809e0502163c49101ca0e620dbd2971ede0ca48994039836e49f401c92890af644b2129c3d706060b1a0fcd4130c5d06de01c8253036e427424d804f03f10a3e27a8474850b18442f785f70119094e0db8039092249ec28a846d150e012c7b29341201507fe2368a86819f124406741eb88de399a0dbc03909220eb433f8683107e4d5426d840b07ce1172067c46d06dd00e601c927d019e428c027849304424a4a067c03924fa498c9d2901125261dbc944409f891233d419988d6807300e492e849124d223345d8919f24ce0c54a0982848073033c94180392346027c84e81b7249a03c400481c3a8260bdc3c741b78072468c94181b700ba0f3400487e7250106de201809f010200e41e691a309224a0c20192810abe14dc39383b319a200241af8406813f00e48d19283013e02b61b48008813f4a0c24880ad249a02bc940805b27223d94a0982f724f606dc04f92790cea07aa04fd283092207fc28f900b002249ec38982df28260bdc72b8e5b04a616241d5927f089e168c41c865d097e027c14783650385094e1af83bb0e2617740b4833307022ccc17a41ff8ec6103a0dbc04b08e61082057c53705f620f463e40ad94664e94940900b0a6e0e7a01cc4912506100c1298081213a02b4926829100724a0418a80ed282606dc1c581fe807300e410588a50b1206dc3c585dd032202ba056c49125060f349408727015a017400481b707160ecc66c851f06662d42056c4912722001c7b28011015a402a129c4910806016c9d2900b02ca06dc12942898a6e1112056c04707320a2405640cf80e6) (q (ReplayFast.packedGroup 6 0xd542b28c7d117e064c0d3823d15f20bdc04640b1803e03f4317802121aa434486b80aba826049c0374089a17a431c86183ad0922059441f8c7d20dd00c604480fd003e0084055907120fe41f483c907709220ebc0ae8851051a180400d80091f6200c41af8713163e0d9a044c0fb003e022431740318042074c1948691190e16742b086210a36120c01840ad86220b74277816116a101be277859d09d616fc1af94130e260174056830b14821d240378162815b0d7ca09871300ba0eec52082e305e9023e42e85dc811301741af94130e260f6c1dd830b011202b40b44089870203fc037c2b103b5007e03787c9003e1c14839401f80de1f2486e87c900de438c00f808921c20c4c248845f28264222044c5370d06437200fc3cd0f9201bc87090dd0f9201bc86590e3003e21c4242820d270607740ef826b05be08dc004808f00a2062c86d406f803e03f403780b101120f3405b40b1843a059c87d406f81fa01bc00f90d700c64162037c01f01fa02c406a805100de00240b28063209d035607e80b105f201ba058c3cd01fa007c0589101016f419427b876721e502c607e801f01aa18b42c8906681130f34880406f8e0a41fa00fc01f00de02dc85f840325ca0204058831328264814044853281634ba40cf80b12375067e249816525ca4ba49758727240a01d41c583b319b2147c2b38b5083130124842406f833e01ba0b7c51f146101be05b801f00de43741e690e321c20eb441f93550a1601a40b7907280df0f34317806f02ca47147a2818904423f9a037c485075a02c43c2883f26aa3e8498a806f0c860044822419f801a504431740b7879a007c05b80fd220243e4466849120fa16040b7c3112826002205bc01f0a5a0eb443484e3107e103c22d8548803f03f400f83cd21a2435c86a90cb0b2218b41f990710692095a00fc0fd003e432485f80b70626504c004805105f102de85f90c9218e16443d2862d210a0594837401f879a05bc07e8549008a0f3410481cf003e436c2ba90dd21c243648718f1f0cea02dc111828d0736067c44f845b0cd5007e02283cd003e41e483f907520fa3c4c83b8871044606841008591033d007e1e6829321f2440487990eb003e3c9a149c531076e0e6c2278897113e4dec2718e7b21f643b487a859308b2116c54f93eb04fe42520dfc5ed037d05be607843b17ea05bc2f7891900620f2c2ae427f851a09361358bee846f50541008bee841312ac0b2831105360c6c10481cf046d092641a884109d1090e02680471fe5088600883a28417012c7dc4087809e124c04341d58dca1a8c1c182fc836706cc98b41c386d2438a0d9c4930c01064e7918f130a163c9a0c2d29301ca428a0bcc04b099905d6781876f1f25029e053879682e711bc96e416f80422fd460784c517b1056e00a90a2829f0054896414b956e1ae20a0c021021504ce0d78162824b1bc450d410f8922006a085c01524e1041e00a927c81f3005493140f3802a4a4a078c26b182500e601c926a81d3292c09240dd8bd203aa06dc24303aa016c15187e502be23dc18580e3068d031602887b2816b164c0288624813f1eec1cd408b82b60c2c180808a811b14dc5e682bc811705cc3e9404183261932018c51307f100a630786190ab2023200ac029002a008493b803121360104925808b23c6165c078820b234209cc93a408b802a00840148031213601040e1924a8083005401080290062426c93b80410bd6478a020c015004200a4018909b24ee44a41af805d282602041dd870506160c4c24b832d23421cf493a872702162a3c0908f6280630054010802900b600c440b939120120dcc92d4031802a008401492770062093400a802100523d8c925805b22520d7ca098713060e0eec17b82df234203cc0259009008249d409782f5008706dc58f4041802a0084014926f06be4684a0982f707761c4c7b1924b22521ab4408833d0fae034c3ee851f24b60f2493684eb0d56092434f833a806300a400a80211ec649dc89487051742075451982a323420b440049275040e04842cb80510e4e14a40628a96802b00c400a865123c900560188041249a00540e1909c802b01741af809f006244ac020924d02f2468c05a925d002a0a6402140158062027c8958041249a4a0c1af805d02f2468c05a925d280a005493d846d1eca0484a09871307760b7c099808b025e043c93f408ba5064a0421b831d0e4e2a2404581a8816b0d7c40a88a11eca402c090804b000612dc42b9321016a49e430f8c9e816b012c5fa8c0f0a3e122408384650322162443340418062027c0c281d5001249ec57d80510082062c92e407d8d7e173a018c0310c5d01061e682a30082176c2558bf51012303c2bc834e806300c403e80b50b22036c299905281b714cc0ba9098816b44cc85492690bbe4a3203ec031016a07d402e835f013e50140bc80e900fa005407c82db05de504c1dd8141061e05c43a483ad01ba21a406084890442012c06d847c828305bc0a58b81029d01f61af80f9025e0b6c1779413077605c418e81b300f904be1af82db28260eec187827e81f30e2432c4031816a027c01881cf01f21644450812e81f342a47b785e5092e0a443f588a50cde2cb40fd8673250e083413d4031a74a205407c81410b220a4c3d4804b1f9a3bfca0982f701de00c43d542939fca) (ReplayFast.packedGroup 6 0x39e16e82db0d860bbc17e86a281c7147c3db80a081af09d45038283035a1302062d33304160afc50f40c39102066204ac47302e501260078184803b007402480c505e2338c16d835906a603fc5ed86ed06fa0cba024c01d05e21c4c252800119c60b6c00282f706b20d4c0248279043603fc13e8227041a038c10b819c80930bc416d8ce307820df439086190d1d00be30785ed09fe0462012c8750049007600e80490b6e00bc04a83ad0a921b645528714809316dc024401d803a07ac0618229055608340bb83590aae09da061c01d004a20340e94095890a152402585b91fed009613a80950b8500762db801d004a00bc24293a30186035c073828d1a8e504a073c35f03d22fba061c02f0186035e03a83ad070a14ac0288c4281870d7c02e85c3039a0256155806786be504c1dd8586804b00bc0fa8013004a0a0c02b8229094a281c155810110ea06a43bb8241012a039c1ac817104ed0096009811717ee220c514820d05da009412080ff06b208e2012c02f0026047408b888317ee07d467582c1059a0f240db82ed026a04641068a29004a197417b80d7174206f41dc4025805e004c08e8117110607d45fb8ceb07920b043a082cd036e0bb409a81191452019c106865d05ee047c0618ba1037a046c4be8024818706ec2a480c3042d047e1e184a281af1214001804501ad045e0178013023a06dc1408135023212140018ba1042d019e3f1813b08fe1002012cb75044a0ffa00ec02f003a4b9c97192eb017e00941468b610f290096141827717de0d2403a85a2803b00bc009801d004a078c0d4815b002600bc0e292fd2072019ca0882a8804b07d401281010949009600981f5004a055c08b83370d650096009802517ee083432e82f704ce0b72012c2ed004a0ba408f411986be0462012c1f5004a2fdc67582c117de074c02d80e282d7060c2a4411980ba05a2012c02f04d605ac08c82e905da09f407f8359090a4e8c64f82f705b90076009802f004a078c0d4801d02b71294114828300ae0bb43bb887506b2025413b82a517190076009802503c600740ab888304820a0407f8359041a056a0d4c621088e0d8208fc27d04ba03fc18682dc803b0bb4012801303c600745fb824101fe0d6416e83a9074e170c134805b03dd0076176802f004a004c09a81e304fa097c07f81a9075a199400e80511fed0096017811f094a009206bc0d7042d047e01781f50202009208cc20920810406176801304520a0c02b8ceb059a21d404a4025875e2144121802520824c3c087930c804b0e6c99983b7104a12149d1877f0856087c2838c9f071e2e5c205802505ee147c333811f020204648e342439e0a3e740878f9a84134c4498983d9261907ae1748a1c83c70ba412281f0838b042c009855519e632720dbd3ef0b3d047608e8477080104d65158a45080100be2db802f009301241af85c328260eec0cd82f701fe09f40db8bee80930bb4424402f826a00bc009815505be076427880010b6e00840e2921b2616457c81e930726ce01242cb8473066107160ec84f10042071490f8199242d071601081d909e2090c1db8799104e4d9c34c903f0e1640ea09ac651005e004c0aa82df000216dc09a86d91ffd04d60ec84f1026a012c1639241033248da09ad00303323fea092c209097900be0108651005e445c90185b71fea04947a783232436140c23a9216824b00bc0108651240616dc7fa846f026a049490a4135805e008432892030b6e3fd423791171002486c67182f105b60aac1ac80c5026a03fa062c27d0482089a017c6510b6e00bc0058ba1064603140f181eb038a108c91841eb83d6108c043908a83c7021c842402f804200bc32881e30b2a0d2a0e2cfff009607120f5c6890dc2147c20688372696207c54d8fca83c7095c01785b70ca20a4c12387eb107e509c9aa81eb084a295450f84910a3e078c7fe41eb9eae3bf424881ea852748f47ac829f1ffd095e01786510d121b8428f83550d063d5a017c6510b6e482c01782c6848f338c17882f705b60aac0fe8359041a089c13e8775097506260c48548818b0084123827505da0ba407f835905ba0c3418786e104ca13b447380c4847f440426e90ec82ef03fc0bb823e84ab234c26f41998e160662121d15f0892066211ec591158508de0098254844311bc39b41e388de2f840f183e884174ccc99087cf14a908263cf9366840301741ae41ef842e19920eec04f00963f020e9c485042e000a0e6c27d03de0b0413441c9a0f6133c87441a188de1d920cfc04f00963ef20c9c04f0415062612181891f7106160bb81ee8307012c81c416b9f363c147cf83d91f4505961148283048206b20adc53505a90506239813e80cf012c033402d87ca00b2093c0a90959042e01084c481ab186c0c140c580420ce205bc61b039902c625c801e81574934054c0db003d01860e48060811b03f40ad4089802a494a018c02100dd007e0448031003e05040834089803e020a018c4d90062007c037c083021500c600f8015030a041a00fc01f0626504c00f831305ba0e94431834107ba27d410682df018a002200fc62f02ca03f400f862f006241e483e80ab20fd00c600f802101fa00c4317808901f602c404690f906be504c02e806f0922147c42e840f21e605ac41d846d0b1202a2046c0fb004214dc1d6883f089e)))) (q (q (ReplayFast.packedGroup 6 0x42b409b8023002e030c857811f2166048c16f82f1011a17c40bc80e7088e3edc83680d5062a150a091c1230b5a21243904137a16204c485a411f8b32420a073c0e72159044608880c3215e13e482a4111818642bc32c90ba81cf42d406190af119a42ea040c1e9018642bc27b905480930084024808104e60f34061801d0222008c372848f03aa1e6c28881c110ba177400480e7015a04440118081009209cc01081d50f360704372848f10ba17741e680c3003a002487a90cf06d243ba088c6510d1202041e680c3003a0f3408840ad80a21a4a040c049004202b408f80c3003a056c00480510102435c16390fa81030124056811f018600740ad8009026e0204011813f0b2e119c2d18499069207ac16d415b809202b408f80c3003a02040c64137815a056c02f813682b7056c87780ad004205bc16390ce82df01149c8819282b70124056811f0186007404688a7026f205c7df411f8b6a007a040c11f015a03341db83af2696214404081dd2186329c8774081823e02b40668021010242f40c982c6810302b40668323011a008408f81370902020410388a71f763f147df84910e4e11b46584137a192229c7e3411f902e02b2073c021218642f41b490c8815b039c05680c2816f14446438691088e1a8c05b842681cf0124010801f0456039c1198041023e203c28d84d308a2342c5fb411f97660c5c37940ad804202b400e82e7011902b6056801d011a07d443b83af10a23c8c79480690223063400440ad803a02340108877075e0eb478e8f291e4e3c8c5e18727015a3c6c3f0834b041a10740248f2300423c742488a670cd502b6010815b1e390186389885a809301240618061003a023443b83b7023e3c82030c0610092030c00e808d015a033401183b726c64c8c1ce905c80c30124061801d011a02b410a8a0b019a0634328908a8093007c19080490626123a024c01f015a004c0aa82ed05be076427880e7004608ac010825502220c44185822d0092018409b4111803e02b4009815503b20b7411582cb022104de00f80ad002605540ec81118fc613c416f80e7004608fc0cc83b721ca209c3cc8b851e4e41941ea8ae70a3e156c83e40ad815a030c00f822b01ce008c088813705b20b74165816f10fa0d5438e85031e2105be05680c3026e0b7400f822b05b20b2c088832121823c6c1ea816f03dd04de05680c30c82007a088c0ad0186039c0118021217a435c866811105ee0c4c86a85d50e4e4342088c0e70046007c115802105b20b7416582df1e3a4164281836d079a4352073c1a3003d02b6010801d011a02b406ec7ef219902b600e808d01ba430410a80ad003a023406e90c1042a039c08b40dd803a023406e83b707364d2c99990e7180643946ad888a81cf007414340ad803a0234a0983930e25009e643851106be039a011c0ad004e007485b8023038a43a2013c01f026e007c33290b6804705dc056802300a221d48484023815a008c008802721be1d6c87f40ad8db23f0a013c0230042434c0bb801d216e418c0e4801303b205547e184f105be012c0138f25038e1da4092851f20f602b4848402782aa08ac03083270462044401384e4839316dc0bbc01f011a42dc10a8117026f01440c6909080c308ac1188137064d008e01190d3004243fc86290df00c6418a011d0c502ee437c0fe8023216e0eb43be81c9075a20fc03041c9803e08c42da8147039101867928425081a284c28f830920f5008e0bb90df218a370c00e808d075a121441f877d284e4e0c0f88f25084a084c50f87d9181229541f580230a42149c27984b100c215220f8c01d011a205c0f841fda1fa05dc86f90c50c8e1a720bbd0c503fa0234878817721ed07f6862801d216e1e441aa8f2483e305347e141efa18e430421583d50dea147c83780ad16b62d420f5c2df03d643243b180c3003a023416f81ef0a3e1b2427541ef81860074046802121ae0b7c50f8c1304e208ec79441eb8042030c00e808d0e160eb40cc83b7090a0ebc43b883f09e2209c9d193b709da13ac34a85890a3e15ac2d1870106920e4416e82f703d642f420681fd263e0f8420784b3086a083c3348297108507ae0cc84f109d613b42c485a306920b7417b870b075e4edc3808391076e209c34a856b0e96147c24293a326c60eb441f8021003a023453d858f09fa07840ef826b04de09b41089059081a4c7c20784b3051a19a42f082690f12015c6c140c38ca2420c85980c302b30b7c38940c3a17607ac85b8159215607bc00880c283df23ac2a441eb82b2008485690ab0d220ca4643858911d6147c2c290b482b305642c484ed09e207a61a190b282b3008485690b5019e42ca058c1590151002e1188609001607c405883350546080a0f1d2ab04e2406a09bca3d16f604dc36d41c5846608a206fc549009e06f408e801d21da014406f41bd837a21dc08e41bd8b6610ec7d483ad26aa17947948417274a122400d8f0e83770d14404868507ae10a206fc0090e26037ca0941a9a74a00a20cec04b0ec1061623381028307088c3a341778dfe359c067417389220e6c99985910cb20dbc278846718ba102a0adc83f1992321a0abd01b008e42b208fd3630739047600e80f28237175c82c4117833a4c643d9403fa0be00fc79b40dd842a09249c187de805306bc014837b01ba167a080c2e10331) (q (ReplayFast.packedGroup 6 0x16602c813281470b0c96940998cf21b64814407b94920092016c00f00f6022466e80991f9e00b403690288133012c237809909ee15ec0aa92ce8133033489e407b80460264027800310d6215c051846f0b4201ea051cfcf16fe40a204cc0571152023203dc0a325a5003e010929b01324a9c3fb80d300462e8400787a90f4a03e403d91f281a7008494d83f725410266010929b20324a9c3b7929e80d749ac00e92a8806f00dc80e804b013100de01b846700d500c600e8030816321ec13440ad83ae18ba050c2810289024e058836b03a101fe82290470512410a01dd249254e01ec01d8077253101ee1af929f254e13643fb91350066009416e82f705b60b7c027804b004640649a092a11ee204bc95280a702ce18b433e929d2532038c8d7403ba4924a841af84d90fee017494f803b04d609c45f7901927fe0eec16e82db1ee21a8416f8533014e008c94e8171053a0dc417785c71172009415787b0807700ec16d407784c24a8202ac04f0a09014e02a929900a646c418392b3255606e48fa405380aa4a6495580532559015600f804680a74d047b99137024203ec168805300aa02b423692af23ea1c4c1af9413025e4acc17782eb0176034c56392b10e4e05c40cd8a8900f609a202ac689008f16dc2a48057004a014402791f5215a1c4c1af9413060e4d0489b82df07760bdc8d88f7305ea0f140c080d302c6011c0c892990a060412023c04703b2004436c901a808f44dc278850900aa406c0238f73012646c4025801f004a01fc3b4924b05be01da049c54f0142055c0494047902a011c8564093851616242a780a1215a0404294405587a61434284812d09e244dc008805501b211e41fe84d5012605b41bc8f732362048431c80f4808f0f4c284850d2556036480d80470006215c080801a81b3112c096847912ad00d6010803501d6105c20d84d50b4d035e00e82f481a313dc06840b7804244e406c9107016e450c06b862c816f11b4892802107ca03847e78271016e0ae489d8517227d0386010913908da0f942e68009224a1f24011812f228a0abc3b340d9819a008489c80d70d8a0094129818b008a013c028804b000e008c0048fcf0e260d7c0d782ef0285035e01091390b224512066c46d019a008c081913e819b007466e86d91f9d02de89a9139051e0092045c9ad0c95018600e862e804f0dfc1bb82a6803f007c0138060803f007c06b4061803e144427684eb0bce033401080e1032a16942738350803f144403082ef09d6007c30c85790e421a8a00fc01f016e0184175851109da162427585e7046e033401085610276022c16e8115069206440b0800900a21d5c0a9408b80c21444275801f016e13b42f380210ac20ca41778b91046e1c8c169811302c618ba00fc2370a2213b42758021079a007c10c83cb0116099205bc237019a17c437280b681af144401084eb09da179c57a80d90ac2094c18f80d681b31444275857901af1a9c17782fc8133124436584af083a21442048dee80d704dc1148a0725724adc01b847b01324aa40a882b304a2040c16082cd00d605ec9af4099826e0264270802281334ae450380991336059406b92b502623dd204cca07050608a416680d902b606b201bca07050608a402b80131bde1d6404c82cd006e1e340c0816504a1043623380c32536223c27892b708e64074252810d05be4afc0cc802482b7003c0f983d1070215240228a09280a01448fb4137a3ee02e40288396821b119c44780570506129404c82f3021901c623780711af618da08fd2b9023e04968fb92bf018604fa08fd2bf075a0e6ca1388bb256e21cc20e8419160e504a076cbef03961932072c051168502ee2ce81b510cd019e07e8022804b4b5c01292af00424aec03380e50045019e01292af00424aec96b859100ce05248124067804a4abc32891ff280a4b5c01092bb00224a8c96585bb2281009632891ff25ae0d7c02e802500ce4a8c07682db077645040c682f50dee4b44183939106fe0e0424891b905a23dec5f7816302420ccc05d8a8d151e1bec53740ed80ce4a8c201865123fe4b5c1af92bb026e46e407b80ed25aa063c0d4802280cf19448ff92d706be019c95d821d25aa03b40ad4067a5964b442368491150e3dec1b98103023e4092012c0670b6e409409280251ef50496951846f00964b5c09292bb055e05562c88818824b012c01092af084a08849684025804a47fc2db902500ce4b2c9518623015a0aba033c5b700ce4abc01092bb204a4b5c3b792ca80cf004c8a0816f02aa076416f82ed09e219e48128067024a47fa033c01300ba0d7c2e181cd00cd05be95d816f00461cb496b416f80262e820add1b9026f4b5c46692d082470bc4252411fa682008a088c169037e058a080c493092e4ab206ac0832495030e23692b681673dd49a0901c810302cc467402380460204855406b804642ac23680c3215e415403690ba8047008c344806b01aa42ea035c06b0047044401140e789f20402035d0b301ce10ec06190af00d642ea073d0b101ce004c008800d011a3edc78c827104460bfa073c0e700020232073d0bb216a42c406190af0cb213c461b83ff03063c6206ac0c3215e164406a8f19001a030c85785ab008a4e4206ac0e7018642bc85680812156004406a83b52171039e85980c3215e1dbc7db40d58022) (ReplayFast.packedGroup 6 0x1c000801d029e45dc8c1916d001e45840de9155112246148be846d0572040c2e6827120ce00240978fe0801f000400e9183000e45dc005916d0806003c8aa84bf00e603f4328828d221e419c0048b63034a20541428c0c801f12442a4804f0096419c7f0934100563cfa005c00f00160004010801d029e00648a38021075a229c7e985e5023500661d78851001e002c00c914f010e415c1b1810f22990066000801d029e003c00c8f39010e229c83093411fb50066000801d029e0d2c20e87e1041a003c0698847010e00fc7ec400f8002007443b814e8017000400e814f00160edc9b1800f1e72084c43c931903bd003e0058021075e21448ae800722e2003424c8ba108ce0064830400b8002003c006800b003a053c00f801b002721dc000400f8016004c00780171742126423383af10a22bdc29d80331f5d003e000801d001e053a00dcf3f00363be2007cba1000221dc0078f1080373cec2b88f3680270004003801d029e3f5c1db93630026016c9c88f350ee645ba009c007075a3f5c09c905c8017008400380110016004c1d191588027002c00981850931004e000800b052200740a780111746003e01083a31e61002e9d28048800f000400e87ef029d00062a48001015201144548001000e036c10b40078002093c0228007046608a400582811356003c07f82a1040a0ea4422400f811626b45b9880e80170004003823302be093c02281ed001625045b68bf715ba061c19a80ff07e20e040b1811102d206c442e81470082379430d86211166167a005c2a10401001e00080450f22002c0078875000e004c025804f033e064c7df842f1ded003e12782a30142253c0d6400b8002002ca0281e502bd002e0008283001609ac025804f033e07747df8ef70262145c7dd846d01263ee2000c0010036003c0238023004a026c09180e5013202e401680a500ed00b68898369227d00960118001001e18bc04c803b0b22018c89f80cf2279008e00d80810c5e019c00d8081001e100c05d400180ce011c00d865123ee1c4c17782df06be0eec000809f0155000600d80470136000409182f123ee004c80e82db22724a6c04c834903fd006e00d8047075a509c011929b00aa0a541f74023804a006c0238023015600b42429383002244e480e80850fe100b65d080668047006c00780472572008c8fb802d006e4a6a019c04b06ad00b6023801b004a4adc0be83ac8047014400d80472572003c09e810d06ad006e36c8025003613e432c80988037009400d91350cf23f3a00dc6450131003e00d802d001e00243d28052801f006c04480530046003c04c803308da00b4031913c806700b400d805300da02dc89e402380e2014c02e8007001a19e401680990b223c0416280232042014c7e7802d013216441af805d003600cc01282db05de504c1dd82df173a10cc053831d056e407a038c053005a02642c88148805b011c01680710cf2407423992b680e3026400d8047015600b433c8071203900d61af803507ea0164250809080e3011c95b8179027e0b7c38991f6805b011c029801b0156003c092800f008e44e402a802d23660c6495e8047023d015602380c2805b011c02a8023023e4af4282804b203a02cc097807a8037014c0eb801b005a004c5d08023009e0be404c401b808e16dc80e804b257201c40098ba10046000c24b885700364ada038c0470b6e4074025800f0186000c42b84610912105c20e86ab256d014e32891f50132011c9548053255a01c4925835f0e260eec177809717de05c41fb8022812f0b7c078407180a601c4051808180260002038d137008e0204954405380e2406c02984732555014e02392a9004a014c038901b0096011c954815501310206068846d255501c602392a9004a4aac038924b01321644019913680e34aac02392a9094a0b7c04c89e900a713e489b404780420204029801f0db2011c80d4053804202049559299019600840409299012e00840408099226e014c80d81e3018e01c48fa40c781020084955901b009605640a5409780420204955924b0d26012c66e901a81030204012801f018e4a849648097019706ac01140978102009404b809b004202ee05d80d4818f025c04080250042031c04d80d4818f0b1c0278023012e020401280bb86be1c4c1dd82df05de027e0b880f117dd026e1788712812f0204012809b013e025c00f91f3058e18fc4068f4b04c647ea04fc081004a007c950838d23f9026e004809f01320204012801f2542014428c8f790b2e1854011934101950206010809b01aa031c040809f8012025e1b4809881031a241af87130776021c011830701760bd41db9363075a4d5416f835f00ba12441c0837f0232058c5f7858901020a34294845d013e012c23381e1012e195c81040c7818e032e36c9022818f03649a08f7906aa4e94950409b81c2026c02e805b23fa008c06386148137026c07080cb25410386070804b058d0386248809b075a021c41f935500461a0c205851f083a13bc2c4845d08ce37bc66e901881370dcc04d80d306aa021c011880d1eed034e3418569019d026e8118283259211b413181e71ef2026c961408b845e022a051c00f2531026604c92a701a6008495986d92052028c06cc0870045034e04c92bf228a158c95340a3a682028c7bf40cd8042110a050c05d0141))) (q (ReplayFast.packedGroup 6 0x4d8c3178029805a000200cc0190212001a00cc00100520034000801d006617ec3288f470ff6002200bc0350026008c000801d020d0036000801d00de001c0188019001a2e8400b80fd21ad005e0188019001a2e8400b803b075a00f437c85e50072433201ec023000200c400c800d17420eb409585e501b90066000801910ee3e5a00cc0190076000400e83ad10ee152443480510bca08f40048f1d1f2a04bc01440198076000400c887702e9006681f801904b63e5a01dc023000200c40fa806b0076084c7c8800d1742432c53880f7242500ee011803b00024bfc01181f500d61b748658877006d00ee011800103ea01ac01d801f25f500ee0118001003a07d401d8031025617c420e806b1f22084c372915705ca123c8e182f700ca23f201dc023000207d4035915726020b845128023006200048ab9301007607d4035820d04263e44006844d046a193a01dc02303ea01ac97d821504b100c6011803d25fa008c01d846d006200f400081f500d64c0c00e83af075a121437f813f1056509c9c1800922ae140c980854125f605645364031804600f400081f500d64c0c01d801d25fa11b409f800910ee504c01882f721961e3c97f403d806a00ee01192db25c200ec01f9341007a3e0201fc3ad0bca42f201ec001003a21dc92d4039806e00041d680390bca3c7201cc817003a02342429383042a03f47dd824b219d00de0008029805200c601180311f224d040b540318046007401c8023003a162c0a68051001200c4341851f006e01fc29b93411f4100de011835f006e3d141d883f4806f008c1af93411fce01641958b9c8063008c7ce9341208500a601a8031005214b402d80370b222ec401e93911f4a1dbc64d83b4807b3e249a0819d206100de01e9391006d00f60b38faa806f059c97a4029806a016c01b802927224b8401dd02b0b22025437e4029804600c401a80371f2e3c0c2c8804b02523d0c0148f9302823d3a01bc05f2682174a01ac563000d00c6018805b26824e4401a92df206a4be4025826125e500d60198563230d00ce031800680633eb479e80631f1a3e9c3b793a51e19008e000801d090a16e400483b726c6008c016c71328260b7c17b81e104fe2dda015c001004b085408b402380620002010c3e30011007e3f78000803709ac0764019a61209c481f400f8426045a005c3050dd6123a003c00b000e000400e814f001e00648b1916722da45ac00d9157092202bc8848e5f02ba2144146829100d2416c88c81a5035e03a42ee401b803645240098f33102e00f200dc0010b6621dc799401980420004003800f003200740a7801b003e00940098022804b2ec40b991528047451c8ac86f91e61008600c8001003a053c003800f0016100c00f85910002397c42880c90036008482b905d10ee14ea010c001089e4dec00f801b003a1e940048663004245d45c080228043113c9bd848d08760082011d10b229603dc9d28034803f006c0009177230e45540de816722c1006e00d918702ce45840098f3f102e115c7f0401b8002397c428859101922f8400d90651fbe4d0443b8f3c8037000472f88510b222f84064844f26f60edc9a58bb10036007c7e98fd7091a3be200fc0570a5e4d047988f3708da07dc3b8401b8002397c9db8bab06920edc9b188790f3a0bdc16f82d48033000400e814f000e45c48c1801922ba113c9bd848d10ee3ce200cc00f230208748c1400f8016000400e800f0032459c00d914f003e45741cd86510e5a17ec36c800920c244347ed80c526823ce200fc0190036453c0059167001e007c830804f0bfe45e200fc0190002003c00591670b22006c8a7833f1fb600743d28009003e04bc8bf401f8032006c8a7800f0016459c2c886c522f1006e00c800b22ce003c00d915d05f2013c0259061274a3f6a00dc019000200740a7800b22ce003c00d8f3917461cb41cd865110f217ec14690612666002417b85f92219006e003801922e2002c8b386f9001d00660078019003605cc007801b0b2200642488001003a053c00f83af07362144999865908ba102c1f3802190ee3cba00fc019001e006c2c8849104c21cb41d7839b00962144999865908ba102c1f3905726823f4200dc00b000200740a7800f003200041b4911900ba006c8a4939108623cca00dc39b2666124452a88471e663f549a080fd20b50066000800b000e00740a7801922c6455c43b8f330b66205c01e91488033000400e814f0032003c1d78851000e1644064801b003e416401086f910ee3cc2010c591228e1d0c43b85d71fa5007e000801d029e003c227937b076e4d2c246801f10ee3cbc03c88b4803f03bc007401b8002113c9bd83b726964564331841d116a452c29188771e69006600c800b000e000400e814f22c6455c8b486e513060adc8b28f332292123c16b821319f9006600780070b220ebc227885126f6032400c915922e641745d0916f0cc6138c3b7851f1fae14fc3e1801126821b9c22a4019801e164400083af10a203241cd9321076e4d8c00e814f00321be4077915f20b23cc402d8213181221e40fd826b05ee0a340584019801e0004227937b076e4d8c00e814f0032451c8a8848d1e5e2c840664019876e225c9a5801922be15048ad4019801e0004227937b076e225c9a5801d029e123400088771e6e150479d400f8016) (q (ReplayFast.packedGroup 5 0x4dfa005c007002e000c006800b0022205c394851f0f6a40cc97b804b0e1d004600b80030002007407c80131f1e3e1c0738f8a801f000400e856f0011002e0068001003a00140cb8ba100b6000400e81f506be1c4ca0983bb05de05c45f7872f01822d8c05e894319fd001600780050006003400b88590022205c005818880233c6c7c483f71f1d002e40b800a801f000400e887701190016001800d0002005c00e81f5000a016c24f8417088210fc26a87070aae0302002c0230002184c30d800d0b3e1f0c28f8003002e0074007800900ea1632001c023001a000400180050c36184c2cf86790bb61f0c06f851f002204640ed87128023085c386400f811e504a002c00d0006000400280ef037900160068005001a2e84008800300020074007811d002a4a243b79010801f2e8400881cf0002004c00782150db23c1a007c7e10001001633c800f000a074c005c00103ea0d7c389800b004e12a4422841b10ba504a007c023000207d40e9805d0e26002c0db8027026a0462005c00103ea01741af8713004e00bc4224003801a000400e80030012008ca09871305be0d7c1dd8001003a041c00381cf00160bbc007843b076e28949b1820d00360782007c023003a21dc0938a248017008c00e8107039e07d408580d707a21a145e9827b10ee007a001c00d0046000400e8107000e000c02d93910032003c21d8bf50bb606ec2bf800b0d86200c06b82d8801f0074028800f003f008c09382591f3d006601180031742004402d939100020074083801900a2007c7ce8f991e0a049c1df8f9a803f003c0004019800210ec0de8c0f0bb612840bf83f908ce04fa001c02300020074083800300a2037c015807d21b1000e011801d020e027402680df0006215c2f585cf004a4c3a006c023000200740068019011a007c010800900a21f1c42b8031005200b41678369262500c601181c321b900b625b82b50053008c0d940218e26504c16f82f700020074010808c803f000400e808d01fa003401485810a3a02d487c85fb003e41e417281a68053000400e80290119006600c8001001a007400980828033006402d93910002005c00e80310e26504c07c82df05ee0086000848516ee4e0c146824d03c1006601b8019006e0004006801d005a1fec010402d8002008c332804b1e0a17ec77d40198002007400c830503f10066000801d0042000409787132826035c17b8042802f005c00c802d0046000400e808d2682041c00a80f303424042018c061000100a60148008805b00a405640198046000400e80191eca00a40118019090a16e47a84029876e4d8c01440198002007400c808d076e) (ReplayFast.packedGroup 2 0x2300060014000801d002e497443b8f83102e02fa002c00b000e005c0018001003a003407c8005001216441d68877001e1c4ca09837105be0bdc02586d70b81003e007800c8013008c0018001002e00749778215090a21dc51287c11f1e0b7c40b82db0e2640dc1a4800900ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39962 : (runProg 6 (evenMask 217) (s39962,get4 s39962 0) p39962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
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
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h67 h73 h74 h85 h89 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s39962 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3536,Z6944,(R u1 Z13 1)⟩,⟨Z967,Z4828,(R Z7422 u125 125),Z967⟩,⟨(R (R Z1763 u97 97) u114 114),Z5561,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2461 48),Z6254,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z286,Z3764,Z7068,Z286⟩,⟨(R u85 Z1126 85),Z5024,Z7550,(R u85 Z1126 85)⟩,⟨(R (R Z1973 u101 101) u118 118),Z5743,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6426,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z522,Z4021,(R Z7172 u125 125),Z522⟩,⟨(R u89 Z1388 89),Z5158,Z7779,(R u89 Z1388 89)⟩,⟨Z2155,Z5863,Z2155,Z2155⟩,⟨(R (R Z3126 u53 53) u57 57),Z6718,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z705,Z4601,(R (R Z7288 u74 74) u119 119),Z705⟩,⟨(R u96 Z1557 96),Z5353,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),(R Z6084 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3372,Z6839,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3616,(R Z6966 u118 118),(R (R Z162 u2 2) u3 3)⟩,⟨Z1001,Z4878,Z7468,Z1001⟩,⟨Z1820,Z5624,Z1820,Z1820⟩,⟨(R u112 Z2481 112),Z6293,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z303,Z3821,(R Z7090 u118 118),Z303⟩,⟨(R u85 Z1185 85),Z5056,(R Z7593 u119 119),(R u85 Z1185 85)⟩,⟨Z2021,Z5779,Z2021,Z2021⟩,⟨Z2991,Z6560,Z2991,Z2991⟩⟩,⟨⟨Z567,Z4185,(R Z7200 u74 74),Z567⟩,⟨(R u32 Z1414 32),Z5185,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2191,Z5942,Z2191,Z2191⟩,⟨(R (R Z3208 u118 118) u125 125),Z6742,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z742,Z4693,Z7311,Z742⟩,⟨(R u96 Z1600 96),Z5389,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u101 101),Z6114,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3418,Z6867,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3651,Z7016,(R Z191 u67 67)⟩,⟨Z1028,Z4929,(R (R Z7485 u119 119) u125 125),Z1028⟩,⟨Z1851,Z5679,Z1851,Z1851⟩,⟨Z2671,Z6338,Z2671,Z2671⟩⟩,⟨⟨(R Z349 u67 67),Z3856,Z7131,(R Z349 u67 67)⟩,⟨(R u96 Z1232 96),Z5077,(R Z7618 u118 118),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z5813,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,Z6632,Z3032,Z3032⟩⟩,⟨⟨Z621,Z4337,(R Z7224 u74 74),Z621⟩,⟨(R u96 Z1452 96),Z5240,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨(R (R Z3261 u119 119) u125 125),Z6764,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z777,Z4750,(R Z7361 u125 125),Z777⟩,⟨(R u32 Z1639 32),Z5451,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2376 112),(R Z6156 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3449,(R Z6897 u119 119),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z250,Z3697,(R (R Z7049 u74 74) u119 119),Z250⟩,⟨(R u85 Z1082 85),Z4982,(R Z7526 u118 118),(R u85 Z1082 85)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),Z5713,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6384 u118 118),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z392,Z3875,Z7156,Z392⟩,⟨Z1327,Z5133,(R Z7740 u125 125),Z1327⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5836,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3077,(R Z6684 u118 118),Z3077,Z3077⟩⟩,⟨⟨Z660,Z4461,(R (R Z7264 u74 74) u125 125),Z660⟩,⟨Z1519,Z5287,Z1519,Z1519⟩,⟨Z2240,Z6038,Z2240,Z2240⟩,⟨Z3322,Z6796,Z3322,Z3322⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4776,Z7401,(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1657 96),Z5499,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),(R Z6200 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3496,(R (R Z6916 u74 74) u125 125),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3542,Z6950,(R u65 Z62 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4849,(R Z7448 u118 118),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5574,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2467 48),Z6268,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z290,Z3771,Z7075,Z290⟩,⟨Z1138,Z5028,(R (R Z7557 u118 118) u119 119),Z1138⟩,⟨Z1977,Z5747,Z1977,Z1977⟩,⟨Z2946,(R Z6433 u119 119),Z2946,Z2946⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4049,(R Z7181 u74 74),(R (R Z536 u3 3) u9 9)⟩,⟨Z1395,Z5163,(R (R Z7790 u118 118) u125 125),Z1395⟩,⟨Z2164,Z5867,Z2164,Z2164⟩,⟨Z3158,(R Z6727 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R Z719 u74 74),Z4617,Z7293,(R Z719 u74 74)⟩,⟨(R u96 Z1561 96),Z5362,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2295,Z6090,Z2295,Z2295⟩,⟨Z3385,(R Z6844 u119 119),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z179,Z3620,(R Z6970 u125 125),Z179⟩,⟨Z1014,Z4902,Z7472,Z1014⟩,⟨Z1827,Z5636,Z1827,Z1827⟩,⟨(R u112 Z2485 112),Z6300,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z314,Z3827,(R Z7094 u125 125),Z314⟩,⟨Z1201,Z5061,Z7598,Z1201⟩,⟨(R (R Z2027 u101 101) u119 119),Z5787,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6568 u125 125),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z580,Z4209,(R Z7206 u74 74),Z580⟩,⟨(R u32 Z1424 32),Z5190,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2201,Z5956,Z2201,Z2201⟩,⟨Z3223,(R Z6747 u125 125),Z3223,Z3223⟩⟩,⟨⟨Z747,Z4709,Z7317,Z747⟩,⟨(R u96 Z1604 96),Z5404,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2347 u101 101) u125 125),Z6119,(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3427,(R (R Z6877 u118 118) u125 125),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3658,Z7025,(R u1 Z199 1)⟩,⟨Z1036,Z4942,Z7491,Z1036⟩,⟨Z1857,Z5692,Z1857,Z1857⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6346 u125 125),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z354,Z3860,(R Z7136 u125 125),Z354⟩,⟨(R u96 Z1241 96),Z5091,(R (R Z7623 u118 118) u119 119),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z5823,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3047 u115 115) u121 121),Z6646,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z632,Z4361,(R Z7250 u74 74),Z632⟩,⟨Z1466,Z5259,Z1466,Z1466⟩,⟨Z2228,(R Z6012 u118 118),Z2228,Z2228⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6779,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4755,(R Z7384 u119 119),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z5472,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),(R Z6166 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3455,(R Z6901 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z267,Z3704,Z7053,Z267⟩,⟨(R u85 (R Z1089 u81 81) 85),Z4992,(R Z7530 u125 125),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u37 Z1925 37),Z5724,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2807,Z6394,Z2807,Z2807⟩⟩,⟨⟨Z405,Z3880,Z7160,Z405⟩,⟨(R u89 Z1335 89),Z5143,Z7752,(R u89 Z1335 89)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5846,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3086,(R Z6696 u119 119),Z3086,Z3086⟩⟩,⟨⟨(R Z669 u73 73),Z4505,(R Z7275 u74 74),(R Z669 u73 73)⟩,⟨(R u32 Z1523 32),Z5297,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),Z6046,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3327,(R Z6801 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z926,Z4790,(R Z7406 u118 118),Z926⟩,⟨(R (R Z1734 u2 2) u33 33),Z5503,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2429 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3503,Z6926,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3574,(R Z6955 u119 119),(R u65 Z68 65)⟩,⟨Z991,Z4863,(R Z7452 u125 125),Z991⟩,⟨Z1796,Z5583,Z1796,Z1796⟩,⟨(R u112 Z2473 112),(R Z6276 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z294,Z3794,Z7079,Z294⟩,⟨Z1167,Z5039,(R Z7562 u119 119),Z1167⟩,⟨(R u37 Z1989 37),Z5757,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2965,(R Z6448 u125 125),Z2965,Z2965⟩⟩,⟨⟨Z548,Z4121,(R Z7188 u74 74),Z548⟩,⟨(R u89 Z1400 89),Z5173,Z7820,(R u89 Z1400 89)⟩,⟨Z2170,Z5871,Z2170,Z2170⟩,⟨Z3175,(R Z6731 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z724,Z4641,Z7301,Z724⟩,⟨(R u32 Z1576 32),Z5370,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u37 Z2312 37),(R Z6098 u125 125),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3394,Z6849,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z183,Z3637,(R Z6997 u119 119),Z183⟩,⟨Z1018,Z4910,Z7476,Z1018⟩,⟨Z1837,Z5649,Z1837,Z1837⟩,⟨Z2645,Z6316,Z2645,Z2645⟩⟩,⟨⟨Z330,Z3831,Z7101,Z330⟩,⟨(R u32 Z1210 32),Z5065,Z7603,(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),Z5795,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,(R Z6582 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z600,Z4233,(R Z7213 u74 74),Z600⟩,⟨(R u32 Z1431 32),Z5202,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,(R Z5964 u74 74),Z2205,Z2205⟩,⟨Z3228,(R Z6755 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z763,Z4725,Z7323,Z763⟩,⟨(R u96 Z1608 96),Z5413,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6134,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3434,Z6885,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3665,(R Z7038 u74 74),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1040,Z4948,(R Z7496 u118 118),Z1040⟩,⟨Z1866,Z5701,Z1866,Z1866⟩,⟨(R Z2680 u114 114),Z6351,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z374,Z3864,(R Z7141 u119 119),Z374⟩,⟨(R u96 Z1247 96),Z5105,(R Z7627 u119 119),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z5827,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,(R Z6656 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R Z643 u9 9),Z4397,(R Z7254 u74 74),(R Z643 u9 9)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5267,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2232,Z6022,Z2232,Z2232⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6786,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4761,(R Z7390 u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),Z5478,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),(R Z6174 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3463,(R Z6907 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3733,Z7059,(R Z272 u2 2)⟩,⟨Z1114,Z5007,(R Z7535 u119 119),Z1114⟩,⟨(R u37 Z1933 37),Z5730,(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6399 u125 125),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z478,Z3885,(R Z7164 u118 118),Z478⟩,⟨(R u89 Z1342 89),Z5147,(R Z7761 u118 118),(R u89 Z1342 89)⟩,⟨Z2136,Z5854,Z2136,Z2136⟩,⟨Z3100,(R Z6708 u125 125),Z3100,Z3100⟩⟩,⟨⟨Z677,Z4537,(R (R Z7279 u74 74) u119 119),Z677⟩,⟨(R u32 Z1533 32),Z5305,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),Z6051,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3335,Z6808,Z3335,Z3335⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4804,(R Z7410 u125 125),(R (R Z933 u81 81) u114 114)⟩,⟨Z1749,Z5511,Z1749,Z1749⟩,⟨(R u112 Z2433 112),(R Z6226 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3510,Z6933,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3591,Z6961,Z158⟩,⟨Z996,Z4868,(R Z7457 u119 119),Z996⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5603,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2477 112),Z6286,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z298,Z3811,Z7085,Z298⟩,⟨Z1173,Z5051,Z7588,Z1173⟩,⟨Z1995,Z5764,Z1995,Z1995⟩,⟨(R (R Z2971 u50 50) u57 57),Z6544,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4161,(R Z7195 u74 74),(R (R Z562 u67 67) u73 73)⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨(R Z2184 u74 74),(R Z5887 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3184,Z6735,Z3184,Z3184⟩⟩,⟨⟨Z738,Z4673,Z7305,Z738⟩,⟨(R u32 Z1580 32),Z5377,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2318,Z6106,Z2318,Z2318⟩,⟨Z3412,Z6863,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z187,Z3644,Z7002,Z187⟩,⟨Z1023,Z4921,(R Z7481 u118 118),Z1023⟩,⟨Z1846,Z5669,Z1846,Z1846⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6330 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z342,Z3848,Z7105,Z342⟩,⟨(R u32 Z1218 32),Z5069,(R Z7614 u119 119),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z5809,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6592,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z616,Z4277,(R Z7220 u74 74),Z616⟩,⟨(R u96 Z1445 96),Z5217,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨Z3236,(R (R Z6760 u74 74) u119 119),Z3236,Z3236⟩⟩,⟨⟨Z772,Z4740,Z7329,Z772⟩,⟨(R u32 Z1630 32),Z5417,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2362 48),Z6148,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3443,Z6891,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3672,(R Z7044 u74 74),(R u65 Z231 65)⟩,⟨(R u117 (R u85 Z1072 85) 117),Z4965,(R Z7500 u125 125),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R u37 Z1880 37),Z5705,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2754,Z6374,Z2754,Z2754⟩⟩,⟨⟨Z380,Z3870,Z7152,Z380⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5122,(R Z7632 u125 125),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2083,Z5831,Z2083,Z2083⟩,⟨Z3068,(R Z6670 u125 125),Z3068,Z3068⟩⟩,⟨⟨Z652,Z4413,(R Z7259 u74 74),Z652⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5280,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2236,Z6030,Z2236,Z2236⟩,⟨Z3318,Z6790,Z3318,Z3318⟩⟩,⟨⟨Z894,Z4769,(R (R Z7394 u119 119) u125 125),Z894⟩,⟨(R u96 Z1653 96),Z5489,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),(R Z6184 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3489,(R (R Z6912 u74 74) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z282,Z3760,(R Z7064 u119 119),Z282⟩,⟨(R Z1119 u21 21),Z5016,Z7546,(R Z1119 u21 21)⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨Z2856,Z6414,Z2856,Z2856⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3981,(R Z7168 u119 119),(R (R Z484 u2 2) u9 9)⟩,⟨Z1377,Z5152,(R Z7768 u125 125),Z1377⟩,⟨Z2146,Z5858,Z2146,Z2146⟩,⟨Z3108,(R Z6714 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z693,Z4569,(R (R (R Z7283 u74 74) u118 118) u119 119),Z693⟩,⟨(R u96 Z1547 96),Z5312,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),Z6074,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3351,(R Z6814 u119 119),Z3351,Z3351⟩⟩,⟨⟨(R Z958 u51 51),Z4816,Z7417,(R Z958 u51 51)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5554,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2437 112),Z6234,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3527,Z6940,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3538,(R Z6945 u125 125),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R (R Z983 u67 67) u81 81),Z4831,Z7444,(R (R Z983 u67 67) u81 81)⟩,⟨Z1765,Z5563,Z1765,Z1765⟩,⟨(R u48 Z2462 48),Z6258,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z287,Z3765,Z7069,Z287⟩,⟨(R u85 Z1127 85),Z5025,(R Z7551 u125 125),(R u85 Z1127 85)⟩,⟨(R (R Z1974 u101 101) u118 118),Z5744,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6428,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z531,Z4029,(R Z7173 u74 74),Z531⟩,⟨(R u89 Z1389 89),Z5159,(R Z7781 u125 125),(R u89 Z1389 89)⟩,⟨Z2156,Z5864,Z2156,Z2156⟩,⟨(R (R Z3127 u53 53) u57 57),Z6722,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z706,Z4605,(R (R (R Z7289 u74 74) u119 119) u125 125),Z706⟩,⟨(R u96 Z1558 96),Z5357,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),(R Z6085 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3375,Z6841,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3617,(R Z6967 u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨Z1005,Z4882,(R Z7469 u118 118),Z1005⟩,⟨Z1821,Z5625,Z1821,Z1821⟩,⟨(R u112 Z2482 112),Z6294,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z308,Z3823,(R Z7091 u119 119),Z308⟩,⟨(R u85 Z1186 85),Z5058,Z7594,(R u85 Z1186 85)⟩,⟨(R (R Z2024 u101 101) u119 119),Z5780,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R (R Z2993 u114 114) u121 121),Z6562,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z569,Z4193,(R (R Z7201 u74 74) u125 125),Z569⟩,⟨(R u32 Z1418 32),Z5186,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2193,(R Z5950 u125 125),Z2193,Z2193⟩,⟨(R Z3210 u118 118),(R Z6744 u119 119),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z743,Z4697,Z7313,Z743⟩,⟨(R u96 Z1601 96),Z5391,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u125 125),Z6115,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3420,(R Z6868 u125 125),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3652,(R Z7018 u119 119),(R Z192 u67 67)⟩,⟨Z1029,Z4932,Z7486,Z1029⟩,⟨Z1852,Z5681,Z1852,Z1852⟩,⟨Z2672,Z6340,Z2672,Z2672⟩⟩,⟨⟨(R Z351 u67 67),Z3857,(R Z7133 u119 119),(R Z351 u67 67)⟩,⟨(R u96 Z1235 96),Z5078,(R Z7619 u119 119),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z5814,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R Z6636 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z622,Z4341,(R Z7225 u74 74),Z622⟩,⟨(R u96 Z1456 96),Z5242,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨(R Z3262 u119 119),Z6770,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4751,Z7363,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),Z5453,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z6159,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3451,Z6898,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z261,Z3699,(R Z7050 u74 74),Z261⟩,⟨(R u117 (R u85 Z1083 85) 117),Z4984,(R Z7527 u119 119),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z5720,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨Z2795,(R Z6387 u119 119),Z2795,Z2795⟩⟩,⟨⟨Z400,Z3877,(R Z7157 u125 125),Z400⟩,⟨(R Z1328 u25 25),Z5137,(R Z7749 u118 118),(R Z1328 u25 25)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5837,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3078,(R (R Z6686 u118 118) u125 125),Z3078,Z3078⟩⟩,⟨⟨(R Z665 u73 73),Z4465,(R Z7272 u74 74),(R Z665 u73 73)⟩,⟨(R u32 Z1520 32),Z5288,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2241,Z6040,Z2241,Z2241⟩,⟨Z3323,Z6797,Z3323,Z3323⟩⟩,⟨⟨Z920,Z4779,Z7402,Z920⟩,⟨(R u96 Z1658 96),Z5500,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),(R Z6206 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3498,Z6917,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3564,Z6952,(R u65 Z64 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4854,(R Z7449 u119 119),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5576,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6270,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z291,Z3773,Z7076,Z291⟩,⟨(R Z1147 u118 118),Z5029,(R Z7559 u118 118),(R Z1147 u118 118)⟩,⟨(R u37 Z1978 37),Z5748,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2958,(R Z6436 u119 119),Z2958,Z2958⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4053,(R Z7182 u74 74),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1397 89),Z5164,(R Z7795 u125 125),(R u89 Z1397 89)⟩,⟨Z2165,Z5868,Z2165,Z2165⟩,⟨Z3163,Z6728,Z3163,Z3163⟩⟩,⟨⟨(R Z720 u74 74),Z4625,Z7297,(R Z720 u74 74)⟩,⟨(R u32 Z1573 32),Z5363,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u37 Z2303 37),Z6092,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3388,Z6845,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z180,Z3632,Z6992,Z180⟩,⟨Z1015,Z4903,(R Z7473 u125 125),Z1015⟩,⟨Z1828,Z5637,Z1828,Z1828⟩,⟨(R u112 Z2487 112),Z6310,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3828,Z7097,Z320⟩,⟨(R u32 Z1203 32),Z5062,(R Z7600 u118 118),(R u32 Z1203 32)⟩,⟨(R Z2028 u119 119),Z5788,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2998 u114 114),Z6574,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z588,Z4217,(R Z7208 u74 74),Z588⟩,⟨(R u32 Z1425 32),Z5192,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2202,Z5958,Z2202,Z2202⟩,⟨Z3224,(R Z6749 u74 74),Z3224,Z3224⟩⟩,⟨⟨Z748,Z4713,Z7318,Z748⟩,⟨(R u96 Z1605 96),Z5405,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z6120,Z2348,Z2348⟩,⟨Z3428,(R (R Z6880 u119 119) u125 125),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3660,(R Z7029 u118 118),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1037,Z4943,Z7492,Z1037⟩,⟨Z1859,Z5693,Z1859,Z1859⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6348 u125 125),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z356,Z3861,Z7138,Z356⟩,⟨(R u96 Z1242 96),Z5097,(R Z7624 u118 118),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z5824,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3048 u121 121),Z6648,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z634,Z4365,(R Z7251 u74 74),Z634⟩,⟨Z1476,Z5263,Z1476,Z1476⟩,⟨Z2229,(R Z6014 u119 119),Z2229,Z2229⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6780,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4757,Z7386,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z5473,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),(R Z6168 u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3456,(R Z6902 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3706,Z7054,(R Z268 u2 2)⟩,⟨Z1095,Z5001,Z7532,Z1095⟩,⟨(R u37 Z1929 37),Z5726,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6396,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z471,Z3881,Z7161,Z471⟩,⟨(R u89 Z1337 89),Z5144,(R Z7753 u125 125),(R u89 Z1337 89)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5849,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3087,(R (R Z6698 u119 119) u125 125),Z3087,Z3087⟩⟩,⟨⟨(R Z670 u73 73),Z4509,(R Z7276 u74 74),(R Z670 u73 73)⟩,⟨(R u32 Z1530 32),Z5298,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),Z6048,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3328,(R Z6802 u119 119),Z3328,Z3328⟩⟩,⟨⟨(R Z930 u81 81),Z4794,(R Z7407 u119 119),(R Z930 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5504,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z6218 u74 74) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3505,Z6929,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3575,Z6956,(R u65 Z71 65)⟩,⟨Z992,Z4865,Z7454,Z992⟩,⟨(R (R Z1812 u97 97) u115 115),Z5585,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2474 112),(R Z6278 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z295,Z3799,Z7080,Z295⟩,⟨(R Z1169 u21 21),Z5040,(R (R Z7563 u119 119) u125 125),(R Z1169 u21 21)⟩,⟨(R u37 Z1990 37),Z5758,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6534,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z557,Z4149,(R Z7189 u74 74),Z557⟩,⟨(R u89 Z1401 89),Z5175,(R Z7822 u125 125),(R u89 Z1401 89)⟩,⟨Z2176,Z5872,Z2176,Z2176⟩,⟨Z3176,Z6732,Z3176,Z3176⟩⟩,⟨⟨Z735,Z4645,(R Z7302 u118 118),Z735⟩,⟨(R u32 Z1577 32),Z5373,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u37 Z2313 37),(R Z6100 u125 125),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3395,(R Z6851 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z184,Z3639,Z6998,Z184⟩,⟨Z1019,Z4911,Z7477,Z1019⟩,⟨Z1843,Z5652,Z1843,Z1843⟩,⟨Z2646,Z6322,Z2646,Z2646⟩⟩,⟨⟨Z334,Z3832,(R Z7102 u118 118),Z334⟩,⟨(R u32 Z1212 32),Z5066,(R Z7604 u125 125),(R u32 Z1212 32)⟩,⟨(R u48 Z2035 48),Z5797,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3009,(R Z6584 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z612 u74 74),Z4237,(R (R Z7214 u74 74) u125 125),(R Z612 u74 74)⟩,⟨(R u32 Z1432 32),Z5203,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2207,Z5966,Z2207,Z2207⟩,⟨Z3233,(R Z6757 u74 74),Z3233,Z3233⟩⟩,⟨⟨Z764,Z4729,Z7325,Z764⟩,⟨(R u32 Z1627 32),Z5414,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),Z6136,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3436,Z6886,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3666,(R Z7039 u74 74),(R u65 Z221 65)⟩,⟨Z1041,Z4950,(R Z7497 u119 119),Z1041⟩,⟨Z1869,Z5702,Z1869,Z1869⟩,⟨Z2748,Z6362,Z2748,Z2748⟩⟩,⟨⟨Z377,Z3866,Z7142,Z377⟩,⟨(R u89 Z1281 89),Z5106,(R (R Z7629 u119 119) u125 125),(R u89 Z1281 89)⟩,⟨(R u112 Z2073 112),Z5828,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3054,(R Z6660 u119 119),Z3054,Z3054⟩⟩,⟨⟨(R Z644 u9 9),Z4401,(R Z7255 u74 74),(R Z644 u9 9)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5272,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2233,Z6024,Z2233,Z2233⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6787,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4763,(R (R Z7391 u118 118) u125 125),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1650 96),Z5480,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,(R Z6178 u74 74),Z2401,Z2401⟩,⟨Z3465,(R Z6908 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z276,Z3756,Z7061,Z276⟩,⟨Z1115,Z5012,Z7536,Z1115⟩,⟨(R u37 Z1934 37),Z5731,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2840,(R Z6400 u125 125),Z2840,Z2840⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3886,(R Z7165 u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨Z1351,Z5148,(R Z7764 u119 119),Z1351⟩,⟨Z2141,Z5855,Z2141,Z2141⟩,⟨Z3101,(R Z6710 u125 125),Z3101,Z3101⟩⟩,⟨⟨Z678,Z4545,(R Z7280 u74 74),Z678⟩,⟨(R u32 Z1534 32),Z5306,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z6062,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3337,Z6809,Z3337,Z3337⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4805,Z7413,(R (R Z934 u81 81) u114 114)⟩,⟨Z1751,Z5526,Z1751,Z1751⟩,⟨(R u112 Z2434 112),(R Z6228 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3512,Z6936,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3613,Z6962,Z159⟩,⟨Z997,Z4872,Z7458,Z997⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5610,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2478 112),Z6288,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z299,Z3813,Z7086,Z299⟩,⟨(R u85 Z1175 85),Z5052,Z7590,(R u85 Z1175 85)⟩,⟨Z1996,Z5767,Z1996,Z1996⟩,⟨Z2984,Z6548,Z2984,Z2984⟩⟩,⟨⟨(R Z563 u67 67),Z4169,(R Z7196 u74 74),(R Z563 u67 67)⟩,⟨Z1406,Z5179,Z1406,Z1406⟩,⟨(R Z2185 u74 74),Z5914,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3205 u118 118) u125 125),Z6738,(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨Z739,Z4681,(R Z7306 u125 125),Z739⟩,⟨(R u32 Z1581 32),Z5381,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2328,Z6110,Z2328,Z2328⟩,⟨Z3413,(R Z6864 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3645,(R Z7004 u118 118),(R Z188 u67 67)⟩,⟨Z1024,Z4923,(R (R Z7482 u118 118) u125 125),Z1024⟩,⟨Z1847,Z5671,Z1847,Z1847⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6332 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z346,Z3852,(R Z7106 u125 125),Z346⟩,⟨(R u32 Z1219 32),Z5070,Z7615,(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z5810,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6594,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4293,(R Z7221 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1446 96),Z5221,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,Z5990,Z2218,Z2218⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z6761 u74 74),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z773,Z4741,Z7355,Z773⟩,⟨(R u32 Z1632 32),Z5422,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2363 48),(R Z6150 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3445,Z6892,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3675,(R Z7046 u74 74),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1076 85),Z4969,Z7522,(R u85 Z1076 85)⟩,⟨(R u37 Z1886 37),Z5706,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6375,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z3871,(R Z7153 u118 118),Z383⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5124,Z7734,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2084,Z5832,Z2084,Z2084⟩,⟨Z3073,(R Z6672 u125 125),Z3073,Z3073⟩⟩,⟨⟨Z654,Z4417,(R (R Z7260 u74 74) u118 118),Z654⟩,⟨(R u89 Z1504 89),Z5281,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2237,Z6032,Z2237,Z2237⟩,⟨Z3319,Z6791,Z3319,Z3319⟩⟩,⟨⟨(R Z904 u2 2),Z4771,(R Z7396 u125 125),(R Z904 u2 2)⟩,⟨(R u96 Z1654 96),Z5493,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),(R Z6194 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3491,(R (R Z6913 u74 74) u119 119),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z283,Z3761,Z7065,Z283⟩,⟨Z1121,Z5019,(R Z7547 u118 118),Z1121⟩,⟨Z1968,Z5739,Z1968,Z1968⟩,⟨Z2864,Z6416,Z2864,Z2864⟩⟩,⟨⟨Z512,Z3993,(R (R Z7169 u119 119) u125 125),Z512⟩,⟨Z1380,Z5154,Z7776,Z1380⟩,⟨Z2151,Z5859,Z2151,Z2151⟩,⟨Z3109,Z6715,Z3109,Z3109⟩⟩,⟨⟨Z694,Z4573,(R (R Z7285 u74 74) u118 118),Z694⟩,⟨(R u96 Z1548 96),Z5318,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),Z6076,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3352,Z6815,Z3352,Z3352⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4817,(R Z7418 u118 118),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1760 u97 97),Z5557,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2456 48),Z6238,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3528,(R Z6941 u118 118),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3539,Z6946,(R u65 Z20 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z4839,Z7446,(R (R Z984 u81 81) u115 115)⟩,⟨Z1770,Z5565,Z1770,Z1770⟩,⟨(R u48 Z2465 48),Z6260,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z288,Z3767,Z7072,Z288⟩,⟨(R u85 Z1129 85),Z5026,(R Z7553 u119 119),(R u85 Z1129 85)⟩,⟨(R (R Z1975 u101 101) u118 118),Z5745,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6430 u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4041,(R Z7174 u74 74),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1390 89),Z5160,(R Z7783 u119 119),(R u89 Z1390 89)⟩,⟨Z2159,Z5865,Z2159,Z2159⟩,⟨(R (R Z3130 u53 53) u57 57),Z6724,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z707,Z4609,(R (R Z7291 u74 74) u125 125),Z707⟩,⟨(R u96 Z1559 96),Z5359,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),(R Z6086 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3380,Z6842,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3618,Z6968,(R (R Z165 u2 2) u3 3)⟩,⟨Z1010,Z4899,(R Z7470 u119 119),Z1010⟩,⟨Z1822,Z5634,Z1822,Z1822⟩,⟨(R u112 Z2483 112),Z6295,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z309,Z3824,Z7092,Z309⟩,⟨(R u85 Z1188 85),Z5059,Z7595,(R u85 Z1188 85)⟩,⟨(R Z2025 u101 101),Z5784,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R Z2994 u114 114) u121 121),Z6564,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z573,Z4197,(R Z7202 u74 74),Z573⟩,⟨(R u32 Z1419 32),Z5188,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2199,(R Z5951 u125 125),Z2199,Z2199⟩,⟨Z3211,Z6745,Z3211,Z3211⟩⟩,⟨⟨Z745,Z4701,(R Z7315 u118 118),Z745⟩,⟨(R u96 Z1602 96),Z5396,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2345 u101 101) u125 125),Z6116,(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3424,(R (R Z6874 u118 118) u119 119),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z194,Z3654,Z7020,Z194⟩,⟨Z1030,Z4936,(R Z7487 u125 125),Z1030⟩,⟨Z1854,Z5684,Z1854,Z1854⟩,⟨Z2673,Z6342,Z2673,Z2673⟩⟩,⟨⟨(R Z352 u67 67),Z3858,Z7134,(R Z352 u67 67)⟩,⟨(R u96 Z1236 96),Z5083,Z7621,(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z5815,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3044,(R Z6640 u119 119),Z3044,Z3044⟩⟩,⟨⟨Z627,Z4349,(R (R Z7226 u74 74) u125 125),Z627⟩,⟨(R u96 Z1457 96),Z5253,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2226,Z6006,Z2226,Z2226⟩,⟨Z3264,Z6772,Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4752,(R Z7378 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),Z5459,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z6160,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3452,Z6899,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z262,Z3701,(R Z7051 u74 74),Z262⟩,⟨(R u117 (R u85 Z1084 85) 117),Z4988,Z7528,(R u117 (R u85 Z1084 85) 117)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z5721,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨Z2796,(R Z6388 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z403,Z3878,(R Z7158 u118 118),Z403⟩,⟨(R Z1329 u25 25),Z5138,(R Z7750 u119 119),(R Z1329 u25 25)⟩,⟨Z2110,Z5843,Z2110,Z2110⟩,⟨Z3080,(R (R Z6688 u118 118) u125 125),Z3080,Z3080⟩⟩,⟨⟨(R Z666 u73 73),Z4493,(R (R Z7273 u74 74) u118 118),(R Z666 u73 73)⟩,⟨(R u32 Z1521 32),Z5291,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z6042,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3325,Z6799,Z3325,Z3325⟩⟩,⟨⟨Z921,Z4783,Z7404,Z921⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨(R u48 Z2411 48),(R Z6208 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3500,Z6918,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3566,Z6953,(R u65 Z65 65)⟩,⟨Z989,Z4861,Z7450,Z989⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5577,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6272,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z292,Z3774,(R Z7077 u118 118),Z292⟩,⟨Z1148,Z5034,(R (R Z7560 u118 118) u125 125),Z1148⟩,⟨(R u37 Z1980 37),Z5749,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z2959,Z6440,Z2959,Z2959⟩⟩,⟨⟨Z544,Z4101,(R (R Z7184 u74 74) u119 119),Z544⟩,⟨(R u89 Z1398 89),Z5165,(R Z7818 u118 118),(R u89 Z1398 89)⟩,⟨Z2167,Z5869,Z2167,Z2167⟩,⟨Z3166,Z6729,Z3166,Z3166⟩⟩,⟨⟨Z721,Z4629,Z7298,Z721⟩,⟨(R u32 Z1574 32),Z5368,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u37 Z2306 37),Z6094,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3392,Z6846,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z181,Z3633,Z6994,Z181⟩,⟨Z1016,Z4904,(R Z7474 u118 118),Z1016⟩,⟨Z1832,Z5638,Z1832,Z1832⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6312,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨(R Z322 u3 3),Z3829,Z7098,(R Z322 u3 3)⟩,⟨(R u32 Z1206 32),Z5063,(R Z7601 u119 119),(R u32 Z1206 32)⟩,⟨(R (R Z2029 u101 101) u119 119),Z5791,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z2999,Z6576,Z2999,Z2999⟩⟩,⟨⟨Z590,Z4221,(R (R Z7211 u74 74) u119 119),Z590⟩,⟨(R u32 Z1426 32),Z5196,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,Z5960,Z2203,Z2203⟩,⟨Z3225,(R Z6750 u74 74),Z3225,Z3225⟩⟩,⟨⟨Z749,Z4717,(R Z7319 u125 125),Z749⟩,⟨(R u96 Z1606 96),Z5408,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z6130,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3430,(R Z6883 u125 125),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3661,Z7034,(R u1 Z205 1)⟩,⟨Z1038,Z4946,Z7494,Z1038⟩,⟨Z1860,Z5697,Z1860,Z1860⟩,⟨(R (R Z2677 u114 114) u115 115),Z6349,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z357,Z3862,Z7139,Z357⟩,⟨(R u96 Z1244 96),Z5100,(R Z7625 u118 118),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z5825,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z6650 u125 125),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z639 u9 9),Z4385,(R (R Z7252 u74 74) u118 118),(R Z639 u9 9)⟩,⟨Z1482,Z5265,Z1482,Z1482⟩,⟨Z2230,(R Z6016 u119 119),Z2230,Z2230⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6783,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4758,(R Z7387 u125 125),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),Z5476,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),(R Z6170 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3460,(R Z6903 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3708,Z7055,(R Z269 u2 2)⟩,⟨Z1108,Z5002,Z7533,Z1108⟩,⟨(R u37 Z1930 37),Z5727,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6397 u125 125),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z472,Z3882,(R Z7162 u125 125),Z472⟩,⟨(R u89 Z1338 89),Z5145,Z7757,(R u89 Z1338 89)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5852,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3093,(R (R Z6700 u119 119) u125 125),Z3093,Z3093⟩⟩,⟨⟨Z671,Z4517,(R (R Z7277 u74 74) u125 125),Z671⟩,⟨(R u32 Z1531 32),Z5303,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),Z6049,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3331,Z6803,Z3331,Z3331⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4795,Z7408,(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5505,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z6220 u74 74) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3506,(R Z6931 u125 125),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3577,Z6957,(R Z87 u74 74)⟩,⟨Z993,Z4866,Z7455,Z993⟩,⟨(R (R Z1813 u67 67) u97 97),Z5586,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2475 112),(R Z6280 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z296,Z3800,(R Z7081 u125 125),Z296⟩,⟨(R Z1170 u21 21),Z5042,Z7564,(R Z1170 u21 21)⟩,⟨(R u37 Z1991 37),Z5759,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6536,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4153,(R Z7192 u74 74),(R (R Z559 u67 67) u73 73)⟩,⟨(R u89 Z1402 89),Z5176,(R Z7825 u118 118),(R u89 Z1402 89)⟩,⟨Z2179,Z5874,Z2179,Z2179⟩,⟨Z3181,Z6733,Z3181,Z3181⟩⟩,⟨⟨Z736,Z4665,(R Z7303 u119 119),Z736⟩,⟨(R u32 Z1578 32),Z5375,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2314,(R Z6102 u74 74),Z2314,Z2314⟩,⟨Z3397,Z6853,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z185,Z3641,Z6999,Z185⟩,⟨Z1021,Z4916,(R Z7478 u125 125),Z1021⟩,⟨Z1844,Z5658,Z1844,Z1844⟩,⟨Z2647,Z6324,Z2647,Z2647⟩⟩,⟨⟨Z336,Z3842,(R Z7103 u119 119),Z336⟩,⟨(R u32 Z1215 32),Z5067,Z7612,(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),Z5805,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R Z6586 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R Z613 u74 74),Z4245,(R Z7217 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1440 96),Z5211,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2208,Z5970,Z2208,Z2208⟩,⟨Z3234,(R Z6758 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z765,Z4733,(R Z7327 u118 118),Z765⟩,⟨(R u32 Z1628 32),Z5415,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z6142,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,Z6887,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3668,(R Z7040 u74 74),(R u65 Z225 65)⟩,⟨(R u85 Z1070 85),Z4956,Z7498,(R u85 Z1070 85)⟩,⟨Z1870,Z5703,Z1870,Z1870⟩,⟨Z2749,Z6366,Z2749,Z2749⟩⟩,⟨⟨Z378,Z3868,Z7143,Z378⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5107,Z7630,(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2074 112),Z5829,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3055,Z6664,Z3055,Z3055⟩⟩,⟨⟨Z647,Z4405,(R (R Z7256 u74 74) u125 125),Z647⟩,⟨(R u89 Z1498 89),Z5276,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2234,(R Z6026 u125 125),Z2234,Z2234⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6788 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4767,(R Z7392 u119 119),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1651 96),Z5484,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),(R Z6180 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3467,(R Z6910 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z277,Z3758,Z7062,Z277⟩,⟨(R Z1116 u21 21),Z5014,Z7537,(R Z1116 u21 21)⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨Z2841,Z6410,Z2841,Z2841⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3973,(R (R Z7166 u118 118) u125 125),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1359 u74 74),Z5150,(R (R Z7765 u119 119) u125 125),(R Z1359 u74 74)⟩,⟨Z2144,Z5856,Z2144,Z2144⟩,⟨Z3103,(R Z6712 u125 125),Z3103,Z3103⟩⟩,⟨⟨Z689,Z4549,(R Z7281 u74 74),Z689⟩,⟨(R u32 Z1535 32),Z5308,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),Z6064,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3339,Z6811,Z3339,Z3339⟩⟩,⟨⟨Z936,Z4808,Z7414,Z936⟩,⟨Z1753,Z5529,Z1753,Z1753⟩,⟨(R u112 Z2435 112),(R (R Z6230 u74 74) u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3514,Z6937,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3614,Z6964,Z160⟩,⟨Z998,Z4873,Z7459,Z998⟩,⟨Z1818,Z5618,Z1818,Z1818⟩,⟨(R u112 Z2479 112),(R Z6290 u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z300,Z3816,Z7088,Z300⟩,⟨(R u85 Z1177 85),Z5053,Z7591,(R u85 Z1177 85)⟩,⟨Z2002,Z5775,Z2002,Z2002⟩,⟨Z2985,(R Z6552 u118 118),Z2985,Z2985⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4177,(R (R Z7197 u74 74) u118 118),(R (R Z564 u67 67) u73 73)⟩,⟨Z1411,Z5183,Z1411,Z1411⟩,⟨(R Z2188 u74 74),Z5930,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z3206 u118 118) u125 125),Z6739,(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z740,Z4685,Z7307,Z740⟩,⟨(R u32 Z1582 32),Z5386,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2334,Z6112,Z2334,Z2334⟩,⟨Z3415,(R Z6865 u119 119),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3647,Z7006,(R Z189 u67 67)⟩,⟨Z1025,Z4926,(R Z7483 u119 119),Z1025⟩,⟨Z1848,Z5677,Z1848,Z1848⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6334 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z347 u67 67),Z3854,Z7128,(R Z347 u67 67)⟩,⟨(R u32 Z1221 32),Z5071,Z7616,(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z5811,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6596,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4305,(R (R Z7222 u74 74) u118 118),Z618⟩,⟨(R u96 Z1450 96),Z5230,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2219,Z5992,Z2219,Z2219⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z6762 u74 74),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z774,Z4744,(R Z7358 u119 119),Z774⟩,⟨(R u32 Z1633 32),Z5434,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),(R Z6152 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3446,Z6895,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3677,(R Z7047 u74 74),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u117 (R u85 Z1077 85) 117),Z4971,Z7524,(R u117 (R u85 Z1077 85) 117)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5707,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6378,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z385,Z3873,(R Z7154 u119 119),Z385⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5125,(R Z7736 u118 118),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5833,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3074,(R (R Z6676 u118 118) u119 119),Z3074,Z3074⟩⟩,⟨⟨Z658,Z4433,(R (R Z7261 u74 74) u119 119),Z658⟩,⟨(R u85 Z1506 85),Z5283,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2238,(R Z6034 u74 74),Z2238,Z2238⟩,⟨Z3320,(R Z6792 u125 125),Z3320,Z3320⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4774,(R Z7397 u125 125),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1655 96),Z5494,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),(R Z6196 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3493,(R Z6914 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z284,Z3762,Z7066,Z284⟩,⟨(R u85 Z1122 85),Z5020,(R Z7548 u119 119),(R u85 Z1122 85)⟩,⟨(R (R Z1971 u101 101) u118 118),Z5741,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2865,Z6422,Z2865,Z2865⟩⟩,⟨⟨Z518,Z4013,Z7170,Z518⟩,⟨(R Z1381 u25 25),Z5156,(R Z7777 u118 118),(R Z1381 u25 25)⟩,⟨Z2153,Z5860,Z2153,Z2153⟩,⟨Z3115,Z6716,Z3115,Z3115⟩⟩,⟨⟨Z695,Z4581,(R (R (R Z7286 u74 74) u118 118) u125 125),Z695⟩,⟨(R u96 Z1549 96),Z5323,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),Z6078,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3357,Z6816,Z3357,Z3357⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4818,(R Z7419 u119 119),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5558,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2457 48),Z6240,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3531,(R Z6942 u119 119),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3540,Z6949,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4848,Z7447,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5572,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z6266,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z289,Z3769,Z7073,Z289⟩,⟨Z1133,Z5027,(R Z7556 u125 125),Z1133⟩,⟨(R Z1976 u118 118),Z5746,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2892 u118 118),(R Z6432 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4045,(R Z7175 u74 74),(R (R Z534 u3 3) u9 9)⟩,⟨Z1394,Z5161,(R Z7788 u118 118),Z1394⟩,⟨Z2162,Z5866,Z2162,Z2162⟩,⟨(R (R Z3131 u53 53) u57 57),Z6725,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4613,(R (R Z7292 u74 74) u125 125),(R Z718 u74 74)⟩,⟨(R u96 Z1560 96),Z5360,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),(R Z6088 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3384,(R Z6843 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z178,Z3619,Z6969,Z178⟩,⟨Z1011,Z4900,Z7471,Z1011⟩,⟨Z1825,Z5635,Z1825,Z1825⟩,⟨(R u112 Z2484 112),Z6298,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z310,Z3826,Z7093,Z310⟩,⟨(R Z1199 u119 119),Z5060,(R Z7596 u125 125),(R Z1199 u119 119)⟩,⟨(R (R Z2026 u101 101) u119 119),Z5785,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6566 u125 125),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z579,Z4201,(R Z7205 u74 74),Z579⟩,⟨(R u32 Z1420 32),Z5189,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2200,Z5954,Z2200,Z2200⟩,⟨Z3222,Z6746,Z3222,Z3222⟩⟩,⟨⟨Z746,Z4705,(R Z7316 u119 119),Z746⟩,⟨(R u96 Z1603 96),Z5403,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2346 u101 101) u125 125),Z6118,(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3425,(R Z6876 u118 118),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3656,(R Z7021 u125 125),(R u1 Z195 1)⟩,⟨Z1031,Z4940,(R Z7488 u125 125),Z1031⟩,⟨Z1856,Z5686,Z1856,Z1856⟩,⟨Z2674,Z6344,Z2674,Z2674⟩⟩,⟨⟨Z353,Z3859,Z7135,Z353⟩,⟨(R u96 Z1238 96),Z5084,(R Z7622 u125 125),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z5816,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3046 u115 115) u121 121),Z6644,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z628,Z4353,(R Z7248 u74 74),Z628⟩,⟨(R u96 Z1458 96),Z5257,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2227,Z6008,Z2227,Z2227⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6778 u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4754,(R Z7379 u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z5464,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z6164,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3454,(R Z6900 u125 125),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z263,Z3703,(R (R Z7052 u74 74) u125 125),Z263⟩,⟨(R u117 (R u85 Z1088 85) 117),Z4989,Z7529,(R u117 (R u85 Z1088 85) 117)⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨Z2797,Z6392,Z2797,Z2797⟩⟩,⟨⟨Z404,Z3879,(R Z7159 u119 119),Z404⟩,⟨Z1333,Z5139,Z7751,Z1333⟩,⟨(R (R Z2130 u97 97) u121 121),Z5845,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3081,(R Z6692 u119 119),Z3081,Z3081⟩⟩,⟨⟨(R Z667 u73 73),Z4501,(R (R Z7274 u74 74) u119 119),(R Z667 u73 73)⟩,⟨(R u32 Z1522 32),Z5293,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2248 48),Z6044,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3326,Z6800,Z3326,Z3326⟩⟩,⟨⟨Z923,Z4789,Z7405,Z923⟩,⟨Z1723,Z5502,Z1723,Z1723⟩,⟨(R u112 Z2428 112),(R Z6212 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3501,Z6925,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3572,(R Z6954 u118 118),(R u65 Z67 65)⟩,⟨Z990,Z4862,Z7451,Z990⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5580,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R Z6274 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z293,Z3793,(R Z7078 u119 119),Z293⟩,⟨Z1166,Z5035,(R Z7561 u119 119),Z1166⟩,⟨(R u37 Z1988 37),Z5752,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2962,Z6444,Z2962,Z2962⟩⟩,⟨⟨Z545,Z4117,(R (R Z7187 u74 74) u125 125),Z545⟩,⟨(R u89 Z1399 89),Z5171,(R Z7819 u119 119),(R u89 Z1399 89)⟩,⟨Z2168,Z5870,Z2168,Z2168⟩,⟨Z3167,(R Z6730 u125 125),Z3167,Z3167⟩⟩,⟨⟨(R Z723 u74 74),Z4633,Z7300,(R Z723 u74 74)⟩,⟨(R u32 Z1575 32),Z5369,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u37 Z2310 37),Z6096,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3393,(R Z6847 u125 125),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z182,Z3635,Z6995,Z182⟩,⟨Z1017,Z4905,(R Z7475 u119 119),Z1017⟩,⟨Z1834,Z5643,Z1834,Z1834⟩,⟨Z2628,Z6314,Z2628,Z2628⟩⟩,⟨⟨(R Z326 u3 3),Z3830,Z7100,(R Z326 u3 3)⟩,⟨(R u32 Z1209 32),Z5064,Z7602,(R u32 Z1209 32)⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨Z3005,Z6580,Z3005,Z3005⟩⟩,⟨⟨Z591,Z4229,(R Z7212 u74 74),Z591⟩,⟨(R u32 Z1430 32),Z5198,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,(R Z5962 u74 74),Z2204,Z2204⟩,⟨Z3226,(R Z6754 u74 74),Z3226,Z3226⟩⟩,⟨⟨Z761,Z4721,Z7322,Z761⟩,⟨(R u96 Z1607 96),Z5409,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z6132,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3433,(R Z6884 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3663,(R Z7037 u74 74),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1039,Z4947,Z7495,Z1039⟩,⟨Z1865,Z5698,Z1865,Z1865⟩,⟨(R (R Z2678 u114 114) u115 115),Z6350,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z359,Z3863,(R Z7140 u118 118),Z359⟩,⟨(R u96 Z1245 96),Z5101,(R (R Z7626 u118 118) u125 125),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z5826,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z6652 u125 125),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z640 u9 9),Z4389,(R (R Z7253 u74 74) u119 119),(R Z640 u9 9)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5266,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2231,Z6020,Z2231,Z2231⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6784,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4760,(R (R Z7388 u118 118) u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),Z5477,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),(R Z6172 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3462,(R Z6904 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3710,Z7058,(R Z270 u2 2)⟩,⟨Z1113,Z5004,(R Z7534 u118 118),Z1113⟩,⟨(R u37 Z1931 37),Z5728,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6398 u125 125),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z475,Z3884,(R (R Z7163 u118 118) u119 119),Z475⟩,⟨(R u89 Z1340 89),Z5146,(R Z7758 u125 125),(R u89 Z1340 89)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5853,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3099,Z6704,Z3099,Z3099⟩⟩,⟨⟨Z676,Z4533,(R (R Z7278 u74 74) u118 118),Z676⟩,⟨(R u32 Z1532 32),Z5304,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z6050,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3333,(R Z6805 u125 125),Z3333,Z3333⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4799,Z7409,(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5508,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z6224 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3508,Z6932,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3589,(R Z6958 u125 125),Z141⟩,⟨Z995,Z4867,(R Z7456 u118 118),Z995⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5597,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2476 112),Z6282,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z297,Z3810,Z7082,Z297⟩,⟨(R Z1172 u21 21),Z5050,(R Z7566 u125 125),(R Z1172 u21 21)⟩,⟨(R u37 Z1993 37),Z5760,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6542,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4157,(R Z7193 u74 74),(R (R Z560 u67 67) u73 73)⟩,⟨Z1403,Z5177,(R (R Z7829 u119 119) u125 125),Z1403⟩,⟨Z2183,Z5875,Z2183,Z2183⟩,⟨Z3182,Z6734,Z3182,Z3182⟩⟩,⟨⟨Z737,Z4669,Z7304,Z737⟩,⟨(R u32 Z1579 32),Z5376,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u37 Z2315 37),(R Z6104 u74 74),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3399,(R Z6855 u125 125),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z186,Z3642,(R Z7000 u125 125),Z186⟩,⟨Z1022,Z4920,(R (R Z7479 u118 118) u119 119),Z1022⟩,⟨Z1845,Z5668,Z1845,Z1845⟩,⟨Z2648,Z6328,Z2648,Z2648⟩⟩,⟨⟨Z340,Z3847,Z7104,Z340⟩,⟨(R u32 Z1216 32),Z5068,(R Z7613 u118 118),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z5807,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6588 u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4249,(R Z7218 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1444 96),Z5213,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨Z3235,(R (R Z6759 u74 74) u118 118),Z3235,Z3235⟩⟩,⟨⟨Z771,Z4734,(R Z7328 u119 119),Z771⟩,⟨(R u32 Z1629 32),Z5416,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6146,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,Z6888,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3670,(R Z7043 u74 74),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1071 85),Z4957,Z7499,(R u85 Z1071 85)⟩,⟨(R u37 Z1875 37),Z5704,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2750,Z6373,Z2750,Z2750⟩⟩,⟨⟨Z379,Z3869,(R Z7144 u125 125),Z379⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5117,(R Z7631 u125 125),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),Z5830,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3056,Z6668,Z3056,Z3056⟩⟩,⟨⟨Z648,Z4409,(R Z7258 u74 74),Z648⟩,⟨(R u85 Z1500 85),Z5277,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2235,(R Z6028 u125 125),Z2235,Z2235⟩,⟨Z3317,(R Z6789 u119 119),Z3317,Z3317⟩⟩,⟨⟨Z883,Z4768,(R Z7393 u119 119),Z883⟩,⟨(R u96 Z1652 96),Z5487,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),(R Z6182 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3488,(R Z6911 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z281,Z3759,(R Z7063 u118 118),Z281⟩,⟨(R Z1117 u21 21),Z5015,(R Z7538 u125 125),(R Z1117 u21 21)⟩,⟨Z1950,Z5734,Z1950,Z1950⟩,⟨Z2843,Z6412,Z2843,Z2843⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3977,(R Z7167 u119 119),(R (R Z483 u2 2) u9 9)⟩,⟨Z1360,Z5151,(R Z7767 u125 125),Z1360⟩,⟨Z2145,Z5857,Z2145,Z2145⟩,⟨Z3104,Z6713,Z3104,Z3104⟩⟩,⟨⟨Z690,Z4553,(R (R Z7282 u74 74) u125 125),Z690⟩,⟨(R u96 Z1546 96),Z5309,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),Z6066,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3341,(R Z6813 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z941,Z4812,Z7416,Z941⟩,⟨Z1756,Z5541,Z1756,Z1756⟩,⟨(R u112 Z2436 112),(R (R Z6232 u74 74) u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3515,Z6939,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3615,Z6965,Z161⟩,⟨Z999,Z4875,(R Z7460 u125 125),Z999⟩,⟨Z1819,Z5621,Z1819,Z1819⟩,⟨(R u112 Z2480 112),(R Z6292 u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z302,Z3820,Z7089,Z302⟩,⟨Z1180,Z5054,(R Z7592 u118 118),Z1180⟩,⟨Z2010,Z5776,Z2010,Z2010⟩,⟨Z2988,(R Z6556 u119 119),Z2988,Z2988⟩⟩,⟨⟨Z565,Z4181,(R Z7199 u74 74),Z565⟩,⟨Z1413,Z5184,Z1413,Z1413⟩,⟨Z2189,(R Z5934 u118 118),Z2189,Z2189⟩,⟨(R Z3207 u125 125),Z6741,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z741,Z4689,Z7310,Z741⟩,⟨(R u96 Z1599 96),Z5388,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2342 u101 101) u125 125),Z6113,(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3417,Z6866,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3649,(R Z7008 u125 125),(R Z190 u67 67)⟩,⟨Z1027,Z4927,(R Z7484 u119 119),Z1027⟩,⟨Z1850,Z5678,Z1850,Z1850⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6336 u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z348 u67 67),Z3855,Z7130,(R Z348 u67 67)⟩,⟨(R u96 Z1229 96),Z5072,(R Z7617 u125 125),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z5812,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R Z6600 u125 125),Z3031,Z3031⟩⟩,⟨⟨Z620,Z4333,(R (R Z7223 u74 74) u119 119),Z620⟩,⟨(R u96 Z1451 96),Z5237,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨(R Z3260 u125 125),(R (R Z6763 u74 74) u125 125),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z775,Z4746,Z7360,Z775⟩,⟨(R u32 Z1636 32),Z5439,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),(R Z6154 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3447,(R Z6896 u118 118),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z247,Z3686,(R (R Z7048 u74 74) u118 118),Z247⟩,⟨(R u117 (R u85 Z1078 85) 117),Z4981,Z7525,(R u117 (R u85 Z1078 85) 117)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5712,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6380,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z386,Z3874,Z7155,Z386⟩,⟨Z1307,Z5128,Z7739,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5834,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3075,(R Z6680 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z659,Z4449,(R Z7262 u74 74),Z659⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5284,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2239,(R Z6036 u74 74),Z2239,Z2239⟩,⟨Z3321,Z6793,Z3321,Z3321⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4775,Z7398,(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1656 96),Z5498,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),(R Z6198 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3495,(R Z6915 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z285,Z3763,(R Z7067 u125 125),Z285⟩,⟨(R u85 Z1124 85),Z5022,Z7549,(R u85 Z1124 85)⟩,⟨(R Z1972 u101 101),Z5742,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2866,Z6424,Z2866,Z2866⟩⟩,⟨⟨Z519,Z4017,(R Z7171 u125 125),Z519⟩,⟨(R Z1382 u25 25),Z5157,(R Z7778 u119 119),(R Z1382 u25 25)⟩,⟨Z2154,Z5862,Z2154,Z2154⟩,⟨Z3121,Z6717,Z3121,Z3121⟩⟩,⟨⟨Z697,Z4593,(R (R Z7287 u74 74) u119 119),Z697⟩,⟨(R u96 Z1556 96),Z5342,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),Z6080,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3359,(R Z6817 u125 125),Z3359,Z3359⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4821,Z7420,(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5560,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2458 48),Z6242,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3533,Z6943,Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39962 ok39962)
