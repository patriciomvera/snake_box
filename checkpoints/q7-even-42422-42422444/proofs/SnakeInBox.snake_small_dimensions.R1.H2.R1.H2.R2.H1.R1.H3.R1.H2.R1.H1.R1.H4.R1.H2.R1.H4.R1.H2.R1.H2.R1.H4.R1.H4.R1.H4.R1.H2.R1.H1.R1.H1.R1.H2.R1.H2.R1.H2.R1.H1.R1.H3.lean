import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s36210 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3424633) (lf 137450094100518) (lf 2113546)) (node (lf 1482805) (lf 9372026973210245202010) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 130851413278728) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028021) (lf 1062947378124177422) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 116560313417880) (lf 7379454317788934766616) (lf 9003056040948131495986) (lf 116560313417880)) (node (lf 1531963) (lf 725162012908371982) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 129755660206088) (lf 16711885013) (lf 16711885013)) (node (lf 1135045111048782010) (lf 6567788570245471715350) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 52228882915351) (lf 8043708243428550230044) (lf 130857723019334) (lf 52228882915351)) (node (lf 1564861) (lf 127552006717476) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 1044919782924828684) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 1062940781859618842) (lf 3408145) (lf 3408145))) (node (node (lf 368651) (lf 9150503887250951602216) (lf 368651) (lf 368651)) (node (lf 130306155323595) (lf 127556905869416) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091621) (lf 130855977238540) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342661) (lf 130853829492772) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42333143965709) (lf 3441023) (lf 8560235097389424853030) (lf 42333143965709)) (node (lf 65424767508519) (lf 141297310679048) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587159) (lf 1044919782924828680) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684415537923154006) (lf 8560181040999756775438) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 117659959230615) (lf 6420178592157042720796) (lf 129755660206148) (lf 117659959230615)) (node (lf 1126004373065261210) (lf 1044923633766301710) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733373595) (lf 1108000964973576200) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 130851950592022) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 9150359766565317345310) (lf 129757942988904) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 945847192018108454) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 16777510924) (lf 729121) (lf 729121)) (node (lf 3277083) (lf 137449288794138) (lf 3277083) (lf 3277083))) (node (node (lf 1433647) (lf 9150485876150976970798) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 137453047652434) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735727) (lf 137455328985100) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539279) (lf 129755660206116) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9961593105863934074890) (lf 8043492064049366286352) (lf 1126034058402234406) (lf 9961593105863934074890)) (node (lf 135802102669463) (lf 141303619682312) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 91264028819464) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117028513516011702) (lf 9002956941965119864846) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50029725442059) (lf 8043537106642709839900) (lf 137453047005252) (lf 50029725442059)) (node (lf 16980091061) (lf 1157540563022135318) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 137455463219208) (lf 1810525) (lf 1810525)) (node (lf 2105599) (lf 8560235088593331830806) (lf 2105599) (lf 2105599))) (node (node (lf 30239724216359) (lf 8855274911780210950174) (lf 1071984268756713554) (lf 30239724216359)) (node (lf 44535120453701) (lf 13557309508) (lf 44535120453701) (lf 44535120453701)) (node (lf 1712289) (lf 1044932977064558604) (lf 1712289) (lf 1712289)) (node (lf 3260711) (lf 1071972170370531354) (lf 3260711) (lf 3260711))) (node (node (lf 3288719377) (lf 9372080996614564446262) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 16779165825) (lf 5436465229) (lf 5436465229)) (node (lf 132507192074417) (lf 7305604285601620901902) (lf 132507192074417) (lf 132507192074417)) (node (lf 3318163) (lf 137453047005220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 82209907429036952849055752) (lf 7600959357463881646096) (lf 9002902918560800620594) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 108860308766732) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 130853829492744) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 1126034056791621646) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 981886983952629915) (lf 7379517370382741323804) (lf 129755929690182) (lf 981886983952629915)) (node (lf 17114325179) (lf 891801247240732698) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 801723200399654924) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 1126035156840136726) (lf 3482023) (lf 3482023))) (node (node (lf 26940786647049) (lf 9371927861033094037534) (lf 137454927282280) (lf 26940786647049)) (node (lf 1044953874766045382) (lf 111063963017286) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621361843598065704) (lf 945864778902454284) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424567) (lf 91264028819492) (lf 3424567) (lf 3424567))) (node (node (lf 16174686377) (lf 9371900862525073948744) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 115454223941640) (lf 16174948553) (lf 16174948553)) (node (lf 16309182643) (lf 1098956382188896270) (lf 16309182643) (lf 16309182643)) (node (lf 3441009) (lf 801731997700866086) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 40134926082057) (lf 3187075) (lf 1062958374851231782) (lf 40134926082057)) (node (lf 64325255864357) (lf 10805583884) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158341) (lf 82465788182536) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 1125997772907364366) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832447000599) (lf 9371765728147973521432) (lf 1099008063396806706) (lf 47832447000599)) (node (lf 3959840795) (lf 78073982910478) (lf 3959840795) (lf 3959840795)) (node (lf 16711884953) (lf 137452241600520) (lf 16711884953) (lf 16711884953)) (node (lf 1711438235534524476) (lf 8560036930209727168534) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 52228882882575) (lf 9150566931048665137180) (lf 1099009164250611782) (lf 52228882882575)) (node (lf 2105535) (lf 17248927780) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 1107970178647539724) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 7305712378589747757082) (lf 3522833) (lf 3522833))) (node (node (lf 483339) (lf 9372080988917983051816) (lf 483339) (lf 483339)) (node (lf 129757137707210) (lf 17248927946) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104396091565) (lf 130857453813772) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260743) (lf 108856349327396) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9887797112474236461066) (lf 7379382255796850196496) (lf 9076743931454231822374) (lf 9887797112474236461066)) (node (lf 65424633258023) (lf 10805084168) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470487) (lf 137449288450056) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672243) (lf 9076689875064563744782) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10330428900450345598984) (lf 7526983236581629083676) (lf 115462277578820) (lf 10330428900450345598984)) (node (lf 8389107771) (lf 130852689395726) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356811) (lf 1099005860212703240) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889967) (lf 7748524306153106620438) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 270361) (lf 6862999530218191224862) (lf 137454524383336) (lf 270361)) (node (lf 178126521466949) (lf 111062620192801) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827033) (lf 111061814788108) (lf 1827033) (lf 1827033)) (node (lf 3473693) (lf 1062958374045925402) (lf 3473693) (lf 3473693))) (node (node (lf 131403519221927) (lf 8043618184630142189620) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 1157560359734657128) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654084812974) (lf 675618013994729486) (lf 139654084812974) (lf 139654084812974)) (node (lf 3277139) (lf 137452241600548) (lf 3277139) (lf 3277139)))) (node (node (node (lf 95668115996815) (lf 7379472327789397770256) (lf 945853783786160178) (lf 95668115996815)) (node (lf 100617327796375) (lf 88520215609356) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 1044926379994693640) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440393833) (lf 1071984264193310734) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738740763) (lf 7822194192156302082076) (lf 1108013059601662020) (lf 50031738740763)) (node (lf 4228341815) (lf 130852689461270) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 78069889089548) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 1126015365630541846) (lf 3162371) (lf 3162371))) (node (node (lf 161631833538599) (lf 7600959365160463040542) (lf 130857723117650) (lf 161631833538599)) (node (lf 57729796874311) (lf 141302814277700) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 1107983372787269644) (lf 15906709733) (lf 15906709733)) (node (lf 3244331) (lf 1071984264998617114) (lf 3244331) (lf 3244331))) (node (node (lf 7583703085) (lf 8043735281518988918842) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 141304023384180) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107209818288) (lf 1071941383239188494) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3473761) (lf 1108013059601661988) (lf 3473761) (lf 3473761)))) (node (node (node (lf 936845490254913678) (lf 9150485859658302554128) (lf 129755929526322) (lf 936845490254913678)) (node (lf 3825541145) (lf 127554154201100) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 108856349327368) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140467) (lf 909811797190721558) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 33537051025421) (lf 7379535384781250838556) (lf 137452511084614) (lf 33537051025421)) (node (lf 12819226783) (lf 1157540563290570778) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 1044917583901540364) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 111061009465370) (lf 3178761) (lf 3178761))) (node (node (lf 128104984289447) (lf 8043555127638289121320) (lf 16779165932) (lf 128104984289447)) (node (lf 1044953874766045382) (lf 1157552660871446598) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835899593) (lf 1098987168514752524) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375425) (lf 1044926379994693668) (lf 3375425) (lf 3375425))) (node (node (lf 168228903354419) (lf 9372026963314640552008) (lf 168228903354419) (lf 168228903354419)) (node (lf 50033618231379) (lf 134148203315208) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 7305658328797149446158) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539313) (lf 8560090982201348735014) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1006739467) (lf 3416479) (lf 1126008769634418726) (lf 1006739467)) (node (lf 12416622771) (lf 141302814277665) (lf 12416622771) (lf 12416622771)) (node (lf 14564368595) (lf 1044917583901540360) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040563618513076) (lf 1044913185855406094) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1252047979033067543) (lf 7896107267041817853976) (lf 1108016362163191858) (lf 1252047979033067543)) (node (lf 138001394393243) (lf 78073983172622) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909905947) (lf 15973564424) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245805) (lf 909824991330451478) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 105014032031887) (lf 9372080982320913285148) (lf 1126034060549718086) (lf 105014032031887)) (node (lf 2105533) (lf 135248588226596) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 108856349065228) (lf 17114587295) (lf 17114587295)) (node (lf 3375385) (lf 891797393312874522) (lf 3375385) (lf 3375385))) (node (node (lf 4094009381) (lf 7379535393577343860780) (lf 4094009381) (lf 4094009381)) (node (lf 52232104501263) (lf 129756466258002) (lf 52232104501263) (lf 52232104501263)) (node (lf 130307497500845) (lf 15973842956) (lf 130307497500845) (lf 130307497500845)) (node (lf 3457353) (lf 15838248996) (lf 3457353) (lf 3457353)))) (node (node (node (lf 17043571204107) (lf 7379400270195359711248) (lf 9003056034351061729318) (lf 17043571204107)) (node (lf 93694038668630720082395158) (lf 13557309448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65427317907479) (lf 13556285448) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672183) (lf 129755929231374) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12416393367) (lf 8043492070646436053020) (lf 134153975529540) (lf 12416393367)) (node (lf 4094009373) (lf 137449759162382) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 134156257230856) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881521099733975230) (lf 9002902903167637831702) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319065) (lf 7896026205547059920926) (lf 16779149514) (lf 1319065)) (node (lf 179226167279687) (lf 1157540564901183538) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810649) (lf 130853024088076) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 1044946174559977498) (lf 3490079) (lf 3490079))) (node (node (lf 131403384938639) (lf 8043618185729653817398) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 141303620665460) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 1062931984961159182) (lf 1974385) (lf 1974385)) (node (lf 3391829) (lf 15973564452) (lf 3391829) (lf 3391829)))) (node (node (node (lf 113261375897743) (lf 9371720687753653223440) (lf 1098976173398458418) (lf 113261375897743)) (node (lf 135802505322663) (lf 10804822028) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 1107976775717404680) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440295481) (lf 130857722560526) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10404369013426366930954) (lf 6862972507520915324956) (lf 16779149380) (lf 10404369013426366930954)) (node (lf 4228309023) (lf 1157560354231730198) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1044913185854963724) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 130857722626070) (lf 3227907) (lf 3227907))) (node (node (lf 12215189671) (lf 7600977379558972555294) (lf 1108016364310675538) (lf 12215189671)) (node (lf 44535120437257) (lf 17248927812) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 115454224400396) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 137454792425498) (lf 3162419) (lf 3162419))) (node (node (lf 11879702701) (lf 9371927876426256826426) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 82464848576520) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 801718802353258510) (lf 16846332147) (lf 16846332147)) (node (lf 3178857) (lf 135255768875044) (lf 3178857) (lf 3178857)))) (node (node (node (lf 14295474329) (lf 9372080975723843518480) (lf 137452510920754) (lf 14295474329)) (node (lf 12416639129) (lf 134151224066060) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 15838248968) (lf 8120901705) (lf 8120901705)) (node (lf 139105067229371) (lf 82467935780886) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10478164998020239958028) (lf 7896044218846057807900) (lf 9002956972751445442630) (lf 10478164998020239958028)) (node (lf 516153) (lf 1098966830100152346) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 1107967979624251404) (lf 6376087583) (lf 6376087583)) (node (lf 3178765) (lf 130852218765338) (lf 3178765) (lf 3178765))) (node (node (lf 127555161366694) (lf 7379517376979811090472) (lf 137455329984628) (lf 127555161366694)) (node (lf 13826097355) (lf 141303217700934) (lf 13826097355) (lf 13826097355)) (node (lf 136905372803241) (lf 127556905664524) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 1107976775717404708) (lf 3506497) (lf 3506497))) (node (node (lf 133602945179827) (lf 9372081008709192351820) (lf 133602945179827) (lf 133602945179827)) (node (lf 185823505596499) (lf 747675606019325960) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407239156768820) (lf 9002758783581515202574) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3342709) (lf 891803990382641190) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 122891) (lf 3539325) (lf 130855441055782) (lf 122891)) (node (lf 16443154611) (lf 17247076360) (lf 16443154611) (lf 16443154611)) (node (lf 16443449557) (lf 84666958954504) (lf 16443449557) (lf 16443449557)) (node (lf 9298276040562678857908) (lf 1107963581578117134) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118209782161559) (lf 9372062965723380514840) (lf 1126035158719184946) (lf 118209782161559)) (node (lf 138001260109979) (lf 111061480095758) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439179) (lf 1044950569250865160) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131196) (lf 891795194289618966) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7010483411371519295630) (lf 8043537107742221467678) (lf 130855978221650) (lf 7010483411371519295630)) (node (lf 1450145) (lf 891803996489564198) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 15837986828) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 129752707399706) (lf 3490073) (lf 3490073))) (node (node (lf 12617908397) (lf 9372026947921477763116) (lf 12617908397) (lf 12617908397)) (node (lf 114912858300615) (lf 1098993766457311314) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080994217999302828) (lf 134156391448588) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3490125) (lf 16777773092) (lf 3490125) (lf 3490125)))) (node (node (node (lf 43433863553039) (lf 6346391609265000529936) (lf 137454792523814) (lf 43433863553039)) (node (lf 101717107957911) (lf 141302814277640) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 15972204552) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805995245751) (lf 137452510625806) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 17044376608779) (lf 9371657643955939688476) (lf 129756465610820) (lf 17044376608779)) (node (lf 12685107373) (lf 891801246972297238) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 135255903092744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056895) (lf 130855440924694) (lf 1056895) (lf 1056895))) (node (node (lf 160531650773029) (lf 7600896314765679738910) (lf 1108019662308687988) (lf 160531650773029)) (node (lf 13826064583) (lf 137450900168754) (lf 13826064583) (lf 13826064583)) (node (lf 1777873) (lf 97861098684428) (lf 1777873) (lf 1777873)) (node (lf 3309861) (lf 1107996569343279130) (lf 3309861) (lf 3309861))) (node (node (lf 1071953480082833550) (lf 9371864823832450269238) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125297862) (lf 17249026284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107241) (lf 693632410356760590) (lf 132507192107241) (lf 132507192107241)) (node (lf 3359063) (lf 1044950569250865188) (lf 3359063) (lf 3359063)))) (node (node (node (lf 44531361898505) (lf 7379517363785671557136) (lf 7748524321546269409330) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 10805084172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 111062620192776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955257345633878072) (lf 1099009160492515342) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120409073885339) (lf 8043564128240474112028) (lf 137455328985156) (lf 120409073885339)) (node (lf 8523341855) (lf 801729254693158938) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 1107963581577674764) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 1108016360284143638) (lf 3326211) (lf 3326211))) (node (node (lf 31338833174565) (lf 8043744273325080887326) (lf 1126035160866668626) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 16778272836) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 134148203773964) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326259) (lf 9076897047244492931098) (lf 3326259) (lf 3326259))) (node (node (lf 11879686313) (lf 9150503904843137646664) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 97859890413576) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 945833992576598030) (lf 16577880275) (lf 16577880275)) (node (lf 3342697) (lf 16779165732) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1482909) (lf 8043483061248158040088) (lf 9076743938051301589042) (lf 1482909)) (node (lf 16711622837) (lf 135250735710220) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 16777773064) (lf 14564384969) (lf 14564384969)) (node (lf 138005018534075) (lf 129752438702102) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 990895282853224602) (lf 9297996768450533867548) (lf 1071984267951407174) (lf 990895282853224602)) (node (lf 466993) (lf 108862456250404) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 84666958954508) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 6567788572444494970906) (lf 3211535) (lf 3211535))) (node (node (lf 3959808045) (lf 7822320299542938452008) (lf 3959808045) (lf 3959808045)) (node (lf 44535388872717) (lf 141304023007302) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621449384) (lf 135253487173644) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195205) (lf 111062620192804) (lf 3195205) (lf 3195205))) (node (node (lf 1089973376620331187) (lf 9372081013107238862932) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 133055269994707) (lf 111060203978760) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664576213) (lf 7305712371992677990414) (lf 139104664576213) (lf 139104664576213)) (node (lf 3277175) (lf 129753512706086) (lf 3277175) (lf 3277175)))))) (node (node (node (node (node (lf 22541666230281) (lf 3449251) (lf 909835987520634918) (lf 22541666230281)) (node (lf 31339638579237) (lf 9372063014101892137072) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610195) (lf 1098956382188716040) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641205973) (lf 1071954577378918414) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237015) (lf 7527046284777389129752) (lf 9076843017243103920178) (lf 1237015)) (node (lf 4094124059) (lf 725164211931660302) (lf 4094124059) (lf 4094124059)) (node (lf 14564368537) (lf 130855171833864) (lf 14564368537) (lf 14564368537)) (node (lf 1144052310303523002) (lf 747680006079299606) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 34636696870927) (lf 8043735265026314502172) (lf 1099008064738984006) (lf 34636696870927)) (node (lf 1564857) (lf 141302814277668) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 129752707055628) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 1071947981114359834) (lf 3440913) (lf 3440913))) (node (node (lf 3959808011) (lf 9150539916047970631720) (lf 3959808011) (lf 3959808011)) (node (lf 130306960629963) (lf 15839346849) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057823949) (lf 1098993765584617484) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162439) (lf 1098976173398310948) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42334217707533) (lf 3473791) (lf 1062964971921096742) (lf 42334217707533)) (node (lf 34638307680295) (lf 88521021014024) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426915254343) (lf 129752707055624) (lf 65426915254343) (lf 65426915254343)) (node (lf 1684415537923153974) (lf 1062958373240619022) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 963870386419859607) (lf 6641539521041959993372) (lf 130855171833924) (lf 963870386419859607)) (node (lf 4094124085) (lf 1157552657113350158) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139035) (lf 137453047005192) (lf 138003542139035) (lf 138003542139035)) (node (lf 1720445434923499614) (lf 1107967979624628246) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 1318945) (lf 6862972508620426952734) (lf 130857454616680) (lf 1318945)) (node (lf 1459212463857270853) (lf 1157552658723962918) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1056849) (lf 801731996492808204) (lf 1056849) (lf 1056849)) (node (lf 3375389) (lf 909835986715328538) (lf 3375389) (lf 3375389))) (node (node (lf 3154436111) (lf 9150539919346505515054) (lf 3154436111) (lf 3154436111)) (node (lf 131405666967695) (lf 141303083761768) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191861423) (lf 137455463219212) (lf 132507191861423) (lf 132507191861423)) (node (lf 3162451) (lf 130855171833892) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9961593105864873598986) (lf 7379454313390888255504) (lf 1126035157913878566) (lf 9961593105864873598986)) (node (lf 105015642841255) (lf 135250735710216) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 891803990382395400) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050661371592886) (lf 9076743918260092289038) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 50031738724379) (lf 9150341751067296202780) (lf 129757942186052) (lf 50031738724379)) (node (lf 12684992669) (lf 1044923634303172630) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 693632409685573644) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 1062964970847354902) (lf 2105597) (lf 2105597))) (node (node (lf 1324087980348211239) (lf 9150422816960100646942) (lf 9003056058540317540434) (lf 1324087980348211239)) (node (lf 48933166964805) (lf 13557047364) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445732885817342951584) (lf 129754317864972) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309863) (lf 9002956948562189631514) (lf 3309863) (lf 3309863))) (node (node (lf 7583703087) (lf 8043681238323460374586) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 17249026286) (lf 5436465225) (lf 5436465225)) (node (lf 132507191877809) (lf 7748326143371455447054) (lf 132507191877809) (lf 132507191877809)) (node (lf 3375457) (lf 129757942186020) (lf 3375457) (lf 3375457)))) (node (node (node (lf 114910844559503) (lf 7822320286348798918672) (lf 1126008770439725106) (lf 114910844559503)) (node (lf 8120639543) (lf 13557309452) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 1098976173398310920) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812229816) (lf 1126035156303265806) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119859250954395) (lf 7896026204447548293148) (lf 130855441317958) (lf 119859250954395)) (node (lf 12819292335) (lf 111061009440794) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 82467935666188) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 747682203089272858) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128485) (lf 9372026940224896368670) (lf 1126035162343063656) (lf 57727649128485)) (node (lf 118761216090310) (lf 945864784204152902) (lf 118761216090310) (lf 118761216090310)) (node (lf 136905372803301) (lf 1044943972181000204) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 891803990382395428) (lf 3522871) (lf 3522871))) (node (node (lf 1466419) (lf 9150548940839411433544) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 127550328242184) (lf 14027399313) (lf 14027399313)) (node (lf 9224480056519836713138) (lf 1107963581577854990) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3457393) (lf 7305712385186817523750) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1188989885655154697) (lf 3219847) (lf 1071965574105972774) (lf 1188989885655154697)) (node (lf 64325524299813) (lf 88520216551438) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672045637) (lf 891795194289242120) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461493) (lf 891790796243107854) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 7379535382582227583000) (lf 1108015262651564082) (lf 47832447049751)) (node (lf 11584834534455804051482) (lf 141296773922830) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9150562459341049888920) (lf 115462277578760) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14020102025498824769596) (lf 9002758787979561713686) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 86441664234464075638292494) (lf 9298140883638609985564) (lf 1108016363505369158) (lf 86441664234464075638292494)) (node (lf 1548473) (lf 134151224066084) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 91262015537164) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 909824991598886938) (lf 3211543) (lf 3211543))) (node (node (lf 1342104577880981514) (lf 7527055302971760164908) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 129757137731789) (lf 134153975898228) (lf 129757137731789) (lf 129757137731789)) (node (lf 132507057627309) (lf 1099005860212703244) (lf 132507057627309) (lf 132507057627309)) (node (lf 3293511) (lf 13556547620) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9887797121270329483274) (lf 5829873768000938803216) (lf 1126015366704283686) (lf 9887797121270329483274)) (node (lf 65424633258007) (lf 17247535112) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 97859890610184) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775538391) (lf 1126008768023805966) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10330573028833030774806) (lf 7600770212876601507868) (lf 127556905664580) (lf 10330573028833030774806)) (node (lf 4094074925) (lf 1098966829294845966) (lf 4094074925) (lf 4094074925)) (node (lf 122610245001371) (lf 1108013059601661960) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578889951) (lf 8560181045397803286550) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 270353) (lf 8043591150937750011934) (lf 15973843146) (lf 270353)) (node (lf 1630279) (lf 111062621102130) (lf 1630279) (lf 1630279)) (node (lf 1827025) (lf 945847186716147724) (lf 1827025) (lf 1827025)) (node (lf 3490077) (lf 1071965573300666394) (lf 3490077) (lf 3490077))) (node (node (lf 131403519221903) (lf 9372026952319524274228) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491851) (lf 137454524047464) (lf 131406606491851) (lf 131406606491851)) (node (lf 131957436039342) (lf 7305586271203111387150) (lf 131957436039342) (lf 131957436039342)) (node (lf 3293523) (lf 115462277578788) (lf 3293523) (lf 3293523)))) (node (node (node (lf 113260302041231) (lf 7527046280379342618640) (lf 1044932977064706098) (lf 113260302041231)) (node (lf 135801968418983) (lf 141296773742604) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 129753512460296) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393817) (lf 9003056021156922195982) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 50031738707979) (lf 8043555121041219354652) (lf 137454523580484) (lf 50031738707979)) (node (lf 4228341807) (lf 141303217307670) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 891790796242665484) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 1071984264730181654) (lf 3187075) (lf 3187075))) (node (node (lf 100617059377319) (lf 7896107270340352737310) (lf 1108015264799047762) (lf 100617059377319)) (node (lf 57730333745223) (lf 17248911428) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 137450899259404) (lf 16443580645) (lf 16443580645)) (node (lf 3309867) (lf 1126027460527063066) (lf 3309867) (lf 3309867))) (node (node (lf 3288670225) (lf 8855419042361449857082) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 137455463571574) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464106941382832) (lf 9002704740385986658318) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3490145) (lf 137454523580452) (lf 3490145) (lf 3490145)))) (node (node (node (lf 114361021759633) (lf 7600977371862391160848) (lf 130855441154098) (lf 114361021759633)) (node (lf 8120639513) (lf 17248911372) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 13556547592) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140443) (lf 1071941383776059414) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 51129237069837) (lf 7527109337371195686940) (lf 8560235114981610897478) (lf 51129237069837)) (node (lf 17114325167) (lf 1044923634571608090) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 129752438587404) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 945840589646364698) (lf 3211529) (lf 3211529))) (node (node (lf 128105521160359) (lf 9150359772062875484200) (lf 1108019664590389364) (lf 128105521160359)) (node (lf 127557846040777) (lf 129755660206113) (lf 127557846040777) (lf 127557846040777)) (node (lf 136904835899561) (lf 1107994367903711244) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408193) (lf 129753512460324) (lf 3408193) (lf 3408193))) (node (node (lf 168229171789875) (lf 9298276015816687157320) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522266157846528083) (lf 135247849160712) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528305913909) (lf 909818393723715598) (lf 66528305913909) (lf 66528305913909)) (node (lf 3178869) (lf 1071954578989531174) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1812045835) (lf 3441021) (lf 945866983562952742) (lf 1812045835)) (node (lf 134702591025331) (lf 134151224172660) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206611) (lf 137449019981832) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618382004) (lf 129751902093326) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1252047979033116695) (lf 8043681219631762702360) (lf 137454926839858) (lf 1252047979033116695)) (node (lf 105015911276699) (lf 141296774184974) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154291458130) (lf 134153975529480) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 139105067180253) (lf 7748434234160559046678) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076303) (lf 6346436652957855711262) (lf 1126035160061362246) (lf 122606218076303)) (node (lf 1515697) (lf 16778534948) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 13556285452) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 111061009727514) (lf 3408153) (lf 3408153))) (node (node (lf 3020201997) (lf 7527109346167288709164) (lf 3020201997) (lf 3020201997)) (node (lf 12322848423588720590862) (lf 141303083581522) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104127393965) (lf 134156257230860) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490121) (lf 15972466724) (lf 3490121) (lf 3490121)))) (node (node (node (lf 25839664226315) (lf 7600761199080276983824) (lf 1126027461332369446) (lf 25839664226315)) (node (lf 93696104730989123407855638) (lf 115459526115336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 115454224138248) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775308983) (lf 130855440859150) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14563877015) (lf 8855148809891132719132) (lf 135253487173700) (lf 14563877015)) (node (lf 8389107757) (lf 141304022548494) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 135255768875016) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881521099197104318) (lf 945866982489210902) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319057) (lf 8043600158137004769310) (lf 134156392153204) (lf 1319057)) (node (lf 179226167328839) (lf 1157552659529269298) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810641) (lf 1098969576328445964) (lf 1810641) (lf 1810641)) (node (lf 3178789) (lf 129755929329690) (lf 3178789) (lf 3178789))) (node (node (lf 131404458745999) (lf 7822320307239519846454) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439662223) (lf 135255769227382) (lf 122609439662223) (lf 122609439662223)) (node (lf 1657395039200477232) (lf 1071939184215900174) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3424597) (lf 134153975529508) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187857) (lf 7379481334988652527632) (lf 1107983372787417138) (lf 1187857)) (node (lf 135801968320663) (lf 17247272972) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 137450093854728) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 1099008060980887566) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10404369013426501148682) (lf 7379481341585722294300) (lf 134156391448644) (lf 10404369013426501148682)) (node (lf 8523341879) (lf 137449759227926) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 129751901650956) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 1108015260772515862) (lf 3260675) (lf 3260675))) (node (node (lf 12215238823) (lf 8043699237328807100446) (lf 137454927102034) (lf 12215238823)) (node (lf 57730333745221) (lf 141303619682372) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 127550328700940) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195187) (lf 1099009161297821722) (lf 3195187) (lf 3195187))) (node (node (lf 11879702697) (lf 9372026955618059157562) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 84664140267528) (lf 14027448525) (lf 14027448525)) (node (lf 16443662547) (lf 78069889269774) (lf 16443662547) (lf 16443662547)) (node (lf 3211625) (lf 16779149348) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1482905) (lf 5829873772398985314328) (lf 8560235103986494619698) (lf 1482905)) (node (lf 16711622839) (lf 134149076582412) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 15972466696) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 891795194289356822) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12684861595) (lf 8043618171436002656284) (lf 9076743949046417866822) (lf 12684861595)) (node (lf 516145) (lf 1157559254988521498) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 84664811470860) (lf 6376054863) (lf 6376054863)) (node (lf 3195149) (lf 1098962979258662938) (lf 3195149) (lf 3195149))) (node (node (lf 127555698237606) (lf 9371765736944066543656) (lf 137455464202358) (lf 127555698237606)) (node (lf 14631403723) (lf 1157559257941311558) (lf 14631403723) (lf 14631403723)) (node (lf 132506789159081) (lf 15839346700) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522881) (lf 137450093854756) (lf 3522881) (lf 3522881))) (node (node (lf 133603213615283) (lf 9372026966613175435342) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410953392339) (lf 801718802353078280) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675405039931916340) (lf 9076545759876487626766) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3162487) (lf 111061815033894) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 221195) (lf 3359103) (lf 1098989370893828134) (lf 221195)) (node (lf 1098981675520925874) (lf 88520215609352) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098999269854716114) (lf 891797393312530440) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023543) (lf 137448483487758) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 9372080980121890029592) (lf 111063962533956) (lf 118209782210711)) (node (lf 855787295844221082) (lf 111060204920846) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003542139091) (lf 129756465610760) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 111060741292054) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191075032088930599054) (lf 6862963501421172195358) (lf 1098993771356258386) (lf 8191075032088930599054)) (node (lf 2105521) (lf 111061814788129) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 15972204556) (lf 761937) (lf 761937)) (node (lf 3522841) (lf 130852219027482) (lf 3522841) (lf 3522841))) (node (node (lf 129754989985965) (lf 9372080991117006307372) (lf 129754989985965) (lf 129754989985965)) (node (lf 131405666967755) (lf 1108000967859552338) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399170220) (lf 135255903092748) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3539277) (lf 111063962533924) (lf 3539277) (lf 3539277)))) (node (node (node (lf 43433863667727) (lf 6862900443329807499280) (lf 1099009162103128102) (lf 43433863667727)) (node (lf 135802102669491) (lf 17248911368) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 134148203511816) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 8560235084195285319694) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673631771) (lf 6346436651858344083484) (lf 130855977238596) (lf 32437673631771)) (node (lf 12685107357) (lf 1157533965952270358) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 16779165704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056893) (lf 1098989369820086294) (lf 1056893) (lf 1056893))) (node (node (lf 160532187643941) (lf 7822257243650597011486) (lf 137455329689716) (lf 160532187643941)) (node (lf 14362935495) (lf 141304022843442) (lf 14362935495) (lf 14362935495)) (node (lf 2105561) (lf 891810587452260364) (lf 2105561) (lf 2105561)) (node (lf 3326245) (lf 137452510724122) (lf 3326245) (lf 3326245))) (node (node (lf 1071961176731410574) (lf 9371900852629469298742) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8191291231262545068174) (lf 141303620681844) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107217) (lf 6125012664882062114830) (lf 132507192107217) (lf 132507192107217)) (node (lf 3424599) (lf 129756465610788) (lf 3424599) (lf 3424599)))) (node (node (node (lf 44533509398537) (lf 9371765723749927010320) (lf 8560181060790966075442) (lf 44533509398537)) (node (lf 9076653869361651826838) (lf 17247535116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 945853783786012680) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775554793) (lf 1108016359747272718) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120409073901723) (lf 6862999529118679597084) (lf 137455463219268) (lf 120409073901723)) (node (lf 12819325111) (lf 801725404724740122) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 137448483045388) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 137454926610454) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 8855419026968287068190) (lf 1108015266275442792) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 17249026116) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361844068098120) (lf 135247849619468) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391797) (lf 1126034057596928026) (lf 3391797) (lf 3391797))) (node (node (lf 11879686289) (lf 7896161336625625464904) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 4563501064) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 1044913185855143950) (lf 16577880243) (lf 16577880243)) (node (lf 3285391) (lf 1108019656671526948) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1745053) (lf 6862900447727854010392) (lf 1126015367509590066) (lf 1745053)) (node (lf 12416524441) (lf 135248588226572) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 111063962533896) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663513306) (lf 130851950329878) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1302559) (lf 9371783744745506291740) (lf 9003056051943247773766) (lf 1302559)) (node (lf 1056825) (lf 13557309476) (lf 1056825) (lf 1056825)) (node (lf 6375989279) (lf 891797393312530444) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 7305658335394219212826) (lf 3244303) (lf 3244303))) (node (node (lf 385069) (lf 8043681228427855724584) (lf 385069) (lf 385069)) (node (lf 51132458639373) (lf 115462278226002) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992018976014504) (lf 16778870796) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3227973) (lf 945853783786012708) (lf 3227973) (lf 3227973))) (node (node (lf 133053122248883) (lf 9372026971011221946454) (lf 133053122248883) (lf 133053122248883)) (node (lf 133055538430163) (lf 945833992576417800) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104664576181) (lf 909824990793580558) (lf 139104664576181) (lf 139104664576181)) (node (lf 3309943) (lf 130853024333862) (lf 3309943) (lf 3309943)))))) (node (node (node (node (node (lf 40133852274697) (lf 3506553) (lf 7748524314949199642662) (lf 40133852274697)) (node (lf 33538661834789) (lf 9372081028500401651824) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 1107963581577674760) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205941) (lf 9002812826777043746830) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 30238650343447) (lf 7379481339386699038744) (lf 1126027462137675826) (lf 30238650343447)) (node (lf 4228341811) (lf 78067741761550) (lf 4228341811) (lf 4228341811)) (node (lf 16711885001) (lf 1098987168514752520) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 7305658333195195957270) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 8043744272225569259548) (lf 1108015263993741382) (lf 52228882915343)) (node (lf 1564849) (lf 15838748708) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 130852218683404) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 9002758790178584969242) (lf 3457297) (lf 3457297))) (node (node (lf 483375) (lf 9372026945722454507560) (lf 483375) (lf 483375)) (node (lf 120960239378634) (lf 17248911562) (lf 120960239378634) (lf 120960239378634)) (node (lf 132507057823917) (lf 1108000964973576204) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211591) (lf 1107983372787269668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217805837) (lf 3506559) (lf 1071972171175837734) (lf 42334217805837)) (node (lf 34638307680279) (lf 10804822024) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426915254295) (lf 130852218683400) (lf 65426915254295) (lf 65426915254295)) (node (lf 1684412239320891446) (lf 1071965572495360014) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 117659959279767) (lf 6862900449926877265948) (lf 1107994367903711300) (lf 117659959279767)) (node (lf 4094124077) (lf 129753177767950) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 129757942185992) (lf 122610245066955) (lf 122610245066955)) (node (lf 1720445434923302974) (lf 137449020358678) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 270367) (lf 7379481342685233922078) (lf 1099005865984163944) (lf 270367)) (node (lf 178125984563269) (lf 141303217438758) (lf 178125984563269) (lf 178125984563269)) (node (lf 106390194915959185433296928) (lf 91264028819468) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391773) (lf 7748524308352129875994) (lf 3391773) (lf 3391773))) (node (node (lf 11142112670088899641358) (lf 9372080992216517935150) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609439695047) (lf 141303217979496) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773255855) (lf 5682272792713718054926) (lf 140203773255855) (lf 140203773255855)) (node (lf 3195219) (lf 1098987168514752548) (lf 3195219) (lf 3195219)))) (node (node (node (lf 113811198713999) (lf 6420241635954756255760) (lf 891810587452407858) (lf 113811198713999)) (node (lf 105015642841239) (lf 141303753916424) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 111061814788104) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050111280234678) (lf 1126015365093670926) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 32437673615371) (lf 6862963500321660567580) (lf 130857453813828) (lf 32437673615371)) (node (lf 16980091053) (lf 1157552657650221078) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 78067741605900) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 1071972170102095894) (lf 2105593) (lf 2105593))) (node (node (lf 161631296618535) (lf 9297996769550045495326) (lf 9076843034835289964626) (lf 161631296618535)) (node (lf 57729259987013) (lf 115459526115396) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 130853829492748) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 9076743924857162055706) (lf 3326247) (lf 3326247))) (node (node (lf 3288703017) (lf 8043699252721969889338) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 137455328985121) (lf 5436465169) (lf 5436465169)) (node (lf 132507057856721) (lf 8559982882616152113166) (lf 132507057856721) (lf 132507057856721)) (node (lf 3408225) (lf 130857453813796) (lf 3408225) (lf 3408225)))) (node (node (node (lf 96767761850510) (lf 7896107262643771342864) (lf 945866984368259122) (lf 96767761850510)) (node (lf 3825639449) (lf 115459526115340) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 1107983372787269640) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302006923448) (lf 693636808403271702) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119859250970779) (lf 8043600157037493141532) (lf 1098989373041311814) (lf 119859250970779)) (node (lf 12819292319) (lf 111061480194074) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 891795194289242124) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 84666959036442) (lf 3547567) (lf 3547567))) (node (node (lf 31338833158153) (lf 9372080983420424912926) (lf 134156392431732) (lf 31338833158153)) (node (lf 127557309112518) (lf 1157540566243360838) (lf 127557309112518) (lf 127557309112518)) (node (lf 132506789388489) (lf 129755660206092) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391803) (lf 111061814788132) (lf 3391803) (lf 3391803))) (node (node (lf 32439284441139) (lf 9371909869724328706120) (lf 32439284441139) (lf 32439284441139)) (node (lf 8855378520966094717072) (lf 15837790216) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 137448483225614) (lf 2007157) (lf 2007157)) (node (lf 3482023) (lf 909824992404193318) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1188989886728896521) (lf 3375485) (lf 9002902911963730853926) (lf 1188989886728896521)) (node (lf 11363716799950966136882) (lf 88521021857818) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262711230546) (lf 111060740915208) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664330421) (lf 111060204421134) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1252030385236410391) (lf 8043618169236979400728) (lf 137454792622130) (lf 1252030385236410391)) (node (lf 103916399648923) (lf 78069889245198) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 127556905664520) (lf 1794139) (lf 1794139)) (node (lf 1711438235534327868) (lf 1125991176374370326) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 86441664369572614550765582) (lf 9371927859933582409756) (lf 137454927003718) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 134149076582436) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 97859890610188) (lf 17114587343) (lf 17114587343)) (node (lf 3277079) (lf 7748434236359582302234) (lf 3277079) (lf 3277079))) (node (node (lf 1417261) (lf 7379508371979579588652) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 16778870945) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 1108013059601661964) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342663) (lf 115454224400420) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9887797121271134789642) (lf 6420169578360718196752) (lf 1062977066549182502) (lf 9887797121271134789642)) (node (lf 65425170161703) (lf 108862456250376) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 4563697672) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775538359) (lf 945866981952339982) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 84628054252200188107210760) (lf 7822131141761518780444) (lf 15839346756) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 1157559254183215118) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 137454523580424) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578824415) (lf 1062958373777489942) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319071) (lf 6863008537417445982238) (lf 134156257935476) (lf 1319071)) (node (lf 1468220762757857351) (lf 111062620839986) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 1044926379994693644) (lf 2105567) (lf 2105567)) (node (lf 3359007) (lf 9002902905366661087258) (lf 3359007) (lf 3359007))) (node (node (lf 105015105872015) (lf 9372062981116543303732) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 141304023285864) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788145326) (lf 909809597630562318) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3342675) (lf 127556905664548) (lf 3342675) (lf 3342675)))) (node (node (node (lf 113261375783055) (lf 7600833256674315042832) (lf 129754318012466) (lf 113261375783055)) (node (lf 135801968418967) (lf 88520752545804) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 130853024088072) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393785) (lf 9076842997451894620174) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10404224882845128286218) (lf 9297933718055750565916) (lf 15973843012) (lf 10404224882845128286218)) (node (lf 4228341791) (lf 1098966829831716886) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 111060203978764) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 9076843001849941131286) (lf 3195139) (lf 3195139))) (node (node (lf 100067236446375) (lf 8043681222930297585694) (lf 137454792884306) (lf 100067236446375)) (node (lf 57729259986953) (lf 15972466721) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 108856349327372) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 130857722658842) (lf 3457327) (lf 3457327))) (node (node (lf 7583703081) (lf 9150566947541339553850) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 141304023400566) (lf 7583965257) (lf 7583965257)) (node (lf 9445818463007429755056) (lf 1125984578767634446) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3514795) (lf 15973842980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1286297) (lf 9372026932528314974224) (lf 1098989371699134514) (lf 1286297)) (node (lf 12416639157) (lf 17248927756) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 115454224400392) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140411) (lf 747680004066017302) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10478020867438799962124) (lf 7600896313666168111132) (lf 1062964974068580422) (lf 10478020867438799962124)) (node (lf 17114325151) (lf 129753177866266) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 130851950215180) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 1044919782924910618) (lf 3293449) (lf 3293449))) (node (node (lf 101166882300070) (lf 7379481348182792060968) (lf 137455464185974) (lf 101166882300070)) (node (lf 120410416455883) (lf 141303083483206) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474212521) (lf 137452241600524) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440961) (lf 130853024088100) (lf 3440961) (lf 3440961))) (node (node (lf 168229171806259) (lf 9372062992111659581512) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823237144659) (lf 16777314312) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727329169461) (lf 1062940781054312462) (lf 68727329169461) (lf 68727329169461)) (node (lf 3277173) (lf 9002812839971183280166) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 106507) (lf 3473789) (lf 1044946175365283878) (lf 106507)) (node (lf 12685058227) (lf 16778535041) (lf 12685058227) (lf 12685058227)) (node (lf 14832804051) (lf 747682203089190920) (lf 14832804051) (lf 14832804051)) (node (lf 9150688575524852891828) (lf 130851413721102) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 100615985504407) (lf 9371846792941266337816) (lf 9076897060438632464434) (lf 100615985504407)) (node (lf 138001528610995) (lf 891801246435426318) (lf 138001528610995) (lf 138001528610995)) (node (lf 1558297154291458074) (lf 135253487173640) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 139105067180221) (lf 1071954577915789334) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014031999119) (lf 6862945487022662680606) (lf 1044950575827714130) (lf 105014031999119)) (node (lf 1515681) (lf 17249026084) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 115454224138252) (lf 778329) (lf 778329)) (node (lf 3424537) (lf 945840589646626842) (lf 3424537) (lf 3424537))) (node (node (lf 4094009357) (lf 8043618180232095678508) (lf 4094009357) (lf 4094009357)) (node (lf 1504253957957607438) (lf 141303217799250) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1135039063399366860) (lf 135255768875020) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3391821) (lf 134148203773988) (lf 3391821) (lf 3391821)))) (node (node (node (lf 25840603766799) (lf 8043483056850111528976) (lf 130857722757158) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 141301337702408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 127550328438792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421719) (lf 1098989369283215374) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972878685320454294) (lf 9150296715071022415900) (lf 16778870852) (lf 972878685320454294)) (node (lf 8389107741) (lf 88520752660502) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 16779149320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881518900173848766) (lf 1044946174291542038) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 29140078370853) (lf 7379535385880762466334) (lf 135255903780982) (lf 29140078370853)) (node (lf 118211393167559) (lf 141303083319346) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 1107976775717404684) (lf 2105565) (lf 2105565)) (node (lf 3195173) (lf 130855440957466) (lf 3195173) (lf 3195173))) (node (node (lf 855780697969049742) (lf 9150485880549023481910) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405532684431) (lf 141303754883190) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161131920359472) (lf 9076473702282449567758) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3473749) (lf 135253487173668) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9346855575561) (lf 7527055287578597376016) (lf 137450899406898) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 91270269943820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 97861098684424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 1108015260235644942) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008792731) (lf 7527055294175667142684) (lf 135255903092804) (lf 102815008792731)) (node (lf 4228243487) (lf 747686059164614682) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 130851413278732) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 137454792392726) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 8043708244528061857822) (lf 9076897078030818508882) (lf 1384489)) (node (lf 48933166948361) (lf 16777773089) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 15838248972) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 1108016360552579098) (lf 3277107) (lf 3277107))) (node (node (lf 11879702673) (lf 9372080998813587701818) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 2416017416) (lf 14027448521) (lf 14027448521)) (node (lf 16443662515) (lf 891790796242845710) (lf 16443662515) (lf 16443662515)) (node (lf 3260777) (lf 134156391448612) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1745049) (lf 6862891440528599253016) (lf 1062964972726403122) (lf 1745049)) (node (lf 12416622761) (lf 141303619682316) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 134148203773960) (lf 8120901657) (lf 8120901657)) (node (lf 140204578857179) (lf 111060741029910) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 14832345243) (lf 8855274910680699322396) (lf 1126015368851767366) (lf 14832345243)) (node (lf 499769) (lf 137449759260698) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 747682203089190924) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 1107970178647621658) (lf 3244301) (lf 3244301))) (node (node (lf 1044936280432255142) (lf 8043618178033072422952) (lf 1126035163148370036) (lf 1044936280432255142)) (node (lf 14631420107) (lf 1157560357452955718) (lf 14631420107) (lf 14631420107)) (node (lf 136904835670185) (lf 15973564428) (lf 136904835670185) (lf 136904835670185)) (node (lf 3547567) (lf 97861098684452) (lf 3547567) (lf 3547567))) (node (node (lf 133603213631667) (lf 9372081009808703979598) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361377491) (lf 78069889089544) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675407238955171892) (lf 1125991175837499406) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3211639) (lf 945847186716393510) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 42334217674763) (lf 3383707) (lf 1107996570148585510) (lf 42334217674763)) (node (lf 1499191) (lf 141296773742600) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 111061009383432) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 909835985910022158) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100066162573463) (lf 6198817663272125448220) (lf 945864778902454340) (lf 100066162573463)) (node (lf 1126004373065261234) (lf 945844441963970574) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510733439131) (lf 130855977238536) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 945838390623371286) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140627843104918) (lf 7527046288075924013086) (lf 1108000970611015762) (lf 8191210140627843104918)) (node (lf 2105505) (lf 111061815795750) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 134148203511820) (lf 729169) (lf 729169)) (node (lf 3195163) (lf 1098962979258925082) (lf 3195163) (lf 3195163))) (node (node (lf 129754989985965) (lf 8043618181331607306286) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912858300559) (lf 1108000965712068690) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413527748780) (lf 16779165708) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3359055) (lf 945864778902454308) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9961448981879765196810) (lf 7379409277394614468624) (lf 1108016361357885478) (lf 9961448981879765196810)) (node (lf 101717107859607) (lf 15973228552) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 135247849357320) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050661371822294) (lf 1062964970310483982) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 50029859676187) (lf 6862945485923151052828) (lf 1098993765584617540) (lf 50029859676187)) (node (lf 16980091067) (lf 111061480161302) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 1108019656671526920) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1056889) (lf 1107996569074843670) (lf 1056889) (lf 1056889))) (node (node (lf 160532187676709) (lf 7896044219945569435678) (lf 137455463907446) (lf 160532187676709)) (node (lf 14362984647) (lf 108862456250436) (lf 14362984647) (lf 14362984647)) (node (lf 1777825) (lf 111062620192780) (lf 1777825) (lf 1777825)) (node (lf 3162407) (lf 8560235090792355086362) (lf 3162407) (lf 3162407))) (node (node (lf 1071961176664227982) (lf 9372026953419035902006) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125297806) (lf 141303754899574) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107185) (lf 6567734522651896659982) (lf 132507192107185) (lf 132507192107185)) (node (lf 3359067) (lf 130855977238564) (lf 3359067) (lf 3359067)))) (node (node (node (lf 82209907429036952849072140) (lf 7379535378184181071888) (lf 1062958375656538162) (lf 82209907429036952849072140)) (node (lf 1515577) (lf 108856349040652) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 1044932977064558600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554777) (lf 137454926544910) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102265185861787) (lf 8043591149838238384156) (lf 945866985710436422) (lf 102265185861787)) (node (lf 12819325103) (lf 1157522971104264218) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 82465788182540) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 9076897045045469675542) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241189) (lf 9150566932148176764958) (lf 1099009166532313192) (lf 57727112241189)) (node (lf 128107132035271) (lf 111063962533921) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098088) (lf 16777773068) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3506485) (lf 1126035157108572186) (lf 3506485) (lf 3506485))) (node (node (lf 16174686381) (lf 8855392028460266979400) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 108856348868616) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 129751901831182) (lf 16846315731) (lf 16846315731)) (node (lf 3375473) (lf 137455328985124) (lf 3375473) (lf 3375473)))) (node (node (node (lf 14295670941) (lf 7379409281792660979736) (lf 1062977067354488882) (lf 14295670941)) (node (lf 16711622825) (lf 141303753916428) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 945864778902454280) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663513274) (lf 1107967979624366102) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 17044242358287) (lf 8043681221830785957916) (lf 9076843028238220197958) (lf 17044242358287)) (node (lf 1056817) (lf 115459526115364) (lf 1056817) (lf 1056817)) (node (lf 8523603999) (lf 111061009383436) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 909818394529021978) (lf 3293455) (lf 3293455))) (node (node (lf 3959791627) (lf 9150485872852442087464) (lf 3959791627) (lf 3959791627)) (node (lf 1495245659191222284) (lf 127556905664545) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1117020815994978472) (lf 1044950569250865164) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3260741) (lf 1044932977064558628) (lf 3260741) (lf 3260741))) (node (node (lf 133053390684339) (lf 9298276023513268551766) (lf 133053390684339) (lf 133053390684339)) (node (lf 133055538446547) (lf 1044913185854963720) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104933028069) (lf 7748434229762512535566) (lf 139104933028069) (lf 139104933028069)) (node (lf 3342711) (lf 1098969576328691750) (lf 3342711) (lf 3342711)))))) (node (node (node (node (node (lf 40134926016521) (lf 3539321) (lf 8560181054193896308774) (lf 40134926016521)) (node (lf 64324987412517) (lf 9372081032898448162936) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045651) (lf 137448483045384) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641074869) (lf 9076599803072016171022) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836387863) (lf 7379517368183718068248) (lf 130857722855474) (lf 47830836387863)) (node (lf 4228341787) (lf 88520215789582) (lf 4228341787) (lf 4228341787)) (node (lf 14564270233) (lf 1107994367903711240) (lf 14564270233) (lf 14564270233)) (node (lf 1711438235534524508) (lf 909818394260586518) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 52231030431771) (lf 8855419025868775440412) (lf 137454792785990) (lf 52231030431771)) (node (lf 1564833) (lf 17248911396) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 1098962979258581004) (lf 14967038159) (lf 14967038159)) (node (lf 3490065) (lf 801725400631099418) (lf 3490065) (lf 3490065))) (node (node (lf 385035) (lf 9298275998224501112872) (lf 385035) (lf 385035)) (node (lf 129756332400842) (lf 15973564577) (lf 129756332400842) (lf 129756332400842)) (node (lf 139104396091597) (lf 129757942185996) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227975) (lf 137450899259428) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9887652997286160605194) (lf 3539327) (lf 9002956955159259398182) (lf 9887652997286160605194)) (node (lf 30239992635415) (lf 97867339808776) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470535) (lf 1098962979258581000) (lf 52232641470535) (lf 52232641470535)) (node (lf 1684415537855774774) (lf 9002902898769591320590) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1253401) (lf 7379409283991684235292) (lf 137452241600580) (lf 1253401)) (node (lf 4094124061) (lf 141303083024398) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356819) (lf 130857453813768) (lf 138003676356819) (lf 138003676356819)) (node (lf 14093889002893308837950) (lf 909835986446893078) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 270365) (lf 8043564129339985739806) (lf 1108013065238921320) (lf 270365)) (node (lf 178126521434181) (lf 137450094862374) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827037) (lf 891803990382395404) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 8560181047596826542106) (lf 3440925) (lf 3440925))) (node (node (lf 97318524477583) (lf 9371765743541136310324) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717255) (lf 1157559260223012968) (lf 131405532717255) (lf 131405532717255)) (node (lf 139654084813006) (lf 675618011847245838) (lf 139654084813006) (lf 139654084813006)) (node (lf 3227987) (lf 1107994367903711268) (lf 3227987) (lf 3227987)))) (node (node (node (lf 113811198828687) (lf 6862963493724590800912) (lf 111062620340274) (lf 113811198828687)) (node (lf 135802505322675) (lf 16778534920) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804653068499) (lf 945847186716147720) (lf 135804653068499) (lf 135804653068499)) (node (lf 2039929) (lf 1062977064938569742) (lf 2039929) (lf 2039929))) (node (node (lf 50029859659787) (lf 7379472334386467536924) (lf 1099005860212703300) (lf 50029859659787)) (node (lf 16980091037) (lf 129753177833494) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 747675606019325964) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 9002956946363166375958) (lf 2105585) (lf 2105585))) (node (node (lf 161631833489447) (lf 9371783745845017919518) (lf 1126027464285159506) (lf 161631833489447)) (node (lf 40136939708425) (lf 127554154201156) (lf 40136939708425) (lf 40136939708425)) (node (lf 1982692) (lf 1098976173398310924) (lf 1982692) (lf 1982692)) (node (lf 3195179) (lf 1126015365898977306) (lf 3195179) (lf 3195179))) (node (node (lf 3288702993) (lf 8043708259921224646714) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 137455329091700) (lf 5436448841) (lf 5436448841)) (node (lf 132507057856689) (lf 1062934183984447502) (lf 132507057856689) (lf 132507057856689)) (node (lf 3440993) (lf 1099005860212703268) (lf 3440993) (lf 3440993)))) (node (node (node (lf 936845490254913678) (lf 8043681215233716191248) (lf 1044946176170590258) (lf 936845490254913678)) (node (lf 8120639541) (lf 141301337702412) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 137450899259400) (lf 8120901719) (lf 8120901719)) (node (lf 9445854496202495295672) (lf 7305604289999667413014) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1286173) (lf 9371765730346996776988) (lf 1107996572296069190) (lf 1286173)) (node (lf 17114325175) (lf 945844442769276954) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 945838390622994444) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 891797393312612378) (lf 3383707) (lf 3383707))) (node (node (lf 57727112224777) (lf 7527046293573482151976) (lf 135255904059510) (lf 57727112224777)) (node (lf 127557845983430) (lf 1044943976006484038) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789388457) (lf 130855171833868) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 945847186716147748) (lf 3350935) (lf 3350935))) (node (node (lf 1378133375436881971) (lf 9150666034429723279432) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1728595) (lf 15972007944) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 747675608032788494) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506545) (lf 7748434242956652068902) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1188989886728962057) (lf 3391869) (lf 9076689888258703278118) (lf 1188989886728962057)) (node (lf 11363716799950966136868) (lf 13557309569) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308438262711230532) (lf 945838390622994440) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9298276040563618513108) (lf 945833992576860174) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1252047977422454807) (lf 7527172385566955733016) (lf 1099009162908434482) (lf 1252047977422454807)) (node (lf 138001394393267) (lf 88520216051726) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278171) (lf 15839346696) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025498824769596) (lf 801723201607843862) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 87421577519247) (lf 9372026939125384740892) (lf 9076897071433748742214) (lf 87421577519247)) (node (lf 1548449) (lf 141303619682340) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 4563697676) (lf 14966972575) (lf 14966972575)) (node (lf 3326231) (lf 1071954578184224794) (lf 3326231) (lf 3326231))) (node (node (lf 3288702989) (lf 9371765739143089799212) (lf 3288702989) (lf 3288702989)) (node (lf 44535523106831) (lf 1157552661676752978) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590573) (lf 137454523580428) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408201) (lf 127550328700964) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1171471) (lf 6862891436130552741904) (lf 1071984265803923494) (lf 1171471)) (node (lf 65424633159703) (lf 141300532297736) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 108856349065224) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672215) (lf 1044946173754671118) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10330573028833030774792) (lf 7895918118056491204636) (lf 15973564484) (lf 10330573028833030774792)) (node (lf 8389107765) (lf 1157560353694859278) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 15973842952) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578824383) (lf 1071965573032230934) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319069) (lf 7379517371482252951582) (lf 135255769563254) (lf 1319069)) (node (lf 179225630408775) (lf 945853789087875122) (lf 179225630408775) (lf 179225630408775)) (node (lf 1826977) (lf 129753512460300) (lf 1826977) (lf 1826977)) (node (lf 3408159) (lf 945866982757646362) (lf 3408159) (lf 3408159))) (node (node (lf 131404458746023) (lf 9372080995515052818484) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 17248927980) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654017433774) (lf 7748308128972945932302) (lf 139654017433774) (lf 139654017433774)) (node (lf 3375445) (lf 15839346724) (lf 3375445) (lf 3375445)))) (node (node (node (lf 927837191354318991) (lf 7822194185559232315408) (lf 130853829640242) (lf 927837191354318991)) (node (lf 105015642742935) (lf 88521021014028) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 1098969576328445960) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440295513) (lf 1126027459721756686) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10404368998033204142090) (lf 9371720694350722990108) (lf 134156257230916) (lf 10404368998033204142090)) (node (lf 8523341883) (lf 1107974029086474262) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 945833992576417804) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 1126027460258627606) (lf 3219847) (lf 3219847))) (node (node (lf 11678318759) (lf 9150485867354883948574) (lf 1099009165055918162) (lf 11678318759)) (node (lf 57729796874309) (lf 15972966468) (lf 57729796874309) (lf 57729796874309)) (node (lf 134156258181349) (lf 13556547596) (lf 134156258181349) (lf 134156258181349)) (node (lf 3506479) (lf 1108015261040951322) (lf 3506479) (lf 3506479))) (node (node (lf 7583703057) (lf 9298140900131284402234) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 78066265194504) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 747675606019506190) (lf 16577896691) (lf 16577896691)) (node (lf 3539297) (lf 134156257230884) (lf 3539297) (lf 3539297)))) (node (node (node (lf 12147990681) (lf 9372062961325334003728) (lf 1107996570953891890) (lf 12147990681)) (node (lf 12416639145) (lf 134148203487244) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 127550328700936) (lf 5973385241) (lf 5973385241)) (node (lf 139105067229403) (lf 801723200399769622) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10478164998020239958042) (lf 7822257242551085383708) (lf 1071972173323321414) (lf 10478164998020239958042)) (node (lf 516157) (lf 130852689494042) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 1098960780235292684) (lf 8523604059) (lf 8523604059)) (node (lf 3326217) (lf 129752707137562) (lf 3326217) (lf 3326217))) (node (node (lf 1044936280432255142) (lf 9150395800859894513704) (lf 1108019664724607092) (lf 1044936280432255142)) (node (lf 119860593524939) (lf 130855172579398) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905372803273) (lf 115462277578764) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473729) (lf 1098969576328445988) (lf 3473729) (lf 3473729))) (node (node (lf 102816619602099) (lf 9372081006510169096264) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823505580115) (lf 78067741605896) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407239156768852) (lf 1071947980309053454) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3309941) (lf 1125997774517977126) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1812062219) (lf 3506557) (lf 129755929428006) (lf 1812062219)) (node (lf 134702859460787) (lf 10804625416) (lf 134702859460787) (lf 134702859460787)) (node (lf 16443416787) (lf 801725399422943240) (lf 16443416787) (lf 16443416787)) (node (lf 9298262528114529304756) (lf 1098956382189158414) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118208171548823) (lf 9372026936926361485336) (lf 1126034059207540786) (lf 118208171548823)) (node (lf 138001528610971) (lf 111060204134414) (lf 138001528610971) (lf 138001528610971)) (node (lf 1558296054712647706) (lf 16778870792) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 139104664527037) (lf 1125997773444235286) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218043535) (lf 7379454321087469649950) (lf 129756466593874) (lf 122606218043535)) (node (lf 2105529) (lf 91270270189606) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 127550328438796) (lf 778321) (lf 778321)) (node (lf 3473689) (lf 1044919782925172762) (lf 3473689) (lf 3473689))) (node (node (lf 33538124849165) (lf 9371864818334892130348) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322848423588720590862) (lf 1098993765584617505) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135039063399366828) (lf 16779149324) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3457357) (lf 135247849619492) (lf 3457357) (lf 3457357)))) (node (node (node (lf 43432789811215) (lf 9371648630159615164432) (lf 1099008062591500326) (lf 43432789811215)) (node (lf 101717107957927) (lf 127554154201096) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 15837986824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310421687) (lf 1107996568537972750) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269787) (lf 9297870667660967264284) (lf 1044950569250865220) (lf 1269787)) (node (lf 12685107381) (lf 88520752922646) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 134156391448584) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 129755929296918) (lf 2105473) (lf 2105473))) (node (node (lf 1315079681447624741) (lf 7527109338470707314718) (lf 16779165898) (lf 1315079681447624741)) (node (lf 117661570236615) (lf 141303217537074) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810593) (lf 137450093854732) (lf 1810593) (lf 1810593)) (node (lf 3260709) (lf 1098989370088521754) (lf 3260709) (lf 3260709))) (node (node (lf 1071961176731410598) (lf 9371846809433940754486) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131406606491791) (lf 16779149473) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577380161131920359472) (lf 1125982379744346126) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539285) (lf 16778870820) (lf 3539285) (lf 3539285)))) (node (node (node (lf 44531361898509) (lf 7379508356586416799760) (lf 909835988325941298) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 97867339808780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 891810587452260360) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 137454792327182) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120407194837147) (lf 7600842270470639566876) (lf 16779165764) (lf 120407194837147)) (node (lf 8523341871) (lf 801725399423000602) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 1098956382188716044) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 1099009161029386262) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 8043735266125826129950) (lf 1126034061355024466) (lf 26940786663461)) (node (lf 57729259970569) (lf 16778534980) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 15972466700) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 137454926643226) (lf 3309875) (lf 3309875))) (node (node (lf 16174686383) (lf 8855355999663247949896) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 91262015340552) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 111060204158990) (lf 16846348531) (lf 16846348531)) (node (lf 3309929) (lf 135255903092772) (lf 3309929) (lf 3309929)))) (node (node (node (lf 14295670937) (lf 7379400274593406222360) (lf 1071972171981144114) (lf 14295670937)) (node (lf 12416622745) (lf 135247849332748) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 135247849619464) (lf 14564384981) (lf 14564384981)) (node (lf 140204578660539) (lf 945838390623109142) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14832607389) (lf 9150422815860589019164) (lf 1062977068696666182) (lf 14832607389)) (node (lf 499761) (lf 10805084196) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 801725399422943244) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 137449288531994) (lf 3293453) (lf 3293453))) (node (node (lf 127555698294953) (lf 7527172394363048755240) (lf 127555698294953) (lf 127555698294953)) (node (lf 1679437) (lf 137452242346054) (lf 1679437) (lf 1679437)) (node (lf 1117024664621449416) (lf 134153975529484) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178821) (lf 891810587452260388) (lf 3178821) (lf 3178821))) (node (node (lf 102266796671155) (lf 9372026969911710318676) (lf 102266796671155) (lf 102266796671155)) (node (lf 119861130461395) (lf 891790796242665480) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104933028083) (lf 801718803561332750) (lf 139104933028083) (lf 139104933028083)) (node (lf 3252619) (lf 1044926379994939430) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 24740957921293) (lf 3408255) (lf 137452510822438) (lf 24740957921293)) (node (lf 31339772796967) (lf 88520752545800) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 945840589646282760) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975031351) (lf 7748524301755060109326) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117658348617879) (lf 6346391615862070296604) (lf 1044943972181000260) (lf 117658348617879)) (node (lf 9224227824150620029082) (lf 1157540562485264398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139083) (lf 1098993765584617480) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872510601273245884) (lf 1044917583901917206) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627843104910) (lf 8043555122140730982430) (lf 137453047988306) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 111061815533606) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 135247849357324) (lf 1056857) (lf 1056857)) (node (lf 3244315) (lf 1107970178647883802) (lf 3244315) (lf 3244315))) (node (node (lf 129754989985965) (lf 7600959373956556062766) (lf 129754989985965) (lf 129754989985965)) (node (lf 131405666967751) (lf 1157560358258262098) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735759) (lf 1108019656671526924) (lf 140203907735759) (lf 140203907735759)) (node (lf 3457359) (lf 1044943972181000228) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9961593097067841052682) (lf 7526983229984559317008) (lf 137454926741542) (lf 9961593097067841052682)) (node (lf 135802102669479) (lf 134151224066056) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 16777510920) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371822262) (lf 1071972169565224974) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 32437539397643) (lf 7379454319987958022172) (lf 1108000964973576260) (lf 32437539397643)) (node (lf 12685058221) (lf 945844442500841494) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 137455328985096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056881) (lf 137452510691350) (lf 1056881) (lf 1056881))) (node (node (lf 1368103) (lf 8043618172535514284062) (lf 1062977069501972562) (lf 1368103)) (node (lf 1646665) (lf 141300532297796) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 945853783786012684) (lf 2105553) (lf 2105553)) (node (lf 3211559) (lf 1062964971115790362) (lf 3211559) (lf 3211559))) (node (node (lf 3288719405) (lf 9372062982216054931510) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125265038) (lf 16779165857) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 693632412504244238) (lf 132507192074449) (lf 132507192074449)) (node (lf 3391835) (lf 1108000964973576228) (lf 3391835) (lf 3391835)))) (node (node (node (lf 82209907429036952849072136) (lf 8043618164838932889616) (lf 1071965574911279154) (lf 82209907429036952849072136)) (node (lf 3825655861) (lf 108862456250380) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 129754317864968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 9076897040647423164430) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 119857371906203) (lf 6863008536317934354460) (lf 1044946177512767558) (lf 119857371906203)) (node (lf 12819325087) (lf 88521021358106) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 747680004065902604) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1126034057328492566) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 9298140884738121613342) (lf 1108016365787070568) (lf 57727112241161)) (node (lf 128107668906183) (lf 111063963279430) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551554600) (lf 111063962533900) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359031) (lf 801731996492808228) (lf 3359031) (lf 3359031))) (node (node (lf 11879653521) (lf 9150539933640156676168) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 13556088840) (lf 14027432081) (lf 14027432081)) (node (lf 16846315699) (lf 130851413458958) (lf 16846315699) (lf 16846315699)) (node (lf 3408241) (lf 137455463219236) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1745077) (lf 8043492068447412797464) (lf 1071984266609229874) (lf 1745077)) (node (lf 16711622809) (lf 16778534924) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 1044943972181000200) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663316666) (lf 137449020096534) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696870935) (lf 8043699236229295472668) (lf 1126027463479853126) (lf 34636696870935)) (node (lf 96718788214909369626001440) (lf 127554154201124) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 945840589646282764) (lf 14967070935) (lf 14967070935)) (node (lf 3375377) (lf 7748380193164053757978) (lf 3375377) (lf 3375377))) (node (node (lf 483373) (lf 9371846801737359360040) (lf 483373) (lf 483373)) (node (lf 12249052440094493409292) (lf 127556906131560) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1117024664621220008) (lf 129756465610764) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3293509) (lf 129754317864996) (lf 3293509) (lf 3293509))) (node (node (lf 133053390700723) (lf 9372081014206750490710) (lf 133053390700723) (lf 133053390700723)) (node (lf 1744981) (lf 129751901650952) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 8560090969007209201678) (lf 139104933028053) (lf 139104933028053)) (node (lf 3408249) (lf 1107976775717650470) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p36210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226429f853b063a0c6c1b189ed00d621bc0028791135b152450847058d8a1b0492f85ed00e626b2370c6e10e09497e1ff80730d8a1b0c360853f0a76184c5a98b7306c629041a389ec8e5b20743964b3f967e2d241a68a2aa4bb02bc4c780f0a4b70fc4246867b17712ed63a987f590161fd2583c7a907d91b4e369800094771e441ab8b06937b2db45c9842b1769067629d853f06c606724b9ca3b12e6152c36286c3137a184403f860e947725cc91b8a3a9747216c4cd4a3b8a7e14ec1b586c70d8a1b0451d8ba3140627a45a5c559130928ee29f853b06d61b143608ba3169628ec1ab89ed249f15544bf524d800e28e2920c4570c7948fe36286c30d82281c30e89fe96471b0c360853f063a0c6c188806b033e21c48cf899a960f0d1c5b44a2f8d8e1b142bf86c11406225c4c289e90ab2002451c4a118d8e1b1429f853b06c615da3adc75b10221ffa4dfc9b7064926f62e88bb8936f490409d47098dca1c224cbc31b0d8226dc188819f160e265a4ddc15b164526e60018a38936f1b0c36388e70b35269e920813892e71b1c3618972931f1c94408871292e715342ca47e38dc21f8a473c31b11130c440cc485b86360c440cd4791945e28ac1a28a388c331f943c846138c321514309419d8d8e1b142a5857680df1b0403789b90a7e0c7418d806b033a216a037c06f0a7e14d41c547958dba1e541be419d8d8201bc18d831114d6008c0ce898e90030184326c7030dbe1c54057464b866214761938071a30e1e0a037c6c10d8a26fc36189c10d6e26dc03785450a92153431f8a1117522e9c32685e70bd2192c4dd89a700fa01dc473888909aa0ad403880af10021c4a038c6c10d86270436289bf00de15244db854d174e179c4dd85e9134e14ec03b88890a7e0c6c18b897280df26dc36086c5137e1b1c4de86c313821adc29d8535247e01bc28c851d08da11d44dd88890836179403888e7056a1a3c40786dd249e1f7c42d81cf0b6d01be91f86c30d821b144df89c10a7614d403785e50bce106c4dd48018dba203c346406f936e1b0436289bf0d8e26f436189c10d6e14fc18e831b00de239c26a82b524aa1a3c17c880f0dba1f7c926406f8d8e26dc36086c5137e26f435b806f0cb2200436f87e1249e216c92cc1cf07a216da92bc2af0d1d01be1358267111201bc4d35255856a135432c868f24a71ffc928c811101d493e29f831d063601aa926c5b707a201ac42d524b881a1ec43ff5249a48a0ca2923c6c50d8e15e2922c7810e7604f2921d1c1028d490639c877f8f821dfa91fc6c70d86165c36086c5137e270418b923b0a8e17842ee91e7134e17a45e4523d8a9a48ee2e98546a473154491bc31b062e05da38dc6e50e3548d629f9234936f1b0436289bf0d8e26f42a989b70a7e154491ac53b06d525ce1b58177136e00244b952338332165a583ca6b03262c1a918c5df053207fa917c3f10f5300043d487db0da548b614c80dca457043c06f51bb801a1cf4374c8090dd11d163a291bb066148a61139192a44f113419e52258d8214342a148cd8ae2199a159c2b305520a9446642b3918a0acc47c5223a4161db2910c3db06c5482690480f0a40f481c292521f8a4a481c207521b85c6486a90ec6c10d8e16a290dc1d3029606d290cc12f05760b6c18f52178ba2151a2e6c6c707c2173290ac6c70b99484e3b582fe933f15cc2d34949929200e401b89249293252401a899ea407480c17f52118bb607f2907c6e50f9d48360a58254a4171b7c40052098a4a1c9440887c4a3c3478407652078f8a1ec640887b08f971b8c3e58524903714943e186e710361a9a902c52907751e663e68798a4071da4900c81d103547fe1b684b68e17202c38551fd90221d6a3d3c0d30f4e1c7e3fb871ea3f714c41b551f98e521b843cb837ea3ef0a5412191f58bbe07fa8f9c5750ccd294e5298a51063d47c60ec82bf033147be2a58546a3db04c48ec853b063d47ae2b68546a3d3175c2a351e7857e086a8f2c54d0a8d478e2a48546a3c31cac17f86e30ee1477e35785a8a3bb0bac35481baa3530b6c14d474787e246a438546f98bbe151a367c0430df21b3c3a3818aa3b704c424380b4a3b304c405a4119825a0b7c08c473fa3521cfa8ebc2b523a147563fb86faa3a71aa432246a78d721a9a8e8c6bb09aa0bfc078876b239f204439251cd8d7e472e2da82ff0fc61f943b751c9843234728e3c5db0a8d1ee640e87b88f3b20743ce51c58e821c363ed870ca36b46d4197478b8f821e2a368c6d10001470e30e8559066147068c6873ca37f462438f46d780021b5636b86d48db71b6c3a251bd8e8a0ccc8ddc6db0f1946e6367878506651c7638e91b790161be28c9d193029146d63c587c10e8546ce3668000a3631b1c36085a6a35f0ccc8d6c3f123571e148d4c80b0f49469e19491a58eee1b2c364c6c900011cee36d873aa347461c3d1517d800245f409e51a183d6465c1f747ab8f821eaa8cfc02314d546763ed87a8a33708a45de519987e207b48cbc7ab0f821d5a8cac15d028d464e39f86cf0ea607b28c8c22903d9463e3a8918d90121cca8c5c20703d51bc640486f08eab1f6c3aa51898fee1b428c3c8090eed461636286c1089618f28c1c28903d9460609d917f800245f639988090d9145ee40587848e931fdc3a45179889a0ff28bbc80b0e7d) (ReplayFast.packedGroup 6 0x1c9609384d524ad1b2e47386cb12e51c8e226809e88db1b1c361846c8dbb1b0c360923f0dba27fa373c12904d611d40558b490cb11b8e3e6872a8dbf173c2a346dd81122b42365c53f0a6a493c1c54497892e243447d80c91171125e24b8947017a2742345c5d5043207f22f4c3a906e9179e2e99178892f030c05d896080b3016441b802510a101660108023119d015e24b805700b229d202bc6c10d8e015c48786c50d8601e403d861280b3016436086c70a7e0c6c18e806b10da125c29a831100ae243c07c853b1482015455685e7112e00144f4838506c60ea41ba80d70095179e36086c700ae01b448744978d821b1c02b890f0d8628143628a030bce17a493340598d821b1c29f831b063a01ac4368889132e1b1c36186c11332166c8cf40578d861b043638a050d8a280c29f831d06360c5c188830900ae020c03591ed10da225c02c899700422864001898512e629d42f489ab23e211b62cd8a6a80b314fc02c8535070901be36f86e280b31b1c360849713ee0c6c1848311062e015c04191ed0d8a11b42a28059145e15dc0bb40598d8e1b0402c80b7092e27dc23686c514060c6c1848311062e015c04191ed112e09ac23a806f140212bc25986c3140a0ad426a81270d6e14ec29680ef0e4a1b743ff92350aa2196432b85e50bd2186c4d585e308b207c493244978d821b143638a0306360c24188831700ae020c8f6889704d611d429f831d00d621b43618a05024e1adc29d85e70ed61b7438987ff015e1964002855106d627a2236c3ff0d821b1c18d830906220c5c02b808323da225c29f831d00d621b402c806f140212bc23689e9000a286451a802107de1e8c3658a2b0eee0ca2236c6c50d8614fc29d853506d6106c03f854b0c2101be36386c100de13ac4fd8057010614ec29684ed13e60c2418e84f112c604841d4845707ce1b0c50284d500b202dc23686e70f7a125a236c6c30d821b1c50282b509aa049c236406f80b202dc36186c10d8e01ba236c72301dd016636386c100b2280436086c7061214b402b8083063a04744b184f1017a1b0c037ca05056a135409380ef0e461b9c3de849480b31b0c36086c7140a0ad426a81270d6e016403788970ec64934077406f80b21b0436383090a5a015c041831d023a258c3618a050d8a280c29d8535010e02144fd806f0d1611b44fb83f30972116431c867c88db09ac23a82b509aa049c36286c30d6e0c5c18483ff0bce2bcc077861304321c9423682588d17015c36086c7061214b4041831d023a258c04280870d8a280c23a8059091a1b0c50282b509aa049c140868b13ee179c57980ef0c2608643938add0dbe4664371c7b30819016636086c7061214b402b8083063a04744b181010dc601644fb46e38d821b1c3458075112d1a2e36086c7061214b402b8083063a04744b186c3140a1b1450186b70a7614d423a826b010e27ec1f984590c361a2c2f2841a8d170ad426a868b24a61952236c6dd0c361ffc32a40598d861b043638a05056a135409386c514061adc29f831d0636179c236868b101e204c40b86dd0dbe1b8c3e287b30e56149420789e506f2265c1b689f3078a016202bc6c70d821b0c50282b500ae1b7440784d50d6e1a323b5c6c10d8e203c3618a05056a13543628a030d6e179c347410b856a1354033c12701e1015e36086c7024e1b14501871300ae225c23a826b0155015e18d831706220c248f686c10d8e14fc18e831b00ae0166035886c80af1b0436286c7140649c44fd84670f8a1cbc3618a0509aa049c35b806705e2098c037809512c613dc292810d00b2015c50c40678ffe1b0436389b913561b14501927113f6119c91c87c50ed61cbc3618a05056a135409386b706220c2417f87630caa1874037809512c613dc166852513a607bc14d80b700ce042c02c8a18a4731b1c36082f90396261436086c50d8e280c35b876324721962938c6c10d8e26e44d587ff0ed61b0c50282b5024e1b1450186b70a7e0c7418d80970132258c037826305a20bfc3b1807700d627dc436846d0396196491c898493731c4c36086c70d8a280c9388897137211b403a89f680cf1f1439786c30d821b1c50284d5024e1b1450186b70a7e0c7418d861d00de02544b184f70a4a042c017805700ce21b24dcc6c10d8a1b1c50182670d8628142f486b70ffe19642a886c10d8a1b1c501831b062e48d40bb89b8a4e3099c0938475015549be36286c10496176c31f525d825249723b6c2ff015a1db4936c8030e2949ae3b682fea447488c17f480182522002934c71510061c0a933c9f700fa26aa932c9fb011201ba3b1c6c30d821b1c50286c51406179c2f489f700ee26aa372c807046a1b943b15263903a1d7a92bc9e5249b1cac37188170d152d264028b3f8f9a1c622abc557249928ee04c91d893cb0ad4078497f8bd2495a382ca3b167d067636286c30d8214fc29d852d07fe1c142f3836312fe1534307819d0b9e174c91b845513722da45a48a3917522e3c1a3842b13c925fe29d853f06c61b1c360831b062e29045a98b73068e27a4931897f135a05da931c6c70d8a05542aa857f174d498637181290e3202ba927c6c70d862d2e2a6859693731b1c36089b90aa62d2a4dcc6c70d82493c4f447918aaa26e2382c7050f21497e39687c291331494437c71510061f1a3c8c6c10d8a)) (q (ReplayFast.packedGroup 6 0x1a1e35d86868d1b1aec34645b38d7e16ca3b3c7cd0f251cc63e6873080031d9c00047598ece1d62387c7670e1d1bbe3b386ee8def1f0437b46ed8f821bb23cfc7e50f3d1e5e3f287968e9b1f943a647bb90061eea3b0c8030ec11efe40887be8ecb20443b247bd903a1ef23e8c7db0fd91c863ed87208deb1fdc37a47cf90161f4a375c80b0dd51f2640487ea8f8f20243e845258f9e14923e2c7c90a491f0e3e385248ee31f14292476f8f86149217fc77105fd1b663b782fe80031b64000405f8256017a086c12502190d9e36083668d6f1b0c35b477782561dda4d2c6bf24b1268623f9220933709d48f3406b826601aa032c13300c901a6099806881f304bc07c4121825a048208ec12d0239172e36385ca8b931b1c2e4469f8d861a7a333c6c50ccd1ad636086b48ccb1b1433246638d8a198a330c6c50cc1046e096811a823f04b408f46b38d821aca358c6c10d611a76361869c8d371b0c34d46998d861a624ccc6850d011dce17f8525241e1dca399c7330e79265e92181388ed31da417f477585fe1dd43b94993821e012a4c4c10f01c906f61da833c837306e418281bc8e2b005c38a4985a2f61cd24b9c63f04a649020e4c6c30d8207224b2d19b166d258e36186c10966175c33d4961a2f61d4a4a7c5ed13f9251e10e841d0ffd1bf63e086fc922310cc199490f8c921892486c4af06e923ee36186c1095a19ea467c3331173189444dc7890ff31f6c3fc489780ea027a438c871177922265b48ba908562e3a438cb7108562e52434c94f134200d4434486fa36a0522399c8090e6604e2436d1770ef121ae1bb859490c32c9459b82271595216e0a486d580021b543a1485190a221845ba485190b62142430cb65085e2aea42dc42b08662b0242ac42d0f0921465cf842d15a1211e08780a48f0b0ccc366c0010f0a202c366480f821e01423ffd1bd02911dae4c988c50042211a3b1c85510d600ec41f475f806e00e449347199292218238ac0fd0df7010c00091890df51b760938269015d1b2e00281c7003e20022fcc5f90c12151a1b3c5030d690d961b2853906cd1ade163869c8c9b0f6c26c85428b6b1afc2da41c3838616ca2dbc6c304f21804331437f856a1a32190c321078e0dfa2abc52524be0432078c12b0042134c0784471824e0ac400f80f088db00048df80cc879b174c20b83fa863b09ac23a852510de02aa0e4c5d70cf9015e36186c1063a14fc18d831100d621c402b81990d821b0c4f8899b004611b202bc53f0636015c36186c70a7614d41888385071607241d4833906d6152491941c98d821b0c29f831b063a01ac2ab40b58e8a051a04bc12b04d611d4326805e80af015c40786cb0d861b043628a07063a14fc18d8097106e222405a806910e102d605a83ff00ae2a2c54986c30d8201d403d8a1d1496226c48880050006007c076c9a7064d02d604b86c30d821b2c02b8aad062e0c443628a0713f217ac4d7821b0bc2478c553409780ae2a4c3658aad0d861b0429d853510a22a7a04ac199070a166a02bc6c30d821b1418e853f0a760c6c18b806910e2015c05a80ed012e02544e08643247e291402a8a7c81db0c7436086c30a7e0c6c03488710612259401a89a5036a1b0c36089650392203c29f831b063a11c40348871006e27d419a83170a76015c05a80a5006a269436583110492052c10d8989248e26bc2a480750d821b0c36586c5140e27e42f58b0f026a2e8a02bc6c10d8614fc18d831d00d221c4365853b0a6a14b418b83110612226c02b886d0836000c2db8989043605b493780ed024211644b286dd006a27040a589a481db0c5c18d86c10d86226c29f831d00d221c402b886d000626240b6813f0d960c4429a853b083616dc10d81e300aa1b14503847504d604ac29683090106092405589c1013a1c4438a811f103a200c05b875f0e4e08c417782c901da275406a891080af1b0c36086c5140e226c23a826b08e2015c29f831b063a01a443883d1039e04ac2a886b70e32020c1e680aa8e331b04361853f06360c7440781c900d221c42968317061204844b28035006e26944fa833513fe1dac04386dd14422704001825b029626222dbc6c10d8626bc29f831b063a01a443886cb0d8a281c4fc85eb1482015453a44718d861b043628a0700ae11c42aa9237131111c636186c1063a14ec18d8317160611c444d8a39016a05dc2db89bb131116de2db831b062e09240bb81508b6f1b2c5d38b030d861b0418b831104362ccc10389ae88e31b0c36086c5140e015c18e853f06360c5c03481770ec50f3638c87cd0ffd072644b80570d861b043628a0713de154c51c86c50d8e203c2bb85490d861b0402b89ef079a281c238832b0aa60d643c987cd0fce1b0c36080570d6e216c4cd81c90b6d225e36186c113de203c365831d0a7e14ec29a831b062e01a44388055000a226c05a833b089a106c4fc8a5b14ea10245334889955a2a8c3248aae8ed717643b5486d94561b2c52086c30d8214ec29a8a3510a3106c20489f8906f17648c2480f8d821b0c29f831b063a01a42abc8710a7e1b0c36085350aae28442a4838b164627c23ffc7e70b691ece267925c8f231f9c383c7cd0e0d1dde0e783d100b91dae36286c10c791d8e438879113111cae2e791ee8aaf015c36186c10a7e14ec18d831702ee0da44c4855713dd) (q (ReplayFast.packedGroup 6 0x2e54438896295970c5c4b2831b135a49bc0e492b9159646c45844acb871a0c5c4b2831b24de072453e8b3b16f20cbc3c1918d230e0fac32186c70d86166c0c68acb16292c2618b831b24de07245e1431b8d8e1b0418d8309036e06d41d785a6955b10244ef49eb8a5a14ec22a86c50d861b045b28345173e19244f589e313be27b42f6861f03d1072618883090391258e20489da839307244b1829a94fb1b1c361831b06224aac95a85450d861b045ad867b06da46c45a84a6d8c92188247dc5dd11f5259695a8549062e20dc29f853b06360c240dd83a906d60ce2473d245064920de36386c1074e169a321c64311ce493a321cbc916a60c5c0d086c70d861b045dd85a7075e0e341d38aad135a2dcc00c8ba7068a0cbc3c18787230e1d24321859b0b2a06342a2818b050219f2321cb5307d70ddc1924317a43a491c18b854d17750c5e3218a6d243a1b143608b0907d62d445de8965106e18f45ca841d08120fb43d1918d230e0c5c09c49a3883a26ea18bcb09243a29b41f58b510d8e1b0c18d831706220c240c681930b360ddc1948a7d081220dc53343eba43a2d4458492470a922e243218a6d243a2e944b286490bca1b1436186c10a7614d45e1867b095a12345ca841b0812268c1f592b782f61ce409c4b09a43a2c22923c6430a8d48fe00b86d687d71eac3bf840907d648fc19343eb88120faa5c7c41b0101259690e8155256e259259bd2510ee12c9691f8560940f2e3c2048ba693df1d0c3bf832493d300445034861802227ba321d21d0a8a1b0c36385970c86218459b89e9177617445e149e9831a27a45844861a43a21824b2d2471749190e90e8a6d043a054c32188618bbe2f0a321cb25043a1b14360896510c2114c32152c7a4021a92962c6d5028d4b0e0fd917724b14b061bb859aa57f1f8c41152bd850219fa95dd26d015d498693082fea5732de45ad834517592e2690e8b88812b1b1c361853f0a6a0c6c188809494db487436386c306360c444d681990b360ddc5d28b0914da4ade0ae8155029e2c92536cb5116e22e945848a6d03260d144d352b58d8e1b0c4738596a5670d1400a918ea5630d14957c325255b01c419752ab8332166a923c549248d4aa615a84d5102e1a32953c5a50d694a961398664a547138c950c2bb01f14a7e26b84ba837306e40dd81d302a14a76174811ea537177425883fa92cf1b34197455d8c921572441c33f0af5212e42588830006259a94cc051252f012c94ac1d500d54a4e323862493ef06844fb4ac588560cca4b0c96103d12b0e5628ac3063d4a46347928fa4a2484a946c42f07d94a2e10e8150a51308a40a35287845e051a942c41d25070ffc1fc5281883a49fe258919aa4fb08ac0f651f1823a01422f8c6850be12ba6341867d09b647c2533ca6714ca0c7a573cae915ce0c7a8efc1af23bd49ee3248560a4f310242fa5277845207a22f8c6490be149d60aa814487bb0f7490a527388aa027a938c1dd0b91499e3fc8740a4cb027423e8454a4bf37dc1a38bf2a4b308740a35257868e308292ac42b0661494e1eb8338a407480c352524d81ce00b2920c3ed247f0cfc20e833aa47310741995237843a07ea91ac44d244e0cec1ea833b23360d7c25352338eaa1b4a910d17f0271483e17181baa41b1a0433e82e706cd4826341867b057a1a7a8f9c4c3065147c6160869ea3db09cc33151e7873e0d7419c49a7934e0c928c8c2892321108e1a184230661478620e8330a3af17741fd51d182be051a8dfc41507f5129e24d84a70a8546d6340869f06021ad28cfd18d161d466e2ee83fca31f469419251898f160cca8c2c16b047a05425d4c75503d92e8e0d48b4982d2053a599c5d123dd2c8e1158aa6961f056c09c4b038e16024a579c73105fd25fe4bf87fa95bb068c0a44221845a08843b94ad18f3e1f12565c20702792b0623d8662957712341f84aaf85020372553c20703d107e6100828103f12a8e1a28330953f189431086b905a62a4e4dc86a495170d341984a75845607a2535c21d14b705540a84a4b86ae306a522c6490be529061988a39a3560fb251ac0910e1a1b4a517c6d70eae07a2515c10f009104460a9814f022228861378258943b0a4450e46198f8a18641ac4a1d852e0c7a50cc6690a8d284635685a6940f01540154a05840207aa501c2010c2928061a3833093ff08644d549fd885610bc73949fb87ae078490a49f982ce04e24fbc21d02a527d620e838d067927ce0d8814e93e30e3419c49ef80aa1b4437a802a93d3081c4f2c1e913ab463c09e49d38bbe09240ff49d1849248c24e0c1550342053a4ddc40907d926e63e58824935f08ac48744038eea100c29249ab8bbe0a640fe497f8f560fb2466d1b3103b45ec198481187da468c194480b8d421882404c5b310071f8c3e247f78c4e0fc4350848d0d051fb609392088fd7049c8f046cb879e1b2a18ec12906391f9635d92548f67049c8e8419d88de1eca02bc19d00ad1f6e09391d68dbb11bc36e41c38d7e070a373c6bd0dcd0c86265832086ff1aec1bf47d38d7a25fa3e6c6c511991f06137920c8f271b148f946598d7a196232bc6bd0cad03be09380ee8d4b1ae435246a38d721a8a32ac6bd0ca91a2635d868880c304ac030405d82560172057c129015d02ae09480aa815304a405440ad825202b2347c6bb0d1d) (ReplayFast.packedGroup 6 0xc3c18c8307026229544698a1714a6056c42189171102238498e8143043a021404e8a4ca63b04bc09887430e7a1dfc8c6931b864e04ec1ff820101012386099812d11c1224e098812d10fa04bc06f8893017a293a98cc133026225c4443800310b123860d0803500922922469c315063205b245fc315026604bc18c8131106221dc00188bf11a623840a5816c91c304c40978877025a229c04e88e1010a2932469c12f025a229c09988310092234c01a8a48a62f0d5c1a28a2ca62b177c147867ca62709d41368150a6230d5c324832725f21582987c309051a0962986c1ad05354c2e0fd82b703fd49a61a2832e88bf09ac23a80ad24d2017a22dc45f0a52116a984c03505aa0432983c26f03a6052c0ba530584d61952981c51102412f362f08bcd03fe046416f811f08924c0a5e6c5e105ca2f3408f93038a0a0ff2980c15302a207ec0ff82dd03a609d410b8308a5ff11fc23b833aa5fb111419e443f8c8a18fc21f8666a5f70fb48d1d1a3064d4be63bf87d6a4a70ea41b845cd8b9a494c90a52f7875e0dc297ac47b0cc14bce1278152a5e310b41f652ef8a020efa976c27102a14bae23c8458a5d30dac19d52e785da144408f52e589b61a72971c3d900d547ee1ed91fb07154b8607c8080a5bf09cc0a852dd868a0c9296dc409175d4b6633f92d78d06174434f52d58a1a4b4e17386b0a5a3169c967c5af03ae4852966c339067a0c7e27f831ea597142c94e52c9966e1a3a95fc35706494af623b845ca573015400652b5890a199a955c1b102a549be937800ca54f416c1a3904a8713114c0504387871214cc1c352918c7e191423d8666a4df1bbc3c0525b868e0c92927c27d0ad605da923c50d254d491613d809ca46b192490ecb750ac148661a28326a38312b48cd51b18ff21f5218fc479063d467e13992a50cce18b48f24bcd85ca026c28581209793143c28885ae9787076415c8308977b0cd41dd4bbb94aa2934438c12d026221c25d7cbaf06512ee63d683ec976300640004bafa3460fba5d6c42d235d2e9e14e80dc974b056c0a28b9fa33e1cf25cac5e107f12e4e2cb859905822e26272869a970b0f5c2d181d70b952de61a2855f065e2dd63c587d696e7024c199870f0f192dc623b8b6d8a0e0c425b4c6a90c792d9633b81fe93f716a42d789fb029d2d6e8bd86eb22ee0cc40078147083a029c10e80a096a712b41b94b518bbe07f230ed17722f60cc430e81469677177c0fd4b35844e4b12598c27323da199c31691e2962b18cc8f64b0988f61992565c47707e61162290c5190a3e148416792909567113c2ec83f88f2709f43c9425f8592097c9094aad89aa2876928868c93eb1424173863b0d61231e4638021004a2122463c8c7004620c218bc15f0ac20c5c0a349bd88f2121c050498fa42a253e34e88fb96661a7a444c98f015520de24486668d8b17ec2a346c3895a475a360c5b90ca60bac2d346538b7216aa326c4d909be0fea321c5b90b31150e8db870b008627d4049453b82d608fc0a8405780ae48d2253c057094d14b602b8a1c863f015c326431b80ae4862188c0570a850c2602b831e839310ac196405780ae2ebc32991b1071a14b432188fb0a760c6c0e4883708aa1b1418485d100ae1b0c3608b6d166a26f45d88333235e1e2424692bd06211b16329864311f62222188c6c50d861d548ce81eb07da17ac4a743098636190c32986c30d820c44184867b0cfa12cc14d431b8ca60c6c37c4a7d871a0dd2503c377071a0dc24f6c97312bd27ae05e88f893cf004436b49e38f561fba4dbc9b7064d206e27e82d91035278616c86a49023102440849df91fe254c05d89c4923f12c406f491b913e247c061891a93bb1b8c07749db82be05124dac22703d126ce8bf8b0e935b1dfc1934973939e02ec4854965a36e0102438c24901390c6e18d86428ec3102419346c78eaa07a218dc057063620dc5d7431b80ae2db402b86c70d8221c43b0854500ae0c6c4b989bd0a8a259402b86c70d861b045d785a7071a0ccc3c4919d24b525ce36286c10a7614b44b94979803201024b2c7611113015c5c9472f821a1cbc8e780668dfb1bf439c48718b522eba428c4af06e5208649e892d011221ea3b0c8fb0ca51c1620b83f88d47186c353465380ae2ee2321c0571709187e0ae81448a7f0e343ff4535a382051218bc6db0fb10736217890e812b087410081fa80af02545658a7d0a7614fc4b289ad06c2190c2f285350a5a1c1402b8bad11f6106c22a8889140e276a02bc64312ca26b453e8acb0e0a2ab4438838d0a7614fc1b0831703421b1c36286c100ae23ec5e68bc30c920ebc4f389ed1566006419787830f0e1f1c8ea8561008601040e682d909fa0f443528235a57e16ca02bc70515960c5c4b2831b027e14ec29f89ad06c2190c2f286c70d8a1b0429a852d0836115402b89db13c2277c4ee885109ea1924329855501061a8c4bc882102961d844d982d30469015e2968acb0a76259422a85350c86179420d89ad14fa1c145568871071a0c5c18d853f06c21b142048b9f00ae19244f188510c3e26d4124832f16621e243aa89ea955b14ec29f83610bca1b1429a8b7916d22dd447d864908362ab45b2470592ca26b4382496394720cca438c53b0a7e0d848d88871174a0d145b84871a362179429d85350a5a2f0c47d841b08aa)))) (q (q (ReplayFast.packedGroup 6 0x242c153926b24da0bfc96b86e30eea1edc40c80bf061e14dc99a869f0bca18344ab84cf081d0c8e09182330176242c153926b24da21fc19180ae881f03c48c7840ea66b08cc05d812d26660dfc4af531d8a820c642b99214a5af0014057490b825a1afc35e895b26622572191c12d046602ec18785410a6e0c6419186bf0d76256c4c7895e864708cc09680bb10fe04cc42080bf00021e04002894d04020a9c29e81230a8214dc17f86e301e224244ab832316ae0dac2b685471666177420d4909825e04c498e4233825e0c3c29b81310466242c34f890924c318042ff80809767000c0e5926092130c3c0978233121604b445882cd10fe150418c89091766485448392d7054a067c46552d7825e04cc41a83d1039e09ac35e81230eea1fa42d95271a5ae1a725d9c537061e1a7434f85d10d061e8629783070e564c62119c12d025e22c41668133106a21fc2a08685055208cc4848bb70cfe2ecc2a887a1038e07040e788cb11b2241c2d092708f431a1433f847504d61aec0978133106a04b4458852f02460c1c3ba88070f421fa432b861b0d6a4cd48e689070b3e240427d803707292ece1358bb70d7604bc09988350246150418c9215120e073c1e88775239a206434286890c922ecc9a1c5d70d014d0608080aa84671a14119933f8cfe2eda3ddc607120508ce342853d0a5e0c5418382330d62198c2e8868084670aa435d812d025e22c41668133106a21fc0918541063204c430d86310c5e2394051808504c22b4c35485c9120e073c144876924c608ca21ac7c30f7610d299ec133025a20ec0e78940a67704b40978943017a23da4f5c12d025e27aa99cc133025a20ec1e883c51282167c49c4875825a04bc0988875017a21ea99bc9090176257299ac133025e20d44d283c5120e167c4805333817613544af487f825a04bc098887f017621e2998c541063215c490a532f80be1b8436c4af3810a0984579810c93d727ac4a2532d8c06199a995c24b0bb607ec2ed824b0d5218fc13c8151265618142a3532b8496176c354863f23a611ec333856b0a8d4ca62ed81fea64f09b412d5325a5fe0c42991c28d03f94c861b583e107b6166a98fc19302714ba656792e8a6371c7c067471d824e04ac00a8026819b049c095812502fe05ec066871d00794c6659986b08137026c285811ca4df09e43038666a373076c0354bbb802e00025d4c01b00012dc612992aa959f0cec1ea833c94f3173c8f24a65858a29560e8819894a7175c3414a358a3a0cb24c6c37307a60dd2497c5d10d221a02492c7cf0e6923861eb85ca912b1024522489383fa09b40ff464d87a6177432685dd23362dc41fd485d882210f41fb483190ba20c2443d1b90f492176246885d1126221c00a838d235e1074216812d0262027c5264887912a224c1b69253110d22fe35485a6912b005452f4893826604b4025888691230054526488b885e4662444c41d013d221e00a9322910b10ac2168ace8437086c0404881825a04c4129809c90fb150429b85470a920e2a43bc133025a012a431c133025a0ea4025485d9062006c00a8315061e0c641838a67095e293a42bcae1068e288a424c9d503d51c8e09681310e45184632d8610906300545314829815649b493542ef85de0bc444480668fd70ad434741658baa07ea018c133025a1fac41e8a55264a24bc0188165122e052c4928049149200cc52c8315061e0c641838a53025e04c442447eb905200c452c812d0262285c45f8a55264a1fac09f883102ca215c5268bbb013e295c20e932710b348cc0f64857860e0c6418a830f14a604bc0988087264e212636b80010e721e0498d4831942e22fc99280310266216442e883110ae01fc43184cf08de21240f78a56909304cc42b8859060e0c6418a830f14a6078c0f3821b0ea61d44375918d001a04f40aa826902ce0ac453480670a961c9c2be926d0cb602ac04182589063285c52c812f0262080404083ff106249bc1934831860e0c6418a830f14a604cc09a8199109120a60188a59026604bc09887830f12461c3aa882902aa05944188a17264a1fac98c885d064e0ffc040820103de079c52b4829a2f6296418a830f06320c1c98f8a5282cb000c50b403194b204cc0968131105221f452a9325110e05941298a4d0062107419d8a5f085a29942ec83f907fe14741978133025a0e3401b804b149100c651a809100621c34524878926410596098812f10ee04b443e87eb264a221c0b28a571126123418a830704b2027c20e919914ca113452f833117521e223f5c12d025e0a0405d80dd149d059652a93250262221c0998829025a21f44708885112604fc29e852f060e21c45dd824b14f21fac22e8acb0672059492382d911291fae0988891067610cc52f4165826604c44148a55264a221c096887d11c222140a588810396285c18a812f061e0c64183808114a607bc0b2888b01762824096812f061e0c6452787eb01ba0ab415881ef03322632992ca55043a296c9928a16a64f00c49908a48a64b29641838319062a0c3c5298131025a087404e8a4d263e45ec375800f01124c9c09d8739264a1b5a993d31f22f604c4097820101020ffc193878100024c96990932380322922990c133025a012c1c6832d14be0ea4531531f825e04c439a877926354c761ff808094ab296418a8133025a) (ReplayFast.packedGroup 6 0x250424b8945242a1e8434f42d3825a066c09788a5017e21d429e831508de11a4239893b127a24d4317849704664cf427d85570cca199c93786330bfe24a449689eb055e099416987b28aaf08cc99e812d1282103c099883b0aa215d448a800300c21c1c3f385b489f704b4099883b025e22942a0853700420e2c49b42338a820c64119440f825a04cc41d854106320f441e78941126a08ce2b79214818302fc096812f0336229426481230f961dc42928817239e1ec438d80bf025a04bc0cd88a50182132443a830f0a6e08cc2f2869f06fe27aa119c12d026620ec09788a5061e14dc3f589450d3e17fc300893b1252099415692d7081d066e099812f017e02f441784fb11ea0f440e7812d0336125c35c823309e221d429e831502460c3c29b86a5104620943f185b50aa21b7434e89eb098e1f2c23a933b0aae199a36ec30f0a6e4b622abc5e5103e49444128123025e131c34787cb055e11bc46d860711dd13ee0cd854106324854414933e833704cc09780bf017a20bc09685410632066c47a85c909f2167c468804f006a2a920cdc233025e02fc05e88750a7a14bc18a812d060e04c427d819b0aae4cec318862f11be028c0428ad30d52249a2abc133025e02f441788d1006a0f440e786bf018e13c443a812308ea1b743e5876f0e9e1f9c39681a50b6a4c242aa80852589066e05f80bd0a5e0c1c0cd44fb846602fc05e852f060e13ec0cdc6b50c36155c99d86dd017e21d423a826b026604bc05e882f07a2073c35f823309e2048c187853706321dcc3e588050caa179434f819b0565155e09780bd10ea04b409886310c5e237c0518085158d13ee099812f017a20bc1e886bf09e221d409185a511da00dc36e84fb267618c431788df11e20214234855689f711d427d46dd825e0c3c29b84c7098623e4477860d8bf21a7a27dc133025e20bc1e881cf0d7e14f409185410f961dbc3f3879d0b6a0e5c2a8855306560da44744233826604bc05f80bd105e031c43a812d05e60b6408180ff05aa0b4424b88d111be13e431888f526760f4422f80030dae22f43a1860d0296050c3db8b270d524cd205fc12d025e02fc49f8777139608cc16c82d5092e13e44ce4233825e02fc479812d127e150418c87771396172490a882912e60ad426a8131111a08cc4e6847504d61b74099885f024613ec24b84fd0d4a209441387cb0eea0f140e089c70b46267227dc54106321724099885f025a24fc09184f90b3e26744e381c109f60f143b9490b89fa2782414c30f0a6e253a3bbc131017e223411989cd08ea09ac36e812f11e604cc42f812d127e048c18785370632073c1e8881b12e61a7c3bb81070562066c4ca477782622234099885f025a24fc09782d9020603fc16a82d1092e117c4ce89b10f42000c9838974820f041c1e881cf0ee60bfc0758707167e1ddc07e80aa820f073c083481b839e11d413582b51036041e0838101105123ee59f80aa90370ad426a83d1039e11d4135877301fe0c72119c6dd017e04c4446812f11e604cc42f812d127e14f418a8123061e14dc5d9823304d209841328975136226a499886311396125c1e884fd11f61a7c331879312e6186c4e184d508e6206a47dc131111a04bc479812d127e048c2f286070c0227244b984cf08de4b2236ec0bf025a24fc097830f0a8214dc18c86bf0d7628544e5897311f64852119c0bf26322ecc1198131111a04bc479813310be04b449f8123061e14dc17f9213167e4944505897500061b744e4890b0d3e25cc997c4d506fd282e05f9319176608cc099885f2662282c1e889caa63304b449f812f05b20b4424b863113612ece09780bf11e604b449f830f0a6e0ab415a89a9268e25ca505c131111a04bc479813310be04b449f853d02460bfc9098b3f24a225744e1879312162724267846f26821dca4aecb3f08e64b5a485c5e50bfe25cc26a868e846704cc42f81cb039e25d499889ca817f04cc0968123025e21fc11980bb054e210405f85150a3e1464237846908e611d44ab8959129a2574485862f092e0c8c4aa87750396073c48c931d12b5255629e812d04d2099448c892b0c0e1e4a191c53d062a04b441388190d4e186c33185e50bfe0c8a317c53d0a5e0c54183862f124f199498c8662921704b409782c9059e24cc3afc631092d02fe0968233017604cc42082a710fe04bc05f89190006072c134890b092e1d7c4ad83d1100204b4097830f0632007c0cf891a8ebf04cc09688410246150418c85c90b3e13e44aa804f124e0f143af82cb14164cba485c87f04d204cc09680bb10820a9c09186b9059e2eca05fc12d046602ec099884110fe048c097830f0a6e242c05f82f104c209ac132893312ba24ac998895b07a218c424b93450c3618cc4ac84f50d4e20943e59333268f180434f5345825a02ec0998841054e14f418a85b70cca47b4999895f0aa2179434788150fc62692318c53d0a5e0c5418386310cca4c648f640bf850e02fa99ac52f062a0c1c35882570bbe1a023dbc319060e06da306c14b062a0c3c29b83190d3e1e840b744f98a820c642d085c8817f08cc05d890b026604b44208123025e0c3c2a08537063202fc0e081cf124e256c2e4931d0b4616844a68955092e4b641e784f90d3a1a9499989b886471a3c4af40bf846602ec0968323125621fc09988410246)) (q (ReplayFast.packedGroup 6 0xf44098888d0a7a0184400870708de11d43f389c90c1216d42a8926e826f26a4099885f0262223418a8319000600144ba89c30dae1ce40bb813723d617ec58548a18d1e0f2c59b4867839e0f448e54829825e04cc41a88f301c202fc0e381cf1196162440448278a5e0c1c36f86b090070f4440189a490470f2c01087950ee11a1e0708825017e24bc2f2812d025e04c43d0849724c204b409788a505b213c44f584c710461a1a412c0bf125e1794070812d025e030c06487a1092e13bc167881f116e0aa43448823a58e203240fc131025e4982404c12d025e241c05d895a8fd7038429e83150cca21fc09985710ade1fac52380030012219a3f5c12d025e230405d89188f671b7c3d947b7800609a403080e90ee91ece29e83150cca04cc42f8131111a15c44ba8003148d1e86297830714f21ac2304c0e10c12273236ec0e1025a04bc4f6460d859e1a9a304c12d025e4cda2e4c0e1025a04bc4d8892d017a237a2a9c12d0262027a070c12d025e038457283730b9204b409780e1017e154c4978af106ee2b7c30683290efa467430486dd0e9f02fc34086c50d051b7618a812d061e0c6418381310bbe17742eb815315ce096444483ec8c1302fc2a9812d025e038456f8377125e2bc430683290efa1f4430483748d8b163450c4609825a04bc0708553017e24bc5788adf0c1a14f429b830702621824342858d0bea080450c86830bba2e3a304c6810cfe175c92345c98b9204b409780e1017e154c4978af10c122bac56f860d06e60ddc194877922f62bbc1ba838d074e49a4570469d95de0e9c57046098c121722306c315061e0c6418383ff0812475c5734609825a04bc07080bf0aa62b7c2a4892f06e60ddc57785b906ea2b5429e831506320c1c1d78a83036a16a40d186a90cc615e42bb8155067e27bc0a245578a92155a2e4c12d025e038457245578b72478c29086690b29154e096812f01c22bd2290c5b90b5113e62ec844b07f90b2e1d783748467073c2d9419b839e0f4440440bf825a04bc07080bf15d903064ee82fe817f14f418a8133025a048c097830f0a6e04c405f80c10192030c439882b033622cc35f81cf07a208cc16584970dba0b3c34e86a5116e207c4119201098e0aa492887e30ede1a3c2da84750bca154433388b4859708cc09780bf01820324099812d018620ac0cd88b307a21afc091830f0a6e0b4c16589a50fce14843e542cb817e030406480c3059604bc096819b116613e43548bb689f31544097812d0a7a0c5433288b50aa613e44534521898e130c45b860d115913ee95d87c289f314f42a0836a85970c3c29b82cb0d3e4cfc29b830f0d3e14bc183840f8d6a4d0c35942d3825e04b4098887308d211d4457862f11690b2e119812f017e03040648133025a030c415819b11660f440e786bf026221cc09185e5059622dc26382a90d1e205c3e5846f08d211d445688af116a181c31788a3092e099429042cb861e14dc34e85d10596182c2a342cb825e04c42fc8080846702fc06080c9025e04b406181310a5e0c3c29b830709d613bc457849704661ad435986350a8e1a0434f86090c160202119c12f017e030406180c9025a0c3c29b823305520a8c45b88a30d3e182c3624233818202fc06480c3025a04bc277849709da22ac2d288a1059604c443984eb115e18bc45a826b026620ac0cd88b307a2073c29e81230a8247342a88553114e0cd41b4419b817e030406180c9025a04bc2a083190b92066c27784ed092e167c455419b817e030406480c305a6066c096812f0a820c642e49215105222dc15484c70d7604cc415813110e614f418a81230f96149440b871b0d1e179411988a7000a103c45a8663148e1aa433f440f825a04c4097887304d602ba119c2d3025a04bc099882b026221cc119931d116a22741358003015d0b4e0968131025e21cc2398475114e08cc45a419b818204b405f80c9018604bc2a083190b92485441488b705521aec099882b026221cc0918517078a0f3c45588a705a6168c1198497114222d416781c104d6480a060c0bf026604b4091812f061e150429b831910ea066c452883b0aae030499d826b081e145c1e883c5128224e42e482d30b46263c24b892313d60b5c0e082b52405103e096819b017e21d409788a501824cec23a85570992048c207849709de1f2c187853724e24aa44f5440f8aae02fc43a80c1267611d4096812f033622942648123081e1494384813310761e8449c874f09f2248c0e0803909f601723a7c12d0336155c05f887501824cec23a812f114a1324091840f0f961f9c3a747a18aae02fc43a80c1267611d4096812f033622942648123081e1f2c3f382d30e9f250499e85b28e5b1c6c057440f817e030499d812d025e066c45284c910ea13ac24884ed127a24e41698941081e1cb43bb8bb70d521d3a3bbc12d066a0e9c49a855316fd1d3e29e852f061e14dc22a85dd0d0218341fd472d88ea04b4297830f0a6e0c1c35a86b30c3618d434085470d3e17943049305249624ea1dcc52f0a820ee42258b7a881f066c09680bf09da24e41698551033604b44a080bf025e22942648133107620a44d289eb0fbe49441bf42d38a820c642cf85c88183155c096819b017e04bc20782d3018213ac277893d0c5e125a2abc12d033604bc18785410a6e0c6435f86b90d76) (q (ReplayFast.packedGroup 6 0x2e4097812d116204cc41a8037120200d446c80e1020e125c07588f30b46242c11a8808820f04bc09680e10dba03c426889df017222c409988350a5e0c1c0838901026e00d446c85a5248e1acc2eb874e826f02e4097810712021b7407884cd120604b407084d113be144c47982a90d7603ac45882cd026221e4099883502462bcc47286310c1209ac36c82ff0dc21cc402f810d000a021c47e8905066a2682083c12f01721b7407884cd120604b407084d113be144c47982a90d7603ac45882cd026221e40998835024600dc57988e50c62182413586d90dc21e7c02f800511fa2684195839281e31b7409780b911e60aa435d80eb025a22c4166813110f2038429e831502461a344068817103248043ba826104d60994472860911ba18c424b84fd0d4e1f2c30d846f0f76198a075c12f017223cc09688b1059a04c443c8133106a038405f853d0246148c28d83cb07a2277c404858b0b0e1b74159868d10321dd4134826104d6230447286090ae2467a05cc0e1017203c4083828701d5041e099812d01c202e405d8841017e1afc35d880912be161c4a98021141103c6099812d01c202e405d8841039e202405f812f038e246c2c589530b124ccc36e82a706fe205c37180f081d704b407080b901760a9c43f8123025e03ac28a851908d211bc23a847312b2255c304894d0c5e255424b8775064503ae09680e1017202ec43f812f01d609841358265126618244958631092e040c36e93330cfe0dfc40b880d2402041c27a89590c661fac9a28808820f04cc09680e1017202ec42081230f960f4435388090c361faa081c53d061e14dc2db860114a61a6a075c133025a038405c80bb10820a9c43f80bf0a7a048c09785410db21dd490982ff0fc620648e7895d129a03ac08187732666134c4ef858710120dac2a888668207038405c82a70a2616cc4048103026604b407080b90176210405f812f0b1211c448d41038d1a1b72075c133025a038405c80bb10820a9c05f812f07960f444ef88090b0e2ab436e40b981c202fc18a8133025a048c0978307026224fc446885f01720ab417782fb0c121af423a81030a9a24bc413849705b213f408389cb0a3e154407589c7170a267453c8547038200d42ea86d915e61d342e481a5027e095a075c12301c204b449f813310be04c444682fb0c121af423a82ef017204bc05f81030a9a24bc413849705b2041c4e584fd055a0f1401b80eb038e26542c486dd09aa4b22075c6d90ee61b84075805c820704c444682fb0c1211d435e82ef017204cc42f812d127e0384091812f061e14dc09b89cb1036073c1e88107139e0b6408180ff05aa0b4434d849708be26742e48669000600144ba89c323d64c1a09bc12d127e038405f852f025e150418c8307026e0b6416a8497133a16842e586078d661ad42fdc5d723c504de098888d05f6182423a82ef055a02e4099885f017e048c2a083190a3e15442e581370bf6265400f8a70826f04c444682fb0c1211d435e82ad017204cc42f812d127e038405f8123025e071c0e08995133a04dc2c585a10dba271424b84d50d1e0f2c27e8b368a3f1af43f28659139e201c2c48775038e265217dc2ef055a02e4099885f02622234070853d062a048c98c82fb1426199c2a8886713961f344ba8003147d0bee070931905de0ab405c813310be04c4446812d127e02fc091812f0a9a24bc41384970d720bec4e581cf020e1dd428c846f1032272434785ff139d0bee05f854d125e1eca177c2ad017204cc42f8131111a04b449f80e1017e048c09782fb04c209ac13285c90c1226a4318849709fa0bbc30086070dba272426a846f0d1e1c9440b801f00421f2c4ca89df07a2162c4e542ef82622234135860904c2172405f853d16610ab6098888d017e14f42f282ad04c209ac2e48b310c110ab6099885f0f6e26540e380b9026222340708123055a147c28c847508e21824371931905fd0ab618785370bca0ab44e7869b0266217c3db8995003e071c098888d0a7a150436589c305de146c26788011392000c4ba836b083617748f542ef8266217c098888d0f6e265436589c3003e071c2f280b9025a24fc070853d024611c492e87270dc6000c936897501561e4c07f86090d7a0bfa156c13310be1edc4ca801f038e04c4446812d127e038426a82ad0c1211d413587db01fe0bba156c5e50266217c3db8995038e0ab44e586bb017204c444680e10a7a0c54091866726321f342b78975138609a44ae82fe8f6f179405c813310be04c4446812d127e038405f853d062a04dc36e86bb09aa17ec17c81cb039e25d44e587cd0b1618244e284750796008403387ed0e4e040493680aa8bf704dc36e84d50266217c05f82ad1396162c4e283cb004203a4099885f017e04dc36e82ad1396162c4e280b90e5203c2156c4d50d7602e4099885f02622234096893f01c214f418a8123025e206c1e886090cce4c642a889a50fce1fa43f187070eea1edc13089750b921e4c31889c3092e11cc27e87c4826f02e4099885f017e16242c989cb138a008426981370e52019a09bc13310be0f44074c79706f902e6070812d127e02e4099885f0262223405f8315061e14dc18c82f505ee0ac407482ad056a26544d489cf0b12272c2fd8003000a04dc4ba89c30bca266c34d81770bbe47aa2fdc13310be) (ReplayFast.packedGroup 6 0x1ad431a91e28153154409684ed127204bc45284c910ea09ac23a852f061e14dc18387df0fc24944905837f0cae27ac30d869b0d8a491c2ab86b480c3021c070853d062a04cc0968123025e04c405480bd0992030c41d887b1286018407587930cce1f3449a85510172250423986bf134a1f9c4ae87cb04c213bc3af85c881d7021c07080a9017a04b40618943099202fc09785e50a9a24bc413881f092e27ac27782b50d1e203490080eb05e61a92075c5e50152038404380c3017a04b44a1881f13d60ad426480bf0d1e20543f1880d240204bc2a6892f104e125c2778061026620ec29e831501d60bc4353861b0cca15442b880b90b6a2502075c5e50152038404380c3017a04b44a1881f13d60ad426480bf0d1e205c030854d025a04c443d8133107614f418a895d126a15d40814061810e038405480bd025a030c098887b026620ec05f8915000601844978a4680c3038404380a9018604c409680bd10f604cc41d80030396250c29e83150cc6199c05c80eb00c2008449b887d0c5a18ac2eb882101462b4a075c12d026620ec18a853d0cce02e42a8813110f6000c0e582690e061c1c93687e70b6a25042b7810d126902e61e883cf128215bc49a40a9810e038405f853d062a04cc09781050d0e03ac33380b9020e21d441780a9026e0f441e788f50ade23a209bc133025e20bc45e8003039604dc02f40a9826604bc41788bd000609a409688a5062a14f43338551005e03f401b88ed037623d44d287e7167e02a20ddc52f0a8215bc2dc83bf143e0696229833a826f04cc097882f117a000c0e58269062a14f433385510e061c1c93687e70b6a23d42b788e9021b11cc0574107862a14f404386870cce1544075861b01c202fc099812d025e04c4064882b10e6041c44e8003021a22cc2dc8a3c821b04b4098812f01c2021c0648873026620ac00189a50fba1f9c900810d05a6183424b410d967e09a405740b981c2021c08283150a7a1a1c333855101721e4c0868133025a048c0978875105e229447a88e9018e13c435f83d1134a11cc00287e70ece1f2c1ad84c50986469a086c3150a7a021c34386670aa20384099812d024604bc09880cb019220ac43988b3114e1afc1e889a508e600143f387e30ece0d6c0008781020e1f1426291f2820f021c070812d025e13bc27584970c5e22ba082c12d025e4cec06488b481d7021c29e83150d0e198a05cc0870a7a0c5409780b911ee1a1c3e640b9810e038429e8315025a04bc06488b5104a1f32043c0e1017e14f418a8133025e02e44798835010e071c0e581cf11962304404858501d618243e6857102071b7c33240eb817e02e404380e1025e23cc0998835039e202407588290dba071c465858b11fe13441e58585039623040e088d905f20bf409688b1026221e4091830708ea040c0568083010a040447287cb0f82205c3e9813711b9040e05c808710521b740978133106a071c46580bf01c223cc0e788090b1623fc26882f7143a1c4a078c0fd020a226405640eb825e04cc41a81cb118204c443c83150632001447e857302ed021e096812f017222c40988879026620d447980e101e2021c01780fd006a00dc46c8901021a03ac17a82a311ba040c3048475015604bc05c8087005e04b44588133106a00d446c80371202043447980e1092e041416692c70e2103ae096812f01c202e40788087005e22c40998835006a236401b8901021a125c35c810501fa23cc166813110f214f418a812301d6069430481070ed249ac900926d0d4e02b430d846f0cc617fc48141a588ea09ac3b6410d86320c1c2d281ba81d704bc05c812d116204cc41a808701c2041407888f3059a04c443c831502460c640018005118223f407586090d7a09ac3b49201034a1a941538496810f04bc05c88f301c20a0c098812f017221e40788133106a021c00188c1000a23f4075860904d61af4479812d11620b3418a812306320bfc3b487312402069408682a78cd247ac0bb410d825e02e4479812d11620b34098887901c20c540918307092e294c34184fd0bbe0434579808304b223920d2c12f017223cc09688b1059a038405f830f0a6e1a6c2a68827092e13f435240eb826204bc29e92610f25021e07880eb025e02e4479812d11620b340998835017e14f418a812300be1c1c04381a50c12198c08385b7125e237450a82a305fd06960978133017220d4075805f0e0e03c4479812d11620b340988879017e0c5409183070d7a09ac22f82ff0106021415282a311ca232c46e82590b1e04de0f88546810f04bc09980b9106a03ac02f86ff24021c1c479812d11620b34098887901c2186c09b860908be0214043810111ca2414353863b092d04de078812f017223cc09688b1059a02fc0918107026e0bfc15282a3119623742c781030c52151a09bc12f017223cc07080bf025a1afc35c8a151012125c33485810a8d041e098812f017221e4130826511ca2374318810281e303ac09780b911e6038409688b1018a0b3409988350dba03c428984d1020e125c33f8137054e017c37f81a524021a8a153c131025e21e40998835000a08d68c78b56834b04bc05c88f30dba0aa435d812d11620b3409888790a7a0c5409187010e0e494417f868904d617943318608826f04b409780b9116204cc41a8319060e00bc01a88d90376))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac35e80bf015a1fa4075891b054a071c02d851b098e131445b88a90b0e16cc459405b903204b4091812f0a4a1a3402d88b681d704bc099812d1056048c075852507960f44454858b116503ae096812f01d502b603080e1010e0014061812d026204bc064887304d604cc41586bd017e048c05c891b015a03ae26384c5116e164c45440ad81c204bc0968087000a032409180610d7a030c099882b026221cc13580b9123611d405f80ad116e16240cd88b281730a940e38774815b01840708087000a030c0968131025e0324439826b08ea04cc41586bd017e048c154868d0eea205c0e781c70f9622cc48d83cb0b1622a204bc06101c2021c00280c3025a04c409780c910e609ac23a813310561af405f812309de0b3c04b88b7098e0aa4346881710321f2c3ba83cb07a2071c45488b30b16246a04bc005059e021c277806101c2030c0968131025e0324439826b026620ac35e80bf0246025c26288a90b0e164c459891b039e0a949014097817e038404380050186032402d82cf09de01840968131025e21cc23a86bd02462a4a02dc12f026604b441583cb07a222a42c388b2800b018435e808701c202fc099812d024604bc43a847504d6025c2a6892f000a02f4264883b104e125c27780eb010e04b409780e1017e025c2a6892f000a02f4413849709de04cc41d84c900c221d423a86bd0246208c04380e1000a02f4096812f017e025c2a6892f104e125c277813310761324030887504d611d435e893700b604dc09681331076048c4a083d109f5017e3d8871280b704b449a8133107611d435e853d0a82000c48a810706d5001605f8097125e03840438875026604b4097882f114a031c02f800500b6131411a405b810e0384096812f114a04cc417887500be031c36b8005000602fc04b854d125e209c24b82d909e21794030826b08ea1af4091805b015a201440387cb0eea0f2c1e888eb11ea162c2c382b2815b1f5c13584750d7a048c32c819b0abd016e0978133105e0384043887500be00144748003117a04b445280bf012e15344978827092e0b64278806108ea1af409181cf038e070402d88f5118a23443b787cb0ae61624931881713d61f4c078405f825a04bc07080bf012e15344978827092e021c45284f1026620bc2f2806110ea09ac23a86bd024602b405c88f500be0bdc0e388c50b16162447588a113d5017e097812310ea04cc417812d114a13c405c88f505b2041402f40b9839e0f4402f40ad81c202fc04b892f010e123c1e68ba081530ca45d48780812f04cc097808701c202a405e882f018e21d418785370206131c262848f13d61a6c04b8003021a22f204bc0e1010e02a405e812f026620bc05c88f507a2073c030887504d611d404b80fd015a1c5c3f185b2821b04bc099882f000a0434474918f23d617745a24097826604bc41783d1039e025a086c133025e20bc29e8541000a0dac4744103826604bc04380e1015202f441780b911ea13c4030887508ea1af408140f1810e0384063806110ea09ac18a831902ea4c1c36b813f0b921d5c04281eb046102e6097808701c202a405e84f100c221d423a86bd017e048c08680f1117a02e4292871b026604bc417887504d611d418a8319015e00140bb857311d102e604380e1015202f409780f1117a04cc417806110ea09ac35e80bf025a0f2c1e283cf11d623b4474858b0ae6231405c81c7092e0b6408240f1817e0384043806110ea09ac23a86bd017a04bc099882f024621d4278810d01e20f2c475858713d6162c15980030396041434680ff102649b4056410d825e131c26289eb0b0e23aa078c0030396017e07885250e12017a082c133025e20bc091851b079623ac2c58587056627ac3ba88190d1902a603080e1010e21d41358475017e04cc096812f1076229426480a9122a000c082810d07960f4449b8941026f162c48d82b1003e4972082c12d01522454099883b00c2021c07080bf0a5e0c1c08283cb07a24ce449b89410d6a1acc2c39342820b21d409681331076000c09788a5099209ac23a86bd02460c3c29b872d10321fa429284ed06fe24e44f5869b0cd204144a091e3017104162aa89a4815304b4099883b01c202fc0978541063202a499e81c70382246c491858b126e0f2c08681050b42172a054c087025a04bc45284c9026620ec03080e110ea09ac23a86bd017e048c054849709de03ac49a8107021a0f2c1e883c5126e250449c858b0b0e2e1448d89eb12460ac434682d7251d04360708087025a04bc24b84ef114a1324030887508ea1af429e852f062a048c1878537060e04c43e5881706fe27ac34d8a530d06177c2ee831d0106096422c8820820f04b4099883b024615442b9810681d700141e784fa8153021c096812f114a1324099883b00c2038443a826b08ea1af405f8123015203ac2a88105020f200c4a041058a5e0c1c2dc860681d704b4099883b0a7a048c2a08319020625042e580b92672168449c876f0a4a248c3ce871b00720e5c96b832b01d5040e091819a815304b4070808710ea018405f852f060e145c24884ed09d624e449e80a90172250408186b50d660ee431a86810d8a0dca081c12d026620ec135853d0a821ddc11987e712ba03ae1b489348173150418c859f0b9502a609684eb127a145c29783070aa202a42da89410b72) (ReplayFast.packedGroup 6 0x23967cf854b1f4903de07b808091bf26e448542cda4a60ea419c82cd067904765e4811c91bb41a42a4906691b709cc33348d985be047208cc545023123460ae9220919710b440847c58bfa147a3cec76f0f3a0e522d2c7970f89079e53581e683771f7c0f641198b4a04640dd8682918b3ebc2a68fb2917322e42a685491f8d22f645e854d0a9240c20bec17d03d51b861a286e091830d143db48bda05a152c81b48b99f9e152c7e148b7916e3eba366c6cd0dc122de2a48fac916b3ad42a48eb691673ccc2a48f30915f22bc2a488b18a9644b2457d1210a9a4492456c40d17322e5c90348a78dee1ce2452cfb30a963eb2451cf370a963cc2450c015003633da40cc0fd1031227645c80b8913300540c9917c911b15342a48d8a910f143c08e487f871a48e243dc6a90d0521e60ae931e8e670574399861e90eb1024978487380260002433c27304a9217e2a68d1890830aa4917483b8a9a355241bc2070512064c42448359a5a1524697482f88124862414c0130dad209e8db803e8fd70d143f548258a0612e2411c1a32451208610388030e721d5c40fc13d02fe462a40dc38d16e520662198092902b12cc1ba465d8a8a197431e4813844e20360ad8809a48604ea401c0190dad1fb61a2878d0f021fae1978a0725b917d64cc85f48fd31f748678549218d1c6e0ae871a8fcb054c137814e8fc3077c3d047df96061d4a3eec54b0a9a430a3edc373068a0faa3e9c1a10f9b1aa42d4471b844e051a292c48d233102be292808f01261c6c057423f847e054a3e5c201027502be13080ae8f8300041cbc78d0f5a0e5a3ddc22901691ede21691ad0dc11ece1a392ae8ac722fc2b181ca8f634ab492d47a9868a30d23d0c14f02a609bc0bb479f9efa057c7af42f982ce0be23cdcf8f0f2715247c84791994e1524657477786ae059c4d340c58f4a466438580c501251db612981508ed310240764767868e1d7e20486fe8e9f0d1c197474d868e3262398c34706fd1cb635492cf117d1c9e2168332877310b41dc4725885a221c9784711871a0dfa384d1a501e11c1e174811c8e070dd41b8848d06ee2eba380c7a925e11bfe19380710dc310b419846dd846e054a36cc5fd0cf91b2e293853108ad1b1e280929e8d8b113419d46bf86ea0dc427f84d9097109e613c86668d6f0d5c0b389b68d4f0adc09b46a58dda1ce2351c3710a0212e2347c24b02991a26978834723451a1e4c2832e8a3f151428f4677849a48c2338d19707d919a61a389b68cb32c8c5da890e8c630d1c8c7462fa3560cb2316c54502a2054c0b4856b23ba18fa315c3a525f916de0a98a21029d0b6e16d85b68c1b151430640b18ce602c2306c43925fe0fe2058c2bd0d350266058809902a2054c0e981768c13059c9884607851207aa300c375131a2db22e4c23d248a05422dbc2dd02a516d6354867a8b6715142d385810cf51696282811a8b4716f40d485aa8b430e7c2dd85aa80d30754034458987a60ce21afc43906be0cea2c3c13b0d8e1cda2c2c545058e0c6c33e45758e761d6428c45178a2e0c9a2b8c2070a31145e3c089b70eb2145a2acd18d230e1f2409d83270a4715642f9451f8d5218fa28dc7390eae146609d851782aa4a2c0f4451594b604ea289c24b03f513ee2a282530d5208c40a8863f088615ac13e866689eb09240fd44f18ad21902277cde108123762276c35f08820cea26ac4d709be0dca266c15d0979131e2408660897f081c4db44bd845e051c933890e892f0e9c19e4473840e49da238cb0f08d305ec0a2445f86be159418885030b4d103e21e841107f10f461d383cf86ea4b341b843c5814e003a1dcc48d235d0e5e199838d15760dd21c9c32700e249521bfd2ad064d0d6e2568b530c9a0dd219ac4d706210c8e0ae832302f6061c910432382ba187c3a1873d063f1b5c8c6818102710c7609d82ffa31a1d448c542fd88960fe217dc20713690be609d85eb0ac10bde436832685eb107411842f380360a24178d23323150bbe0ae8345136d0b6620e821d0c8e190216bc757091a1dfc1b982d586ee0ca2169c34702b626da168c4b900090b3e4f185f2859b0c7c1ba42b58036370a159c34512cd0aa624682a8855b10b45d48bb885530ddc1b942a786ee0cfc8c742a588120fb43d287a322f6461c1948a07066504ae0958822819b006c066425f85b64c3a0e7c2a304bd01760e7805c84670f4411941738bc20ff20b8c173062605c2143c475260908d627f8aca8463175c8e941cb8bae2da202dc2e100b5026e172809a83770bb4981419b84fe20da0bac47b162904de2f081fe821b17840fe410789d21ada082c61d0ac1040e92a842b147103c61ab832681d716e42bc40e189960df202ec3d100ba1e4411940c3897e149c25e40bf8352054a05cc433066102b61298152812f176c12681fa810f136c34d4061857a19c434d405b8cee140c35940058a5e04b4097830701c2021c00280c30192025c24b805b0a26145c27688ab00c222dc154868d102a1f8c207812f026604b4415859f046622ca030c12d025e038404b8497010e001406480c3017e016c28b851300c204c4439826b026620ac35e8123015a19a436285471152163c48d802306fa1e6c14380b8815b0c3c29b87a10d35016e0708005050e04b409780e100c2021c00280c30262032443984750266)) (q (ReplayFast.packedGroup 6 0x6c3ef842d00021c04917878d0812123465e83470376463a063c0a9018e0324054801b0e0210244e28c929083006c065c6d70eae460a064c0a90196152c2a488b1019232c20ddc377065a0e341b740cb815247a439588b1197e03261a3842d00362102063c54b0b9e006c15682890dae0ffc3ab8a05138d031621682270192031406580c703750326113842d0da648bc0648858938b0d1c36648b188120ab2054cb69015227144588b33227922c64e280a911622ccc1668aef1cc5271645889c515df005c07e8bbb0dae1b4c47887570e1a0ffc144892391f211b449181ea938b22c405489c513df2ea44f79138938b02a445882cd138a397a55dc40911fb000447848b196d222c40548b33222522c6054910f05e63e9a452cacb200518d6565901e8c5b0a2447e42d58a923f4a054c5510c6a02a416a862d23d2271445246ab95963d92316c5d70c5a478c4a288b123d118b6316854b05e61592316cba911e20ffc204856515de1a4456590168acb006c55d901a85ab18d40548551132a18d40548f9b0c6a02a404183e705e64394870869105aa0ffc57742d98812081c2f983ed05b207a2054cdf123d2152c2a480a9059a1594316821d0d5623c420491648d571d648c140a99be247a4054854b0aca27147ea40a99be247a42a4854b015115961d388bf0aca0ce2054c0a908122b2c81b40a991e237b45dd8acb01520ddc69642d58cb6152c2eb869115de184410082d5043a18fc32086ab08ee115a16ac1e913ca1d5c0c6877f05aa16726f8d1e90a9237c41798fa09be347a42a883b29bdb0a2416bc20723420b5c8c548eb8f5a1e0447546359bda18d42a491310a92152c88383a71be20cf419c856d0aca054431d85a68c6b37b431a90e9205244ec53c9130a053102481487570512462c7db50298f560fb420e81bd247e38e231ac72b0c6918e656590108c6b18e41d386351be337c42048a029be30f9c05b86bf204e1eb41448df0a04f0e9c1f79023891a0dd26f8c75903da089c5dd8df494072b2c820499fa082280c730463985123ea48888409040e462c3a8918d0f9204ec2f9910702aa191c07546358a8e0ce419e86390c6a267c0a84ded9bda15248b446bf87521afc6c54deda21a006c00088f108121b7c8b84d8b87520cf2308c5cf0c2134b680692531be1336e348859c979308a456e45778b7215da5dcc3450205220e8bd9177065e220c0a24bb586ea19d42d34bb3881229025ccc21d02992e5e0c4927c8fb70d1437087b70f0612348c387da970b2b2c80a40c98e1a03240494b7b868a006c36647df885a08ac55680c50196031c3ef927c818b10b406283f08a3b0d1428e86e0967f1a4459f4b6da21e2da600d8aac967f185c30782010c8e07a45da8624966f403c144842f0456222c4ee848d1bd2400c165900a966311dc320425184a206b40a94b1582aa15ea585c42b1fbd2c0e21583ec95e70ebc3294a7d94fa1e12578c1b10ca52bbe2e7865b0c1d222e115888a8b430ed40de81b1067211e42d0836a95db17542a34aeb8b7215ea56ac189030e464a441c15511052b4e17686b49597006c55dc28910b119c621784090ce22c8a556c42f04561b4c917870d0eaa024c064927c954b006c36b4a93a46649f2538c8ff0b72269a4dac5d123c52516204894511e124be34889b5125d28f61448a3c94a719bc2ce4a3d845223a251cc01519b5150e07e8542944300546664a19802e38b250ac4db0b29284e07e80d294172eec4f74a03802e21624e2c409138923f636886d3245e1c7c3aa88fc93df102447844a187320e94188838309420dca4f6c4090e111ee620488ec886f1ee421b42d1860e14dc187829f05a127ae952861493c71ad433d49e1a44619524efc227045640a24eec01701fa27364e686d2908321048c748f9802e03f447c86d2939f191c50149cd8e1a024a47bc40911ed272e217867124f927262e789c78cb618524e2cba911e1270e32d863c93732eec6eb49b58cf626c617086b4935313941c549a7876a06c42d549a58bba3cea4ced2930c29266e2ee85469333080430b485b844e216a4cad0e10a92437a4c7d0eb12ff1524876497588a606f24b9c18d01d9257e2a284530c81086e0988537061e04bc18a853d0836086a4aec155251607b24abc9571f99256e1138a2e92b309e43204859844e21624abc54d1fa925561ab918e92a7006c384472da5a21cb42848458929f360c2a68d7e929b409c2a69022928b1cec3ac8570928735942a48d62928337b42a68df0927f24fc723854b1ca524fe2a685491c9524f6806854d20110ece1d9854d0a9243ea1d9d0f70a96440a1d0c3b307420c4249dc409040e24523d3c2890f4d24e60d1861e926f0ec419e493589660dca499c17f027924b61e88e589257029c040492981ce0202480c4091201249e80d854d202d248e10080e707d20204053808e923704c4187812f062a086a48cd06d0a9a41a2269c3af220104ae269812a922b1564364490b9e521534796490780263332482c01519f9182e305867c920700448d34901976223c247fc3b5036227cc3f0c7e1009923f6069808b03d923e639080d291ef10bc115897f121d23d63d587fa91e70b8c0da47a78f4e0fba166c863059923c63d6878111d923be3bf87ab11db490419348eb86520aa41f748238512208a474c1a32325) (q (ReplayFast.packedGroup 6 0x19945848b3789020fe2577c15103a6054a576c1a7029d2ab60d4814f03c216aa555c5a907621ac251dc5db0c7e24ac509c47b04f1144e2ed85129423077c0354a0588ee1384188411b85ca028408d49b987a60e141c384e50b2d1efe1478b50892b1dc43df849491630b0c0cc47e789d21a7a12ac14f04a901f60f7893b00fa038a209c41311611e663248357062d09c613889b8879305741a292b116f20cbc1bf878d09961b6c0a28967003a0f241be87990fce070a501c5d5260127be8c8801b246508ee11d821103f5272e0d792f28f7710ac3dd49c78baa07f24dcc47d1475267e26b8503062114d60ad8535027526660d481690299254e00b8a1292834c941df493d8486053249dc5e107f5216626a8858925b13641b684ba9257176c1258644925304dc993810c8e8f1d1c0494277847209dc04e48878092221c02649238bc207ea47bc4e901f122c62e983fa914b1214330488b876228422bbc5490aed216623b86008fbf0d344b3472d89ae11dc27f83108e03102497d46d98a962bb2355c40911d502a61138ad5015118d61a3815b0169161618685848c23152c308462d8bb2144a075c54901d5173614080e48b4346cc8bb8adc892f068c00c885a818f12ac1ba40a990b2061442d408b81162dec2d080c7011602a47d687df224e006c15682f30dae0ffc8929121115e1ce43ab91290b9e1a4424b45a18116031406380a920290b5e2168396818f006c045842d0f81022e04580c705ad033e0f085cc818f033c316801b0b4219c406345a1819e006c55689ee836719c489940cf819e168414486351c61033e2d081b3019e10244a289b911e1033e0d98a790b4238d47d98bbb019e23c22d0c1b30152168431cc8ff225516862d08a79226625147d8463597761b64478462d95de38e40d980a90acb44c42d09136887f13fc97540e781ce24aa0d9c0a903662e14565901d085e08ac47b82890aca272c80f85d107fe405c4938b3e836706cc31a8acb051247a480c80170da61d540f6821d11f2123480f85d717761fc435486390a3e19ec80d86470d0a10242f741b38d5618d45658deb163a175c05b81e305e6159480b89270d22406435483b50cfa19ec2d792cd0366167415c829a85af0b5c04580a921be43a4873842f045623dc87285d10512272c1ff90e10a9a2cfa16bc2d7087e005c3698755011602dc04181e307ce43a42eb828911f207b4871848d043a1aa4341867b0c8a18fc15e847b0536115c0d785070b5d125e4cc8518887f0b5c0458e1d087e3e6c2eb801b04a2022c5af80a921be02dc1f3893b21ca43842a6869121c606c44f986a9047e16bc33e867b076e2f0c25b84d90b3910fe04590e885af022c45241c1a3a2032643680f08117032404581c115de0b3416b801b155a378a16bc0a907ce020c166894505ae10fc31685d10a8e153472883a7092e0ce423c84590a561cb2316c289111649f424687571cba1dfc1d3833906de0fae19f83ea887f251431642d785ae39542a685470ba2398a16bc2cd1cbd07060e0843f05ae13be2e885470a9a3e8221fc1c101162db4204843f11ee254c64341c189de0702338c54d242d13be00d808b05ae17442a3854d155a441216bc01b01162ab488941c1811602a40e08b6d003624ea0e0d0fd0ce243ea045c0c901162bbc16681c100360b5c53c8ddc85af07041f382cd09de23f20e0c2d70e02005c0e04801874e0ce23e2c35702ce4ae2067c0170d924634067821d02a2055409d81e50db1033e00b86d30eaa46cc38586d10e3e0ffc07e89dd011a07a41f480a7040224a40674701928a02a4166862d14f239441d38e570d5222fc4fd81d70b9918b6555892c85af251405482cd15de392c53c8e46823b008c0064007800e00aa045c01b05ae0474144808b0db23752045c6d30eaa0a240f6821d0da21d2400087ad0192469c1f783ed06ee1234045836f08da0e340a981a10e2a062c0128cca823b0b5c0648251016e020c08e8fa2887f02a47cf42d7803602a406482d7087e24ec38081c18c5a46cc38586c9231a1b448ea8bbb0f021eb407e8709234e0ddc1f783ed064e123421083c706de0e3438a803f034207040a7815302aa087409c813b011a008c10188008e03389c53c8e228d7f0004475462d85121b6221fd0f705e629e487d42d7803602a406482d71276094405b8083023a10fc4aa837706e61234316411d83620ebc08e8050887f442453c8c8085af0a2487b8a7921f6102416b40c981922b2c21f801b155a1afc6f9903d17760a243d686d9204d1afe00d886307a22ab481e443f9596032459b41bb82ba265a064c0a9019206ec56586bf1ee610fc7b646bf959603248f48f72837703245658f62819302a406481bb0d7e0b34565843f0e022eec3d687f1002e1514369875505b240ec2a690348e030bcc4a0443f859a151421f46d9802e1b4c3aa870d07fe03f4491443f874e1aa445f85af03ae06d418182e305ba10fc36c851e8d7f03240548acb200e006c49d893c8c731aa400b86d30eaa151447c81ed091a08743e2867a8377032405b83e70c721afc565828905e6267c2a69038819347a436f82f31405031e556912e815302a43ef80c70192006c15682890dae0ffc2048757227207ac89e854b0402174430b8691225d032606380a901922ccc00d87df138a3302064c0c70152) (ReplayFast.packedGroup 6 0x213c1c68ac710ca154c5668869157229e415985d30e8a1e12159c03115722adc5638865062a0c3c18c830723c60acc561486990a60ddc018884f074e2b22432c0311121214e0188a4d10a62a044328861143d21960188ab50062064c52648538062214c55e4553806229340188abd0062154c540885390ee0ebc564484f80620dc455e482d825a04bc41680de8aa700c455a8553002208048be803103262ad2422c32917761e02400c12d025e21122a9c85310ca00c45268ac706ee213c54085e50a7a0c54099812f061e14dc18c830702622ad4040841b12922d4c50f869b00aa16742a48ac302ee4c84400855290cb00c455e48538062213c5408909156e240c526484f921200c455b8133025a012c50f838d157a218c3988ab8908b12bc06f48438512062a419c03115be2a3c47c8ab6900300c418a830f06320c1c50f8ac306ae2ada3b1c2070b0d1d16018888511ae2afa391c00d0dcf1ba4364453f82b646ec0a3436987fe2e5201ac133025a219401a894a817b1d140a4403b8daa0512018c03b14c600c4002830f060e19a414d8871007628c401d8b1d06320c1c37381b7062a05b4096813100760da404e821d013e10744a48031025e037c5bc853f15f2064c0ad80bc8dcf04b41b48133009102f6096812f12d2244c45d80bd15c90da601d894902660c6418386e710e206d454c8b1d14622bec0d1883283eb1e243fc890e807700c400286e7025a04c404e81f5043a027c20e803b06320c1c1b48871036a14f429785410a6e0dcc1ba838d0e460e9c22a893b07fe0f34469838b1342478c37288690ec62c6451a8b168ec704cc0968763016a210c4b68917006a2a523b1c15b02be2bfa391c031000a0c1c187812d025e1b9c06f82a106e604c404e81f5007614bc2a085370d6a19ec2a3858d07151b9e01886e686d300c40028133025a04bc1878319060e012402583af036e21c406f930c806304cc0968319060e00c44388369100200c41b487630e4612b42f084af060e0c3c15081ff043a2ddc427884510a6286c5438635151d214e3b18031109e21141b48723095a17842578307061e0a840ff821d16ee2b743a1878b06622edc52391e3069a2eaa427c0310ec621c41b484ad164d2116096813111111d8e096813111121d8a40ec8c90042213a3b1c03110e21d8c40e483380aa064c4224763825a04c404e821d062a0c3c18c83070ec62a7453381a30292279c3a1481d906212349178b208ec720c4246922e806f04cc096812f006e1d8c40e898b003e235240ec035007225421b4c0310a5e04b4097853706d212dc91684b486d300c4438812d02621c8c5af8b1d06d2027c04e841d043a14fa1b4c03110e21c8c2f08319060e06d454c836923c62e0a29fc133025a012429f804a8287068c0a1403180622074595882d895e12cc455481d80622b6440e8b2f091a04b40988a5710e61eb444483f0903b00c459584ad167120161bb918e9003012c42980488aa7059c4214031806220040968131013a154c1f9821d106204bc0408201145d20060f186e7861e0c1c002829b0cd304b409780de8aab20743a9452582b646020cfc4090cd100c60188afc82df11d4135865511f62012018c801065620b409681310062027404f841d043a2204400832b02de2c844198a3282df04b4098809d013e107410e852480632004195882d0a8214f4400832b170a0d842f28083062a04b418c8131013a027c1298633171e15340b792150dca04cc098812f061e150429b831900620e2c0cf88c713b2223c4eb89770aaa1b9a5c7c1e323d20b425c2c1e305a22d1e2a591e8905b14f4297812d026249ca292c12d025e037406f82810a49200657e8b4703c614f4096812f0a8204c45c7809d013e2e1410e841d17220ffc1f687ad0eb207b414080dd105a0b4459985d106d617e4400920c9723078c096812f061e0c1c0988081040207a43ab87ab07e2123400280df05352e3e29e852f025a04bc0988af9171e02042a98201013a1154516821d04a6161c0ad8b18971f2bf42f28b470a7a14bc096854102620ffc59e8553013a107422a83630c664bec12986e5262e234c1d9857c968f2bf40f188ab0ce22e4257ec1e3043522ae168884d825a04bc1878307174d0b4629782d090672d8c5a2863515f920b6297812d025e14dc00280dd096d00ee0968131168d00de099812d106600dc4168025107200ec422482d826604b4097882d007620aa01bc12d025e008c01b8021113d20ce4198021115520ce099812f109a0094419436994620da45af4b85825a04c4229809e91af10b42198b9a8dcb235c38c8b3c86d32dfc29e852f0a820cac1a683bb06d21b925a3c24d0139235e38c8b47069a28a229fc1a10a7d22ae096812f11ae00d44554b79826604b41da804a8e67068c39945b58bae16d20f9c53d025e14dc09885d503e617845c74b6794ae2934527828911f1252618c830f03311b96099812d0dc921a629e83150cce04cc0968a1b146e290c51f864910d1214e1d781b6907b068c0a24719a62e28dc1a38b668dcb25243728853007620f2372c133025a1c6232bc6e50cad2dd62ed81fa85c30b841504b6d869a15845ba833096d30d1432540a38906028a353c24b0d4e18b259fc48523d92c260b9893b08ee141c22e469f84962bba34cc6990d3e126c270893a8ccb)))) (q (q (ReplayFast.packedGroup 6 0x1086280833c87eb043c04f43d181be0aec14e4057a44e45e4226805709da14041a98acf093a04b21e7c0151a510e86282850b02e50db60a491c501250d6e89682071f5d0d562eb887a86a70fe436383fc86a317748f1433588ee1152196d1bd02890c661ea83e1117d0c5635481cb0cba17f4096849f0b690c460ff81fb05b60adc091430f82be4c42001c00314050c260018a04860f000c42c42d180061802159c003133d0a9e001872c853f000c4a0429b80061282141c003079d09a600183a084bf000c1ad421b8006117a0f9c00307a10676001825e82f3000c32640578006015a0b1c003094d04c6001852c825f000c912412d80060c42091c0030611044e00184d70622267c28086450c7a0cdc139856926590426001833d0a022b3c1fc860d0669040630184810336199c12080a08177094c0a886410ad609f430184810ccd00fe10e841d121d00d612693288063044c94c4029914e27a2012c0010f1a0cb200fc44b24fd001e354851f029616a2002c1a30075000e096812f004a00140038801245a1d14001801f03e621f200fc12d025e001406f8003004a0db4418801f06ee14f42a0836b231e0ce438c4007804a20b4002c02500060c3c1838007005202ec43e80310bba178414f800506da0fd419b4031805200c4599803e806302ec01a80290a92001c29e85370836058c018853d0a5e116419d40ff8812469a01fc6d905a100a607f82b300520094003886302022a8453486d123aa03f429e854106d628dc02a803e8203007c001837701fe25540978131142e469c1ff8081144a03be10088988053288c07f801f0566009400388631506000c52786d123aa1bd450683770246218402a80290562463c8d3833f06a20d5426780ef239e1dc4084803f93e200fa01ac0030a8214dc1c540078006150429b838b006a040407f800715f104ce36b8739263d02ee07f801f054e000a003c0030176007c52f8377032628b4368918f0dea001a05dca5f263e20a439c403581fe040409981790e5614f4159801f0dae1d5c018852f062a04b4097830708ba00d41a38a4308661b6412c8a27045649f449880bb11c505e629e82b3003e03fc00186d70eae0ddc018852f234e0ffc0bc845d006a0d1c5218a3f144a2c8c4658a27172a28ca0bcc00306ee03fc099801f234e0ffc2a48163a38e246a099c003003e0ddc372918e82570d148c74101803e03fc42b803481ff006c00a8a4e811b0ddc8d34035803e2014001401f803e006c01a8ade804b000c2a085370709007e5a08025071a408c00f40258a6e1504001838500021e3400f848d000a0acc1878307006a00944318b3d0f0a1c9c20e8b4502e60a6a01ac01f091a19a2012ca8f0da2475452c82b315be03f401f80551451007e52c801f168a14dc2a08003070a20040128b3d10c620cc1408b57095a0012012cb57003e2d1429b854100060e144008adf002612b48e0841d14f9007e29b854100060e14159812d025e007c06f883106da48bc20e842d067a2cf200fc00314b20ddc56f8013003e2a3c5148af70043064c430401f8a6e150400183850566218c1b08b3c800725240018035004224d456f82b3003e03f4547886310ee0dcc5a98b3d071a12345d68b44803f000c00f8a5880432d04001c2b3061e0c640018025004203f40cc801e804300d40108b53006a008449a8025000600441598307061e0c5418c8ae706e20dcc246808d085a1a72046c307061e0c5418c922f15cd00960018035004224d41598315061e0c6418380251506218c1b9801516a62b84246836115cd00960018013006a00845a98371071a009454e886316c600043c6832f068e28ca012c02106e2009443183a71551009601082b3004a10b454a92f716dd00f62eb892b04962d92012c02106e612340018013245d000e01a8021126a293c1598315061e0c64183801b00062924431887716a6297c1c6885514cd000e49a837314a2293c00d82b323661c2c8db86c9231a03f45048031062a0c3c18c8307091a12b40018b670ed623e453385df05020a0c5a881ff0402087409d917d13ba02341348179084210a40ce803d0256469a001ca4f00360acc8d9870b236e1b248c680fd006212345b388f90bbe0a045a881ff0402087409d917d011a05e4001803c8043252407f8035025a04bc5728b830aa6247c096812f245a086a00fc021026604b409780251152007c41f4025826604b40978025004620aa07fc035129203fc2a98b8281ff298c097813101fe0204100889915f503fe4a48a6307fe03fc5c185490b3216e45c340ff95f6252415988290e7221cc3c0812306520c9c1bc837b141e2e2c5bf819311324c7c1a98021041608240b1810101fe1dca2a9c54d19b50ee639d87ca86c310b49174035806a2d5a01bc42f245d0086099812d025e247444f8021107100d65c6884d006a2ac45df8371056604b4097838d074e1c545bb8af51002037c1dc8ba0806b213453f855303422ac45df8bb703462c9c01b83a7109e2ddc0d082b3006214f42978541060e1ac422e8bcb0a4210cc5d58361068a00d201bc949006d213e1258152909b0dc41d78bbe8ed703f498d86d08e8b0014297812d025e14dc06e84b88aa7213453f830f060e0a7459c830f063206642a98133025e2c4c0c9876a8aa70a2457a42b380622af4018885306ee) (ReplayFast.packedGroup 6 0x2a7600d801519f52a661d5812c952b1b9c007488783be221a433c27b25d909660a987e50f420c1412c47e7858e1f9a424c189030221221aac28912a50a5e1aa823103960a5c4334a8f8fea46743fb4a8784522032541ce1503463fea540c499025915fe323857e94ff081c3024a7d8c922c944874a69935a07fa082c34d02be1f3c0824a678b8215e235ac6b30bae1ad2532c5071779193666781931bb1029612980a48c0b059c09d446f8c0a284a089c5450225049635c812480bf11bc02f45418a821932018c52b006127662a689d88d07177c34140bb8a8a02ea2c2c30b0b09270e2e789c2925b140449649c98a96272248dc3b5067119ce15e86728a23136448d40b189b602c2176c51105da1acc2a491e915a524be2e8892e84370d7410d460f8cb6173c2a5860f058227222fbc5470bee1652531c2490141297e8dd8144943707ec03b809c93c7177c34189e291bf005400044fd94360a9a092c12509fa237a52ccddd0326334a52bc5070a12169a528c47907c604b2527c3471199293634a867c949733c41138d48900f0ebc40a4775861a06da0e7c2c9039d1dbe40382050ee910de0d1902e85bf10dc3b7411f8a0a0b7c06d811e936314244d845cb83ba172a524c4d909fe04b2523c4d90a0247fa0f7c1ef056e46a2521c5ff18de05746204a3f88960cda502c62d049628124e3c5e10c89085e35482e0829b092408785c9013a085c4e38293024605340d381df0091271e03981f6842f03cc14680dc8427084c10b8122937f08644e38705082e0f3404089bf09ba4a8251dc4ad06dd150e00b8542946f1dfc3d587b8946b17641fe4a298a5628a24b0c7810e761de48bb8147027608744b0409984922bbc04c812294671a445a5470796a612b41bb8375071a4ac2025c04b0e0e013234bc5d90a8d13ee2a6869684cb13ec8f4405f84ca103402f80aa94630a4433e4a2d835e16ba514c3ab25a117fe6168f8f02be3d82263c5ff098d289e7b08f69068a3d8a38cca250e323132512c15b02ba329a339c67325c9288e2f08249140a07ea50fc47908f615da50dc52b0a72115a50bd2dd00e22a8a28fc51f23d128460ae8808941f072c53c854713b208c2506c5d9123928264918a05935a04da501c345017127c61a288cc93cb09c404083f3060d27662a4854502ea2cdc8cf49ad856e0b6c57789ac93af08543df49bf87e6036404049ada626048a4d0c4ad0799185e2e986730c2d267e1ea83e3009517d62a289ab053208042fa498b8a8a190430281fa92ef18b4125932b03fe016c51d496d8a8a14de1a288c915450f661ce837087630ec429b404587b201124b0c20102c904a60948125085a46cc385808e91e708640b248cf8856233c19989630bd625820ebc8bf0b5e075c479470f81fa243c049870f0ff925a61288aef024522763248433045622724a8c34524a92526117836c9283203c43f8846920b006c48249378a724812498c505123e12e4061804709b20dc248fc5052539209e0088055104e46ca34fc5db0a2708ec289824b0d3e07fc3e18152923b112c3b2c3fd05470fe4145c33d159e140426b92ff0259073e15181e5039e1d94145491b8a020f4c0964917890a198a489c481166105360d3814c80d317641fd83f9093210ec0964045808a01a22e1c207032627920f8c1ef03e2483201cc03902890f7635488bf25a2170c1ee4687869a1a1c4fc46978b32167434b88528e230ffc38885a6921324241a292569213292c79349038e7204ea090c0df0242038a471c2eb0b4d235e32488d291ab36542a48d8c91a70d5c0b3813b124a1582465c545089e1902464c41d25060c9a45dc07b01c522ae1a3815b137d22a6050819b0c81229e1ab8167137d227e40a8935071a0ddc958489182ba04ea447c78b0efe22261978885940e0c92440d14f040e3ef243ecf9d040e43c23f1d1d1062e1d0c2f589ac88cf0e3440a426ba5ba0c941ab8c7c8467059c1a6813b0e6a45ec37587cf0662003c006855f0ac2119c13580ab04661c5e3f1871690c71514257886307f921ee942890e90ef11340844871893a46fa434c8691d7a113487348698896113c7534865882e4a6a431c545095e0c1c1fd403980720032084c54502120ff2305c54503de182a28fc51f1675216612680970a3f181428f485782e60c1c49d485383c209bc0914683852a1a0c17381fe909f14041de42eb85d61ac2426c59514ca166241fc3a706e920ce13e81228e0b174c3824831889a0fda174c30b05d120b6228833c82430b7c090482b87b604b2402c3df237109fe244827f0cc520067d087cb83263592174c30d02d902660a982e9013a026405247c3856e0b7409140038492000a3d4c5b90b4d1e7e8f3835f025a111449b477387b228423b5c98d089a07cc1d483a507ee135414f47458a922baa396c48507aa04b238cd02f02ce3db2372c10f01391a7661c869d18c11b1e75d8e75040e3a4234ec207196d19a61038c928c2f0fcc30b465d8f3e056c0b38fe88c9b31541a28c568c0330bc3d48c2c8bfb4a9c2a0c34d06ae411222ac50b08a914f674c8eab06ae302a29bc39f025914be0ad803a8a5b09cc12b44cf8346017208dc11b023d129e24f8372894307642cb445f9dde064c681406f88c601bc3e144298b3e19ea03ec4b1246201f44d5407584a6113c55980750141)) (q (ReplayFast.packedGroup 6 0x112c69a4a4b843a292c6b08d2b19ce08a40838d849497292c43b8ab31a4e08a46b54a4b83c6337c67282290896292a2aac795040e2c642a48aa5068a207c3b0832707fe155452d821d165e0d14103854502ba34ac1fc841d1092233252dc2070a8a2a9c2c3875302ba45ec5958d2a8aab1e5458c8549154a0d1440f832707fe1d84103854514b6161c0b38555083a0fe45f045558aaa2a9a52dc795163215245528345103e0c9c1ff8761040e087452d8b2f82761cd48bd87cf0ac2191c3248b270a8a19041fc8d8496570fe4593c41d1545207e3ca82070f021cec3ac881e8f2b2c642a48aa51a1e1e545ea49af9a360e9c68947958a9a151468e8357164e1e2c3bf87ab01e21d841ff8d1507f210745458d11135e112c3ca87fd1a3e1b5c3ac8b96964f153468e87fb164e26bc6888d130e0e34824d7c87702122b7c66e841d135e347a593c3570a9a347468a876108121df48c3919d137610745938d110d92344c6c5801919892c9e1ab837f071a1c0c6894b2586ae15143c5877f01e21d841ff8d1512da0fe42258d109643081c5174b1d82fe45f258ccb1d163235ca58ecd5516421d643ab86d7163a006c6818d7310c61aac6bf4b21963a462c68c4b1d907602246c94b198a8a0a041448d031b2e257e49a84b3131a26a434047959a22347466e87b910ee3452389cd730e2635940448d93059a1aac5d88cd28e27066c0448d9307931024392838d0e0635ca0cdc71317ca02246c983c91afe10240cd888d0a8a056c20c8d6506760cfc4db83270402081c3bc92c31a851c4e1e48d7f083a2f940448d93081210646b2819b111a28dc583873903022c3a1e4cceb16320f245f246878342203a289cd7304be365a1e4c19b111a15140ad841907fe0fe4559841d1b2a280431a878d04520f2220cc347033622340ad80891b260b4c19382070f020f265708d42833702242a8854e820f0e240cd895e811315340838d730a9a217c2f28889162e02246978d6507920e341ab8371111e0ddc3a1877702f6276a1e4c3c90d0d041e2a6810719a60b346b941078bca22242a680891a5e2c5c42f8167000902262a68089163a359205dc1670dd2003400783cb01561e5438940898176041c2f28b17011222241ab885f02ce151420c894f07f21074545864b0f061ba48c3800f257e132c02f44198bca2c5c444854d020e33ac20c8a8b0f061e248c3919d0a264afa20cc545083a10ac6ca82530eda2bbc9278640817715342f28b17020e33ac44483570a960ffc20c84171afe4bec20e92e9017635945dc8d94820f17944448b1706ae15342a5810707fe03c43bc917b0832105c6bf86e11aca4ba4589c41d25f5041e2f28b1701120804444835710be059c2a68b211aca2c4c3c186e9230e1f1c00792bf0ac2029c1bb86470102184c163810711ee24d46b94b138bca2c5c444854515161b8420e8b129643153458ecd9103e635ca339c33f034918ce2a283fb0a9a152c0fe86730c6529d61008586937f084c55b408990be179444488a706ae1adc044854d0bca217c444860507fe26fc6bf87390f56144e53a83f081131794444885f06ae107430287350dd6059c00780a710be179444486050e6e1d542a6808919d6028410e81e91422350c56c8d2e81131534444883b10be0d5c35b83ff137e35fc30287370eaa1ce43d587350dd6229c0b38545001e29d41f8842f011236540f48a111a86144c6974a7586ee12341b98d72937f217c30287370eaa1cd4375917b02ce15342a283f9083a2a2c6b28b190896365400780a7137e29d46a1483b9076356258ccceb10ee359258bcbe50a9a2fa2589c3f9129d2bfe1bb838d06e235dc2a68d72851f0c04186828f15691a6634c82c10f7d2bf614c89ab096601e40714afb883a211a555c123155a06a40a7885315552be610a932295ef10ac1cb4af59ae21eb443189bb1af92bae4dd8888812710b40494aa595d635c46a988890eb21d5c3558d7d10c62a946804aeb95d6354c446873b11120bcc6808d7110c61aac32b4aeb911222341038ae7926607aa0bec73b0eb200040be813c95cb0b346688889176236246c787ad0f0220fc3dc84ad0cad2b7e2258108927f33a456c82c8917b283c35488bf087616cc2dd8162911b345c346c5491a31195e6be85491afd0b266a185491a81098e2f982c904c6195a157c5f30bde0abc34646bb8d761af42f74889915e01060208015111901060208ade8fd3064c4d94041a2fe2b9c49f88b9008222f41d9c15b0009010645c91b3236e2b9c49f87e907660a0c1c6888d00aa4c7c4e080408fd32b943c0878d11121fa2573cae50f021e343f482cd076622261a3888895cb237c4464ae18db61cec2a2813b012a051a56fcadf0a9615346524adf99521524658488d911a364c2a58d8695b3092418846338bc20fe4491861304e618cc3324ad38a8a025c1268ab88be308042f881f094d329a40fd403f862200fc08447c384ea1f0a3f1c545040248dc3f14887860a221a321c5490c850bfe17f8a7e92b700644ad400580320012566cf9f159315247d04ac7882e153a561c48d12a52afe2a29208957b092c188caef0a8a0c4498981fa95731aa411891e908de18fa55bc7bf167608dc0914ab58bbe07fc34081fd058209b40914ab1931a0dcc1c1812c95530eb40964aa18bd61892387c42f0e1d) (q (ReplayFast.packedGroup 6 0x2142a282870cce022407088891b26351c6b48d9f068a2b64677843309a2285c32587390fae0ddc1ff83fb0296059c58b414b8a8a04ec09c855f040206342d881fd0162166a070c667050e02ec04282af1ad636546a485491b1a0d1426887390fae10c42b0813b0abe08042f585b101c2248c1bf814b071a0892218c15501c336542a48d8d14f629dc070843119b22eec68488631af110c64f98d9a855f144c2a486670176021415784250c9210c469d834509a21f5c2b0816717b113462a2878b0efe2324198443195b233941a284310f161dfc1988369864e10741b44431868a2b6432487d70ff6156c2d88311043a243c311841d0d422e543888cec884b021449f42af8a26152433380bb010a0abc1648d6308660c4410e8d8f084a00043c286d30ffa2bd41c6870d0c4e340435088191b1233440d885ae884b01f412f8904855f199c05d8649055e10cc1a28aa30f061e243e387f90ac229ac48742af8c92199c05d808514c2297469d86ff00021ff43648311043a243c20e8431084a2e541ff91a7230e1f242f7832709a20d3c3b89251055d1bfe54e88631abd1afe2de85a88d0f08741884667850e02ec41d847515b2338c6aa85491a9a354c6ad8649086615665ed851582ce2db2143c0bb050e281423ac0851a710a1e05d80850a8a0a1c50282c91a760d14193877922f62a8c20e83fd0567352c2568d3c807b1a9c1f9892b007a0b82143c0bb010a0ffc1438a051a850a1e05d8549050e28140428d4a850f15141fd8089010a1b0c69e854512ed02ee28a80bb050e02146918d2f0a9a34cc2ac8d2b1a4e34941a282b31a6a192430e84750ac118762a287d70faa1dfc3fc887b064d11d60b38bd6856702146918d2f0a9a151411d855108ea0ffc2088667056511d623a8d36856702146918d2f1a4a0d142a2832706fe1de48bd8aa3083a2e541fe863d08220acc1c68d290b770e041b845a5849a232a2accd251a4e0d1420486ff19be15445eb817106ca059c9888971049a34d22aac54d0a8a2e541fe863d07fe104405882b300b60ca42dd92c08a2b0a1c05d919522ee06ec0c091b287831d0c0c086d6850f20d41e08549050e35c220cc149071a1a1a143c3c10a92354c6b182870832097c6c744199112195c20486be850f15246a988890bca021416484190cae1024381838d0e4a258c674842b1b1a093414344198a92218c00d8d008783355438985130cad02ee04280bb059220d41e08d651aaa1c4c32b8419083a2f94500815b15c21e3220ccd55172a0ffc20c8be487830f042a48d8f04be35c21e0c5491aa6358c10e8545010a0b240fd82011112195c20482d317c50a1e2a2841d085a10ac67488a91b1902ee10e80850176348c6978d270a9a34cc6928d370a8a07ec100923119ea006c1438d2b07820ffc23ac6c31a510f061a285590f060cc4694832f883a4702143c409122902ee04280bb011208740ae8545050e07ec6a38d3b068a097439a8779027620bc1938d3f0bd648744b6428782ba080409d87350e72097469d8d6d24622a7436b425da2ee05140d087cf22f615141a28aa3065e15842af841d071a191c30e85b10c8208962d58d9a8177087405d41c78a8a07ec0ff82b70aa24a4410b8d56830748c46ae40bb82ba02142a28d3903f608048c0813b0e6a45dc0c38144810f26ec47a890e810b021441d8795040e021c5538a5b0ead021e3ca80851076081c58c8549154a021c692815d02761cd439c873722ee1d548c5814503061b5a043c21d010a20ec3ca80bb010e33249558d568177081c28a408790061ce2042c555163215342a48aa50f2a021c4208d33010a02ec6b4881f078102ee2aa8b171632152455283450aaa15343ca8087108234cc10e815102aa2bbc927817704ba219c0e38cef0142107454587830dd2461c3e3800f25ba03c42b08475099602ea0e3c21d14de29cc2a282250456367c320841d15161e0c374918d0f8e0034007860513f215840e3876f050d0f0600c8cd6810b46cc8db86c90dd200043c08b190a922a943ca8555010e15344208d33043a29bc5398aef02a605440d0815501c22fa40bb8d6906ae4afc0078867103e2bfc66b804301f6021404e8cee81c31e043c68345065e0cc496e832709e60f0407084cb08c61692420c21d0452089c6cf8cef020e35a41a2884102ba1ce43a18469027121064478d76810f2c642a48aa50aaa15344208d330f2a057450881bb028e08040c687430e7a1bb43bf87c717d20d5c95f80f1001e157c1bb83ff1aee029c2d8859b06e6020426d82c7010e24d407c4a4b90c6341c43b8109059a33bc20e889f93ba335a420c55516321524552854d149635a46d08d77113e21046834a4b8aaa2c642a68be9103e335c00c87951632152455286d70e721d5c4fc817f03d9207e2a68a711b3115563ca8b190a922a9410385551656059c40f8aa70ea61d443fa855907fe10245f0854507f210744878bdd15be2faa40fcb190a922a943ca8b2b02ba05542aa82070a9a151410e8151103e15641ff840914960fe4695481f8aaa2c642a48aa50f2a2cac0ae8155043a054469385450ea21e8c40f822b1a6a2b7c6958a370fde0b6240fc555163215245528795165605740aa81511a4e337c43b8d2b103e1ee2595c795040e04ec39c820714b7212436b4a4b9496089c1158d271a56) (ReplayFast.packedGroup 6 0x1e943d19177231a461c05580f117ad02ae2a2815d232a025409d406797b234e4033835702ce03b469c80f1230e060436440678a8a0ffc20482fd1a7d003e112854d033602142a2800f1a8e34e46a480671a7e2f6430483ff05660fea033cd471a7200fe204860917b1003e112854d0336003c0b38be90336003c0ae8167016202245f58bdb17ae192456c831117a208742178a370ff61892007c0b1044a15340cd8089010a151401f883b1b3e2fa41ab80671a6603e4328864f01d2020c085821d03f6080409d88a70e6a1bac8bb87cf001a003c30f855f079602ac38b81c282170d5c8e8899710121d0c15586ed041a003c47d875c81d308942a68d3319de052c94380c98782265a033c54d1b3e2b641888cef043a10bc40f8d7719ae27746838afd1b4100fe058819b0192356c01f8ce3085e13346928311043a243c3fd831f0fe500fe0cd82250192356c3248bdb016200fc2a6855101122b640b88d2501d203e419f833b25ea019a07cc545062e158410e87d9077207ea033c225080e15342a2897d00ce230c07c82010bda07f44c382bb09d21a6c4d588f681f301e44b7406780ce1ca43718797102e0c844c0858d265e261a033c10b00ce261c158858f12d503a6324855105164bd422089830836130429984df09c613841b589811186261c4be810b078e47e2064c0b1007e08942a6819b0aa2022420480c915b205c407c864905164bd422089830836130429984df09c613841b589811186261c4be810b069e03a4394428b86764ba445292ff130503e62898d34819302c420482250a9a066c2a880890a8a03245f5851306ae03c435b8d3525f61df41008311048610748ce87d103fa08dc19d92e923b60fbc29892ff0102123415d80f90bea2aac6cd40c98812066c044931117a210bc1f685890f4a15643e787f50622087453e40b1807e066c0448d51129e361432480b117c20d5c0b385610fae1dfc192837706e635ba058cd85019234ac188821d01620cec20e890f0fe62f8406cc7c7231a0d5c0b382f9262102c66c280b1019234ac56c843f019234ac188823715b219242a8854505162f841b591db11a614c410081fd0102036495040c98c920322058cd850c9202c456c8d2b01932f841ab87e311a502c629c852b08b22b3a01fc19b019215141fd803f02ce2fb42568bde807f03242a283fb007e126c24c8d7a807f066c04482250b7617bc43b854d0a8a00fc058821d03f608040a586490aba34944698bd68abb066c3248545043a07ec100808910ee08bc67188d317a1052e677822f1a6502c601f80890b76066c11280c90bde15141fd841d10ee1534058883b19de34cc94387430e7a1dfc8c687c70aba0c941bb814a8abb20ec1ab8b168163192448787f30ffa1f1c36d8561028e34941ab8bd6807f02242dd8445087204b40cd8225019217bc2a283fb083a0c4410e855d0a2209a41cf839907ae195c01f87f3231a1f24333854d0a8a12ec2f881fd0162166c0c681388ccf01f46bd4657811221dc112854d19de335c4ee8da100fa341a2aec089062208742dd8445087204b40cd82250bde107443b854d06720cfc1f186670cae1572333c649007e46c42b04657843a1534431807d1b4242d430ec6490c3a15822f7c41d0bde0c4410e8d7910ee33c4166886319b2277468445ef9a6a05746bc82cd000a33622f5c14704020874491455d99de341c025889e81930ffc2dd841d011221dc112854d033615740ae85130b1220ec6778be901924a1a2c4c19b099a338c1878bd08abb0ffc2dd819b0a8a15746ad8d3517d60c4435b820103fa35e443192a313c915762dd808910ee08d41ff8445087208942a6855d1a660c4410e8a4b1aed15760cd8225011215143248559007e1fec3f9877f231a1f1c3e485ef0d0a17ac5ed816713f246fc2ae8561031a04b42d8833f0b12166a2f5c54501e20c9c19f91bf067204b41cf8be68ab3156469245bb821202222acc60917ad144e6ad8d9f17d60d5c3f186b687930e642dd42c9849a041a112cd73011207cc6c8419b81120f246b982cd19a600641e4819b19d602246b982cd19a6089404282c91112144c6978abd0622235410e84250cae218c0848d03083a2772289c3c9011208946b98be5033633ac1668cd3010a0b242a2871302b6195c4318d03247e1b448c087430e3e080494381fd1b2a0a0456184f8884b10242178b0681ef085420a80f68337089404282c901062b640cd883487931524112808915ca35c2070c6952629022605d80e10112195c4a18889044a10241e48549084a1c941c687031ae10f264448225010a0b2456c83c919d508966aa85491aa5022605d8225011211d4289824b1ab5144e188847488631814157c9851515022611280bb010a02241578d47157a367a157c2af044a038405d8085086234fc55e8d8488630d142a28409105e1d7c3bc87cf08623524670876d04a605542b0864716261902218cad9157a33c2157c2250176021469d8abd1ad5089607080bb010a08946b28d3b1ac2153456c8d691a9a33943248409085e4a343d287f5055d0896070822510763544324842b0ab1089607080bb010a02241a28225072634fc56c843119cd0e4e2048392886319241a2843301721e243fc82af8d0e1892112c3451a8e360c56c842b19de285c3db8377091a0dcc6bb40e18176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8743288f3102ba0bdc789405b82e62e5409b89c70a06016c354929e807b092c01e813680ef3c4c03b8f391dd230743428f37040e194446b8f3080ef01dc7898f390d0a3cdc797863b1e162e541ff85e100123c8c2dd8f31068a0c9c3bc877d22f61f4405c8a451cd2080427a40779e723ba403b8efc8b7716ec78546859e5e18ec3824077983a056c03b81470e861dfc34386851e151a1e31d8f2f0e0a3cdc103880c8d0b18ec0048f231e5e2e541ff8f130cb30d1c19340778c763cbc10e822f045239a47858b95124601dc050463b9e2618ec79b80091e463ba43288f31083a0d145518783231a461c3e3832705f2307231dcf1300123c8c79786590bb219447988ee9083a18ea2f6c5ed0d09196632c8f128d0b14544e784308cb3107477486511e623ce432c8c1c8ccf19c4799465980123c8c79785150c923cdc2e986148caf3cd40758f328ca3154479789a50b49193e93d8925027518ee60e8615868a1454218864b0c8e3ccc10083ff0a9a18522ddc5bb1e5d179e500898504e516b62a5923a899b0874479400980123c4a151c5d30546179a004c4cd1e16002479785ad1e623ba420e844d089639a479c822b0c76196479b463b8ba617ba31bc0f110da276a2f8c5090671133679785e11dd2002479884cd08a2247420e8a091e7208742f88f37121e1fcc06c8c1c899b3cbc2ff8e690bc200247988efd0a8e18dc79b8109083a112c2668f388c6f17c4797463388961c122ffc5e10beb113415191788be317842f7c5470bdb153479940099e5e002478585bb8bc2478c79945a59166151a004cee91e5e16ec78985a508963ce42a888a3040e002460e45bb9e5e16b608485a5934a151a2c7c8b30123151c00ec5df1e75002620e844d1cd208ac51781e90ea61d5c3a8870b0efe46347748091027604f467e8009003a0c922c4c6a90f5115ce2bb87a90c8e202a209c49b082515ae3fc899c8abb1aa40e584810605156e4d681fa8ab30dcc4c689a885ef051c1a282f68aab048c0b4825a8a27064c39943d187a20392284c43904d113a635e8207040a278208dc1931a85027e08d809e89c745fc43c43078bb20fec1838a3485fb143417e446f8ad611ba181c63d11b61912163c2c711ed06e60bb8303037101a62ec8069094a0fea26fc2dd0eea0a8223dc2e30b5911e61b7845987362a621cec39d155111462f08764888f11fc23c8b94887f0dc41b9839b059d101e0ef83df00d50f2e6bf81931f750f06293852b0a52141c15a43b9a41226c48da433d83e60cf21d0c04b00d64a5418291f0833708bc0cd42d185a20db614d837085a30e0c1c08a4905a10d3e2ee849b237d0cf622589b0864313fc283836e863f4a5c4074275948617fc13a81671fed0bf631b92d2819f15cc06742798bb607fc0fd821704f218fa167c4a515010aee1c1838102590ad6096838b09fe0dba159c7f50f9e1924536855b0d4216c42d342b1947a316a145c019003636fa13fc019056909ee00c801b1b7109d60ad85fe84e7056c09d425d86720cf4228882a846b0d14447417582ea09cc48b833a844b3ac42048ea883eb198c0e3c27f08f60282051c4770145070e13a827b0101045e97b82cb075e13644078051022e12e20cdc0fd03460db20c1c5692569052e7998eb720d2022c88b410b8742236207cc017198d03a620b863280bb102416789ba8067003c68c8033001e343c0428d0d00ce345420480e901f23444216842b19ba347c56c805d1a1503e600780f9135e0cf207cc41d01d3003c687803300ce3454204888d13761e8c8c380f117a902c6509863e81571a1493c4067810a003c68680671a162b6405580b101d208d407c8d111a2620fc68d40f9801e019c68580b101d211dc0428d0d15b202ac11a832b161211742848d210b66346a074c00f1a26470469040b1801e344c3618d208157003c0428a051a19019e042800f1a1a1a340338cdd0156347c559844f02021692055c00f1a1e22342a2806719ba21dc68883450066192405883ff07f2107455187830f8e02ac2b040b1801e00cc68780e91119019e00780331a1e22340338d1f01620ffc074c30f17a90326117843303ea2a8a058c00f006622342a283f9083a12f4055c15f17a9019e042800f0a8a3434687888d15be34441a280ab07f20fec20e848d15461e1c38f8067198a344c2a283f9088e01a41c083d880cf02c4140895300cd02c62a2823b083a07f40ff8215043a091c31d80bd0246068435f8d1a8157003c56f8d1107fe0172033ccf310c6344a02ec033001e343c4468bd502be03c459287790e86496412e4033801e217c68e400f810a066c112854d001e00cc6a3854d157a34cc0ae805d043a03240a3405d8a9a2af4699815d0a8a07ec100813b23021cd48bb81870c3d00ce0078225033602240428067157a00cc5ed8d2502ba151411d805d043a03248e8405d8a9a060c0e340338112066c112800f010a019c05880e9021602ac3ec80f902ba0d5c078855f05f21cd48c686eb22ee003430f86c900660172085c0b101d203e40ae854d0aa215145f0844b172a042c39a9177232a08740fd891312b1042e2a2813902760634100892303fa27642aa40ab8e761b6c05540e9957a2b7c69540b188122af405880e90f7203e63bc878122ee1cec05540e988122af45eb835702ce1c240c080ec8163) (ReplayFast.packedGroup 6 0x382c8528a3d20891a1e3ca87a308121f0c34347c78b72152442685568f871d645dd84731c511e8e8878a3d1c4d1e568308df90f0f2ec435547778eba26cc4688c7e8e67234487b47138e261ccc71147138eba358c3898e208eeb234471047138e26279c44c87110e861c5e100871715b91dc63388d688edf1dbc271909e8edf1dbc27190f88edf4bdc1d783770e06102433890fb03261ddc642475b8eb6332c3768d628eb71d6c7058513213d1d6e3ae86d700021ce435588790eb51a36346818a8ebb02dc54e475b8ce243ea39ec15d0e6f1b5c8c087298e861c9610081470e2f087459d47138dae1d5c376919121f91c4682d86ed1bf11c368398d3f0a2637f2376c15d00091b8e8e0833d088a10e415d46bfa0be442c51e8e248d33417c6b3910b221208a42e146758d7e43e219ec6c323821774256833c886f057459a43c19336470422284ad09f21b0c4f185f90d320c242c6839914750ee621b825f077207cc1668e3f078247a437c9151147a41da1e0c54922910ee687783b91c3e0b2c1d7897f0a8e19d43d490ec877325fc8f486f921e628f482c433d878213e41dc84e10d020cf433d4437886e1b8c0f982cd0dda1bfe71f85131b011bb616681f302ba12b432891c109f210743768e5b1b6633541178193132d1bb62898d9b033633b2371c43704be43bc3718e1f25ee0ddc6b088790e721dfc135909c8dc7144c6b046bf9c4a144c6b34437886e43e487584ad0bba266c8e086c308ee43dc8df84790d370aec2c18a56886f04fc0f982cd2282392425686511d96470407e84f9083a457c21b8948816b05741a68431012a02d2346c28104022d42343c78106511a1643381768ce710ac91746678b72165a32bc64902ce158232ac649153d0abe15789f88ca317742fa464f834e2d2228dc2070dae146a067c91b134e033c4f946418bbe478a2b3c5670f99156e2ef82490ab6274a31dc41d151514261d88aac81d308640744063888a10e40968509034e018c0264623843a02420e7c1e515b62b5c0e74615871a0cfc2b941e78e721d5c0f3813a85570554155406180c207da301c22b145d17c6096835d02e917be19f87608bdb0fe430181ca8b1f45dc8bd86a9028e051410e81a1046221fc2d7405b8bb6016c985843b04f1026610e809889e326cc61244538bb6093422981a509e2471a17ec2810b1d090610082fd1725060e229824d1316471a083c453034a041c0e582410305173e20486711de502c6058823082c716041eb81630cf516962eb88bc8b1f0804908456988a606942b481ca897f113c1184489845e06ea1f5c65325aa14821c4c5d523c90c5e2dc854902b62c3c0a2818d0342190c4dc8652862306343a283eb0c850bf60c6813c85ef05240a381a102aa148407586a10c8e188a151c44d054508561a2861c82eb17c419d4169868a193a061c7f5121e1074084409984022032048c3110df1007629082fd0ca500267748f130122030c79b81691e2600240618f3708123ba404881751e46007479883450a3a39a43b6809902aa12fc7854169801210240ba8f23003a30743b386591cd21e040b4873b0eb20e220bac48901863cda048c0091e263ba479c809101863cdc17b8f37043a3ce400e800902ea0c5c7988a37010e1fbc21788951cd2081c10a43178012154432b8155062e163c78544e9867e1d12061c6671e7502467898ee9001213a40aa80c31e6e024417bcf2305de3072048c01d00120c5c78583110121030e7898ee90b4a3c8c60e800901863cc421582f70c29169678980c3003a054c2d28c1d003a2bbc0618f3109d200241ab81772626219c13e85bb1cd210bc97d83ff03860b1c30945bb813a4b2c05045a5803a23fc79a44e982a200721e2c0a102aa0f1210ac2491e15026604b8211042a02620b4c76d015a025c01a81690f851226244815509d1145e8fb89be89d3007400483170d3e3c2a244c009003a054451b824b0e721d5c1c4c5711e150c5e204820711de240a169c42b14010b263a28b3f01d50aae3a280eb167e0542133c2c9238d0836215834d246a2a2a0e0c42b0a2906fe217822f250e20243a187410f561fe4550928c8187152c17b8546807b1d8497c927a803b00240e0801d183a3c4c77e8ee902b600f479b8409040e067c40989b71e4619cc734403d9dd23bf460e81c1003a1cac7988171018600f48e840c3983a3c4c3958f3106ae173c0ad80090c360f9c571821d044e088c10f8e69041a3c8c1b281bf07fe17b420e83e912f6030c1188f34837f0d5c0ad82d301e218dc97d80ed0ef2107c0df87cf09d21582106c45307124ba42448640838300747898c1d1dfa3c2c1068f371dd2002420485db04ce08740e085a484cf002420485db16ea080413987390e6e1eac3e885f30c8e268c320420d803a3c4c2f28f0b0c36307477e80091dd223cc10e85171e620d5c0e081bb14220c5c20082ab04ce19543ad820c8a2f176c8f7401d9e263ce477e801d18390bde2e88f3a803b0074774407789ca0e1200ec15b003a08a4944803d8e862b5436b401d9e1600f479b801d00ed0bbe1a3839280ef056c00484092622169201ecf0b0baa17ba004c6511e6218ec79780770bb20fe41ff803d1dd2002479187051e6e3c4c10382ef068a145c77e403d80ee3ba431d80091e463cbc7858b9502e60ffc01e8efd00b6)) (q (ReplayFast.packedGroup 6 0x2148f48d9f0ce236520fccd490e56351a0ddc0b5008202ec0dd801b03f21cf46a941f997522bdc6ad801b0c82158a0ddc60b00362ea439e8af70d562f8c5f5872b17d102d602080bb016a06ec18a819300261b5c39c874b0eae07e218ec347161e223c39c43158326004c36b811d0eb61ce43a58757062a316a0fcc1f9062b050498f41f9a092413c25682ca82830a240a041bb816a004c02080bb027e1b5c39c81f9037609d498f41bb8026000457b81931366315417981ba83f3004c0008af70dae1ce408e86ab037621e46558ca908ae4bdc1d78776837715440fc8105911247a205ac0bb0bbe097c18a831d0c8a31b485b819310f202d40dd90bb0e6a107410e8105046242fa322c60b193221e411ac2350e710c7612f85df063a478c85c431d84be177c009831c8c17056c1a3888f0e721d0c3928272863b04748f18c9a823b46cc375815b068e26cc08e8630862b004c02080bb00020c7416b801300022bdc36b87390c16004c0008af70e6e1aac39e815b195232ac608831510b2471a305c60b10f2177c74f8097049a2ae4862460b90f2432218ec01300022bdc2ef831d0c16478c2b1d1e900020e5c866841d075e158a305c7e918ed0c7600985df0e6e1aac0ad81f90e56478c65841f9966632f2044cbbb0f190106020808903f2006c18e41f983f20224020801b0c1634e451e84759ab611d48f4460b8346144c0c989e720961d2c42141f98112006c02081f9063b332416cc6d70e7221e470841f9803607e405d408980820b640448df713de0bcc70c872b1c2d022605d804100360b64195831d1a7228f46ad808923d10c760d1852f0326279c3a5818b0512315204ac1a30dae1d0c3a58add043a025216cc0410176006c0fc85df23c6384a0fcc5df06561b5c3a1874b03462b7410e809501121be204ac193113207e40c540418176006c04a804105b20ecc32642d980361c4c3ba860a80830b6404a801b01761b5c00091b30e861e343c086eb0082056c1a38631136600e450081470ec20ddc0c68a590e22107410e855304623962020c01b0dae1ce40208bfd10f22f3a020c01b00021eb436b87430d76175c18e8add0d5247a410e86451346010216cc09505b1182e64c851317c10b6600d87370dae05740ad874317c6182c5fe42b184022cea04ac01b0176025416c82b10d321c4e3ad8bfa8d3302ec04a82d90562006c326c3470c62259c389864c8563006c15885d723d2478c36b875b0edd0ac61d982b08ceb478c62f42b180361ccc1588ca085b3025400d82d90d32175c8f18a5913662ffa16cc0bb23661bac00087ad0f1a1b5c3f787570e8600e433a85d723d2478c02082d918bd19d6000878d0dae1d0c8d986eb00722ccc33a875d0f8e0ddc8d3840918c628f465e475d97ce1a7444c4095803602ec3ca809480e328040388658812b177c3ae80010dae46cc3c687430dd60254326c64d13662fea04ac03917c2226404a8adc8073056c3a7834700711e562ef801b01761cdc0ad91e317fe1e548f4801b00021b5c3a186ab00811e5600d80010f5a1cdc0ad8b330f2a300c3d18c048f2b006c39b815b0dae1d0c00087ad0bbe1be48f1804108121e523d1c40916051e565818cb28eef29e41ee477580361d6a3b7c74300820bcc83a475ba3821b0c20e83ff0eb51d76256893b07fe05cc20e875b8f0a1c4c8d34733a3821b0c20e83ff0f0a2114389c38d06ee28ea0a0c1ed0282062a388c01b00021e3436b87390e2221e44a88cd88e2337fc4f78e4c8d7700043d686d70e961d0c41e81a302ba1aec2158a3d13764204338907c8d77420c6c682890326062a34ccb330d3238041798e528d332ccc00d86990f8e0ddc8d384091cbe27bc70246999cb627bc701467580021eb433a82f308122c0c8454675a11228f48b5460b8e2e22621dcc0b3013d02ee05d82cd003607cc18e83b9017607cc599867516662ea43d682cd03e6134c30540418346187c0204675a1a60bcc8668641209d182e72c8b330aa201048f486f922de28f484744d38f021ee222bc01b0dae1ce4512931f1b110c7636b8739063a057443c800519a90c7651280051c910c5651287368177134c05d88010eed02ee33880bb09a60ee418a84570c16057433a820705120c7233acd3b03261e54822460b9ac620dc82d44578eba35a40c989b319090c563ae86f90ede022217ec37725ed02ee00d84d3062a115c40080bb0d7e1c4205dc01b0df202ec17e87128a3f27548c542fd83261dd40c989e7034645f43a582fd0315115e1dc84d30eb50c5600d84d3062a115c400873288af19c434c91e90d750c5626983b90df21a6440091030df21c4c1f3813f016e19d428f88590d52075c3058a2907361efc18a84570d9611f423b92e08d3319c404488890a26389a343c5250002081c35590448c33102438144d3966615441dc84d30bae478c3ae88011366440c85086191ac902ee09f80ba89a71d741dc86871002134c34c47958d56102439d8703027a0ebc103905e89a72ccc4d98c691366321420484d30e051a663ae8b330d321aec82e86bf840e45f235dc7a320c11a6659985510df2440c850875d136604fc05d8619881221cc3d687810fe226ec1f783290ec21aec248848f06f211945b586188d0f2ccc32091e30d0e1a642dc83af17691a1e3208b3307721afc3e383770d0e) (q (ReplayFast.packedGroup 6 0x22648fa81ce834b00540c989e703461d0c3a58149031607948be4029827e069401483e9084607cc5418457199236a400a885a88af125c75044239c16125c74c43e9884624d440a83d3096600a40d280a907d207cc1d2812109ce0e2c6d98bb10d5619c476b43e9902a0e342598dab07d23392211c029034a02140548e6703e639aa1f4c193072b00544f381a307d21d2c07d85cd0315069604281a5032a0e546a681f31aad0e5649a881503260e540f98e1503e6144c86290cd09da0a6a1cac3771c16218463441a58052078c1ca893506ee108c22b81f319aa07cc00c8bb10dae463c3558743067e36645e481a50ce2459a22bc1e317ba332c00c89b30d0e1dc43e54423832600544d9842303e630042898899194e2ccc34e4423832600544d98bf71762144c3558c7f166632121f4c01903461bea1cac08505fa07cc682837b8326005427842fd99f62a743f48c1a832b3c440f98f1a8053021417e8815126a2bf41c6837706f607cc0ca8d45032631840148b0e86f7315c6fc8d3b02b601540d1931f0dfa25e217ec37b0bbe07ec0f982fc8447144c111437b9e1207cc78742fd9b92177c68285131e92478c7a641fb99f6370428981fb1e4d088e7a686411e9107ee8f18f28832b37e40f98e02819b0054661408584460f9c0fd80cd0082006c14489ef17521b5c3c083970eae10740f6821d032a021422b81bb868a06ec96e422387ce03340fd82cd008234447c4887313de0fa41ca818e819b07ec144804105fa033400086d713de1d5c0f6821d04450bd62a8837b23d2152445c8fcd05ea26ea1bdcfd71fa22ccc3a285ef1fb5088e17e8397083a087e0ca821f04623e4c2118fc4843f3e5c2118fc8832b0654118872b041f3e4c3558fd4832b3e5c59986ab1fb5033602080cd099e3e220c7c37b03e647a47eb40cd80820bf40fd8475048e2eec4f3874b0eae0a2451e88e90346062c0f58223043e03340ca818f0d56083c8fe9213161a2c4453c8b0488eb34440f98d1a86f747a47d342fd8026005c66241fb808207ec7bd837b1a1a3dd400982fd1efa108e1a281bb025507ee02081fb1f1a02ac1bd81fb17522bdc23a8041010b3e4c0428f9683f7108c1bd80411a2a004c0fd8fb9068a06ec009812a83f7108c0fd44d3868e223a211c42306f602ac0208ba90f1a1e0457b87eb08af3f247e28085810a47a435492f7075e160c2d3442386f6010400d800115ee07e461e872b0d5630ea1bdc0ab00820dec1668f7686f702ac166837b08ad0fa66178fa300364bdc1bb8954872b1aac472437b86f6010400d82cd072a3e8c97b837712aa30ba1cacf9f03e63f121bdc041059a3e7402082cd0aa21be47d188e506930ebc30c42479baa07cc6ef41c59eee034e0f98f808157071405580411f1902ae0e280411eea07140208dd3038a02ac12380411a1e006c36b874306f62b7410e80410692177c7c980d31f2d0d2636b874315ba1b4437a80010f1a1fec002842b0ce6470c92a8491091e0d2c1a48a9f019a1c721bdc0411f1d07160558247038a01046ec8fb9068a005c4b38a07231d07160558247008207147be8dd11a1a0d1400b8873119a1e047bf842b105e3e1453c8f82838b010400d81c51bb62a145448cc502560d141bd837912ce23342798395083e2b420e2c1c51a2e346c1f4878b12a21b8468f822119b90fa668b85df0e861fbc56e821d167608048e48ab9112a347a110cad323d1071600d81a30bbe21cc41480050f1a1e043a1874b15ba08740ff8b3b0502062c0c680cd038a06541f48ab909a62c047e4867324aa108c248848f06820882269c12b12a220bc1bb8fd10aa63f6a17ec87315ee3e1439582fd1f0502ae05580411eea11d62a880410f361be2055c247008202ac7bd81fb8bbe01040fd40ab8156343443987ad1efe15248f48f85085626ec3388f828157177c05591e31bb902ae00d89d70bbe154400086d70f021fc43a1874b034620f456e8155043a07fc4798b3b05020a5410082110316048c0c680ab0df2170444484090ec217cc19f857e81573f347ea85490b8e02ac2cb4247848e11d4267c04103e63e4a23ac24708af01047c442478082091c213cf9d07bb07cc7de4247848e01041ee81f300823e041f4c01b0dae1d0c1f48ddf0d92461c36b87ef0e862b7410e8b3b040200147e28fd50812148c3b043e991e6087456e8dde87bb006c7cf8f771baa34442ef88731052068c7d187f10e861d2c56e821d1f4207fc59d8281052a080455c818b1f4e063444a8fa5062b084c2de8a3285fb21cc35542478082091c18a8f92848f010412382fd0aa207cc7bb8acd0df10bf600d80411f461b4c000919d05fa3e0218ac1f31f110bf6599864109a63f3a123cf7b0bbe07ee8f18fba83f30d1c31881bb940e259a069cab903f503462ef8247052a07fa062cb5b0ef102ee5d48396816b08a45174085a5ee0ebc1ee4041808202d404280bb1aa212b41658d568177010405a80850176034400d8ba90eb61e0469f82f313de03146c18d850e5635f2068c25f1aa2097c3058be0818b4b7417e8d80810b02d40dd80851a7227bc23a4085808200bc05d801b17521b5c36887d915ee1d5c38f808503f20a2406281eb03da23ac1cb82050446101421383e901a21cbc06941f9a3661bac5ec8d4102b60d1c297855f099e0032042c6ab03f2) (ReplayFast.packedGroup 6 0x65c0d29046832f190428990aa815702ac0cb820f001e35ca107c00f010a35bc36486d3230e46743dc86711aed065e0078085032e38b488b820f20ca19c488d82070a4a322a107c513039f190488a41978156003c04286c90da6461c8ce8197039e1ee471a81fb8ce238c20e7c1cf034a41a20e7c6d3233a1b248c388ed081219c40d2906c832f003c042873d032e38bc0e2c6411c61065e00780850da646740fd83ef091e003c04281fb108a0de43649187064e1cf42ef86d70e86071438b86d3233a26ec23286d70fde1ce48be81cf24f2065c50e878e83f71cf420485df038b22bc2a340ab801e02ac0e290dc839f14944488358838b0214369919d07de1024870867121c902ae00790dd010a1b4c8ce86c9230e1b5c3ab874b0922123c70e8b6116ba357c05590570116438433890e5081226ec239876106520f1c23282de8157064c44c81a30d19021600b8906801f097c0074043844e2772020c1f316660d4419e400f8082003c02182cd1f3a3454619801503f23e32021c00f008234546ec81a3010a010c619805501563ee41a6815f14bd02ae020800f1f1a010400783471f7615248f48fbf13de08a4775846710dd010e020800f1ef602ac02140858082003c213404395fa3baa020c00f008212cc40a893502f2010c40390bb008212cc40a893502f20ddc02183a9071a201c00790ef0f663272020c25f0082003c78a8041001e33fc0c980851e4a0c7460f4043801e010c0e28815126a12cc0bc8e0f001e010c0e284b3102a24d40bc8d51001e010c0e281a50966205449a817915fa4122021c00f0086073c40a893509660e341bb817903f6083c958821f199e36bc71d82271666170c720421f902a24d425981790346006442d81a519cd083e0078043039e07ec49a84b3102a05e41078815126a12cc0bc81a51ac207cc6c041fb926a12cc57e881502f20e34749870d1bfa068c0c7905907d241e4219822f0ffd073e020800f03f6073c10f8cc3002a1d6a10fc0190eb5073e67f81cf1b8507ee12f8f25010b07cc7a04043801e02140e28815126a12cc57e838d06ee05e495887b318b632645fd8019034620541c6893506ee1ecc25981790656020c1f48b3303f6064c64f820711ce04f4924834306821cd439c840b22f646dc8bb86f70666010c5e4871d09ee2e7421a41fb9b0a360c1148b20838b010400781c504be07ec6e141c58082003c0e2825f1e7d0716020800f04be33fc6e18f0d0a26177c8f18f3c810b003c0428815126a12cc1c683d302f207141e5838b09ce038c06f828101f638f40d180190d9d071600780850966205449a8179038a083e70f81f31c7d07160078085038a12cc40a893502f2083c0f9829b09da1bfc0d28d7c841f003c04281c50966205449a81791ac2144c87583e9166643cc43e8a8718f907162598815126a05e457e9059031f07cc83b40858082003c0428dc3031e3702042c00f008202140e2818f03f7069467f41c5801e010479285dd03f50216020800f010a3c34784818f895a17748bc408584be02146e140ffa38228ec21e8449057502167928cff03e6088a007c00f01fe063c0428807102a346c1c6801512ce3e4c1a38c38810b003c0428ee5010a003c6798015000223ac2e78eee831f003c0e28cc50032063a0e2c015031f003c07f818f126a0ddc40a838d06561e1420e842b038a374c6f192b107d2376a0e2c0ff0dae1d0c000800f15ba087410f418f801e02146dc8ee5001e02140d18cf3002203fc36b8bb1000a1d0c3d6878102aa052410e8eef0b9e2c0c77a82f514f23bb44178ef281ff03fc00782fd102a201c1d48fa281ff003c23a82fd126a20541c68afd0966003c00a81c501fe0e9c12386d7072a1d0c4008bc9031e3e9c2c685b481ff003c17e8afd126a0ddc0e2801501fe083c6e98ddb12aa2fba107c9e7041e1d0c2f28bc912ae063a07fc00f05fa24d41bb80151666083c6e980ff1bc1083e5d8820e85fb003c0428ee703e63bc2014c15b132d003e014800f102a24d440384b3071a0ddc17e84971aae064c00a84570d9248ac378924c892f0ddc3d98be706ee1ecc00a92b10f0a10ac65c879123d1115e00a8785085a3a821bdc42d16e50bf60078029102a0ea44038d670052003c40a83a9100e064c00a89b3190502664d580992461003e04282fd19f20dec67d8bd3068e056c3058cf70f76003c8f48d0886f707cc68242fd8052021417e801506f6000436b8f19072e1ce421588791e363c7c78b83af0b110dee00a8193063a00041bd87ed18410dee00a800103f21aac5998c2685fb021417e81f306f5108e0c9815b173e20f2196c15b06590fa649a881507a612cc8f485490716156429385b5077d00a6211893506ee20541c683e90052115c00c8cc90f662f3a22bc7850856003c8f48d5b0f662faa211c08507d2330c00c86d70e862b7400791e91a1208a437c8cf687d3108c40a84b307d200a400a838d00021b5c3c287390856069443c84571c9a3844355810488af069422b91e90e56152444c8559040e16d472c44579c320474602442387d202140c98015034a1b5c39c88791b8a2ccc35f8dca87d30fa40148193002a20541c6896709662bf41ca925e87d3021400a86d70e7221e40e78dbd1b8a177c8f18dc6839f005436b874b0e86064c0d1800515ba062c0ab821d0502)))) (q (q (ReplayFast.packedGroup 6 0x38a09ac671222d0256000878122fa02548c040b189c202ae33d89b10d0100e6055800f0162002417989ef007207f2055c00f001202c4055801b026a1b5c39c8743045904d600d819313660b7c64540ab801e02ac83540b182ae078c0078009043e006c14489ef05e61b5c8d9874b0eae07ac10080b104e609b40d2858f026a0502139c9b302f614ba136c671191d08b65ef83171ae502c614a80b10c2244d210fc15703c6003c00480051596087c1168b3305e63aec4ba89ef227108b600d8c7b21c226cc2dc82f3031a28cc872421fa25626d414a4209840e147a0abc209001e00240ab801b00021e348d9904720d631640ad82d30b1e41ba0abc00f000a0824823905720d62ccc0de891b02ae41b2105c42b085a3a8a104c00f0012006c10f8641191d055e20e833f0e01047600c802d8daa2f22002c00f000a002401681571c1a082470e8ccd002a04745fc42099c1a0824717822d1c5a17742589179041508b666688790e7238c43bf87ab0ce21ee471a420984123332105c0a91b59082600a819316661afc71a41c582861ce20abc157005900e62a48351007106d686e835121c1055e00c86d70eae1d2c3a18739034620f40a48ae7026a07940c541438efe1eac194832707da0fbc27584c508ca0f1c24a40e78402039a016c02d001e050c6fd86ed20cd050e0078005001226ac9188201043a28440a18e2e806b13b48f3812d094603d4071402d801e0014004802d00fa0bd2016c00f000a002401681571c5a37ec4d592310532080410e8e33101205547188e0d0e8a0cfc3388e3505921d7c01a8dac82af00b4007815720ca1544835906911ba068c0da41bfa4360b220dac32b027e47a4599906f085606fc0e281b50d820e341968c58838b074c1898a67122e1d120dfc5210ca6155c35683d30775055e0078005001248c410e814380321682016c00f005a07146fd402d805a003c00280090286154446e41438a9615242a28551001e04fc4d59231053209b457482e701561ab4354825b132a13b48f3812d09461a043f380e2805b003c01690650c82445a016c00f000a1be483591e9166641bc836802d1d2206fc0ad8c58805b415c599906d23d241bc5968b2909da479c00c81a320d216e4445812d208e130434984090b2a165c1bb818d0652492469e87790ef6082410591770dea05240a2802d045a055c06040ab8c8244aa01cd1e9223900160078005007202ac139814285ef192428a42739c1a177400d8222844f1774111c347000223343c0841d2506196210fc15b0dae1ca4292421b85e638d2055c039000a003c0a18e1d0436087c111801b0155087e2ee8a0d089a0fe438283ff1c5e383471b830f1c69086e00780050072051e1a88e30828700e40078bf8815736b471784371bf502161e6870501d21a2c10c861680af086c51f404398f6015c6064039802e00140078143008602148d99177043e056c0a3821d166a4a2437580010f1a00e4055421fa36645dc6468c9102ba1c6c8ca9289181a087425f8c94810b005c8d991770dd600043c6800f010a056c01c9289028e2cd410e80ab9d3642bc25f90b2810b003c16f40438286005c002800f008602148d9917702b64a240f185dd001e02ac2fa8525040e087c38d88690e0a1b1a10fd1270c664492055c5dd001e087c05590e3089e2acc8f48a0f158d021600b85dd236645dc6468c7b0e3617d460640438286001400b91b322ee003c021815b25121b5c39c85dd044e0d4402b800f16660d6c0424227a1ce2d1c139820721c9010e2ee80170da61d5463d8057181a010c17d841d0e0a324a0a1c005001e089c0a182f586a241a20a1c01705be056c8d991770a4a08040a142df86a2323a113c0172366089c8bb82d982b620f20a1cb3b043a050a113cc8d0e7a316210fcea70e36437a055d0e70156437a042c2f312b63aea01dc65b1386251c31f40058076003c7168085001e00ec1138a19000a41944f7821f2239001650c8005043f46cc88b91190a920b7c2dc8b150b1d001688b911d1432177c00091b30da21e043fe91770e92446417b90a9043a07fc0d180050502062c04ac155062100ee0428095001e087c717801b02ba1b5c95b803a843f38c410f85fb1c6d087e2158a9b152e006c3398785119a2c1c0acc491091e0f0c235879c812b0214007809502b2003c10f923f0eae1d2c3a1801723660bd417e82d90b1d0bf6376912285eb24e4833421f843e48fc3ab87430ce2068c0d2861f20cd05660078085012a056216fc33f12ce23341c6841d117e15bc0e54159a47e1d5c3a5801702b2001483482d982820a2409a81ea82b32eec3c6923f0eae1d0c0028add02aa08743388159052a16e43a28231117e0c645324295a0d6083e179913282b3069483582d920dd02c689586912265025600b873d0bbe48fc3a18095000a2b740ac8157043a448c59d81ff04020a548be818d032202c418a820e81632e045be821d224a0b7c89386a901610b7e5dd87ad0f1a005c3398ac5160608b4248848f071e100a16cc42b09d20cc204ac5df002e190404a8d72844f1bb488a422380361cf4717421f802e1b5c3a1820f927244820fecb33225906968c882f32271065e57481fc815705749444085801e02ac85680ab001e353c055800f010a065c16c8641166637dc70b82070a4a2fd20cbc0ab001e) (ReplayFast.packedGroup 6 0xc642ee801f001249fc258929b016207f214ac34f03f90a0e0f9909280ef219c8ec406580ee165a02bd1230c9244ca00fc057003e0194089c1f31cb9007e00f80570226003c020c1f31fb1007e00f85e100ae0a0c02091e3051f07cc8b4428380ae07cc03291610226019402b81f30a263672089c11300ca015c0f9903e833712bc42b418383e6435a089c06500ae007c511811303e63b6a089c31f0bc20e7c0f98f5680cb015c17d801e80af007c03281131bae3edc2ff8e750306015c7b285ff1cea01f400485e11f6a066c20e8764830701f418f80088227044c71c811300ca007c2f0800514d247dc11b82830226007c002818300c9044e00f80650226178414791e322610a3e147801f00ca044c89486ed203d0a3e00f8065022617845348451043a10742ff8ebf13ba0a54004411380fa00e40048017051e3fcc14f901d00af015c089429f8d9200e437c9017124e0d4480a80d918890a3e2f08a6923ee08dc0c182838f3e2e8c24d828f0245060e0c1835b0df1060e37c860d06f1019600f85ff003e0194090c07d226d01967d8800900ca44dc05ac03920310196719801f08a210742f08a69043a277475c401f803e04840f98f7900ca3f9401c907080cb04840f9801f016a411c83881f31bf600644cd927f0c1a11140c1806520cd060e94d83ff03e61c2462c40b5824207cc00f8a0d20de37ec00480b50ca241c205ac1f31d2241c400b91b303e6266c084841d13ba0b0410e838d02a20ce42b6833f20ce0acc48c401f824207cc00f8183024207cc00f8a0d1c6e02d46d6822b1c7207cc6eb88651c6a170c66640b5824207cc004801f016a060e3288e38816b04840f9801f1bae38e40f98dad03e6266c56f8e370456042420e801b051249f4718831d0ea619c471787f5121e38d200fc12103e6007c05a8e7503e619447db40b58242007c05a81e703e6407c1418207141a44f45438c96816b048400f80b50032060c328851b0505060e00c81f31d7e219428d8eba816b007c09081f30012005c0c181f303ce0a0c80f8207141a02d489e41e783e61944194418383e60024144801703e6146c36b828303ce19440c186c6850707cc75f82a32275007e09081f3053e007c506808303e60bf4141913c85fb08ac04181f3003228bc103828305f9007e7db81f31f161774258929b003e0ffc7da801917622a4c3c08281064e1a0419f84e106790bf6898923d22750a7e09081f3053e00240f98fb703e6266c0848adf083a3ed411589dc853f04840f980090242283414f80170dae1d5c0f989dd154e107408487651336174c89d429f802e1b4c39081f304560d54179848d079a44e2090c12120d6097c8494283a4fe12c494d8445072904860908e3304be3972090c121030b3ec412f8fd8824304840c2825f05fa3b6a0c2c29f1d710486199812104be28348b941218666097c0418283071a0e641d2818502423d5a0c2c0170e2a06145494333a26e283489a822b0bba1d9420e8445003227743018009040e12c4899892f22550a7e2268acf244e0ef4427829e85fb113456786c5244e0e9417e84af06660b3a14fc8310a1e225a090c4af10a20484273829f025a10e41fb439f90c6151a1cac07b02410e1e25783cc86bb245c2bc4319895a17742a38adf23821b0c22280ab0bf20c2418c839906dd0ca673a80391d0d00166f580051bad0b064ee89f70e2906e657781b902a107562f081ff125227d423d41139336177422585ed0651015e4cd844b09f2015c5ca839f0822044a032c351069e0ec4096838706ba16fc1f285ab03aa019202bc4f90bb2112c1fc84d700ad07c611b824305ea048c16081f086f3145c209850886b7153c2f08a69046e090c228843913ae0d3c09183b10b450a562f08a69046e090c2288445087217fc57c8123155a0e7c14a40e9882e1c1421c85e101d223cc10c89ea86b3064c4fc433d86760ce421c83b08667121c04f432da3ca422a194c5d9062a0fe218fc4511412107410e89dc863b1544178888913350c660f986e282c717740b1428786560a1a18bc54d0bed075e35481d6820f15a408343158bae1572137c26f0aa90c463418ab4861f074c44342fd8ed6489a089c2a702250bee0f983c085eb47dc55b42e789fe108211dc3f309f9049e2ed823a8183049c06042df8bb2283a0fec43903f90a56096849d05290b260c98208852b03d40904273824606ac2de87cc832f177c0cb426785120022116c63b0e09087e2d28696829312c40a4929a8133267c0bd4039864602640d28039001e064c00a89b31919069600a84e2830719c475b40998072003c6b840438306099a01cc039000a003c04c927f253601f41ff847710ca010a0a4c07b2455010e1a781fd083a05240ab85dd069e07f40218c6b1926081c0d2404398f6439410380428293411c0a48c5883fb11142f840439026010a0d2c41d0bce0b7a021c043150e21a20a4c07120ad026600780990292055e0ab82728293052400a8bde82931b5c64787390eae19c43348ae68133052401c800f034a026482341a5801e31aa0a4c039001e05240d28c8a8293052401c800f013234f400a87e882f7043c18f41498072003c62c89ab2462080410c821d19262024647815502921dfc3b0833f0e8a32420a4c7390e8604f40bd8148834b02648324157830e06045d24141a49a)) (q (ReplayFast.packedGroup 6 0x4a62021c453008506f61c681bc866f120431e4333868e2a52194c443108d0c7620482fa860b21cc57b42fb8ce23eca173c253015a1db457786850b7506f600881bc845f3f641178f931f621b0c8e083ff083a2da47e683511f890b8e940800882e724ec95e8172854712bc1fd83fd08ee1174283890c841b0fec1fe807b0822083214fc21d14110a4e0d08b988427084c0b2422f9f7a08bc7c98e7b18720d1c14f86cc845f08bc7d8427995fa3f62117cc391f7a0a4c7788f93068e006c13c822e852730e4149838d054500968d980250dd60ac620e827485473e4c1a38967053f005468d4293902a3f6213cd1b3119a1bac20e842b1fae09d612983c50ed909c62a491c6849b205449a838d06ee1eca110c10f24ca211a10cc21d15f508461ef85111325083611d845d0a16037a0dec05512ca46ca064c0151a2502161ce837480b7016c02ecf9b1ec6003c7d4405b80ba3de47b2805b1f163eac7d68fb1068a3ebc7db89d7010a034409381230b7a1f3445f81a103a206ac1c68937037a28cc437821d04f102167d683451f6a19c42158bb31f65016e7b28fb11f5e3edc03e8085041a0324354821f05be016c1c6841d087608743ff81630fa503260428fb30bc23eb47c5834501923d92106c0851f6617847d68f8b068a3d948f480c99f6a19240648e75081e19847b28fad02e2084461840e982be083202ec22f01d23d7c5138f691ec208647b38f6b1ee601743388f6e80bb3da43af8e6d04423dc421580870c920874158805c84333d843838f7281d3003c7c3800f01d23f2c7e0824d0baa3e644798219043a3f4c1a28a790a9a3f7c215895114821e241ff856a849b003c7e08fcb1fba3e641a28bb30ebe10742158e7f1fbe09342ed88a881d3003c7e5800f03363bdc7cc8345003603a2134c2bb087d08be7b6800f1fb108461b2815f12f907f6216881a83ab0d1407441bda46219dc10e8e75085a02f20bac39d02170aec1b840f7869a2332074c6c9119a461c1b440db87fe1b0a061c377004101962dc80650c8502c62e3920e813729c4067407f97621e02035c671225d018e36d87f080af021c71a404fa25606cc89b404b82aa29f200fc04b089a007c6c5804f003e012c22681bd226d013e328804b941a013c00f804b0bc21d940fe844506be0d3c07b83b5016201aa027c04b003e013c1d480c30c5603dc92991fb02e9013e027805700c644f202bc2a3009e007c02b88ff2269018e01c8fb480af0a7c80e404f80ae013c00f804b0bc21d940fe844500c6084402585e100fe1d9202bc04b003e178402b804e80ff04fc035404f80c604fc025801f00fe0ed448d81bd088e0dac1f183e1088a026c0ea804f05261ac42d3404f8216238c027409b8096007c48d844706d60f841da80e913ae1be42a785a70b561abc0d58929033219b4990407f80c604fc02585e100fe149c2988533069e21c48df80f7059e01ac1a9407f8096007c0748063013605cc5ca82e7082209a4096833707b6494c03f84bb045e0c6203fc07f133e036c086409b803e107421c8445025a026c92983db02e9026e02580e900c6026c89b822f80723ecc61c8e75045e1e647e2409b827e09d417d8f8f1ce212f47ca40638096178400f80630eca11140fe809b04230ed407bc5330bc2007c43883a0813703dc031831d0096007c2f0876503fa01ae299804b0bc2007c4388415237e137404d930b03fe042c26f82a100920c14035409b84e2026c040821104b60c14171806b009103de031804b003e17843b281fd06be02c65348077048603dc058431d8096007c2f08056816329a411b826f15da048a031c06301623dcc058801f11fe0c72058c06301623d940588063003e23fc7d8406380c60a7e0f9825f018645a2031c063203e159400f40638652012c03e8905053e178400f88ff00c6151c0488c91224644cc10e835702ce1872194c31f003d018e00f806308a10c7e8568ff314e242ba031c41300c6145a18ec2a3226d0bee01c8d7b03260bea18cc0391f150bee89484891d7d0a3e1479130856700e47d740c3803e0ea448680c2852b081c81841e78ba6105c33286128097012c151801f05f60ed40de844503ce007c14a81bc83cf44c4084c65305d61ea202bc2950ec9012e02b82fb03e6012c8388109007207cc7bc410983e63f92025c2fb009604240f98ebe821302a402582fb00ae07cc80f404b85f6015c02581090152079a084c01f12360cfc0f9831905664a6c17e83ff0502042493e87570efe0c9c7f9431983e63a1a159c01f03e640740f981bd083a246c19f83b5202a07cc80d800905660a243a9927c80970bec00f81bd088a246c1da841314a2219402542fb85f6424c058906a85f70bec76d80b11d710bf625888bb25350bee02b80a9203202c481f410981624072061c3710bd20e0425283a08163007c1d484ad06e9015e00f805701620ed457880ce81630a8c83582a31d72015c15180c3016e02c489b40c3854644d415180090512006c5494057803e0b3400f88ff20d6007c47f9135003e23fc75c8057003e23fc89b801f11fe177443291232266030c7d84057803e23fc75c801f11fe44dc17d801f11fe002414491350bba007c47f822b24fa1d4c3fa85470212107402b8624818708ac59187530186151a17dc6710c72007a160c0150dad0a8e166801e8163) (q (ReplayFast.packedGroup 6 0x41bc83682ef18b10676338802482d70294023906a82631bac8bd83470d120cc41588e9081e702940239068815b05543b640a5808e029407980ad026227cc0aa92ab043a00940048f9b051207b43a8918d0ce24394103813a8223089474c40ad804a03cc09880ad019706c43f289f32556175c12887cd0d52032a056d2ab03621f944f981110092077c18d80ad04b104c6052804721c503ce052804721c1032e2de885302622932056c5210b7215243358597100a1652052c047014a032c05289f3255606c401280f3015a175c12887cd0d52214c07ac695146102b60fe80a581e600940528047015a0024338820e815b03cc07a8047004a19c42fd80ad215e0d6c899875f1d7103d60798047004a44d48578c9105de06ca079c047004a03cc0d889f301ea1aa404989fa81eb07f4065c0092556087448280ca81e7011c89540ad821e02b2052c047004a08bc05280f5036203cc3e685bd0f4104460d8811081e74aac10e81b10fca27cc0bb85bd03b216ac519838d01e503d611792ab043a06c401285210ca61aa41c6867101e73ed44678fb2814b011c7d740938ace47a2023c0470126095483b4093808e024c12a90ee8127095402380a5004a024c33880f5033a081c079816a833b450c85e8d83193e064c06f416b827a064c6be860517c103d659980f3110204f40c98d8081e71ce485d84d31939037e11a89f8812709548a4408583260aba03dc00115ed01de21587f6808f03cc12a8025008e417c12a8077010a01ec338910880f70954880407784aa428a023c077008e02dc12a904f114207e46304077808e03cc12a802500ee19c403d4085840e15d4355407b80360a2403d81f917ce0b2465b407ba1a60b246ab4077a19a006c0fc8cae808f011c0128255210e19c4827807b1e1e12cc49a80770706021203dcc61211e1d9c74a4077833a094c1944047804a03cc12a80770ce2011c03685d723c63c6c6128f531e921d9c103823280db3c6c7aa8c2505de3d4a023c67104aa12cc40a8935071a0eb415d80470bae47a48f180330b1a1a041408193002a08240498cb6808f24d41bb8815071a12cc0d6819d034e011c22d80e501be0a04098806d00f603d41b2848b04fa4b7a07ac16b0cbe0544245821d067e07b43a9875722f61dfc39381c9064a3a8a03bc2551e9a12cc40a8935131a0e2c29884d501ea037c915804700ee053c0a9808102aa087453a419d896606b40878989034e17240984111821e0442079c255047d035e29d812281270bc43ef915c80630ffc32c402581ae009404982cd004b00c401280f313e600240aa8fb700360792079d137004b03cc0188255033a3d5c8868339071a006c42a8cbb1db60d1c012419d9eae44346ce830522e503ce079819d216907960998d7a833b067434f8031214e3c8486d842b017506760188f99033a44dc95589f3001208740aa9071051207b43a8918d263e35ea018c03101e70b3404940318062035e8a98255223d00c606b8031226e27cc0aa81e51af500c606b80f3006107a687f92bf191103ce0a6869f033a07a40d380f304aa4434110842d0456368c5f682ef1b4108ae00a87c08443304c77082ef1dbd07a612a814f02aa36740f2c0150265067612a90d681e71a2c0ce88f281af035c018814d1f163ea473f8c3f0192271206bc2551fb100c6018911f006209548a940a5845e3e72018c031013644dc16680308127026c89b4031812600c4831909303624aac5b88369043a03ec74b8355091a0b2c8384093806207f48494031812608842468031014a03cc0d892ab13e60da410e815501f6035c0f2820103d21d5c3a8918d045604ec1608d1084570d542c38e7e83cb095425a853109ae01dc04040f384a21acc886848d045e08f4128848d0c9e14ec11d812301e6093c76d842d07e21eb43ac857503ca08aa127cedb085a0d548cc80fb155d029608785c904a62dc405280ad12d2107407983f101ba1eb414082b7057a1d64308822b047f08bc7d1422ba31645c2110c1fd221a07f40498221091a08aa11ed0d722c2230476d422b83fa435c11e8edb0f6e08ac1a38cb8847b3b6c216836103124662110c0310442093c11e810f091a08fc14080dd01e601b409183f5034e193c20e880f22c20fc41c690d7068a18ba11fc21d233210ac8b941fd836206b6172810f06d1024e0fe90e903fa0b6c0d6825107a203ec1af8093226e06c495589f30f4208fc10e830d03b20e341d1829d01c603d41c2837b02aa08742c3913109f61b1a049c25107a203ec16d864f0a76048c07980e305020adc15e8611226e4aac4f9821d02aa07b42c387530e16024c363435f84a20f4407d82db045e4aac10e8e75085a03244e641fd835a09441e882cb06d6443410e82cb04a20f4407d82db1db607f41ba41ad85b60b940d681b1008e0dd489b42db821e262416d83d08063140401842e582a616dc1728368835b0f440d6836884770d7c11d89c286d7054c023837486d301440248773029d02b6056876d0b92069c0bb435f84a2193c29d860f024509664f981b10f4209640ef8a2a86bb10ac1698a8b2185067611b819c86a70d742bd4255875e06c41a992f6847f094411f81530fc209521adc345068e323219cc37506e2136425c850506710d56216874686a70134203814e8637039418d80de867b12e419cc52b075a) (ReplayFast.packedGroup 6 0x2c46ef40bb8ce23942058c04f016219c40f98e50816307cc70a89451cb1013e00f80b1009e04d400f8fab003206ca027c0b1009e02ec0c2c6711f5d02ee058801900021b248c387ad017503960cc82c510d627a205dcfb30f723e2a027c0b1009e19c41368b3300321b2437490ad1ae61f14890404f803202ec28d86d70d921ce437480e50aa235dc027912d11124c7c8f482aa81cb42c46bb87c5224902c600f81f301623ef405881f3003e03940b5c671229103960f981ac816302c40f980e50ce23f32072c1f300323e4c55d8fd4816300640dc851b01ca2ccc2a880190dae1ce40f98d9903264c7c4309165111205541bb8151029e02c442640e5803206e436b875703e605ac10e81ed05020a2407286710ba2006436b873912be117c4fc8f4881cb006436b875703da0a0428d81f3030a12cc40a80e5071a03ec4138d98837307cc0dc8b33196e251463941b983e605ac10e81b9196e19c465741b9928a170c5ed41b38a36446a0d6c019003e146c8a741858032146c36b875703da0a247a9416b8372054a0b4cc570a82059c39180551a75052600f8e351c1a251471640bb803e31ac6458945192502960088c7b21be024e37387c480d3009402380a5012601a412f906a814b01a4052825520e10296849806980d2011c012825f014a0024049822f004a024c12f912b06a205aa052c02500d249fc20e8047012608bc12f82fd050247a41438193002a082485789f11111024e0d889f323d21f34354809313f616bc16f843b02c501a603489f302aa4aac10e8255014a011c8988a790b0e081c89d4069a26e011c012825122d217641838499094a05d4359853908760cdc03440a5845e09547db4047814a011c0b480bb20de00941a89067003e415c91e906d20d64aac4f9899b043a055410a9046817702940238025029200240b480bb030a4aac4f9899b043a055414481ed0ea2463498f8066830b0094052804702d20d4405d8149001205ae14491230ce244cc17f8c90829300940b485dd003e05aa05dc0a502d200941a88047003e3e6c7da80bb1f5a4aac4f9899b043a05547c588c5068a49ec44e87d91cea1d640a4826703d905a6052804720e202940238025003e06140d892ab13e648f41f581551f6e43a489d8207216a44f40b49128834f44f4874912914063afa0c2c0a5008e44da06ec10f01b9011e012825f008e09548494047808e06140128255003e443412a82071092435c0fc8cba830b009412a80e1a47a45c2023c255008d02960709069030a27cc0aa92ab043a02943b180e11f5d0616070912a814b0294070912c82d712c40a4820c81c3009412a825f22d102ee1178f9a814b03840b580a5017641a20b5c0a5004a05ac0d892ab13e62ccc3f2821d02aa27ec2c38201079a19ac0f3416b814a02ec89540e1814a3ebc05dc9a1004902968b482552261011e0c28025808e0b34012809b2231009602380250176026c05280910d3e07c40d3814f02aa190416680e1009e102489a8c912622448a05dc047013602ec07082cd20d6251402740e1808e0b3409f831e8177011c04d82cd1f610296023809b059a44aa036d17f13f1011e02380a50176095403690dd004a4cac12a911d004a07042ad825503623acc7d587a10b7a16ac1c6891103921e0a065c34509a6059c3eb927a814b02940369118814b011c012869f0bbe029205dc0bb00da095488b40bba29201b60368025008e02ec07089f30196070412a869f21ce4aac10e855b04aa3a9c217816b21ca021c84d416b84aa437a070c025008e02ec07086f90a9e27cc2ad851713fe0c3a070c0bb13e6011c0d680248177011c03680e1017503ce204860881c3009433890e30d3e156c757910b15fa3cac884801b084a428a05dc06d2201029653480f303e101b6023869f004a01b44f992ab04aa06c48fb80a502d606cc0e080e10d42077c2ad8ebd224e42cc05d913883bf4aac10e842b0c4e1fcc0e4d18d13e605542ad813b040226ac18782f481c316a407088528383156c4f992ab0d3e47dc32785b90a9209bc17a8695057e165a0d9c025008e0294036869f04aa44bc4f981552556087412a81b1085606cc4fd86a10c4e1fcc8c6931f1ae506ce4f981ada556156c34f91f713ae09ba0b5c9f302aa4aac10e855b04aa06c434f85170196193c0f089fb0b561a841c6816b036606b42168ed2836704ec10089ab1da6241442a41ad8e6a45ec8ad8a8b196505ae215862723121fea05dc4090a3901b6023869f014a009405d806d226a19c40b59123226619240e08c9080db1a7c0128afd0ce201b47aa801b0d3e43540fc8cb880db2bf434f807b003601b205dc047004a02ec895419d93ae048a05dc69f22ce2bf421580bb1e9905ae34f85df0c9e07c453440f395fa069c2ad830f029d02960528f9b04aa3e8a052c22f004a011c12a92ab0486156c0d8932b13e602940658e7501e63f6c7cb8767187903ce216821d045e275c42985a90b561a841c6862711361c9a065c5170a9a1a442de84a0814b08bc12a8fae808f011c052906501e6011c05280cb13e60554955821d222e06743b1911a81e702940238faa819702940239118814b011c01280a501e605ac0ce80cb035a415a065c9f3255606c42eb825116e21f3435480cb0b72214c2d78695076e19ec25b85310d960c0a0d6c19d208e))))) (q (q (q (ReplayFast.packedGroup 6 0xcac073806d03060d4482680310d85060e2fe904b1a820c9c08dc3ff0015039e0c9811b1a8e0d44073414198aa317c63391c10d860d4420e83ff16d23172073cd41006604cc34b8d4880cf006c02f804f004e38146fe925f00de37da013c05f009e019c8248c5b068e006c5dd87810cb20ffc69f800b8d921bc437480550326226401380e70015019e00d86d717761fec3c687810282060c0c781b500362eec3c0806723c6175c84b814920a9019e19585fd038201bc69c80672095070684090510126351a0dad04d029242220c7c32b031e0b4c2158ac524aa41341c6833f0ae617f20c7d053029242520c1d08f209e052e1a3806e82832eec3c087ad18c631544dd882f085631746338c650bae19d2099c34d0cad02961a3878d0f0222143a7406fa34a1d82033c34d0149017e02f806700de372c6e685d123ca371a037c207109201ba033c05f00ce086c06dc1fb1c71019e02f806701b604cc02789a10036174c1118c068267268470d40db80ce017c02780db1752386c3c68e451cae153436f8c0705a6398a06dcb3301b62ea43c681330ce238f41ae808b1caa044c6d8413397f62ff45ff89510a9a47a460240db8ba24794709406780be0a2400d82f30dae04cc66b405f809e017c004806701b6050400b8135826a174c1114141a47a42b209ad23d191d036e033804f00be036c09a8009247e1d5c5dd87810f1a447c0048289011607ac10080f31d7e0c9c92a83ff028244f209ac05f0012019c06d923f05121d5c5dd87810f1a04d402781eb040209b432c82d307fe19c40a58141225d036e85a86712159019e02f800905e6005c91f8009051204cc6bb405f809e017c033818306562ec43c0818f01b648f47a840db9666242406d8326831f2684790418380ce017c027818300322ec436987810eaa063c0d9c207163a462a0c7cc270cb20ffc3618f5a83070064364918d18323c7453f8f211e2e0d4478c406f840e2c74178406780be013c0c18067031e2eec3c0865907fe1b0c1f380170c622eec3c0865909960d1c179878d0e9e0cc45e38bc507220e3c037406797761e3403385d30a8e08b43ee4067a47e0bcc39c90d9219e0d444cd90c706b2019a0c1c2f317761e340d981830ba60bcc2a38889164e1c120d9cc75247a31c20c7c5d3002e088a02fc05f0366063c79f86711e8d06ce027805f036606d40dcc01903f106d600c8bb10fb21e3428d8f1d036a3c5c0b7c34d02ce49540b741b596663c820d9c0190d92463436987550ae2309c6118671185105a631882a906c10526204865880bf013c00b91b30dd648fc3ab8bbb0f021e340b481b305e60a240a481b5068e1964318874f119a132c1c8838f08c6181c20687af0f6a1ef43cb837d00aa002c24988f900bd06d685c8671218105265dd87810f1a005c0a490bd231e1964265874f119a0e441c78463115906ce00b923f17760bcc1448133036607e46aa854d0dbe0e5c215867121b506ce00b81f91ab105a691f801705e60a24099816917ca19c45f6418f9e86006428d416f869a158454a86cd02dd060e91f801705e605a65f482890265058644487ed0161052664f8347217905064e482e682271cac17340f3992e0d1c85a40e5a1b2430436f8af721b5034e3ef87ed18d902c686187df18e1013e02780b101a63ea200ec01d02a5034e058804f1fb203060f98fb68163013c06090630182013c71580c1009e35b400880b119121b5c39c819310c244341bb8899263e081c0aa9111220e16e418b80ea8163013c06090ff003235b40588c888127004404940c181a60304027907081a7013c14180c18182013c0898e38818716e442640c1809e030400c801f223e030c2a890b5128a325c36886f5111244dc89891e7174616e46bd806503260392061c0192252325c03681931af503060278183003e07cc00c9153178232ec36b86d117621ce43ab86f511e214646ce8405040608140c9813300aa4c7c1428289004e058406040a582ce00440a4404f814a013c7bb80d31ef1029602780a51bf2030c69d8b3320be006482e91e30bae1b5c39c82ab263d030e02780a51bf2416c00c8168814b0294027867120d207cc84340a5803e013c0529065003e063a052c04f014a07cc6fd906d18b2006406191e9208e27b446e40c383e60064834906d20de030c83388dd0b72479c44590470812109474884ed230a198c09680eb0aee1a4c0aa833f12e6165a061cc5901e6411a052c04f1c06013c8278901211d00fe6a08d47007e3522027c04f018602947cd40d78352035a052c0c3009e3874061804f1abe0504061804f036a013c06180a521350506061804f028219c487041419abe064c5ae8b61213643941038409041204f414481c48187013c0618dd50282389c3388e228283050466541ad82fa1aaa0a0c207032604f439c86f70412005414082891b8212cc49a83770281030e02780c309de06b47ce899b159206b47ce899b0d86470423b84ad0a9e062c7d141ad9f4a1e1c7c4418b8d360d3c23c40c3809e030c2e885e50ce2151c6b28019111242840498c8082930154391413383261ce43a58757263e062c0f681550525030e02781330032146c6428f2d1ad2030c49a41338512006436b82f30e721d5c6b4895d263d02c60b38132809f013c0588dd703f60522058c04f003e07cc71f81f3009e) (ReplayFast.packedGroup 6 0x29e47ee405f9f8200647e5834516162332018c00b1f32009e018800b004e017c1a88fae815b1aa42ee818307f5017e027800b004e00c44cd80190eb61e4a018c027009e002c018805f0bba02967d68bb100ff1e043c6853680bf002c7c54031809e009c00c875b004e013c00591c1003210747c780f71859009e027800b004e00c47d5804f0016009c018822f00fe0024049805f1f5d024e1178fb517621e343fe81351f5d01fe03f804f0016009c018822f0116024c2eb86a9014a196c31f82531ce9029600b8c3102963eca049cbbb0f1a3ed41698c3080ff013c005802700623e2a02fc6a90bae16e429080f523be035a018c03100be01fc775893506ee00643188c3280ff08bc00b8c330c620ddc3e38fba80bf2ccc117805f007e019c3c38fda80cf2ec457b405f966601fc2a491e900ce3bd45d8805e80cf005c5dd806680ff3bbc599801701162eec03f806780be019a03fcb33045e099473c4067987a052c7ed405f8f5a1e34169842b137630ea018c22f1f1a00c47728815071a006401f8f9708561e1201fc4b30bae16d48f18558806308bc91f8bbb0ff61e347c8854923d204d47cb402b9f5600ac7d74027804e013c0058f8b1f5e3eac7d6802b80fe0d1418e8326804f013c0058027102a0e3400c832b12ce18040fc834d1f1d009e027800b004e19c400c8bb10dae1e343ab802b00623ee461a814b1f8d00c600c8bb10f1a1b5c3ab802b0f0206ea015c22f1f1a3b947c78c2d05120d3407b81ed24aa107410e82311f2d009e027800b004e20541c680190162259c1a38c36804f002c0278eef17761e340138e7905ce3f447c88fc312a23eea013cf911f861b847dd400d80360332005c00b001a37ec013804f17e6497c70480db1bed003602f804f0016009c006802b247a00c401f8347025641b4033869711ba059c26887390fae0be42af837f0b620e3445f907080cf48f4095906d20de41c44cd929b11ba0ffc304403fa08e097c82a403198b2097c633402b804e0034027800b18c2413c095906a801b017c0058031001a00ac0a0804f004e002c12680931a9500ae3389054801b013c013800b01a600c4015800d20ca41b4033840905de1de4098906e801b013c005805f004e00fc12680a50dde352c83d8347002201540b4800d015a3a5a01fc24d0bc6478c05286ef210a1f1401f8d3e81b7205408289348057411c82a9049102a24d41c683771a72006402a819310aa00ac74786f30dea09948bd87f50ef6063a018cc5518b200c462d878718c5034e02f800b004e3184027904f068e034c2a6906b09a61b7c39c80db06ee0c943bc917b0235036e195837106e612ac1df83d507ae16640c680df027205542bd907e81a70d1c83580a50dde41dc84780d302921d9c3bc8e9522f6478413a40d3a0ee423c177909080bf009c0058c5f211a41a40278815126a0e341bb87b32099002e005805f004e013c06d80d3180e386c51c81f881a719c45998815126a0e341bb8e472562384a005c05f0016009c027838710ca00642e990b50446325a005c04f00be009c00580191762034c88f90c103f2328a069c671222e2ccc40a838d01a644fa005c00b01ca44c400c86c90dd2179489b80e701e6325c36688cd05623afa072c00b00322ec42f281610a9a1b7c57b80e503f233020b0ccb5014a4342005c67100322ec43c08161215a323c1a3865907fe002c6b941618ba217945998815071a05842a340e797621ff43c68019192e44f40739129026b10ac562861524a9039e8d9917b0dae1f5c0b7405f826a039c02f802702fa013a0c1c5b509c22afa0becbf91c6a081c71c927f083a10c40a3c1471c5d039e027805f026a04fc5fc8e351c5a039c7064135809e017c00c86d70eae06cc5d88781003242c46498659068e0ffc0058d7680bf009c027805f0306067c103825f1c36301c09a817d0f01067e12f8e608307006428d825f176232fc3c090d9026b0d1c192837710a104ae1a3890d10a204161c683770f61017e013804f00be041409f8e611c3639140738c06820b24d41bb8105040e04ac09a8bfb068e05f43c08324826b081c0d6412b91323322082c93506ee300c70b8631002a335a02fc82100bd039e1a38207033e0524204876705de1c040b387810efa107c3ac87d12316098c553405f80be013c5d890d9014a32fa049c01103f1017e4108027126a0ddc02780191762017c01086311ab1017e64f8c7515ee04ac0828cbc804f017c0138dbd009e002460b81b91e0d009e02f80931bf6017c0498027009e039c00d8dfd00021e3492f92551c0e29e47004093804e017c02780930306006c09a81c08307024c027802700be060c0da923d2119070691e904c836b006c599832b0bfa0cbc466418397761e34633832b166631742a0832f0661050633890708127009c02f80310126050453c908c8283013c5dd878d20aa41ec16990988127013c02f802700622eec3c685d11666050453c86df209a41f4049803282834794196835d20e9046e827907705a64242018cc670ce2317a013c05f006237ec018805f009e009c62c801b208e089c8384067a0da41940a490468063017c02780670062039e5f98df7003600043c0865907fe1b0c704403180ce017c018804e80db1f1435289f8806305045dd87d90f02006c01890551a960d1c08d86588063)) (q (ReplayFast.packedGroup 6 0x1a7c8ac404b95fa4cac7a28bbb247e1e043ec8739229619041c4914522aa0d1419382f919410076025800b004e000c0188067010e186c04486d9229a013c36c914d0a92478c764918503ea0072044c04b0016009c001803100ce186c0f980bb049202fc0a8815302ee1724433931314c616ec0fb845501aa11dc0e1404b804e000c033800b0062021c06586d90c36453402789990b721524219861b19460d1c500804b0111032e219914d0712455c65182f7228d021e2ad80870176190476140bb981e3b04761838901963b1a043c09108662bf410e89dd010e190479f4087983e3cf479f82f707123d0a033c03103e6000c005806721e64cac87a4067806207cc0018027001643d400c81f30df21b24876898f071243c406c8c7c803b07cc2bb89bd06c60e0400e404b8f0646348c38241064a07dc1bb828d0332190a018c0031c7e00c4001800b22a6156c76240318006009c00580310096006421988cd068e3272018c00322a6000c005803100971a7c8a8403180162bf4001827f006243bc7a08bbb0ffa1f648d98091043a45242a1864103424504025814e806305ac8a74003804e002c01880bb00ce021c001869f1cc5000e00182ef180d000e6db80031cc1021e00587db010e1d9c60340879c9e1b647304067817600c404380270016019c069801900de0d1c34f8cc081a7034c06d8edf07123b5206dc2490d3e272c05f821322e9034e5d882d6817700c404381f31c5600c4043802700161e1c0f9805e8063021c013800b15fa4cac37c855b006202ec06b8db51b4a2ea43c687ad01a5035e21687db054a222205dc6f901762ec43c687ad0f02034c2ad932b1da619041c48ecd105e3b72069c42b12a22baa05dcbb101631e343d686e110ea2222053c42d160e00dc4668785080a10041a08391092900c62ad932b15fa07cc0188e291b8236ac00d8425014d00c62ad81f300622ec43c08ead0c820e24088853d064d00c60f98afd00321be405884250062242a058c1f326562ec43c091050c820e2487e910f081203c46434031885e00c2043c0bb0016009c0438e5d0d3e034c8b98bb10f5a10ac4dd80b11db5034e5d887ad0f1a1b8443a806722be1b648b740bb80161a7c0058087004e02ec069855b1b65034e57e8e510c8237245bd8e488177002c06985df176202ec76c84f5040222646cd40bb8f5a1e342158951137602ea069cbb10f1a1eb437088750177222437c408780161a7c06980271cba396c005855b1b66002c2ef8a69043a02ec2178e59010e39443208e4881a7002c01380d3221a2ec43c087ad0f7245c42ea91e5051d034e013800b01a62bf406b855b1cd5035e06b855b1d5d035e2ad80d70ce23b4206bc55b14163b5a069cafd17621eb43c080cd22161ee40698f4f0ce23d62069ca0b22ce19c48b740cd803210942178091043a27747a986711e99009e06690a9019a3834005869f004e033485a800b215e156c1058e9b216600648d987f522f604a45838037158a495423584c316860e441c7833f153e191c856857701a642aa066c0270016033470780d721824cac85d40d7a17e430457e8f150ab63a742198030819b009c00580cd01ae386470d932b1c29035e0058e1b151a2a4457e8dbf0516156c6d4803710aa1b340ac82ac819b002c34f80270016033406b801923661fd48bd80db21a204d486d40dba1b600648d987f522f610ac5838ac524aa48bc2618391071e2d545ac80d32195035e00c855b04161f02066c0270016435c57e80cd003246cc3698785119a1fd48ce8b4d169e435478d8391071e0fc41f6848f01a6433432090c481a70d2c32a921e819b10ac86a4089a2b23d1c04480b881871e343fe81348163000c8b840318c462772013c0270062382a053ce270712388a018c027006207cc70640319c2a009e0188027214d017e8888389220d013e0df83ea806300c401381f3216900fe34f800a8063435c013c0270062002c8fb8091046e00fc5d1819c807f002c854855b1d36024410e932b0bbe2ec43fe90ad23ca42ac85881cd216500c685780278016009c0f9932b0ab62bf40ca909d1d32429421789dd043a2cec0778d4c804f009c00586412199009e86290cd0ce2002c57e90d3032a42ec34f80910ab6435410e870f1d41002e00580271ef2009c005804f006200fc7c384ad23361b0c20e83ff16d23df41a88f7e807f002c0138f748063002c0138f790016009c7c3804f0016009c7ba8c2b068e3dec6e88019176218c43c6878106ee0b4c3b089351f0a3e0c089872b1cde1b847be40278016009c6eb800b004e3794013800b0062097c6ec40318016013c018822f004e017c40a8935071a0ddc9588ddb1666378401f88110856378a02fc031009e009c0058bef068e36e413d808b175201bc6d3878d1bc20b4c0898de28063009c0058dd2804f002c01380311f6d0076061801c8063013c005803100be21441bb890d071a009c7cc87b3187d017e027800b0062009c02f8ef70bb2151c5dd8f9900fe0b547e5405f8016009c7cc8ef70016009c0278017247e0a243ab81ed043a054c0a8815500be16ec0538333187d017e14480171cfe2a4c7ef40318016009c7db804f001600c4013805f1f8202c43958bb10f023f743b08347187d02c65d88af71fbd017e027800b0062009c7e0805f17621e047e5882f1fa6) (q (ReplayFast.packedGroup 6 0x3e2c1f3804b0016000c01380311f6e177c7d786f923ca3ecc3af8345116d00c67db855b1ce9009e1f3800300963edc02580030016009c2ad8e752462087414c85df0061009e005801d0096000c2ad8e750012009c2178017006e3e22025c0030096017c00c842b1f32293c61f405f809600740f980031f51012e00e81f30006002c57e855b13fa012c02f8e65002e39c45278c0880bf002c001801d0ab61be457e8119009607cc2ad89fd08b61be457e85df01ae3b9407e8c2d03e63e443cd91e3069a0d944a5404b83e6156c4fe8afd1f123b9c7398019006f10944ee84cd1f49009e0f98026803b000c00e8dde804f10bc00489dd0c463eda00ec01d0016009c0018278804f000c00580270ab63f62013c00300163bc473d8fd71f7a3e4c00b842f084a27742668fd4803b3ec4001c00b0006281400e800b0006009c03e8e390bc2007c51182a2804f009c01b801d0016000c5118db6804f00dc00e80030016009c02b8a231b59009e00e8e33006e002c0018bcd003a12b40138db2806f007401b8e390016000c01b8009009600742f08ba91c1a01fc0a3404b8006007400f8e1c806f007400580030bc200dc02f806723c6012a033c01d006e395a02fc003003a00dc00f8e2a8097386c6e68e4f175201fa01bc01d0106002c001801f00ae12b48e0805f16120dbc20e835106ee389470a8a171c9100760058003140a002c0018a230bc200dc03e839f1d7e002c001803700fa007403385e1073e44f42f091e3073e10cc511801f216a012c89481a700d61e22033c5e1073e01f489840378016000c01b801d0bc2019c0438089247a478c2a38a231d7a3a6c75a8ebb068a13443eb8133181902265118eb7010f288c02b8ed5144617848f18057247a151c7708ea51dbe3b3c1a284d10fae04cc60940678016000c01b801d00ce00242f0808923c6021c2198019224e07548594089810e10cc8974087853e2772033c5e100ae019c219916d23c63d745d490db00fe458a033c5e10a8e015c044923d23c6021c7908f5d1eb63d2c1a284d10ff6019a043c019010d022602b8019010e3d42035c7f900cf0a7c48740378016000c5118003001600dc03e80671db500de0058003140a00dc005800300ce288c75c40278bc2009a01bc00b00062f34033803714463b6a01bc0190bc2007c36191c107fe11dc01b845d06420ddc8d38ea080cf002c0018a050006002c033812100d6019c00e800300160024044801923661c2c5d4878101fa2774047821d04c2248c09b8201050222648be88f908da064424684c912760ffc193865906864972044c433226901ae85780678106007400580030bc2007c03382a300d6107421991c122e501ae00c806b1eae021e2f089dd043a248c09b930b04020a848c082dd02aa24f2035c0190106007c25686c316120ffc046836e80cf002c001819b0016000c5e690d70106178400f84ad0d86470402f80ab16120dbc1a886710b26131c86a8f1b218a355c86980fd0c92064c490405f803e12b436191c102e62c2423b85270a560ad200ec00b0006007400f805f00ce4cac874824b026e4cac353862d0bc20e7c2a382a1042e06bc495863f08de1a3a033c01f21ce015c889405f8016000c00e806700d6006436485e1003e017c88391e321fe0364644406b8016000c00e8067003e429a033c07d0c36015c00480170c36015c4cd801f21361b248708995247a439406c8c7a80af266c511801f095a1b0c8e08173161211dc293852b0d5a16cc15a4027806e24ea00ec01d004e000a01bc2491435009e00f825f21c50076001801f2219000e001801d1c5a0074001911f004e0074001800b00d6021a013c01d0006447c013801d0006015c005402780ce000c00e8019006e10cc0139117001623341a281ce810f0074001911880d74cac88e40378016007401b80030d3e447201bc03700cf0074001911e806f0074001800b006e015e2ad8eb2806f009c001801d00164374048821d0032445c3208671222a446c3248037001226ac10088d3191500de5dd91b30fb21ff42a189c114f9007600e80031c7200dc00e80030016156c6d64037803a000c71c803700164cac00e8027000638dc048842f043a38c4320867100ae38ba01bc01d000638ca00ec00b0d3e000c00e80370016009c89e80670ab63af2033cbb10f1a1eb489a86e110ea449c89c8ba30a2d00de00e80270006002c01b869f227900de5d880670f5a1e0499590e700d61ee401b40678032021c0338036810f102447e90e280cf1a7c03540378d3e44e200ec067004e000c005801d006e021c75f8249139602fc109913b01e60e4a043c019085604a45d880870ffa1ae435e8620810f10ac1b0885523661b340538491091e0e3c3858343068e03f40574067800600dc87480190016009c00180371576012e8988389227500de01b800b004e000c37c855b1d6e22d41c48ebb081218246064031803200c201bc00b003a000c2178091043a277400482991356080400c8037230212340aa83110352053a018c42f23662a3c369401d803a000c89b401d8006009c005801d0ab63ae200ec019084a033414c89ab0d16080444c8d988007009c005800300620074025869f1c85012e0f98e1f17f60d1c0258daf0ab63912025c0b90f1a2ea46e18afd1c8900760058027000600c4033801d0096) (ReplayFast.packedGroup 6 0x319c63c80ab0197034c65640ab987e07cc6448095040e32fc53c80cb198102564248094814f07cc6448ca3071232fc06c80ab195a176c6608c790812029a06ccc3f01a706945f640ad84aa002a015c02b01a6009412f802b01a6002c12a8cba8057323c0698007192e32546488025001600ac91e899b06a2177495589f318f602b4649821d02aa31ac1ad861c800f0094005801f140a17642a3803521c643a416f821f255627cc354843b02c6276400340d381a6311205dc4090175034e06c8c4d01a631046298c4b182a19c44038c4f0f0e2fc2069c0d9188231346258c530ce2313c20481f31886006c1a48bf1177601bc3d68345160631242a480d281b3311c12f8c5281af07cc80890050d86470423b899b03e64044256818b2011035620480b881a747a462840d18cce2e2432140c78756031a066c039001e3eb2065c22915ee2b5400040c3a1d200e47cd40c186e64bbc1b840bf8d460dca05ec01f202502ee338901a817319c481d4011817236ec0088cf48173004c07c40b1875e06ac2d540af843a0592056d1e3191901fe0ae807f0e761b6c2f5813a8157478c65640a788562c0c08189630f4a0cfc1c687f50ae502964eb812701a209ca04dc2a1024606ac5154051876a0142033d17b00ce08645004099851e441a006c0190019024e000878104d6463c3a690ea8123011c16592f7022e1364498833c811f006451c408d8036005467f408985220b0c06e40878036005467c4047875e4bdc165804702f5017e8f183af05962bcc3d481a10a060bac314805e8107043c48d83b5013101de276836d05360e0c12e406380c60dd2034c3af0211019e8bd917708321d3a031c4ab021101763a2891701d5015e00c80151991012e0d08940808f14e4108403b8032288201bc0251ecd00d6034800a805b011c005402b8136002a012c0250015009e439807e803b007c0f185e1006d0016013801d0016373c0078004804f379400ec01d0056009c7ce83dd1f55009e013800b00563d8c7b281f31ed9009e0158031005a009c0078fb0805b3f64013c1f3004e06140604027805600b4013803a805b00ec0078fb31f1610240058019006a3de401680011f6a1eb47d883ef07da282c246841d0096002201ac03b001e3ec401d800f03463e2c7d9800b1a26282c0049231006a075c0de8c30806b48c410e89ab0402003c7d98fb5006a3eb456e80631129012e8f48107052d00d614c85df112648c432081970d5a1abc01a825a80773f640158fb703e63ea2015c01d001600ac7b3805d1f8100ae025803b0056002c3388f6a807700ac0058f728057012c117832b0016015c00781a30056016c04985d10d5200ea015c057001e012c2e8802b1f6a08a45e488e90e861d0414087ab0ff201da015c057001e002c02581a30ba208bc354802b1f5a00ee32d803b0c7e0e340eb402b80ae003c7c5801d0055015e025832b0016019c041805700b5020e00c802d1fbd019e0258a791fa5015e36c8f8680970074005805700ce015c005804b00323d847b7840901063dc42158b0681073dbc2eb8f611ed6478c7b4800100d71e04417404b80ae003c117832b00163ecc7c5806b00b615447d788b723d23ed421580c317661b6c025406b80ae003c0d18fb31f1610240358fb516061cfc5e4406b801e3ecc20491e9116e18dc61840679ece01760078faa80af00747e0800b1ee6015c11780191f323f74000802d1fa61e047ef882f1f960b548f186d70e8601741c687a90ca618a40d0805fa4ea03aa02ed1b30b72259c19f88830aee0684314852080af0cac005805700b63e1c1388fd280af3f4c005832b00b600747ef822f1f82030c36d8f991fba3dcc215822f1766012e19f874502aa20f201fc3ab0b7215240758745090a1cb415d8a15156100de8f1805a803b007c11f800b006e007401f8faf23d212b436180ad0bf216d201fc00b1fa600de00f805d003a006401b82df043e10741c68784806f00742ec91e30a8e007c7b981a300b63edc4318ef70512208c8c98e7f043a113c55981011195007600f801d00b900c67d48027801e3e6a00ec01d00623f4c00ec01f003a17748f180270346003c02d8f8b1f5a3ed41a28229147a0b8c05e402780323d843ad8f64803b00747db8f731fbe3e1c51e8bc91dee1d0c257890d0f160e341d5891104d2217473f401d8bc2009c00e91e300633ebc0078f6a804f178400e91e31fa500760f1801f00b5002e001800b004e00fc00e8dd9003e37541178de500ae375a00ec003004e00dc01f801d00623e740f98faa806f00c401f8003003e002c7d1801f1f36015c7d44031807e009c001800b00623e341178f8b00ae3e62018c003007e009c0058031006e39dc2ad8fc0806f08bc5118e7500ae39fa018c003007e002c01880370bc208bc0258057014a478c7d7404b803217841178ef7177646cc3c6870b1fbe244440c838d043a07fc98582e1145a0a8201bc5e100fa0e7c7db4031800600fc0138fbf0866006446683471865009e005869f0006002c0138dd3006e369c02585df0062375c06b85468063000c018404b8006009c6f240378006002c2ad8de48063091c6eb402787ce0074001800b004e3e5c01880371dea012c73e8fdf0df22eec058404b8ab63f7a01bc00b0006009c7da8afd1fbd00c67d381f31f69009e1f380030096)))) (q (q (ReplayFast.packedGroup 6 0xc4c012800f005e07cc05887cd0ce2001402e803f002200ac0708d27200e01b46f44037804a003c017802b006e40947fa81f30f9a19c4802805d01be4082026cba901aa23aa024c6ab201900fe0438ff100f63fd201ec19905720b1415f830b060222c40078029005e097c5a8802502da00f424684a9093e00fc0ba85392372015c0db804d0092291c03588e100aa165400a803280d700bc2a485fb05da095c33e89bd0ba2071c2be4057805e4bdc1d785910b162ed42a34055804a00a40db804901f602cc04083ff1e0640943d38fea807f127c254825f001e00a40128011007e012c09680b30882027a025c3c9005d00fe00284a9004a0634017802b22fa1b5c39c813913f200fc38c85490bf60d9c33e85d106a6162c2e280c0807f0094007802f0056012c33882950cb900f60148025005e0dd41b9898d0cfe1a041c1850d025e175c35a8257075e4b9c05180b3010100a601e8083005212cc01f819911620a44071403f807a020c0148935100a01e40e881d9145600fc0f9804e807f00bc40a800f009e00fc33880db00ad011e015804709a637a402a8d26808f379c02a8d2480530224041802b00f2011c063802902aa059c0ad9033009700bc2a485b90e8a15e401f8485021500a60238089007a063409c8739100600f40c6802b011204e439c808303e600a471584d31c35011e015807900d640fa014c089010601e401e818d005e011c81f8029043a1b94423804b08fa0b44886404b8056022401e818d161e1cd48bd8029043a012c5d24029805200aa044c083000a011c0278fd88107020c002803d1f6e022452a8083000a025c01e4083810600ac0ad803d031a2c3c39a9177028a1ce40c386d6812f033c0ed8a2a810701e47b2808300f303d403c4083805600bc80f9019010603c40734083807a0634021807fa03e019e338802e8087078c80d8095040e06248be403d805e00ac01e81e3008601e4033901f00fe02f480990030bba49fc94d91e3083a0ffc80a834d0c963fca03fc03d0086078c03c80671eca407c05b8d29032600ac58f9019163600bc7f980bb02861ce498f813d13f20554103901511121d1432183db00c9019e021802b00fe00e40028fb101063e6c7c58067019246ca03fc02b0086055c7db4079804a01d40164043807a078c017802b008607cc0238053000a01e4007893506ee19c406d8de70042349203cc043008e001401e81e300a607cc01580611bea404400c807783f24002030c1570055010e021804f21ad010e021804f801e097c01280d88087010c0128079207d010e015801f0256443201ec02b009e014403090931fb203d481f815b21ae00f488684d3013100f60158fd90336454c07a903f02b6435c0178077008645848b983571b3a00f40c99171099a265a03cc02b00d7055c7ec4061809e011c005802b000a07cc028806120220ecc7154061805e013c030819b0712011c005802b000a0144035902b2082400426982ef0e72410c04b827104021814819406b809e00ac0238157000901860278047000a01440298fef1a9600ac2118e0880a703ac00540518056003c12f8afd004a3f8412680d903e63f8a027c04f226e41ac4e889ab053202d403c8004809f039c027800501ba3eda027c0e7009e00e4079404f8056039c07a802f203e056c0288053003e010c1c4911f227a44ec0279129216a0d5c01e404f805e1524027854680a7039c028802b01ea407c0ad802f21d2014c88f806b0a92190c1bb804f216a0d1c45583250402258499180d0809f00bc32185490cce13942dc85db0baa013c5c9806080d743a4015912900d6176c2ea913d01d244ea035c02b21d244a40ad802f216a0e242a3913b15c201aa029c0f5203e00bc065912900fe42d2028c02b01ea407c017810f00a2080404190e9015e447c2f08923019604340559323043a0914894809b069a014c29f40af812e44f407a901f21d242d4215802b05de18d4057913a80a3043c015815b101a14d409d821d03421cd4028917b128243a207ac14d001503ce017802b13a203c64d5807d0402404c7f980bb0d6e03be320901481bb0a644d5807980f20372073d07101ce3de401c8fe501d72dc401640e7a0e2002c00280391fc903961118ff2811f005404782551b3903860fc802a80f701ec7ff40db84be00ac12690051bd21e1c80640d984be00bc7fd902501aa34c446f88ea80af20541c6802b1fe23fdc02b87de819f203c9718a2a805f00ac017815701b1026639c874308e100be0678099005640e40178ff9049a3c0400d81f881b300bc0078fd2819f033c056802e819f00bc8b4825f005e45a40078025206902660178099001e033c880903501a7007c01240cf805e07cc04c800f015a4022017c0d3226244ac0178e31019e438401a802b004a01f42ee8905044642b2069c0d3202d00be017800a81a70acc89840cb8bc2478a055c23904ee248a053c22f1f5102567f28209203500ae01580950072003c618407f8bc201fa04acc79012a029c65a80e1005632d40538c97015602540658323111232b434b85470b5a178484b8e61023a45d2065c0ab00d2032a055c01f1fb2001401892f700d234841bb92b31f9501a62a4869705961294034409598f2029c65a802b197630fc06585490a8e178463382070129029e64b8cb5005632ec61f8ca3014e) (q (ReplayFast.packedGroup 6 0x6411782f10171006601586d723661d5c8bd927d03da087400c83470e9e022c31888cd071a0ddc20e8a3b0462277a00cc005005e3d847ff82f314f23ff200ac011000a00bc7f2901f1eca19c40028043203605fc1784011800a003c7b28189030201fc04a400f801a001400c801b002a331c67a88071a61003600280151a6d0016030800d001e01040188011015200340178005001e029c1d792f705961364015813f00b6152402f803d0e86018c26991c71ee9003609f8009005e39d47c58fb701523de400e8fab00463e6c33880c90019008e0048e75005e00ac3b382fa8023002473f800f1ce9003601c8abb1f6500260068011001244dc80c80391f610026019803f0012003401b80391af644a4015815b00522414008802706ae25540118722807f00cc0c68011001a00bc2a485b90c8601944dc83db0ca61b043a2857703a60ba44194037806600440068d2903263d92019c011001a00cc0048037203e0034017802b1fe640541ab816713f203b439a83ff01761f3c338901320362acc93d901c806f00340148033001200ac48289b280130034014890500563edc01f8009019a00140af803701ce27bc7da91b312ea163c7cd4037802200bc00e8036807f00340088f6480670034017854900663edc4cd8037801a00447db8029120a00bc01580271f5619c47d9806f15760d1c7cd4033801a00a44828011005600cc01b89b3203d00de320802e806700440068029001200ac017890501ce26cc80f82890ce20252013c00d004342d418c8ff2802f030c8014011801a004489b8011006600a40068009005e35d48579119003e17741a890e3004e448a008c05314460092006c011005200bc00b81f3001a0b2c97b83af04aa0244252849900420e0494c803702e90086496803c801b0014005800d00220184800400d802e008497b8005002e008497b8029002200fc006802503e600ac0fc8061202100fe0108017087e4bdc1b883ab005210f41dc4021802e07cc008802f070200841658091075e09541678069253200de1b28115087a103c20880b30bc200dc0504021805e0ddc00b81f3002200a40068021007e43d4000918f234e1e0419f83ff03d215dc3a28ab304fa48f43318ac10a520fdc4968108807f00a400683770c6200aa01ec02f0a921ea4360850309721a5c35840218022005c017838306ee00a401583e7007a00843d9838d06ea20943d4402183e60ddc0158e2b1ada0084002403d802e00a400683770056004431881f3234a07a200bc011005200bc01580451cba011c886803d21ae3d5c00b80010f0200fc1bb82bb257e13b48b0403f805e0044023910d003e454c0148f5721ae011472e801700021aac8b8854d007a012c1b980bf091a135426d8049245e10742ce803f0b950126017802b0b2a166c2a4854d031a002c7ec91610e3245c41ab8768808f004486b802b0022011472e84d30e86002c7ec82d9207d0116008802f0056435c023801f221a011481f807500920ddc1c087b3071a0dd4167840f0bc200b2024c011008a40fc0158047003e443486b837106e60f641c682cf0e6210f41ff8b9500690116015801121ae011c00f910d09a61d0c39c80451fb2056c23440478022435c014802f0056011c1bb8383004a40fc7ec815b009244342f4803d097101260158347018a0c92023c01122a6435c014802f00560dc41b99253017e0e3488684db09a61cc439c840922e215342ce818d008a009481f404580562c3c7ec403f8676027c2b780730c2500f61d2882c806f10f4559852d091500ce1f3802480230044009c25f0049004612f8011005200cc015800f1ff63c0c812802f1a62004c0fc900b01aa0ea44758bbb1bdd00ce0078ffb204a00bc06a8702802300bc01b803d0ce207cc0078029008a0ddc1c1803306ea0b2c1c683ab08b20044059809f083a287c221803f0002024c3c28048806700bc01b803d008a00ac1bb867103e6003c014848d148e015c019854723d2199c33c8365007e011c0fc8347030206244c84033805e0ddc33881f3001e00a40158583006622fc00a803f03f2011e80292db201901160178037007a013401492f706e20dcc253805d08b2151c022859b0b3e19f408f80b3005202740f792e10b0a0202022c02b005e190c01e802906e20dcc02e817125ee0014253845908c2151c1d581f306ca003c34a85810cd616a4022891f077211f49708033058e08040c9813d10961ce44638059103a011c1e384cb024a20e2026c02f006e00f4338804d00520154254849f0836120c23b806b25ee027a035c02f006e00f43388029009a015424f841b08fe12042bb8477039612341ff81f3001e0ddc01f8baf011a024a02bc02f0b1a19bc2a340558ce20b2c1b78383083614a42418477013d01360f98037007a0eac1cd804d001e0ebc1ff8029005e015c2a285d70022015434984590906027a02ac02f00aa167202ec545005e291c529405783e600dc01e83ab073601341d783ff005e19c401491e3062a015c24f805c80af0ebc1d58029005e015c349805d8772116202bc3af005e00a40078011007a07cc33d859f0b3601561bb91a7007d01361538335061216d201ec02f095a177407f919b07f605e41d5839b061210a42cd40378052097c01e81d903a207740c680250626003c017803700aa3c0c0268ffa80ab) (ReplayFast.packedGroup 4 0x88c06b400780060014015800b207e009400f910d21ae001c0fc400b809e000a003c003011e0032001c011000a00ac00980070bbe000c809801f00fa005c48280e48007000c0038011004a002c00f8015047d000e00880070bbe00ac0018025003e01f4482801521c6088c8574015804a01f40178351001227cc0d886dd061e05da003c01300220014017802b203e44dc88f80cb247a17842a39129227642d41ab800b000e3edc955913d02ce087430e401387ce00440028009005e004c012901f1d0e406401080a50176407421783cf160d004e01d802b07ce0044002802f004a407c01080bb0e1203ba008c01101a6004c008802f000e00b2009c011006a004c056910c8023004400a8005003207cc027903e80330014004802f00323a147f18f630dae1d5c00d8efb05120bcc93e900d14f2403a00dc0052022402c01788071fe219c406d40198032006c00e802b000a01da00ec005003a3b8c36b873900ce3c14103893305e1007600280090056097c40a824d1fea0e3442a8e82803700147f780511df100660158005001200647408fef236645ec0338fed1fc21d3c3188767071a0ddc51d8fe680330014004802f003239b41448e8d05e219c47454019800a00641448f73000a00bc36b875705e249f48208a79208500661448005005e))) (q (ReplayFast.packedGroup 3 0x1be42a680ad000a00242ef91e300021b343c08e8b105e3a22009c02f0022000c00580070df21534056800503e6078c2ef91e300b62bf40158efb200e3fc4806800f06ae004a006c003000e02b400280d70006001c0f980ad0022078c017800b0bbe478c02d8afd000a00ac00686f91dfe40844a6834d1fea003c009c02b0dae1ce45d487d905f21c22006c02b0006002c36191c107fe10740388003001600448e0841d005e001c0f980ad03c6177c8f1805b000a00ac7fb80851a49002e0018007015a00340f98011000a0024017802b2002002c815838920823a343b390108017000c00380ad0022001401583e70bc2) (q (ReplayFast.packedGroup 1 0x24017802b0022000c00380ad0016177c8f1800d002600047418ff7085a003c07b40018006001c056800f002600ac1a3802f0022000c0058007001a) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36210 : (runProg 6 (evenMask 217) (s36210,get4 s36210 0) p36210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s36210 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3860,(R (R Z7596 u61 61) u98 98),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1307,Z5865,Z1307,Z1307⟩,⟨Z2138,(R (R Z6744 u55 55) u68 68),Z2138,Z2138⟩,⟨Z2985,(R Z7123 u54 54),Z2985,Z2985⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4942,Z7720,(R u74 (R Z508 u73 73) 74)⟩,⟨Z1466,Z6106,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R (R Z6851 u54 54) u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3156 u117 117),Z7321,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z737,Z5167,(R (R Z7787 u54 54) u55 55),Z737⟩,⟨(R u96 Z1643 96),(R Z6379 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),(R Z6940 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,(R Z7418 u54 54),Z3393,Z3393⟩⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z5387,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨Z1953,(R Z6607 u37 37),Z1953,Z1953⟩,⟨Z2771,(R (R Z7018 u55 55) u70 70),Z2771,Z2771⟩,⟨Z3641,(R (R Z7518 u55 55) u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z262,Z3883,Z7612,Z262⟩,⟨Z1369,(R Z5968 u68 68),Z1369,Z1369⟩,⟨Z2193,(R Z6787 u68 68),Z2193,Z2193⟩,⟨(R (R Z3020 u51 51) u57 57),Z7139,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5059,(R (R Z7736 u54 54) u98 98),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1516 u85 85),Z6146,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2330,(R Z6867 u68 68),Z2330,Z2330⟩,⟨Z3211,(R (R Z7358 u55 55) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z775,Z5219,(R (R Z7803 u37 37) u54 54),Z775⟩,⟨Z1723,Z6422,Z1723,Z1723⟩,⟨(R u48 Z2467 48),(R (R (R Z6958 u61 61) u70 70) u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3446,(R (R Z7452 u61 61) u98 98),Z3446,Z3446⟩⟩,⟨⟨Z1148,Z5548,Z1148,Z1148⟩,⟨Z2010,(R Z6650 u61 61),Z2010,Z2010⟩,⟨Z2822,(R (R Z7035 u61 61) u70 70),Z2822,Z2822⟩,⟨Z3688,(R (R Z7534 u54 54) u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4779,(R Z7631 u61 61),(R Z323 u3 3)⟩,⟨Z1396,(R Z6020 u68 68),Z1396,Z1396⟩,⟨Z2224,(R (R Z6808 u68 68) u98 98),Z2224,Z2224⟩,⟨(R Z3049 u115 115),Z7155,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z627,Z5083,(R (R Z7753 u61 61) u98 98),Z627⟩,⟨(R u96 Z1558 96),Z6268,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,(R (R Z6883 u61 61) u68 68),Z2348,Z2348⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7377,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z941,Z5264,(R Z7819 u55 55),Z941⟩,⟨Z1819,(R (R Z6538 u37 37) u98 98),Z1819,Z1819⟩,⟨(R u112 Z2485 112),(R Z6986 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3503,(R Z7470 u55 55),Z3503,Z3503⟩⟩,⟨⟨(R u32 Z1209 32),Z5707,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),(R (R Z6699 u55 55) u61 61),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2873,Z7073,Z2873,Z2873⟩,⟨Z3756,(R (R Z7551 u61 61) u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z379,Z4860,Z7702,Z379⟩,⟨(R u32 Z1419 32),(R Z6067 u70 70),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2242,(R (R Z6835 u55 55) u68 68),Z2242,Z2242⟩,⟨Z3099,(R Z7171 u61 61),Z3099,Z3099⟩⟩,⟨⟨(R Z667 u73 73),Z5128,(R (R Z7771 u37 37) u54 54),(R Z667 u73 73)⟩,⟨(R u96 Z1602 96),Z6314,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),(R Z6921 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,(R Z7397 u61 61),Z3335,Z3335⟩⟩,⟨⟨Z1001,Z5306,(R (R Z7839 u55 55) u61 61),Z1001⟩,⟨(R Z1865 u98 98),(R Z6571 u37 37),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7002 u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3575,(R (R Z7491 u82 82) u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u96 Z1245 96),Z5773,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),(R (R Z6724 u68 68) u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2939 113),(R Z7092 u82 82),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3828,(R Z7578 u98 98),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3866,(R Z7600 u54 54),Z161⟩,⟨Z1322,(R Z5879 u70 70),Z1322,Z1322⟩,⟨Z2144,(R (R Z6765 u68 68) u82 82),Z2144,Z2144⟩,⟨Z2989,(R Z7127 u61 61),Z2989,Z2989⟩⟩,⟨⟨Z522,Z5001,(R Z7724 u54 54),Z522⟩,⟨(R u21 Z1483 21),(R Z6115 u82 82),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2287 112),(R (R Z6855 u61 61) u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3180 u54 54) u61 61),Z7326,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z742,Z5184,(R Z7791 u55 55),Z742⟩,⟨(R u96 Z1647 96),(R (R Z6388 u55 55) u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R Z6944 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3399,Z7435,Z3399,Z3399⟩⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z5417,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R Z6616 u37 37) u55 55),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2775,(R (R Z7023 u55 55) u70 70),Z2775,Z2775⟩,⟨Z3647,(R (R Z7522 u82 82) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4741,Z7616,(R Z269 u2 2)⟩,⟨Z1375,(R (R Z5990 u68 68) u98 98),Z1375,Z1375⟩,⟨Z2202,(R (R Z6792 u61 61) u68 68),Z2202,Z2202⟩,⟨Z3026,Z7143,Z3026,Z3026⟩⟩,⟨⟨(R Z586 u10 10),Z5064,(R (R Z7741 u37 37) u98 98),(R Z586 u10 10)⟩,⟨(R u32 Z1523 32),(R Z6154 u55 55),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2335,(R Z6871 u68 68),Z2335,Z2335⟩,⟨Z3248,Z7363,Z3248,Z3248⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5236,(R (R Z7807 u37 37) u61 61),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6501 u37 37),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R (R Z6963 u37 37) u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3455,(R Z7456 u54 54),Z3455,Z3455⟩⟩,⟨⟨Z1181,Z5603,Z1181,Z1181⟩,⟨Z2016,Z6668,Z2016,Z2016⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7058 u98 98),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3703,(R (R Z7538 u61 61) u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4803,(R Z7690 u98 98),(R (R Z347 u67 67) u69 69)⟩,⟨Z1400,(R Z6030 u70 70),Z1400,Z1400⟩,⟨Z2228,(R Z6812 u68 68),Z2228,Z2228⟩,⟨Z3054,(R Z7159 u55 55),Z3054,Z3054⟩⟩,⟨⟨Z634,Z5095,(R Z7757 u98 98),Z634⟩,⟨(R u32 Z1573 32),(R Z6278 u55 55),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),(R (R Z6891 u70 70) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3317,(R Z7382 u61 61),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5269,(R (R Z7823 u54 54) u55 55),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1824,(R Z6548 u98 98),Z1824,Z1824⟩,⟨(R u113 Z2549 113),(R Z6990 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3521,(R Z7475 u55 55),Z3521,Z3521⟩⟩,⟨⟨(R u32 Z1216 32),Z5733,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R Z6708 u61 61),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2890,(R Z7078 u55 55),Z2890,Z2890⟩,⟨Z3761,(R Z7555 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4865,(R (R Z7707 u37 37) u54 54),(R Z404 u68 68)⟩,⟨(R u32 Z1430 32),(R Z6078 u70 70),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R (R Z6839 u68 68) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3132,(R Z7299 u37 37),Z3132,Z3132⟩⟩,⟨⟨Z679,Z5138,(R (R Z7775 u37 37) u61 61),Z679⟩,⟨(R u96 Z1606 96),Z6324,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),(R Z6926 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3351,(R (R Z7403 u37 37) u82 82),Z3351,Z3351⟩⟩,⟨⟨Z1022,Z5322,(R (R (R Z7845 u54 54) u55 55) u61 61),Z1022⟩,⟨(R Z1869 u68 68),Z6580,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2668,(R Z7006 u70 70),Z2668,Z2668⟩,⟨Z3614,(R Z7495 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5785,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2084,(R (R Z6728 u68 68) u70 70),Z2084,Z2084⟩,⟨Z2959,Z7098,Z2959,Z2959⟩,⟨Z3832,Z7582,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3875,(R Z7604 u61 61),(R u1 Z195 1)⟩,⟨(R u74 Z1336 74),Z5930,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u74 Z2166 74),(R Z6773 u68 68),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2994,(R Z7131 u98 98),Z2994,Z2994⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5015,(R Z7728 u55 55),(R (R Z536 u3 3) u9 9)⟩,⟨Z1502,(R Z6131 u98 98),Z1502,Z1502⟩,⟨Z2308,(R (R (R Z6859 u37 37) u55 55) u68 68),Z2308,Z2308⟩,⟨Z3189,(R Z7345 u37 37),Z3189,Z3189⟩⟩,⟨⟨Z764,Z5192,(R Z7795 u61 61),Z764⟩,⟨(R u96 Z1651 96),(R Z6395 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R (R Z6950 u70 70) u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3432,(R Z7444 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u21 Z1100 21),Z5454,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1995,(R Z6634 u54 54),Z1995,Z1995⟩,⟨Z2779,(R (R (R Z7027 u54 54) u55 55) u70 70),Z2779,Z2779⟩,⟨Z3656,(R (R (R Z7526 u54 54) u82 82) u98 98),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z302,Z4758,Z7620,Z302⟩,⟨Z1381,(R (R Z5998 u37 37) u68 68),Z1381,Z1381⟩,⟨Z2208,(R (R (R Z6798 u37 37) u68 68) u82 82),Z2208,Z2208⟩,⟨Z3032,(R (R Z7147 u37 37) u54 54),Z3032,Z3032⟩⟩,⟨⟨(R u74 Z594 74),Z5068,(R (R Z7745 u37 37) u98 98),(R u74 Z594 74)⟩,⟨(R u32 Z1533 32),(R Z6166 u61 61),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,(R (R Z6875 u54 54) u68 68),Z2340,Z2340⟩,⟨Z3260,Z7367,Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5252,(R (R (R Z7811 u37 37) u54 54) u61 61),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6508,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R (R Z6967 u55 55) u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,(R Z7462 u37 37),Z3465,Z3465⟩⟩,⟨⟨Z1193,Z5658,Z1193,Z1193⟩,⟨Z2020,(R Z6680 u54 54),Z2020,Z2020⟩,⟨Z2840,(R Z7063 u54 54),Z2840,Z2840⟩,⟨Z3708,(R (R (R Z7542 u37 37) u55 55) u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4812,(R Z7694 u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨Z1404,(R (R Z6046 u70 70) u82 82),Z1404,Z1404⟩,⟨Z2233,(R Z6816 u68 68),Z2233,Z2233⟩,⟨Z3061,(R (R Z7163 u54 54) u55 55),Z3061,Z3061⟩⟩,⟨⟨(R Z643 u9 9),Z5104,(R (R (R Z7762 u54 54) u61 61) u98 98),(R Z643 u9 9)⟩,⟨(R u32 Z1578 32),Z6288,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),(R Z6895 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,(R (R Z7388 u54 54) u55 55),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5277,(R Z7828 u55 55),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1831,(R (R Z6556 u55 55) u98 98),Z1831,Z1831⟩,⟨Z2628,(R (R Z6994 u70 70) u98 98),Z2628,Z2628⟩,⟨Z3553,(R (R Z7482 u54 54) u61 61),Z3553,Z3553⟩⟩,⟨⟨(R u96 Z1229 96),Z5746,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),(R (R Z6715 u68 68) u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),(R Z7084 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3793,(R (R Z7559 u54 54) u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4903,(R (R Z7711 u37 37) u61 61),(R u74 Z498 74)⟩,⟨(R u96 Z1445 96),(R Z6090 u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z6843 u54 54) u68 68) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3138,(R (R Z7310 u82 82) u98 98),Z3138,Z3138⟩⟩,⟨⟨(R Z697 u10 10),Z5142,Z7779,(R Z697 u10 10)⟩,⟨(R u32 Z1628 32),Z6338,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),(R Z6930 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3372,(R (R Z7407 u55 55) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z5353,(R (R Z7850 u55 55) u61 61),(R (R Z1038 u68 68) u82 82)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6588 u55 55),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2672,(R (R Z7010 u37 37) u70 70),Z2672,Z2672⟩,⟨Z3618,(R Z7499 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z1284,Z5816,Z1284,Z1284⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6735 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7104,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3849,(R Z7588 u98 98),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3879,(R (R Z7608 u37 37) u55 55),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u74 Z1343 74),(R (R Z5956 u68 68) u70 70),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2178 74),(R (R Z6783 u68 68) u98 98),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2998,(R Z7135 u98 98),Z2998,Z2998⟩⟩,⟨⟨Z548,Z5055,(R Z7732 u61 61),Z548⟩,⟨Z1511,(R Z6138 u37 37),Z1511,Z1511⟩,⟨Z2326,(R Z6863 u68 68),Z2326,Z2326⟩,⟨Z3206,(R Z7353 u98 98),Z3206,Z3206⟩⟩,⟨⟨Z771,Z5203,(R (R Z7799 u37 37) u55 55),Z771⟩,⟨(R u96 Z1655 96),Z6414,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z6954 u54 54) u70 70) u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,(R (R Z7448 u54 54) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z5505,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z2004,Z6643,Z2004,Z2004⟩,⟨(R Z2783 u117 117),(R (R Z7031 u55 55) u70 70),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3677,(R (R (R Z7530 u61 61) u82 82) u98 98),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z310,Z4769,(R (R Z7626 u54 54) u61 61),Z310⟩,⟨Z1389,(R Z6008 u68 68),Z1389,Z1389⟩,⟨Z2217,(R (R (R Z6802 u55 55) u68 68) u82 82),Z2217,Z2217⟩,⟨Z3041,(R (R Z7151 u37 37) u61 61),Z3041,Z3041⟩⟩,⟨⟨Z620,Z5072,(R (R Z7749 u54 54) u98 98),Z620⟩,⟨(R u96 Z1547 96),Z6258,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,(R (R Z6879 u55 55) u68 68),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7373 u37 37) u55 55),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5260,(R Z7815 u37 37),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6530 u61 61),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2481 112),(R (R Z6982 u70 70) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3495,(R Z7466 u37 37),Z3495,Z3495⟩⟩,⟨⟨(R Z1197 u85 85),Z5679,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2024,(R (R Z6688 u54 54) u61 61),Z2024,Z2024⟩,⟨Z2867,(R Z7068 u82 82),Z2867,Z2867⟩,⟨Z3716,(R Z7546 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z360,Z4839,Z7698,Z360⟩,⟨Z1409,(R (R Z6062 u70 70) u98 98),Z1409,Z1409⟩,⟨Z2238,(R (R Z6831 u37 37) u68 68),Z2238,Z2238⟩,⟨Z3078,(R Z7167 u55 55),Z3078,Z3078⟩⟩,⟨⟨Z654,Z5110,(R (R Z7767 u61 61) u98 98),Z654⟩,⟨(R u32 Z1582 32),Z6306,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R Z6899 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,(R Z7393 u55 55),Z3327,Z3327⟩⟩,⟨⟨Z991,Z5298,(R Z7832 u61 61),Z991⟩,⟨Z1843,(R (R Z6567 u61 61) u98 98),Z1843,Z1843⟩,⟨Z2648,(R (R Z6998 u70 70) u98 98),Z2648,Z2648⟩,⟨Z3561,Z7486,Z3561,Z3561⟩⟩,⟨⟨(R u96 Z1238 96),Z5758,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),(R (R Z6720 u68 68) u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),(R Z7088 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3800,(R (R (R Z7563 u55 55) u61 61) u82 82),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z4916,Z7716,(R u74 (R u66 Z502 66) 74)⟩,⟨(R u96 Z1452 96),(R Z6094 u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z6847 u61 61) u68 68) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3150,(R (R Z7315 u54 54) u82 82),Z3150,Z3150⟩⟩,⟨⟨(R Z721 u70 70),Z5146,(R Z7783 u55 55),(R Z721 u70 70)⟩,⟨(R u32 Z1636 32),(R Z6366 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),(R (R Z6936 u70 70) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,Z7412,Z3384,Z3384⟩⟩,⟨⟨(R u21 Z1044 21),Z5375,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1937,(R Z6600 u61 61),Z1937,Z1937⟩,⟨(R Z2676 u115 115),(R (R Z7014 u37 37) u70 70),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3633,(R (R Z7514 u37 37) u82 82),Z3633,Z3633⟩⟩,⟨⟨(R Z1302 u81 81),Z5852,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6740 u37 37) u68 68),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2978,Z7119,Z2978,Z2978⟩,⟨Z3855,(R (R Z7592 u54 54) u98 98),Z3855,Z3855⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3861,(R Z7597 u37 37),Z158⟩,⟨Z1309,Z5870,Z1309,Z1309⟩,⟨Z2139,(R Z6745 u68 68),Z2139,Z2139⟩,⟨Z2986,(R Z7124 u55 55),Z2986,Z2986⟩⟩,⟨⟨Z512,Z4957,Z7721,Z512⟩,⟨(R u21 Z1474 21),Z6110,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2281 112),(R (R Z6852 u55 55) u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3157 u117 117),(R Z7322 u98 98),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z738,Z5173,(R Z7788 u54 54),Z738⟩,⟨(R u96 Z1644 96),(R Z6380 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),(R (R Z6941 u54 54) u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,(R Z7419 u55 55),Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1056 21),Z5400,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1958,(R (R Z6610 u37 37) u54 54),Z1958,Z1958⟩,⟨Z2772,(R Z7019 u70 70),Z2772,Z2772⟩,⟨Z3642,(R Z7519 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z263,Z3884,(R Z7613 u54 54),Z263⟩,⟨Z1371,(R Z5970 u68 68),Z1371,Z1371⟩,⟨Z2197,(R (R Z6788 u54 54) u68 68),Z2197,Z2197⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7140 u54 54),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z5060,(R (R Z7737 u55 55) u98 98),(R Z563 u67 67)⟩,⟨(R u32 Z1520 32),Z6148,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2331,(R (R Z6868 u61 61) u68 68),Z2331,Z2331⟩,⟨(R (R Z3232 u55 55) u61 61),(R Z7360 u98 98),(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨Z777,Z5224,(R (R Z7804 u37 37) u55 55),Z777⟩,⟨(R (R Z1734 u2 2) u33 33),Z6428,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2468 48),(R Z6960 u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3451,(R Z7453 u37 37),Z3451,Z3451⟩⟩,⟨⟨(R u21 Z1160 21),Z5569,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2013,(R Z6656 u54 54),Z2013,Z2013⟩,⟨Z2823,(R (R Z7036 u61 61) u70 70),Z2823,Z2823⟩,⟨Z3697,(R (R Z7535 u55 55) u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4789,(R Z7632 u61 61),(R Z326 u3 3)⟩,⟨Z1397,(R Z6022 u68 68),Z1397,Z1397⟩,⟨Z2225,(R Z6809 u68 68),Z2225,Z2225⟩,⟨(R Z3050 u115 115),Z7156,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z628,Z5085,(R (R Z7754 u54 54) u98 98),Z628⟩,⟨(R u96 Z1559 96),Z6270,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R Z6886 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7378 u54 54),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5265,Z7820,(R (R Z958 u17 17) u51 51)⟩,⟨Z1820,(R (R Z6539 u37 37) u98 98),Z1820,Z1820⟩,⟨(R u112 Z2487 112),(R (R Z6987 u54 54) u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3505,Z7471,Z3505,Z3505⟩⟩,⟨⟨(R u32 Z1210 32),Z5712,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),(R (R Z6700 u55 55) u61 61),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2876,Z7075,Z2876,Z2876⟩,⟨Z3758,(R (R Z7552 u54 54) u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z389,Z4861,(R Z7704 u61 61),Z389⟩,⟨(R u32 Z1420 32),(R (R Z6070 u37 37) u70 70),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),(R Z6836 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3101,(R Z7172 u61 61),Z3101,Z3101⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5132,(R (R Z7772 u37 37) u55 55),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),(R Z6317 u37 37),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),(R (R Z6922 u70 70) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,(R Z7398 u82 82),Z3337,Z3337⟩⟩,⟨⟨Z1002,Z5309,(R Z7842 u61 61),Z1002⟩,⟨(R (R Z1866 u68 68) u98 98),Z6574,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2665,(R Z7003 u70 70),Z2665,Z2665⟩,⟨Z3579,(R Z7492 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z1254,Z5776,Z1254,Z1254⟩,⟨(R u112 Z2074 112),(R (R Z6725 u68 68) u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2942,(R Z7093 u82 82),Z2942,Z2942⟩,⟨Z3829,Z7579,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3868,(R Z7601 u55 55),(R (R Z163 u2 2) u3 3)⟩,⟨Z1325,Z5883,Z1325,Z1325⟩,⟨Z2153,(R Z6770 u68 68),Z2153,Z2153⟩,⟨Z2990,(R Z7128 u98 98),Z2990,Z2990⟩⟩,⟨⟨Z531,Z5002,(R Z7725 u54 54),Z531⟩,⟨(R Z1489 u61 61),(R Z6116 u82 82),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2292,(R (R Z6856 u37 37) u68 68),Z2292,Z2292⟩,⟨(R Z3181 u61 61),Z7329,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z746,Z5185,(R Z7792 u55 55),Z746⟩,⟨(R u96 Z1648 96),(R Z6390 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R (R Z6946 u70 70) u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3424,(R Z7436 u37 37),Z3424,Z3424⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5422,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1976 u70 70) u98 98),(R Z6618 u37 37),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨Z2776,(R Z7024 u70 70),Z2776,Z2776⟩,⟨Z3649,(R (R (R Z7523 u37 37) u82 82) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4751,(R Z7617 u61 61),(R Z270 u2 2)⟩,⟨Z1376,(R (R Z5992 u68 68) u98 98),Z1376,Z1376⟩,⟨Z2203,(R (R Z6795 u68 68) u82 82),Z2203,Z2203⟩,⟨Z3028,(R Z7144 u61 61),Z3028,Z3028⟩⟩,⟨⟨(R Z588 u10 10),Z5065,(R (R Z7742 u37 37) u98 98),(R Z588 u10 10)⟩,⟨(R u32 Z1530 32),Z6158,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2336,(R Z6872 u68 68),Z2336,Z2336⟩,⟨Z3249,Z7364,Z3249,Z3249⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5242,(R (R (R Z7808 u37 37) u54 54) u55 55),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,(R Z6502 u37 37),Z1765,Z1765⟩,⟨(R u112 Z2474 112),(R Z6964 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3456,(R Z7457 u55 55),Z3456,Z3456⟩⟩,⟨⟨Z1184,Z5649,Z1184,Z1184⟩,⟨Z2017,(R Z6670 u61 61),Z2017,Z2017⟩,⟨(R (R Z2836 u115 115) u117 117),Z7059,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3704,(R (R Z7539 u37 37) u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4804,(R Z7691 u98 98),(R (R Z348 u67 67) u69 69)⟩,⟨Z1401,(R Z6032 u70 70),Z1401,Z1401⟩,⟨Z2229,(R (R Z6813 u54 54) u68 68),Z2229,Z2229⟩,⟨Z3055,Z7160,Z3055,Z3055⟩⟩,⟨⟨Z638,Z5097,(R (R Z7758 u61 61) u98 98),Z638⟩,⟨(R u32 Z1574 32),(R Z6280 u55 55),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),(R Z6892 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3318,(R Z7384 u55 55),Z3318,Z3318⟩⟩,⟨⟨Z967,Z5271,(R Z7825 u54 54),Z967⟩,⟨Z1826,(R (R Z6552 u54 54) u98 98),Z1826,Z1826⟩,⟨(R u113 Z2550 113),(R (R Z6991 u61 61) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3524,(R Z7478 u61 61),Z3524,Z3524⟩⟩,⟨⟨(R u32 Z1218 32),Z5743,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),(R Z6710 u61 61),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2891,Z7079,Z2891,Z2891⟩,⟨Z3762,(R (R Z7556 u61 61) u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z4868,(R (R Z7708 u37 37) u55 55),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1432 32),(R (R Z6084 u54 54) u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),(R (R (R Z6840 u37 37) u68 68) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3134,(R Z7303 u55 55),Z3134,Z3134⟩⟩,⟨⟨Z680,Z5139,Z7776,Z680⟩,⟨(R u96 Z1607 96),Z6326,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),(R (R Z6927 u54 54) u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3352,(R Z7404 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z1024,Z5324,(R Z7846 u54 54),Z1024⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z6581 u54 54),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2669,(R Z7007 u70 70),Z2669,Z2669⟩,⟨Z3615,(R (R Z7496 u54 54) u82 82),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5786,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6729 u68 68) u70 70),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2962,(R Z7099 u37 37),Z2962,Z2962⟩,⟨Z3842,(R Z7584 u55 55),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3876,(R Z7605 u37 37),(R u1 Z199 1)⟩,⟨Z1337,Z5943,Z1337,Z1337⟩,⟨Z2168,(R (R Z6778 u61 61) u68 68),Z2168,Z2168⟩,⟨Z2995,(R (R Z7132 u54 54) u98 98),Z2995,Z2995⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5016,(R (R Z7729 u55 55) u61 61),(R (R Z538 u3 3) u9 9)⟩,⟨Z1504,(R Z6132 u98 98),Z1504,Z1504⟩,⟨(R (R Z2316 u37 37) u61 61),(R (R Z6860 u37 37) u68 68),(R (R Z2316 u37 37) u61 61),(R (R Z2316 u37 37) u61 61)⟩,⟨Z3192,Z7346,Z3192,Z3192⟩⟩,⟨⟨Z765,Z5193,(R Z7796 u61 61),Z765⟩,⟨(R u96 Z1652 96),(R (R Z6398 u61 61) u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z6951 u37 37) u70 70) u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3433,(R (R Z7445 u37 37) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u21 Z1101 21),Z5455,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1999 u37 37),(R Z6636 u54 54),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2780,(R (R Z7028 u54 54) u70 70),Z2780,Z2780⟩,⟨Z3658,(R (R (R Z7527 u55 55) u82 82) u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z303,Z4760,(R Z7622 u61 61),Z303⟩,⟨Z1383,(R Z6002 u68 68),Z1383,Z1383⟩,⟨Z2209,(R (R Z6799 u68 68) u82 82),Z2209,Z2209⟩,⟨Z3035,(R (R Z7148 u37 37) u55 55),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z595 74),Z5069,(R (R Z7746 u37 37) u98 98),(R u74 Z595 74)⟩,⟨(R u32 Z1534 32),(R Z6168 u61 61),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,(R (R Z6876 u54 54) u68 68),Z2341,Z2341⟩,⟨Z3261,(R Z7370 u37 37),Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5253,(R (R Z7812 u37 37) u55 55),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6512,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6968 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3488,(R (R Z7463 u37 37) u54 54),Z3488,Z3488⟩⟩,⟨⟨Z1194,Z5665,Z1194,Z1194⟩,⟨Z2021,(R Z6682 u54 54),Z2021,Z2021⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7064 u55 55),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,⟨Z3710,(R (R Z7543 u37 37) u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z353,Z4816,(R Z7695 u98 98),Z353⟩,⟨Z1406,(R (R Z6048 u70 70) u82 82),Z1406,Z1406⟩,⟨Z2235,(R (R Z6817 u61 61) u68 68),Z2235,Z2235⟩,⟨Z3067,(R Z7164 u54 54),Z3067,Z3067⟩⟩,⟨⟨(R Z644 u9 9),Z5105,(R (R Z7763 u55 55) u98 98),(R Z644 u9 9)⟩,⟨(R u32 Z1579 32),(R Z6290 u61 61),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),(R (R Z6896 u54 54) u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3323,(R Z7390 u54 54),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5280,(R (R Z7829 u55 55) u61 61),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1832,(R Z6560 u98 98),Z1832,Z1832⟩,⟨Z2645,(R (R Z6995 u70 70) u98 98),Z2645,Z2645⟩,⟨Z3555,(R Z7483 u55 55),Z3555,Z3555⟩⟩,⟨⟨(R u96 Z1232 96),Z5749,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R (R Z6716 u68 68) u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2927 113),(R (R Z7085 u82 82) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3794,(R (R (R Z7560 u54 54) u61 61) u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),Z4904,Z7712,(R u74 (R u66 Z499 66) 74)⟩,⟨(R u96 Z1446 96),(R Z6091 u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z6844 u55 55) u68 68) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,(R Z7311 u82 82),Z3141,Z3141⟩⟩,⟨⟨(R u74 Z703 74),Z5143,Z7780,(R u74 Z703 74)⟩,⟨(R u32 Z1629 32),Z6340,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),(R (R Z6932 u70 70) u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3373,(R Z7408 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z5362,(R (R Z7851 u55 55) u61 61),(R (R Z1039 u68 68) u82 82)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6592,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2673,(R (R (R Z7011 u37 37) u54 54) u70 70),Z2673,Z2673⟩,⟨Z3619,(R (R Z7500 u61 61) u82 82),Z3619,Z3619⟩⟩,⟨⟨Z1287,Z5834,Z1287,Z1287⟩,⟨Z2110,(R Z6737 u68 68),Z2110,Z2110⟩,⟨(R (R Z2970 u50 50) u57 57),Z7105,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3850,(R (R Z7589 u37 37) u98 98),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3880,(R Z7609 u37 37),(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1355 u82 82),(R Z5958 u68 68),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2183 u98 98),(R Z6784 u68 68),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2999,(R (R Z7136 u61 61) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z557,Z5056,(R (R Z7733 u37 37) u98 98),Z557⟩,⟨(R Z1513 u85 85),(R Z6139 u37 37),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2327,(R (R Z6864 u54 54) u68 68),Z2327,Z2327⟩,⟨Z3207,(R (R Z7354 u37 37) u98 98),Z3207,Z3207⟩⟩,⟨⟨Z772,Z5211,(R Z7800 u37 37),Z772⟩,⟨(R u96 Z1656 96),(R Z6417 u37 37),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z6955 u55 55) u70 70) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3439,(R (R Z7449 u55 55) u98 98),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5508,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2006,Z6646,Z2006,Z2006⟩,⟨(R Z2784 u117 117),(R (R Z7032 u55 55) u70 70),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3679,(R (R Z7531 u37 37) u82 82),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z320,Z4773,(R Z7627 u55 55),Z320⟩,⟨Z1390,(R (R Z6012 u54 54) u68 68),Z1390,Z1390⟩,⟨Z2218,(R (R Z6803 u68 68) u82 82),Z2218,Z2218⟩,⟨Z3044,Z7152,Z3044,Z3044⟩⟩,⟨⟨Z621,Z5073,(R (R Z7750 u55 55) u98 98),Z621⟩,⟨(R u96 Z1548 96),Z6260,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,(R (R (R Z6880 u55 55) u61 61) u68 68),Z2345,Z2345⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7374 u37 37),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5261,(R (R Z7816 u37 37) u61 61),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6532 u61 61),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2482 112),(R Z6983 u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3496,(R (R Z7467 u37 37) u61 61),Z3496,Z3496⟩⟩,⟨⟨(R Z1198 u85 85),Z5692,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2025,(R Z6692 u55 55),Z2025,Z2025⟩,⟨Z2869,Z7069,Z2869,Z2869⟩,⟨Z3719,(R (R Z7547 u54 54) u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z372,Z4848,Z7699,Z372⟩,⟨Z1411,(R (R Z6064 u70 70) u98 98),Z1411,Z1411⟩,⟨Z2239,(R Z6832 u68 68),Z2239,Z2239⟩,⟨Z3080,(R Z7168 u55 55),Z3080,Z3080⟩⟩,⟨⟨Z660,Z5116,(R (R Z7768 u61 61) u98 98),Z660⟩,⟨(R u96 Z1599 96),Z6307,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R (R Z6900 u61 61) u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,(R (R Z7394 u55 55) u61 61),Z3328,Z3328⟩⟩,⟨⟨Z992,Z5303,(R Z7835 u54 54),Z992⟩,⟨Z1844,(R (R Z6568 u61 61) u98 98),Z1844,Z1844⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6999 u70 70) u98 98),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3564,(R Z7487 u61 61),Z3564,Z3564⟩⟩,⟨⟨(R u96 Z1241 96),Z5768,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2934 113),(R Z7089 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3823,(R Z7564 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z4926,(R Z7717 u61 61),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u96 Z1456 96),(R Z6095 u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R (R Z6848 u37 37) u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3152 u117 117),(R (R Z7316 u55 55) u82 82),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z724,Z5147,Z7784,Z724⟩,⟨(R u32 Z1638 32),(R (R Z6370 u37 37) u82 82),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2410 48),(R Z6937 u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,Z7414,Z3385,Z3385⟩⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z5377,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z1942,(R Z6602 u37 37),Z1942,Z1942⟩,⟨(R Z2677 u115 115),(R (R (R Z7015 u37 37) u61 61) u70 70),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3635,(R Z7515 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5859,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6741 u68 68),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2979,(R Z7120 u37 37),Z2979,Z2979⟩,⟨Z3856,(R (R Z7593 u55 55) u98 98),Z3856,Z3856⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3863,Z7598,Z159⟩,⟨Z1312,Z5871,Z1312,Z1312⟩,⟨Z2141,(R Z6746 u68 68),Z2141,Z2141⟩,⟨Z2987,Z7125,Z2987,Z2987⟩⟩,⟨⟨Z518,Z4969,(R Z7722 u61 61),Z518⟩,⟨(R u21 Z1477 21),(R Z6113 u82 82),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2285 112),(R Z6853 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,Z7323,Z3158,Z3158⟩⟩,⟨⟨Z739,Z5178,(R Z7789 u54 54),Z739⟩,⟨(R u96 Z1645 96),(R (R Z6383 u54 54) u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R (R Z6942 u55 55) u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3395,Z7420,Z3395,Z3395⟩⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z5414,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z6612 u37 37) u54 54),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2773,(R Z7020 u70 70),Z2773,Z2773⟩,⟨Z3644,(R Z7520 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z267,Z3885,(R Z7614 u55 55),Z267⟩,⟨Z1372,(R (R Z5974 u68 68) u82 82),Z1372,Z1372⟩,⟨Z2199,(R (R Z6789 u55 55) u68 68),Z2199,Z2199⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7141 u55 55),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5062,(R Z7739 u98 98),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),(R Z6150 u54 54),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2332,(R (R Z6869 u54 54) u68 68),Z2332,Z2332⟩,⟨(R (R Z3235 u55 55) u61 61),(R (R Z7361 u61 61) u98 98),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5225,(R Z7805 u37 37),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6436 u55 55),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R (R Z6961 u70 70) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3452,Z7454,Z3452,Z3452⟩⟩,⟨⟨(R Z1173 u55 55),Z5586,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2014,(R Z6660 u55 55),Z2014,Z2014⟩,⟨Z2833,Z7053,Z2833,Z2833⟩,⟨Z3699,(R Z7536 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z336,Z4799,(R Z7688 u98 98),Z336⟩,⟨Z1398,(R Z6024 u68 68),Z1398,Z1398⟩,⟨Z2226,(R (R Z6810 u37 37) u68 68),Z2226,Z2226⟩,⟨(R Z3051 u115 115),(R Z7157 u61 61),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z632,Z5091,(R (R Z7755 u55 55) u98 98),Z632⟩,⟨(R u96 Z1560 96),Z6272,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R (R Z6887 u70 70) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7379 u55 55),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5266,Z7821,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1821,(R Z6542 u98 98),Z1821,Z1821⟩,⟨(R u113 Z2508 113),(R (R Z6988 u55 55) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7472,Z3506,Z3506⟩⟩,⟨⟨(R u32 Z1212 32),Z5720,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),(R Z6705 u61 61),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2878,Z7076,Z2878,Z2878⟩,⟨Z3759,(R (R Z7553 u55 55) u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z4862,(R Z7705 u37 37),(R (R Z400 u68 68) u70 70)⟩,⟨(R u32 Z1425 32),(R Z6074 u70 70),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R Z6837 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3103,(R Z7293 u82 82),Z3103,Z3103⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5133,(R Z7773 u37 37),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),(R Z6318 u37 37),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),(R Z6923 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,(R (R Z7401 u82 82) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z1003,Z5312,(R (R Z7843 u54 54) u55 55),Z1003⟩,⟨(R (R Z1867 u68 68) u98 98),Z6576,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2666,(R (R Z7004 u54 54) u70 70),Z2666,Z2666⟩,⟨Z3591,(R (R Z7493 u37 37) u82 82),Z3591,Z3591⟩⟩,⟨⟨Z1255,Z5778,Z1255,Z1255⟩,⟨Z2079,(R (R (R Z6726 u54 54) u68 68) u70 70),Z2079,Z2079⟩,⟨Z2946,(R (R Z7094 u61 61) u82 82),Z2946,Z2946⟩,⟨Z3830,(R Z7580 u37 37),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3873,Z7602,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1330 u10 10),Z5895,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2159 u10 10),(R (R Z6771 u37 37) u68 68),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2991,(R (R Z7129 u37 37) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5007,(R (R Z7726 u54 54) u61 61),(R (R Z533 u3 3) u9 9)⟩,⟨Z1498,(R Z6129 u98 98),Z1498,Z1498⟩,⟨Z2295,(R (R Z6857 u37 37) u68 68),Z2295,Z2295⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7331 u61 61),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z749,Z5186,(R (R Z7793 u55 55) u61 61),Z749⟩,⟨(R u96 Z1649 96),(R Z6391 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R (R Z6948 u70 70) u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3427,Z7437,Z3427,Z3427⟩⟩,⟨⟨Z1095,Z5433,Z1095,Z1095⟩,⟨Z1977,(R (R Z6626 u37 37) u61 61),Z1977,Z1977⟩,⟨Z2777,(R Z7025 u70 70),Z2777,Z2777⟩,⟨Z3651,(R (R Z7524 u82 82) u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4754,(R Z7618 u54 54),(R Z272 u2 2)⟩,⟨Z1378,(R Z5994 u68 68),Z1378,Z1378⟩,⟨Z2204,(R (R (R Z6796 u68 68) u82 82) u98 98),Z2204,Z2204⟩,⟨Z3029,(R Z7145 u37 37),Z3029,Z3029⟩⟩,⟨⟨Z590,Z5066,(R (R (R Z7743 u37 37) u54 54) u98 98),Z590⟩,⟨(R u32 Z1531 32),Z6160,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R (R Z6873 u61 61) u68 68),Z2338,Z2338⟩,⟨Z3251,(R Z7365 u54 54),Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5247,(R (R Z7809 u37 37) u54 54),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6503 u37 37),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2475 112),(R Z6965 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3460,Z7458,Z3460,Z3460⟩⟩,⟨⟨Z1191,Z5651,Z1191,Z1191⟩,⟨Z2018,(R Z6672 u61 61),Z2018,Z2018⟩,⟨(R Z2837 u117 117),(R Z7060 u37 37),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3706,(R (R Z7540 u37 37) u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4805,(R (R Z7692 u54 54) u98 98),(R (R Z349 u67 67) u69 69)⟩,⟨Z1402,(R Z6038 u70 70),Z1402,Z1402⟩,⟨Z2230,(R (R Z6814 u55 55) u68 68),Z2230,Z2230⟩,⟨Z3056,Z7161,Z3056,Z3056⟩⟩,⟨⟨(R Z639 u9 9),Z5100,(R (R (R Z7759 u54 54) u55 55) u98 98),(R Z639 u9 9)⟩,⟨(R u32 Z1575 32),Z6282,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),(R (R Z6893 u37 37) u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,Z7386,Z3319,Z3319⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5272,(R (R Z7826 u54 54) u61 61),(R (R Z984 u81 81) u115 115)⟩,⟨Z1828,(R (R Z6553 u55 55) u98 98),Z1828,Z1828⟩,⟨(R u113 Z2553 113),(R (R Z6992 u70 70) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3540,(R (R Z7479 u54 54) u55 55),Z3540,Z3540⟩⟩,⟨⟨(R u32 Z1219 32),Z5744,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R Z6712 u61 61),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2892,(R Z7081 u61 61),Z2892,Z2892⟩,⟨Z3763,(R (R (R Z7557 u54 54) u55 55) u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z4900,(R Z7709 u37 37),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u96 Z1440 96),(R (R Z6088 u55 55) u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R (R Z6841 u68 68) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3135,(R Z7307 u82 82),Z3135,Z3135⟩⟩,⟨⟨(R Z692 u10 10),Z5140,(R Z7777 u54 54),(R Z692 u10 10)⟩,⟨(R u96 Z1608 96),(R Z6330 u54 54),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R (R Z6928 u55 55) u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3357,(R Z7405 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5330,(R (R Z7848 u54 54) u61 61),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1899,(R Z6584 u54 54),Z1899,Z1899⟩,⟨Z2670,(R (R Z7008 u61 61) u70 70),Z2670,Z2670⟩,⟨Z3616,(R (R Z7497 u55 55) u82 82),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5787,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6730 u61 61) u68 68) u70 70),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2965,(R Z7102 u54 54),Z2965,Z2965⟩,⟨Z3847,Z7585,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3877,(R Z7606 u37 37),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u74 Z1339 74),(R Z5951 u61 61),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u74 Z2169 74),(R Z6780 u68 68),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2996,(R (R Z7133 u55 55) u98 98),Z2996,Z2996⟩⟩,⟨⟨Z544,Z5020,Z7730,Z544⟩,⟨Z1505,Z6134,Z1505,Z1505⟩,⟨(R (R Z2319 u37 37) u61 61),(R (R Z6861 u37 37) u68 68),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3193,(R Z7349 u55 55),Z3193,Z3193⟩⟩,⟨⟨Z767,Z5197,(R Z7797 u37 37),Z767⟩,⟨(R u96 Z1653 96),(R (R Z6400 u61 61) u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),(R (R Z6952 u70 70) u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3434,(R Z7446 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u21 Z1103 21),Z5459,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z2001 u37 37) u55 55),(R Z6640 u55 55),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R Z2781 u117 117),(R (R Z7029 u54 54) u70 70),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3672,(R (R Z7528 u82 82) u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z308,Z4763,(R (R Z7623 u54 54) u55 55),Z308⟩,⟨Z1385,(R Z6004 u68 68),Z1385,Z1385⟩,⟨Z2212,(R (R Z6800 u68 68) u82 82),Z2212,Z2212⟩,⟨Z3037,(R Z7149 u37 37),Z3037,Z3037⟩⟩,⟨⟨(R Z616 u68 68),Z5070,(R (R (R Z7747 u37 37) u61 61) u98 98),(R Z616 u68 68)⟩,⟨(R u32 Z1535 32),(R Z6238 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,(R (R (R Z6877 u54 54) u61 61) u68 68),Z2342,Z2342⟩,⟨Z3262,(R Z7371 u37 37),Z3262,Z3262⟩⟩,⟨⟨Z894,Z5258,(R (R Z7813 u37 37) u55 55),Z894⟩,⟨Z1796,(R Z6516 u54 54),Z1796,Z1796⟩,⟨(R u112 Z2479 112),(R Z6969 u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3489,(R (R Z7464 u37 37) u55 55),Z3489,Z3489⟩⟩,⟨⟨(R Z1195 u85 85),Z5669,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2022,(R Z6684 u54 54),Z2022,Z2022⟩,⟨(R Z2865 u55 55),Z7066,(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3712,(R (R Z7544 u37 37) u82 82),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z354,Z4817,(R (R Z7696 u61 61) u98 98),Z354⟩,⟨Z1407,(R Z6050 u70 70),Z1407,Z1407⟩,⟨Z2236,(R (R Z6829 u68 68) u98 98),Z2236,Z2236⟩,⟨Z3075,(R Z7165 u54 54),Z3075,Z3075⟩⟩,⟨⟨Z647,Z5106,(R (R Z7764 u55 55) u98 98),Z647⟩,⟨(R u32 Z1580 32),Z6298,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),(R (R Z6897 u55 55) u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,(R (R Z7391 u54 54) u61 61),Z3325,Z3325⟩⟩,⟨⟨Z989,Z5287,Z7830,Z989⟩,⟨Z1833,(R (R Z6565 u61 61) u98 98),Z1833,Z1833⟩,⟨Z2646,(R (R (R Z6996 u54 54) u70 70) u98 98),Z2646,Z2646⟩,⟨Z3559,(R Z7484 u55 55),Z3559,Z3559⟩⟩,⟨⟨(R u96 Z1235 96),Z5752,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),(R (R (R Z6717 u68 68) u70 70) u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2928 113),(R Z7086 u82 82),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3797,(R (R Z7561 u55 55) u82 82),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z4910,(R Z7713 u54 54),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u96 Z1450 96),(R Z6092 u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R (R Z6845 u68 68) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3143,(R (R Z7312 u37 37) u82 82),Z3143,Z3143⟩⟩,⟨⟨(R u74 Z704 74),Z5144,(R Z7781 u61 61),(R u74 Z704 74)⟩,⟨(R u32 Z1632 32),(R Z6346 u61 61),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),(R Z6933 u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3375,(R Z7409 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R Z1040 u68 68),Z5368,(R Z7852 u61 61),(R Z1040 u68 68)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6596,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2674,(R (R (R Z7012 u37 37) u55 55) u70 70),Z2674,Z2674⟩,⟨Z3620,(R (R Z7512 u82 82) u98 98),Z3620,Z3620⟩⟩,⟨⟨Z1293,Z5837,Z1293,Z1293⟩,⟨Z2121,(R (R Z6738 u68 68) u98 98),Z2121,Z2121⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7106 u61 61),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3852,(R Z7590 u98 98),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨Z257,Z3881,(R Z7610 u37 37),Z257⟩,⟨Z1360,(R Z5960 u68 68),Z1360,Z1360⟩,⟨Z2189,(R (R Z6785 u37 37) u68 68),Z2189,Z2189⟩,⟨Z3009,(R Z7137 u37 37),Z3009,Z3009⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5057,(R Z7734 u98 98),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1514 u85 85),Z6142,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2328,(R (R Z6865 u55 55) u68 68),Z2328,Z2328⟩,⟨Z3208,(R Z7355 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z773,Z5213,(R Z7801 u37 37),Z773⟩,⟨(R u96 Z1657 96),(R Z6418 u37 37),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),(R (R Z6956 u70 70) u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3443,(R Z7450 u98 98),Z3443,Z3443⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5537,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2007,Z6647,Z2007,Z2007⟩,⟨(R Z2785 u117 117),(R (R (R Z7033 u55 55) u61 61) u70 70),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3680,(R Z7532 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4774,(R Z7628 u55 55),(R Z321 u3 3)⟩,⟨Z1394,(R (R Z6014 u55 55) u68 68),Z1394,Z1394⟩,⟨Z2219,(R (R Z6804 u68 68) u82 82),Z2219,Z2219⟩,⟨(R Z3046 u115 115),(R Z7153 u54 54),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z622,Z5077,(R Z7751 u98 98),Z622⟩,⟨(R u96 Z1549 96),(R Z6262 u37 37),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2346,(R Z6881 u68 68),Z2346,Z2346⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7375 u37 37),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5262,(R (R Z7817 u37 37) u61 61),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6534 u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2483 112),(R (R Z6984 u37 37) u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3498,Z7468,Z3498,Z3498⟩⟩,⟨⟨(R Z1200 u85 85),Z5704,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2027,(R Z6696 u55 55),Z2027,Z2027⟩,⟨Z2870,Z7071,Z2870,Z2870⟩,⟨Z3733,(R (R Z7548 u55 55) u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z377,Z4849,(R Z7700 u54 54),Z377⟩,⟨Z1413,(R Z6065 u70 70),Z1413,Z1413⟩,⟨Z2240,(R Z6833 u68 68),Z2240,Z2240⟩,⟨Z3081,(R (R Z7169 u55 55) u61 61),Z3081,Z3081⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5122,(R Z7769 u37 37),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),Z6308,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R (R Z6918 u70 70) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,Z7395,Z3331,Z3331⟩⟩,⟨⟨Z993,Z5304,(R Z7837 u55 55),Z993⟩,⟨Z1850,(R Z6569 u37 37),Z1850,Z1850⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7000 u61 61) u70 70) u98 98),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3569,(R Z7488 u61 61),Z3569,Z3569⟩⟩,⟨⟨(R u96 Z1242 96),Z5770,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R (R Z6722 u68 68) u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),(R (R Z7090 u54 54) u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3826,(R (R Z7565 u61 61) u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4927,(R Z7718 u54 54),(R u74 Z504 74)⟩,⟨(R u96 Z1457 96),(R Z6096 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R Z6849 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3153 u117 117),(R Z7318 u82 82),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z735,Z5152,Z7785,Z735⟩,⟨(R u32 Z1640 32),(R Z6374 u82 82),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2411 48),(R (R Z6938 u37 37) u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,(R Z7415 u37 37),Z3388,Z3388⟩⟩,⟨⟨(R u21 Z1050 21),Z5379,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6605 u37 37),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R Z2678 u115 115),(R Z7016 u70 70),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3637,(R Z7516 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5860,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6742 u68 68),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2983,Z7121,Z2983,Z2983⟩,⟨Z3857,(R Z7594 u98 98),Z3857,Z3857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3864,Z7599,Z160⟩,⟨Z1316,Z5872,Z1316,Z1316⟩,⟨Z2142,(R (R Z6747 u61 61) u68 68),Z2142,Z2142⟩,⟨Z2988,Z7126,Z2988,Z2988⟩⟩,⟨⟨Z519,Z4992,(R (R Z7723 u54 54) u55 55),Z519⟩,⟨(R u21 Z1480 21),(R Z6114 u82 82),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2286 112),(R Z6854 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z7324 u37 37),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z740,Z5183,(R (R Z7790 u54 54) u61 61),Z740⟩,⟨(R u96 Z1646 96),(R (R Z6384 u54 54) u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R Z6943 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3397,(R Z7434 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z5415,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨(R (R Z1973 u70 70) u98 98),(R (R Z6614 u37 37) u55 55),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨Z2774,(R (R Z7022 u54 54) u70 70),Z2774,Z2774⟩,⟨Z3645,(R (R Z7521 u61 61) u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3886,Z7615,(R Z268 u2 2)⟩,⟨Z1374,(R Z5986 u68 68),Z1374,Z1374⟩,⟨Z2200,(R Z6790 u68 68),Z2200,Z2200⟩,⟨(R (R Z3025 u51 51) u57 57),Z7142,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z5063,(R (R Z7740 u61 61) u98 98),Z565⟩,⟨(R u32 Z1522 32),(R Z6152 u54 54),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2333,(R (R Z6870 u55 55) u68 68),Z2333,Z2333⟩,⟨(R Z3236 u55 55),(R Z7362 u37 37),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5230,(R Z7806 u37 37),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6446 u61 61),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z6962 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3454,Z7455,Z3454,Z3454⟩⟩,⟨⟨Z1180,Z5597,Z1180,Z1180⟩,⟨Z2015,Z6664,Z2015,Z2015⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7054 u82 82),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3701,(R Z7537 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z346,Z4802,(R (R Z7689 u37 37) u98 98),Z346⟩,⟨Z1399,(R (R Z6026 u61 61) u68 68),Z1399,Z1399⟩,⟨Z2227,(R Z6811 u68 68),Z2227,Z2227⟩,⟨Z3052,(R Z7158 u54 54),Z3052,Z3052⟩⟩,⟨⟨Z633,Z5092,(R Z7756 u98 98),Z633⟩,⟨(R u96 Z1561 96),(R Z6274 u54 54),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R Z6888 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7380,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5267,(R Z7822 u61 61),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1822,(R Z6546 u98 98),Z1822,Z1822⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z6989 u70 70),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3519,(R Z7473 u61 61),Z3519,Z3519⟩⟩,⟨⟨(R u32 Z1215 32),Z5727,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),(R Z6707 u61 61),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2879,(R Z7077 u54 54),Z2879,Z2879⟩,⟨Z3760,(R Z7554 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4863,(R Z7706 u37 37),(R Z403 u70 70)⟩,⟨(R u32 Z1426 32),(R Z6076 u70 70),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R (R Z6838 u61 61) u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3104,Z7298,Z3104,Z3104⟩⟩,⟨⟨Z671,Z5137,(R Z7774 u37 37),Z671⟩,⟨(R u96 Z1605 96),Z6322,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),(R Z6925 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,(R Z7402 u82 82),Z3341,Z3341⟩⟩,⟨⟨Z1005,Z5318,(R (R Z7844 u54 54) u55 55),Z1005⟩,⟨(R (R Z1868 u68 68) u98 98),Z6578,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2667,(R (R Z7005 u55 55) u70 70),Z2667,Z2667⟩,⟨Z3613,(R Z7494 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5783,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2083,(R (R (R Z6727 u55 55) u68 68) u70 70),Z2083,Z2083⟩,⟨Z2958,(R Z7097 u98 98),Z2958,Z2958⟩,⟨Z3831,Z7581,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3874,Z7603,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1333 u10 10),(R Z5923 u37 37),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2162 u10 10),(R Z6772 u68 68),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2993,(R Z7130 u98 98),Z2993,Z2993⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5012,(R Z7727 u55 55),(R (R Z534 u3 3) u9 9)⟩,⟨Z1499,(R Z6130 u98 98),Z1499,Z1499⟩,⟨Z2302,(R (R (R Z6858 u37 37) u54 54) u68 68),Z2302,Z2302⟩,⟨(R Z3184 u54 54),(R Z7343 u98 98),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z761,Z5189,Z7794,Z761⟩,⟨(R u96 Z1650 96),(R Z6392 u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z6949 u70 70) u82 82) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3430,(R Z7440 u55 55),Z3430,Z3430⟩⟩,⟨⟨(R u21 Z1098 21),Z5453,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1984,Z6632,Z1984,Z1984⟩,⟨Z2778,(R (R Z7026 u61 61) u70 70),Z2778,Z2778⟩,⟨Z3653,(R (R Z7525 u82 82) u98 98),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z300,Z4757,(R Z7619 u55 55),Z300⟩,⟨Z1380,(R Z5996 u68 68),Z1380,Z1380⟩,⟨Z2205,(R (R Z6797 u68 68) u82 82),Z2205,Z2205⟩,⟨Z3031,(R Z7146 u37 37),Z3031,Z3031⟩⟩,⟨⟨(R Z591 u10 10),Z5067,(R (R (R Z7744 u37 37) u55 55) u98 98),(R Z591 u10 10)⟩,⟨(R u32 Z1532 32),Z6164,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,(R (R (R Z6874 u54 54) u55 55) u68 68),Z2339,Z2339⟩,⟨Z3252,(R Z7366 u55 55),Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5248,(R (R Z7810 u37 37) u54 54),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6506,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R (R Z6966 u54 54) u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3462,(R Z7461 u37 37),Z3462,Z3462⟩⟩,⟨⟨Z1192,Z5652,Z1192,Z1192⟩,⟨Z2019,(R (R Z6676 u54 54) u55 55),Z2019,Z2019⟩,⟨(R (R Z2839 u115 115) u117 117),Z7061,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3707,(R (R (R Z7541 u37 37) u54 54) u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4806,(R (R Z7693 u55 55) u98 98),(R Z351 u67 67)⟩,⟨Z1403,(R Z6042 u70 70),Z1403,Z1403⟩,⟨Z2231,(R Z6815 u68 68),Z2231,Z2231⟩,⟨Z3060,(R Z7162 u61 61),Z3060,Z3060⟩⟩,⟨⟨(R Z640 u9 9),Z5101,(R (R Z7760 u54 54) u98 98),(R Z640 u9 9)⟩,⟨(R u32 Z1576 32),Z6286,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),(R Z6894 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,(R Z7387 u61 61),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5274,(R Z7827 u55 55),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1830,(R (R Z6555 u55 55) u98 98),Z1830,Z1830⟩,⟨(R (R Z2574 u82 82) u98 98),(R (R (R Z6993 u37 37) u70 70) u98 98),(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,⟨Z3542,(R Z7481 u54 54),Z3542,Z3542⟩⟩,⟨⟨(R u32 Z1221 32),Z5745,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),(R (R Z6713 u68 68) u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),(R Z7082 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3764,(R (R Z7558 u54 54) u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4902,(R Z7710 u37 37),(R u74 Z497 74)⟩,⟨(R u96 Z1444 96),(R Z6089 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),(R (R Z6842 u68 68) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3137,(R Z7309 u82 82),Z3137,Z3137⟩⟩,⟨⟨(R Z694 u10 10),Z5141,(R Z7778 u55 55),(R Z694 u10 10)⟩,⟨(R u32 Z1627 32),(R Z6334 u55 55),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),(R Z6929 u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3359,(R (R Z7406 u54 54) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R Z1037 u82 82),Z5349,(R Z7849 u55 55),(R Z1037 u82 82)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6586 u55 55),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2671,(R (R Z7009 u37 37) u70 70),Z2671,Z2671⟩,⟨Z3617,(R Z7498 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z1281,Z5788,Z1281,Z1281⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6734 u68 68) u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7103 u55 55),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3848,(R Z7587 u61 61),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3878,(R (R Z7607 u37 37) u54 54),(R u1 Z205 1)⟩,⟨Z1340,(R (R Z5954 u68 68) u70 70),Z1340,Z1340⟩,⟨(R u74 Z2172 74),(R Z6782 u68 68),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2997,(R Z7134 u98 98),Z2997,Z2997⟩⟩,⟨⟨Z545,Z5053,(R Z7731 u61 61),Z545⟩,⟨Z1508,(R Z6137 u37 37),Z1508,Z1508⟩,⟨(R (R Z2320 u37 37) u61 61),(R (R (R Z6862 u37 37) u61 61) u68 68),(R (R Z2320 u37 37) u61 61),(R (R Z2320 u37 37) u61 61)⟩,⟨Z3202,(R Z7352 u61 61),Z3202,Z3202⟩⟩,⟨⟨Z768,Z5198,(R (R Z7798 u37 37) u54 54),Z768⟩,⟨(R u96 Z1654 96),(R Z6410 u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),(R (R Z6953 u70 70) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3436,(R Z7447 u98 98),Z3436,Z3436⟩⟩,⟨⟨Z1112,Z5480,Z1112,Z1112⟩,⟨(R Z2002 u55 55),Z6641,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2782 u117 117),(R (R (R Z7030 u54 54) u61 61) u70 70),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3675,(R (R Z7529 u82 82) u98 98),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z309,Z4767,(R Z7624 u54 54),Z309⟩,⟨Z1388,(R Z6006 u68 68),Z1388,Z1388⟩,⟨Z2214,(R (R (R Z6801 u54 54) u68 68) u82 82),Z2214,Z2214⟩,⟨Z3038,(R Z7150 u37 37),Z3038,Z3038⟩⟩,⟨⟨Z618,Z5071,(R Z7748 u98 98),Z618⟩,⟨(R u96 Z1546 96),(R Z6254 u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,(R (R Z6878 u55 55) u68 68),Z2343,Z2343⟩,⟨Z3264,(R (R Z7372 u37 37) u54 54),Z3264,Z3264⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5259,(R (R (R Z7814 u37 37) u55 55) u61 61),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6520 u55 55),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2480 112),(R (R Z6970 u61 61) u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3493,(R Z7465 u37 37),Z3493,Z3493⟩⟩,⟨⟨(R Z1196 u85 85),Z5671,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2023,(R (R Z6686 u54 54) u61 61),Z2023,Z2023⟩,⟨(R Z2866 u54 54),(R Z7067 u61 61),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3715,(R (R (R Z7545 u37 37) u61 61) u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z357,Z4828,(R Z7697 u37 37),Z357⟩,⟨Z1408,(R Z6058 u70 70),Z1408,Z1408⟩,⟨Z2237,(R Z6830 u68 68),Z2237,Z2237⟩,⟨Z3077,(R (R Z7166 u54 54) u61 61),Z3077,Z3077⟩⟩,⟨⟨Z648,Z5107,(R (R (R Z7765 u55 55) u61 61) u98 98),Z648⟩,⟨(R u32 Z1581 32),Z6305,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R Z6898 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,(R Z7392 u55 55),Z3326,Z3326⟩⟩,⟨⟨Z990,Z5293,(R Z7831 u61 61),Z990⟩,⟨Z1834,(R (R Z6566 u61 61) u98 98),Z1834,Z1834⟩,⟨Z2647,(R (R (R Z6997 u55 55) u70 70) u98 98),Z2647,Z2647⟩,⟨Z3560,(R (R Z7485 u55 55) u61 61),Z3560,Z3560⟩⟩,⟨⟨(R u96 Z1236 96),Z5757,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),(R (R Z6718 u68 68) u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),(R (R Z7087 u37 37) u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3799,(R (R Z7562 u55 55) u82 82),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4911,(R Z7714 u55 55),(R u74 Z501 74)⟩,⟨(R u96 Z1451 96),(R Z6093 u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R (R Z6846 u68 68) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3147,(R Z7313 u82 82),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z716 74),Z5145,(R Z7782 u54 54),(R u74 Z716 74)⟩,⟨(R u32 Z1633 32),(R (R Z6362 u82 82) u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),(R Z6935 u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3378,(R (R Z7410 u61 61) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5373,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1924,(R Z6598 u61 61),Z1924,Z1924⟩,⟨(R Z2675 u115 115),(R (R Z7013 u37 37) u70 70),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3632,(R Z7513 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5849,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6739 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2973,(R Z7118 u98 98),Z2973,Z2973⟩,⟨Z3854,(R Z7591 u98 98),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z3882,(R (R Z7611 u37 37) u61 61),Z261⟩,⟨Z1362,(R Z5966 u68 68),Z1362,Z1362⟩,⟨Z2191,(R Z6786 u68 68),Z2191,Z2191⟩,⟨Z3018,Z7138,Z3018,Z3018⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5058,(R Z7735 u98 98),(R (R Z560 u67 67) u73 73)⟩,⟨Z1515,Z6144,Z1515,Z1515⟩,⟨Z2329,(R Z6866 u68 68),Z2329,Z2329⟩,⟨Z3210,(R Z7356 u98 98),Z3210,Z3210⟩⟩,⟨⟨Z774,Z5217,(R (R Z7802 u37 37) u61 61),Z774⟩,⟨(R u96 Z1658 96),(R Z6419 u37 37),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),(R (R Z6957 u70 70) u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3445,(R Z7451 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5543,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2009,Z6648,Z2009,Z2009⟩,⟨Z2821,(R Z7034 u70 70),Z2821,Z2821⟩,⟨Z3684,(R Z7533 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4775,(R (R Z7629 u55 55) u61 61),(R Z322 u3 3)⟩,⟨Z1395,(R Z6018 u68 68),Z1395,Z1395⟩,⟨Z2223,(R (R (R Z6805 u61 61) u68 68) u82 82),Z2223,Z2223⟩,⟨(R Z3047 u115 115),(R Z7154 u55 55),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z626,Z5078,(R Z7752 u98 98),Z626⟩,⟨(R u96 Z1556 96),Z6266,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2347,(R (R Z6882 u61 61) u68 68),Z2347,Z2347⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7376 u37 37) u61 61),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z936,Z5263,(R Z7818 u54 54),Z936⟩,⟨Z1818,(R Z6536 u98 98),Z1818,Z1818⟩,⟨(R u112 Z2484 112),(R Z6985 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3500,(R Z7469 u54 54),Z3500,Z3500⟩⟩,⟨⟨(R u32 Z1203 32),Z5706,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2028,(R (R Z6698 u55 55) u61 61),Z2028,Z2028⟩,⟨Z2872,(R Z7072 u98 98),Z2872,Z2872⟩,⟨Z3735,(R Z7550 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z378,Z4854,(R Z7701 u55 55),Z378⟩,⟨(R u32 Z1414 32),(R Z6066 u70 70),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2241,(R (R Z6834 u54 54) u68 68),Z2241,Z2241⟩,⟨Z3098,Z7170,Z3098,Z3098⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5127,(R Z7770 u37 37),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),(R Z6310 u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R Z6919 u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R Z7396 u61 61),Z3333,Z3333⟩⟩,⟨⟨Z999,Z5305,(R Z7838 u55 55),Z999⟩,⟨Z1852,(R Z6570 u37 37),Z1852,Z1852⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7001 u37 37) u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3572,(R Z7490 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u96 Z1244 96),Z5771,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),(R (R (R Z6723 u37 37) u68 68) u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2937 113),(R (R Z7091 u55 55) u82 82),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3827,(R (R Z7566 u61 61) u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z4932,(R Z7719 u55 55),(R u74 (R u66 Z505 66) 74)⟩,⟨(R u96 Z1458 96),(R (R Z6098 u61 61) u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R Z6850 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3155 u117 117),(R (R Z7319 u61 61) u82 82),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z736,Z5160,(R Z7786 u61 61),Z736⟩,⟨(R u32 Z1642 32),(R Z6378 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R Z6939 u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3392,Z7416,Z3392,Z3392⟩⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5381,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R Z1950 u54 54),(R Z6606 u37 37),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2679 u115 115),(R (R Z7017 u54 54) u70 70),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3639,(R (R Z7517 u54 54) u82 82),Z3639,Z3639⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5862,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2136,(R (R Z6743 u54 54) u68 68),Z2136,Z2136⟩,⟨Z2984,Z7122,Z2984,Z2984⟩,⟨Z3859,(R Z7595 u98 98),Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36210 ok36210)
