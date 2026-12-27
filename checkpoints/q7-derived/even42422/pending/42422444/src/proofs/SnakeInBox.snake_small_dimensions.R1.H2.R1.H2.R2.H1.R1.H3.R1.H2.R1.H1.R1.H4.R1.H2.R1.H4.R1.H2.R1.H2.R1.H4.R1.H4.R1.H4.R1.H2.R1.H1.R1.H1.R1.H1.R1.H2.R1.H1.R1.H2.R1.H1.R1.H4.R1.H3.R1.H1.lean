import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s40924 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3408193) (lf 9076707901557701165092) (lf 548875)) (node (lf 127005338443943) (lf 6862891436130552741904) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175202411205714526218) (lf 7822338320538517733428) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66528037642313) (lf 17248337958) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321394720901) (lf 3260783) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819226767) (lf 7822131141761518780444) (lf 12819226767) (lf 12819226767)) (node (lf 1728595) (lf 9371927876426256826426) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 1157562559697469558) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 981891931351760920) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 9371765731446508404766) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 9372081013107238862932) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936701104218) (lf 127552744914956) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 51129237069845) (lf 1144013269854871604) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564861) (lf 9371927866530652176424) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 10805690382) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 1107970178647539732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3195211) (lf 115462009143366) (lf 13355786375)) (node (lf 57727649128485) (lf 7600959357463881646096) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793849485) (lf 9150666023434607001652) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803241) (lf 13288611910) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 17043571204107) (lf 3408249) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174686353) (lf 6862999529118679597084) (lf 16174686353) (lf 16174686353)) (node (lf 8929206034056095482002) (lf 9371909869724328706120) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 84671522357256) (lf 2023543) (lf 2023543))) (node (node (lf 12282224787) (lf 756691603313459230) (lf 12282224787) (lf 12282224787)) (node (lf 12685107355) (lf 8855419026968287068190) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 9372063014101892137072) (lf 1794139) (lf 1794139)) (node (lf 8389566557) (lf 1044913185855012878) (lf 8389566557) (lf 8389566557))) (node (node (lf 10551816850933027127310) (lf 1080973869248479299) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1597507) (lf 9298140892434703007788) (lf 1597507) (lf 1597507)) (node (lf 14967038159) (lf 90170758299668) (lf 14967038159) (lf 14967038159)) (node (lf 3227925) (lf 1126008766681628692) (lf 3227925) (lf 3227925)))) (node (node (node (lf 110510650499207) (lf 3408215) (lf 137454523727976) (lf 110510650499207)) (node (lf 101716168319113) (lf 7526974227183351070744) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300615) (lf 9150512902146787754038) (lf 114912858300615) (lf 114912858300615)) (node (lf 200119438377004) (lf 17248993398) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 113810124972175) (lf 3506557) (lf 113810124972175) (lf 113810124972175)) (node (lf 93091568025198314593222676) (lf 9150422815860589019164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254343) (lf 8855401037858544992332) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805995245751) (lf 9076707886164538376200) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416393353) (lf 954855485616971816) (lf 12416393353) (lf 12416393353)) (node (lf 12685107381) (lf 7822230227550390878248) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 1157533965012746248) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186634616894) (lf 9224110705267177717774) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319071) (lf 1144027568137027662) (lf 1319071) (lf 1319071)) (node (lf 113812943986823) (lf 7600977388355065577518) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105567) (lf 137449758998548) (lf 2105567) (lf 2105567)) (node (lf 3490079) (lf 9076536759274302636058) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7379454317793767399558) (lf 3539297) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 7379454317788934766616) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 9298077849736501100602) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011328954544) (lf 1157559258209747018) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 82209907429036952849072140) (lf 900799095143686160) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 9298275991627431346204) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068499) (lf 8855419053356566134862) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554793) (lf 891789696731086860) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87421711769747) (lf 918829986596020270) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341879) (lf 9371846801737359360040) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 891801246301208588) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 8560199055398266290190) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499013) (lf 1117024662070427760) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098593320968) (lf 9371909855430677545006) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1990887) (lf 1157559254988521498) (lf 1990887) (lf 1990887)) (node (lf 3457321) (lf 9076843004048964386842) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 9224317882944665042980) (lf 1597573)) (node (lf 127005875364007) (lf 7600770206279531741200) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300482) (lf 7822347327737772490804) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1621361844068098120) (lf 945847192018108454) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670225) (lf 9150296715071022415900) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846519874) (lf 9372062984415078187066) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641205973) (lf 7453115184498247565320) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46732801187861) (lf 756690503801831452) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 9371783745845017919518) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 9150666042126304673878) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 7453376395475658784780) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736230924) (lf 1135007169977540662) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 9372062974519473537064) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 909815644944941070) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 13288128532) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3440975) (lf 137452242026566) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 9371864802941729341456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 990906280989769868) (lf 9372062981116543303732) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579048063144) (lf 13557047370) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 43432789811215) (lf 3506553) (lf 43432789811215) (lf 43432789811215)) (node (lf 20535754804) (lf 9297969746852769595420) (lf 20535754804) (lf 20535754804)) (node (lf 64327135158293) (lf 9298239987019668127816) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 108860778528776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429905055) (lf 900827138461597726) (lf 14429905055) (lf 14429905055)) (node (lf 16845856923) (lf 9150666011339979096094) (lf 16845856923) (lf 16845856923)) (node (lf 67626206978075) (lf 10805583892) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067245757) (lf 6051225688587089690638) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551960982613844549646) (lf 1080976068271767619) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1630403) (lf 9372080991117006307372) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 270356) (lf 14966972575) (lf 14966972575)) (node (lf 3408153) (lf 1107996566926999572) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110510650499205) (lf 3539287) (lf 7748542346939895201862) (lf 110510650499205)) (node (lf 128105521160329) (lf 8855139800492854706200) (lf 128105521160329) (lf 128105521160329)) (node (lf 113813078204559) (lf 8855419040162426601526) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523472943) (lf 909835987185123398) (lf 8523472943) (lf 8523472943))) (node (node (lf 113811198828687) (lf 3441023) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 8043699236229295472668) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215151174) (lf 9150666036628746534988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805189939383) (lf 5682236762817187397644) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269787) (lf 1144006672785104936) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 9150404808059149271080) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356811) (lf 1125988426656464904) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099733975230) (lf 9224119712466432475150) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 981902379597906006) (lf 1351717) (lf 1351717)) (node (lf 127007486173319) (lf 9371864819434403758126) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105565) (lf 747686059164614682) (lf 2105565) (lf 2105565)) (node (lf 3227941) (lf 108861986488346) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033271307) (lf 3260771) (lf 5033271307) (lf 5033271307)) (node (lf 11879686285) (lf 7379535382582227583000) (lf 11879686285) (lf 11879686285)) (node (lf 7583965201) (lf 9150512904345811009594) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 1098993768604794962) (lf 16846348531) (lf 16846348531))) (node (node (lf 97316511015053) (lf 1080943082922860560) (lf 97316511015053) (lf 97316511015053)) (node (lf 16577454263) (lf 8043537107742221467678) (lf 16577454263) (lf 16577454263)) (node (lf 16577650899) (lf 9150666037728258162766) (lf 16577650899) (lf 16577650899)) (node (lf 136905775325369) (lf 1098955282677137420) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073885339) (lf 981880382318731310) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 7896134297435675148328) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 1157552656979132428) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 9002956941965119864846) (lf 3227907) (lf 3227907))) (node (node (lf 1026919682631073957) (lf 1144046259834699888) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 119310502125705) (lf 9372026949020989390894) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 17248321572) (lf 16443580645) (lf 16443580645)) (node (lf 3227955) (lf 7748380198661611896868) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 106662426886276) (lf 3260743) (lf 127554489745446) (lf 106662426886276)) (node (lf 1035923583082487942) (lf 8855148803294062952464) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 8855392017465150701620) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 1098969579348983846) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552835717) (lf 3342709) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702697) (lf 6862945485923151052828) (lf 11879702697) (lf 11879702697)) (node (lf 120410819158163) (lf 9298077857433082495048) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664330421) (lf 8559928836122088685576) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671562899) (lf 900827138327379996) (lf 10671562899) (lf 10671562899)) (node (lf 16711622809) (lf 8855355976573503766558) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 9372062999808240975958) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663513274) (lf 9224281840953506480140) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 990879889489084556) (lf 963872580610580538) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105533) (lf 8043618180232095678508) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 1044923633766301710) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 16375513108) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 135253487173706) (lf 22541666230281)) (node (lf 92919941079177) (lf 9150512881256066826256) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139655) (lf 8043681236124437119030) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052578913616040) (lf 14093918290) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43433863536651) (lf 3219847) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825639461) (lf 7896026204447548293148) (lf 3825639461) (lf 3825639461)) (node (lf 1098999269854716114) (lf 7822347340931912024140) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684415537855774774) (lf 134149546344456) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 963870386419859602) (lf 981891931754414110) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 4094124077) (lf 9372080983420424912926) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 725157614459142152) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606779068) (lf 7748326143371455447054) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12819095695) (lf 963883575726948419) (lf 12819095695) (lf 12819095695)) (node (lf 47834058006599) (lf 7896026214343152943150) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 141300532297748) (lf 761937) (lf 761937)) (node (lf 3522841) (lf 1099005860212703252) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001391241) (lf 3539291) (lf 9224317901636362715206) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 6641539518842936737816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8191291231262545068174) (lf 9372026953419035902006) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 201219084238894) (lf 1098987171535028294) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 927837191354318991) (lf 878285499884830736) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1098981675520925860) (lf 8855401011470265925660) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12618104422856248672326) (lf 9372062994310682837068) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9150697582724241866934) (lf 7305550241306580729868) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 32437539397643) (lf 927836086473351212) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091037) (lf 8043618178033072422952) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855771) (lf 725164211797442572) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056895) (lf 127552879132686) (lf 1056895) (lf 1056895))) (node (node (lf 160532187643941) (lf 1144031961552699459) (lf 160532187643941) (lf 160532187643941)) (node (lf 8486466154191170060422) (lf 8855364992568851546158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1777825) (lf 10335821850) (lf 1777825) (lf 1777825)) (node (lf 3162407) (lf 134150754304026) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 9372026936926361485336) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948559) (lf 9371900854828492554298) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 1157559260223012968) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 878287699444989976) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639543) (lf 7600842271570151194654) (lf 8120639543) (lf 8120639543)) (node (lf 16577650887) (lf 9372062995410194464846) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812229816) (lf 7748326142271943819276) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 837756402579759250) (lf 1144009971319988270) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292319) (lf 9298086847040151207976) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 88520215658510) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 9224416950041839468558) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 972891882211819656) (lf 7527091336166825705524) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577798375) (lf 1157552658589745188) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 111061680865316) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 90169349832837) (lf 3408201) (lf 7453376409769309945894) (lf 90169349832837)) (node (lf 26940786663461) (lf 7822230214356251344912) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167996941) (lf 8855419039062914973748) (lf 5167996941) (lf 5167996941)) (node (lf 136904835899593) (lf 1125991177113255974) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891648401540) (lf 3277175) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 8043555121041219354652) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056162730178) (lf 9298086864632337252424) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618382004) (lf 909801896485748744) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429708441) (lf 1080949679992627228) (lf 14429708441) (lf 14429708441)) (node (lf 8254890043) (lf 9150512888952648220702) (lf 8254890043) (lf 8254890043)) (node (lf 16711885001) (lf 9298276025712291807322) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 693632409685622798) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1135009369000796218) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 9371864818334892130348) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 1125988427059118094) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 945864778902454292) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188989886728896521) (lf 3391829) (lf 135254024044626) (lf 1188989886728896521)) (node (lf 128105521160359) (lf 9372080975723843518480) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302214671) (lf 9371864823832450269238) (lf 5302214671) (lf 5302214671)) (node (lf 8389238829) (lf 16375513121) (lf 8389238829) (lf 8389238829))) (node (node (lf 9961593105864873598986) (lf 3342715) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3557072917) (lf 7527109337371195686940) (lf 3557072917) (lf 3557072917)) (node (lf 134155184283858) (lf 8855392030659290234956) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905775440087) (lf 7748524298456525225992) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1253401) (lf 783718698635870248) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 8855220874082240544808) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 725164211529007112) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243728959) (lf 7748371179367729233934) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 270367) (lf 1117005965339246659) (lf 270367) (lf 270367)) (node (lf 1468220762355195970) (lf 9371783754641110941742) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 106390194915959185433296928) (lf 141302814277652) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 90170288537626) (lf 3375389) (lf 3375389)))) (node (node (node (lf 6198790635083801870468) (lf 3440993) (lf 9224471026222716846154) (lf 6198790635083801870468)) (node (lf 12483674284) (lf 8043492068447412797464) (lf 12483674284) (lf 12483674284)) (node (lf 5436465225) (lf 8855337977568157040698) (lf 5436465225) (lf 5436465225)) (node (lf 925745) (lf 1157562556476244038) (lf 925745) (lf 925745))) (node (node (lf 26939175854093) (lf 783705504496336912) (lf 26939175854093) (lf 26939175854093)) (node (lf 7986470967) (lf 9371927859933582409756) (lf 7986470967) (lf 7986470967)) (node (lf 135804250415303) (lf 8855401038958056620110) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393833) (lf 9076437672385918910476) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738707979) (lf 1144008871808360492) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341791) (lf 7822320299542938452008) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 9395511308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105599) (lf 7453376396575170412558) (lf 2105599) (lf 2105599))) (node (node (lf 125905692598437) (lf 1135026961187029059) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532535098593321030) (lf 8855392014166615818286) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 2900034) (lf 945844442769276954) (lf 2900034) (lf 2900034)) (node (lf 3309863) (lf 7748524308352129875994) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217805837) (lf 3309933) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 6641539521041959993372) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 9371909862027747311674) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 1108019659557224564) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252850312) (lf 900803493190197272) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 7379508364282998194206) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 9298239993616737894484) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 91268860657676) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981886983952621714) (lf 954862082686738484) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325151) (lf 9150548923247225389096) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 738678859104550926) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 891797393312530452) (lf 3416479) (lf 3416479))) (node (node (lf 161631833489447) (lf 7526956208386795044880) (lf 161631833489447) (lf 161631833489447)) (node (lf 1044953874766045320) (lf 9371765743541136310324) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16577781927) (lf 1157562554194542628) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 135250937036836) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 17314627594) (lf 3440961) (lf 9224281854147646013476) (lf 17314627594)) (node (lf 127005875314855) (lf 7379400270195359711248) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175256454401242972170) (lf 8855355988668131672116) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 66528037642281) (lf 1157533967026012198) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 855780697969049742) (lf 7895918118056491204636) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 50033618231379) (lf 9150666026733141884986) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 5239505895649074839560) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29139004497941) (lf 1134990677303123992) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 8043618172535514284062) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 9150566962934502342742) (lf 5973385241) (lf 5973385241)) (node (lf 1702429936701104186) (lf 134149814779916) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 33537051025421) (lf 981891933365026870) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 9150666016837537234984) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 17248141326) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 1125984577425457172) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171591) (lf 3244363) (lf 127556637229126) (lf 1171591)) (node (lf 57728185999397) (lf 7822320286348798918672) (lf 57728185999397) (lf 57728185999397)) (node (lf 120960239378634) (lf 9298239976024551850036) (lf 120960239378634) (lf 120960239378634)) (node (lf 132506789159081) (lf 17248600134) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 25839664226315) (lf 3424633) (lf 25839664226315) (lf 25839664226315)) (node (lf 8855234388183685070992) (lf 7822230220953321111580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1744981) (lf 8855419050058031251528) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 90169080578056) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429708435) (lf 783713201077731358) (lf 14429708435) (lf 14429708435)) (node (lf 16845873339) (lf 9150566932148176764958) (lf 16845873339) (lf 16845873339)) (node (lf 51133398278219) (lf 9372081028500401651824) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389566525) (lf 1098956382188765198) (lf 8389566525) (lf 8389566525))) (node (node (lf 10551960966121102983182) (lf 1117002666804314179) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 581699) (lf 9150666019036560490540) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 141298250317844) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 945866977925742612) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261111943) (lf 3424599) (lf 135256305746036) (lf 110512261111943)) (node (lf 128105521160357) (lf 7600761203478323494936) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912858300559) (lf 9371900852629469298742) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751503) (lf 16778535034) (lf 8523751503) (lf 8523751503))) (node (node (lf 113811198713999) (lf 3539325) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025317) (lf 9297996768450533867548) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470535) (lf 9298122895628379537484) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310323415) (lf 8560235080896750436360) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14563877001) (lf 963862685005930536) (lf 14563877001) (lf 14563877001)) (node (lf 12685107373) (lf 7379517376979811090472) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 1157552656710696968) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889919) (lf 91268994875406) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1319069) (lf 1080980466318344259) (lf 1319069) (lf 1319069)) (node (lf 127008023060679) (lf 8043699246124900122670) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826977) (lf 141304022384660) (lf 1826977) (lf 1826977)) (node (lf 3522847) (lf 9224110711864247484442) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7379454317793767399556) (lf 3162467) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4094009381) (lf 6715425574329711493144) (lf 4094009381) (lf 4094009381)) (node (lf 5436448785) (lf 9371864826031473524794) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 1157560357721391178) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072136) (lf 927820693310562320) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577405111) (lf 9372080982320913285148) (lf 16577405111) (lf 16577405111)) (node (lf 14967038163) (lf 9150566958536455831630) (lf 14967038163) (lf 14967038163)) (node (lf 136905775554777) (lf 909804095509004300) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102815008792731) (lf 927837185984978990) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 8855355982071061905448) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 909815644810723340) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 9076707889463073259534) (lf 3187075) (lf 3187075))) (node (node (lf 125906229502117) (lf 1135039055815114819) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 9371927869829187059758) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892547) (lf 1157560354500165658) (lf 1892547) (lf 1892547)) (node (lf 3506473) (lf 91270471270436) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 108862791794726) (lf 1204359)) (node (lf 127005338427527) (lf 7822131135164449013776) (lf 127005338427527) (lf 127005338427527)) (node (lf 113263389532354) (lf 9150512901047276126260) (lf 113263389532354) (lf 113263389532354)) (node (lf 1621361844068098088) (lf 1157540564095877158) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 112711552868493) (lf 3178869) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 9297870667660967264284) (lf 7583703081) (lf 7583703081)) (node (lf 120410953392339) (lf 9372080998813587701818) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 7748263089678137262088) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1243022086335823893) (lf 783712101566103580) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16711622837) (lf 7600959365160463040542) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 9298239994716249522262) (lf 14564384981) (lf 14564384981)) (node (lf 140204578660539) (lf 7748524300655548481548) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 103914386186381) (lf 1144014369366499382) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548473) (lf 9372080988917983051816) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 1157536164438687758) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 13556596756) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3293521) (lf 115462277578826) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 7896134284241535614992) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120960038027404) (lf 9372080995515052818484) (lf 120960038027404) (lf 120960038027404)) (node (lf 8855486620552901755048) (lf 17248632906) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43433863553039) (lf 3539321) (lf 43433863553039) (lf 43433863553039)) (node (lf 20535787572) (lf 9371756723147742019612) (lf 20535787572) (lf 20535787572)) (node (lf 12544308438262711230546) (lf 9372026963314640552008) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684415537923154006) (lf 111059801817096) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14429905031) (lf 927828389891956766) (lf 14429905031) (lf 14429905031)) (node (lf 1126004373065261210) (lf 9298239963929923944478) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694859) (lf 2105377) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975708) (lf 6125012664882062114830) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10671579279) (lf 1135019264605519939) (lf 10671579279) (lf 10671579279)) (node (lf 1663171) (lf 7379508373079091216430) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 1318932) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 1126010965704917012) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001325701) (lf 3359067) (lf 9224281872839343685702) (lf 92919001325701)) (node (lf 6789194545579406164104) (lf 9297861658262689251352) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 122609439694991) (lf 9150566945342316298294) (lf 122609439694991) (lf 122609439694991)) (node (lf 201219084517454) (lf 1157536168196784198) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 783713206245908614) (lf 3506559) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134153036562613) (lf 8855355975473992138780) (lf 134153036562613) (lf 134153036562613)) (node (lf 12617996333166656897094) (lf 9298239989218691383372) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9372063017957968363734) (lf 6051171644292049518604) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 17044376608779) (lf 783720897659125804) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091061) (lf 9371765736944066543656) (lf 16980091061) (lf 16980091061)) (node (lf 122610245001371) (lf 1157562552315494408) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061709118423230) (lf 108861181181966) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 29140078370853) (lf 1080981565829988419) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093634) (lf 7822347324439237607470) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810593) (lf 1157516374034399258) (lf 1810593) (lf 1810593)) (node (lf 3260709) (lf 111061009776666) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1812062219) (lf 3309923) (lf 1812062219) (lf 1812062219)) (node (lf 12684992677) (lf 8043618169236979400728) (lf 12684992677) (lf 12684992677)) (node (lf 101553901283135817486237712) (lf 9298086856935755857978) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577880275) (lf 1157559258746617938) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316511015049) (lf 1116971880478695440) (lf 97316511015049) (lf 97316511015049)) (node (lf 16577388711) (lf 6862963501421172195358) (lf 16577388711) (lf 16577388711)) (node (lf 135804653068487) (lf 9298239990318203011150) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641238745) (lf 1107962482066096140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102815008776339) (lf 1080959575597277230) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 8043708250025619996712) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1157559254048997388) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 9076743918260092289038) (lf 3252619) (lf 3252619))) (node (node (lf 1026915284316102788) (lf 1135043453861691459) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128106595147913) (lf 9298276001523035996206) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1157533966891794468) (lf 15638241445) (lf 15638241445)) (node (lf 3277107) (lf 9076545771971115532324) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 9463472261) (lf 3293511) (lf 134151559610406) (lf 9463472261)) (node (lf 1035927981128999046) (lf 6420223621556246741008) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5436448843) (lf 9150539922645040398388) (lf 5436448843) (lf 5436448843)) (node (lf 136904835915945) (lf 1157559255793827878) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552966797) (lf 3211639) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 7379454319987958022172) (lf 11879702673) (lf 11879702673)) (node (lf 133605361377491) (lf 9371864833728054919240) (lf 133605361377491) (lf 133605361377491)) (node (lf 134705544077493) (lf 693629111150739464) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282175635) (lf 963856087936163868) (lf 12282175635) (lf 12282175635)) (node (lf 9150418326558640242840) (lf 9298077834343338311710) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368585) (lf 9150666044325327929434) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663316666) (lf 8560235083095773691916) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 990895282853224602) (lf 981886979388497978) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515697) (lf 7600977387255553949740) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 1157552657113350158) (lf 8523604055) (lf 8523604055)) (node (lf 3293455) (lf 16509747220) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 137452510462026) (lf 40133852274697)) (node (lf 128104447402149) (lf 9371873810140984098832) (lf 128104447402149) (lf 128104447402149)) (node (lf 52232104534087) (lf 8855337975369133785142) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389533773) (lf 17248698450) (lf 8389533773) (lf 8389533773))) (node (node (lf 43433863667727) (lf 3244411) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852204085) (lf 8855256896282189807644) (lf 7852204085) (lf 7852204085)) (node (lf 120960776315090) (lf 8855365009061525962828) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905775538391) (lf 135249057988616) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 963870386017157254) (lf 1080950779504255006) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 4094124061) (lf 7379481348182792060968) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357961290) (lf 1157503178686709768) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609204125884) (lf 8559982882616152113166) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14966579343) (lf 981897974504865859) (lf 14966579343) (lf 14966579343)) (node (lf 12027664488512367419458) (lf 9150404811357684154414) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 729169) (lf 141300800765972) (lf 729169) (lf 729169)) (node (lf 3244315) (lf 1108013059601661972) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 9076743951245441122378) (lf 110511187435657)) (node (lf 8560118009301034123400) (lf 6862900447727854010392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 999913480378728590) (lf 9372062982216054931510) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1974385) (lf 1157559257941311558) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354310790) (lf 702640711203520528) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1499191) (lf 8855419025868775440412) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 9372081008709192351820) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957162926262) (lf 7453124193896525578252) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50029725442059) (lf 981879282807103532) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564735) (lf 8855274917277769089064) (lf 1564735) (lf 1564735)) (node (lf 138003407790235) (lf 1157509776025010188) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056893) (lf 134149948997646) (lf 1056893) (lf 1056893))) (node (node (lf 160532187676709) (lf 1080983764853276739) (lf 160532187676709) (lf 160532187676709)) (node (lf 8486466157489704943750) (lf 9150512897748741242926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105553) (lf 17248239642) (lf 2105553) (lf 2105553)) (node (lf 3211559) (lf 135250265948186) (lf 3211559) (lf 3211559)))) (node (node (node (lf 24740957921293) (lf 3342697) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 9372080980121890029592) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 8043744288718243676218) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 1157560359734657128) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6493974569610265067656) (lf 711652308504789016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639465) (lf 8043564129339985739806) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 9372081009808703979598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302006923448) (lf 9224065668171392303116) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 981871590655615122) (lf 819754092724666420) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325175) (lf 9371873823335123632168) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 141296773791758) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 9076897040647423164430) (lf 3318163) (lf 3318163))) (node (node (lf 30239724216359) (lf 5756068777307456864272) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044949476249747592) (lf 7822239241346715402292) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257863) (lf 1157559255659610148) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 115459727441956) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 9597689991) (lf 3457353) (lf 9002920926362240368678) (lf 9597689991)) (node (lf 22542605918217) (lf 9371765723749927010320) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448781) (lf 9150566944242804670516) (lf 5436448781) (lf 5436448781)) (node (lf 136904835899561) (lf 1157562554328760358) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918828892453732493) (lf 3309943) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686381) (lf 6862972507520915324956) (lf 16174686381) (lf 16174686381)) (node (lf 8043744303020015894674) (lf 9371873840927309676616) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9150688575524852891828) (lf 1044909887320129544) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282175623) (lf 1116978477548462108) (lf 12282175623) (lf 12282175623)) (node (lf 8254906427) (lf 9371873817837565493278) (lf 8254906427) (lf 8254906427)) (node (lf 14564270233) (lf 9372063002007264231514) (lf 14564270233) (lf 14564270233)) (node (lf 8389615733) (lf 9529622542) (lf 8389615733) (lf 8389615733))) (node (node (lf 34636696870927) (lf 1144016568389754938) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105521) (lf 7896134299634698403884) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 1157562552718147598) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 1044943972181000212) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188989886728962057) (lf 3473749) (lf 137453047332946) (lf 1188989886728962057)) (node (lf 128104447402121) (lf 5829873772398985314328) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989319) (lf 7896134305132256542774) (lf 6375989319) (lf 6375989319)) (node (lf 200119438671948) (lf 16375881844) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 96216999387271) (lf 3375485) (lf 96216999387271) (lf 96216999387271)) (node (lf 7852171301) (lf 7822257242551085383708) (lf 7852171301) (lf 7852171301)) (node (lf 134155184308437) (lf 9150539935839179931724) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905775308983) (lf 7748542312855034740744) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10330573028833030774804) (lf 819747495654899752) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094009373) (lf 9150368779262130241576) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 738678858701897736) (lf 138003542139091) (lf 138003542139091)) (node (lf 8523833439) (lf 8560027918612425900046) (lf 8523833439) (lf 8523833439))) (node (node (lf 270365) (lf 1135020364117164099) (lf 270365) (lf 270365)) (node (lf 1468220762757849154) (lf 7600959373956556062766) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827037) (lf 141303619682324) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 7305649328194964455450) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379382255801213173892) (lf 3473761) (lf 9224480033421971603530) (lf 7379382255801213173892)) (node (lf 1425580) (lf 9150296712871999160344) (lf 1425580) (lf 1425580)) (node (lf 7583965263) (lf 9150485882748046737466) (lf 7583965263) (lf 7583965263)) (node (lf 140753663492304) (lf 945866983227408458) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 44531361898509) (lf 810727102260609040) (lf 44531361898509) (lf 44531361898509)) (node (lf 7986405415) (lf 9150666010240467468316) (lf 7986405415) (lf 7986405415)) (node (lf 14564384967) (lf 9150548944137946316878) (lf 14564384967) (lf 14564384967)) (node (lf 113643749955258445950812216) (lf 9224011624975863758860) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10404369013426501156891) (lf 819750794189783086) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341883) (lf 7896107275837910876200) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 10805673996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105597) (lf 7748524301755060109326) (lf 2105597) (lf 2105597))) (node (node (lf 99517145063557) (lf 1144034160575987779) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101460473106039095304) (lf 9371900848231422787630) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1892581) (lf 1157540563290570778) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 9224263834251578359834) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9887652997286160605194) (lf 3162479) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879702671) (lf 6715326497336932417564) (lf 11879702671) (lf 11879702671)) (node (lf 16174948553) (lf 8855419042361449857082) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768820) (lf 1157560360539963508) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7674638256168252833928) (lf 918841536568459288) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 7822230222052832739358) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 9372026969911710318676) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 108861046964236) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 1080962874132160564) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 9371909852132142661672) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 747686058359308302) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 945840589646282772) (lf 3449251) (lf 3449251))) (node (node (lf 161631833538599) (lf 8855121781696298680336) (lf 161631833538599) (lf 161631833538599)) (node (lf 1663051) (lf 8043618184630142189620) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 11140382753) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 137449960325156) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1106053) (lf 3473729) (lf 8560235096289913225252) (lf 1106053)) (node (lf 127004935774343) (lf 8043483056850111528976) (lf 127004935774343) (lf 127004935774343)) (node (lf 12175256455500754599946) (lf 9150503893848021368884) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129453998121) (lf 909818394999078950) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112709673787525) (lf 3309935) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288702993) (lf 8043492070646436053020) (lf 3288702993) (lf 3288702993)) (node (lf 1522263958689046594) (lf 9298239979323086733370) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104933028053) (lf 630578715964833800) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46731190542357) (lf 711654507528044572) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 9150422816960100646942) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 9298140915524447191126) (lf 8120901705) (lf 8120901705)) (node (lf 1702428837122097210) (lf 135249326424076) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 51129237069837) (lf 1080963973643788342) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 9298239969427482083368) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 891801246435426318) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 11006148628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 134153707094086) (lf 11208351879)) (node (lf 57727112224777) (lf 8043681215233716191248) (lf 57727112224777) (lf 57727112224777)) (node (lf 990906280989769868) (lf 9372026952319524274228) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136904835670185) (lf 13556596769) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43431850270731) (lf 3449251) (lf 43431850270731) (lf 43431850270731)) (node (lf 3959873589) (lf 8043591149838238384156) (lf 3959873589) (lf 3959873589)) (node (lf 64327403610195) (lf 9150566955237920948296) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827109511223) (lf 7748371176069194350600) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429905043) (lf 837756396606275614) (lf 14429905043) (lf 14429905043)) (node (lf 12819325083) (lf 9298140884738121613342) (lf 12819325083) (lf 12819325083)) (node (lf 67626206978123) (lf 9372081032898448162936) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 1107963581577723918) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551960982613844549658) (lf 1135017065582231619) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 614467) (lf 9372026947921477763116) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 91270269943828) (lf 14967038111) (lf 14967038111)) (node (lf 3293461) (lf 1044946171204288532) (lf 3293461) (lf 3293461)))) (node (node (node (lf 84122371432581) (lf 3473751) (lf 137455329034356) (lf 84122371432581)) (node (lf 128104447385737) (lf 7895909108658213191704) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858267791) (lf 8855401025763917086774) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751471) (lf 17249026170) (lf 8523751471) (lf 8523751471))) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 9371783744745506291740) (lf 134702859460773) (lf 134702859460773)) (node (lf 65427317907539) (lf 8855419052257054507084) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204310323383) (lf 9002956938666584981512) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14564139161) (lf 1080956277062393896) (lf 14564139161) (lf 14564139161)) (node (lf 12685107357) (lf 8043600163634562908200) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 1157559253780561928) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061709118619870) (lf 7453232281387094294542) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1319065) (lf 1144030862041055299) (lf 1319065) (lf 1319065)) (node (lf 127007083520135) (lf 8855355985369596788782) (lf 127007083520135) (lf 127007083520135)) (node (lf 1810649) (lf 738678859909857306) (lf 1810649) (lf 1810649)) (node (lf 3178789) (lf 91269800181786) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 3020201997) (lf 9297969744653746339864) (lf 3020201997) (lf 3020201997)) (node (lf 7583965257) (lf 7896134307331279798330) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 1157562556744679498) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849055752) (lf 963849490866397200) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292327) (lf 6420223629252828135454) (lf 12819292327) (lf 12819292327)) (node (lf 135804116164807) (lf 9298140911126400680014) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 945832893064839180) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 102814874558611) (lf 954858784151855150) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341855) (lf 9298077839840896450600) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 945844441829752844) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 9224281842053018107918) (lf 3195139) (lf 3195139))) (node (node (lf 125905692565637) (lf 1135039060579942512) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 9150666020136072118318) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 1157562553523453978) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 7305658340891777351716) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 111061815083046) (lf 1597575)) (node (lf 819750800968704134) (lf 7895918111459421437968) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119860459299010) (lf 9298086853637220974644) (lf 119860459299010) (lf 119860459299010)) (node (lf 1621357445551554600) (lf 1044926383820439590) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 95118293049477) (lf 3277173) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703057) (lf 9371657643955939688476) (lf 7583703057) (lf 7583703057)) (node (lf 118211795902611) (lf 8855355999663247949896) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461525) (lf 9002641686692668473352) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243039680132481045) (lf 810733699330375708) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416524441) (lf 8043681222930297585694) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 9372026971011221946454) (lf 14564384969) (lf 14564384969)) (node (lf 138005018534075) (lf 8560199054298754662412) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 121506572230797) (lf 1144021519950659638) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548465) (lf 7822230229749414133804) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 945844441963970574) (lf 8523604059) (lf 8523604059)) (node (lf 3293453) (lf 14093533204) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 127556905664586) (lf 13356032135)) (node (lf 97318121824421) (lf 8043708236831480463376) (lf 97318121824421) (lf 97318121824421)) (node (lf 120960239378572) (lf 8043618185729653817398) (lf 120960239378572) (lf 120960239378572)) (node (lf 9150634525732254580904) (lf 14093533217) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 25840603750411) (lf 3187075) (lf 25840603750411) (lf 25840603750411)) (node (lf 20535787574) (lf 6863008536317934354460) (lf 20535787574) (lf 20535787574)) (node (lf 12544308438262711230484) (lf 9372062992111659581512) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1684415537923153974) (lf 115457848393736) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 819742003801768070) (lf 954870333990141982) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 1548349) (lf 9372026940224896368670) (lf 1548349) (lf 1548349)) (node (lf 50033349713947) (lf 141302814277665) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975676) (lf 84671925010446) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12819095707) (lf 1144026463994478659) (lf 12819095707) (lf 12819095707)) (node (lf 1728707) (lf 7600869301964008489006) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 1056788) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 1044950569250865172) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187370117) (lf 3391835) (lf 9002956972751445442630) (lf 110511187370117)) (node (lf 8560118009301034123428) (lf 9371648634557661675544) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439662223) (lf 9298140897932261146678) (lf 122609439662223) (lf 122609439662223)) (node (lf 201219084517422) (lf 1157540566243360838) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 927828394321764486) (lf 3539327) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134152768102564) (lf 9371864809538799108124) (lf 134152768102564) (lf 134152768102564)) (node (lf 12618104422856315822162) (lf 9372026965513663807564) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9372063017957968363702) (lf 6124958620587021942796) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 32437673631771) (lf 819749694678155308) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 7379535391378320605224) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 725157614727577612) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153061708849987774) (lf 111060204470286) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1315079681447624741) (lf 1117010363385823299) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7896134315035445444742) (lf 7896134300734210031662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1777873) (lf 10335035418) (lf 1777873) (lf 1777873)) (node (lf 3309861) (lf 115459056353306) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5033287691) (lf 3342691) (lf 5033287691) (lf 5033287691)) (node (lf 11611185293) (lf 9371864807339775852568) (lf 11611185293) (lf 11611185293)) (node (lf 14027448525) (lf 9371873833230728282170) (lf 14027448525) (lf 14027448525)) (node (lf 16846315731) (lf 1157560358258262098) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697059465) (lf 1134986279256612880) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974287311014) (lf 8043555122140730982430) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967038151) (lf 9372026966613175435342) (lf 14967038151) (lf 14967038151)) (node (lf 136905641107641) (lf 1125976880844013580) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120409073901723) (lf 1116988373153112110) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325179) (lf 8855364989270316662824) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 1157560353560641548) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 9003056021156922195982) (lf 3260675) (lf 3260675))) (node (node (lf 1026919682362613892) (lf 1144050653250650179) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128107668906121) (lf 9372062977818008420398) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 1157536165915082788) (lf 16443547813) (lf 16443547813)) (node (lf 3309875) (lf 9224119724561060380708) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 11074084997) (lf 3342663) (lf 135251071254566) (lf 11074084997)) (node (lf 1035927981531652230) (lf 7379481334988652527632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 9298113875234985246772) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608430249) (lf 1107976778603741222) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 774704907479523460) (lf 3228023) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174686383) (lf 8043537106642709839900) (lf 16174686383) (lf 16174686383)) (node (lf 120410953375891) (lf 8855365006862502707272) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618513108) (lf 9126969352) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429659283) (lf 981870486714081308) (lf 14429659283) (lf 14429659283)) (node (lf 1531963) (lf 7896134291938117009438) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 9298239996915272777818) (lf 16711885013) (lf 16711885013)) (node (lf 1135045111048782010) (lf 9076842996352382992396) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 8117414157133615939724) (lf 981891933633462330) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515681) (lf 8043699245025388494892) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 1157559254183215118) (lf 6376054815) (lf 6376054815)) (node (lf 3375377) (lf 16778215444) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926016521) (lf 3293523) (lf 127557442535506) (lf 40134926016521)) (node (lf 97318121824393) (lf 9298239956233342550032) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302214727) (lf 9150485880549023481910) (lf 5302214727) (lf 5302214727)) (node (lf 8389533741) (lf 15570575464) (lf 8389533741) (lf 8389533741))) (node (node (lf 9961593097067841052682) (lf 3277179) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094074917) (lf 9371765730346996776988) (lf 4094074917) (lf 4094074917)) (node (lf 1098999269854716114) (lf 9150512914241415659596) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672215) (lf 137448081276936) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 963870386419859590) (lf 1116979577060089886) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 8389107771) (lf 7600842277067709333544) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961242) (lf 88519813005320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 90169483231246) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 981897981551394894) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12027664488512367419458) (lf 8043618181331607306286) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1056857) (lf 115459526115348) (lf 1056857) (lf 1056857)) (node (lf 3277083) (lf 1126027458379579412) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 9076843030437243453514) (lf 110512261177481)) (node (lf 8560118009301034107016) (lf 7379409281792660979736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 999913480378695822) (lf 9372080996614564446262) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 925801) (lf 1157560357452955718) (lf 925801) (lf 925801))) (node (node (lf 1187857) (lf 878288798419763216) (lf 1187857) (lf 1187857)) (node (lf 3825655847) (lf 9150566931048665137180) (lf 3825655847) (lf 3825655847)) (node (lf 135804250415315) (lf 8855392031758801862734) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372058511608756486326) (lf 7748272099076415275020) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50031738724379) (lf 1080958476085649452) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 9150422822457658785832) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 747686058225090572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 135249460641806) (lf 1056889) (lf 1056889))) (node (node (lf 99517413531813) (lf 1080983770423492698) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 9298086850338686091310) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 1157533966220705818) (lf 1712289) (lf 1712289)) (node (lf 3227943) (lf 137449289236506) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42333143965709) (lf 3178861) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154436111) (lf 6346391615862070296604) (lf 3154436111) (lf 3154436111)) (node (lf 14027432137) (lf 8855401027962940342330) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 1126027460996972648) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674566190327676371080) (lf 756688304778575896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 8855220868584682405918) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 9150566961834990714964) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 90169349013516) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 981886983952629915) (lf 837768491234181172) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 8855392010868080934952) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 725164211931660302) (lf 8389369885) (lf 8389369885)) (node (lf 3326211) (lf 747682203089190932) (lf 3326211) (lf 3326211))) (node (node (lf 1324087980348211239) (lf 5829855753602429288464) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1044953874296258696) (lf 8855256909476329340980) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257831) (lf 1157560355171254308) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 127554355527716) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1122439) (lf 3490121) (lf 9224281855247157641254) (lf 1122439)) (node (lf 57727112241189) (lf 8043618164838932889616) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241755149) (lf 9298140896832749518900) (lf 6241755149) (lf 6241755149)) (node (lf 128108474212521) (lf 13288128545) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828892453707908) (lf 3342711) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879653521) (lf 7379481341585722294300) (lf 11879653521) (lf 11879653521)) (node (lf 8929188018558074372242) (lf 8855401035659521736776) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 1107960283042840584) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429659271) (lf 1134992876326379548) (lf 14429659271) (lf 14429659271)) (node (lf 8254873627) (lf 8043735266125826129950) (lf 8254873627) (lf 8254873627)) (node (lf 16711884953) (lf 9372081016405773746266) (lf 16711884953) (lf 16711884953)) (node (lf 8389615709) (lf 909805195020632078) (lf 8389615709) (lf 8389615709))) (node (node (lf 52228882915343) (lf 927851479636181059) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 9298113870836938735660) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 88521021014036) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 1098987168514752532) (lf 3522833) (lf 3522833)))) (node (node (node (lf 84122371432583) (lf 3539285) (lf 134155988795496) (lf 84122371432583)) (node (lf 97318121808009) (lf 6862891440528599253016) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302181903) (lf 8043708257722201391158) (lf 5302181903) (lf 5302181903)) (node (lf 200119438671916) (lf 17248977012) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 113809185431687) (lf 3391869) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852171285) (lf 8043618171436002656284) (lf 7852171285) (lf 7852171285)) (node (lf 1761367) (lf 9298113888429124780108) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 8560199052099731406856) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330573028833030774792) (lf 900812289283219496) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107757) (lf 9371729708147047514152) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439131) (lf 10805641224) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523833407) (lf 9002749776382260445198) (lf 8523833407) (lf 8523833407))) (node (node (lf 270361) (lf 1135020368882270286) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 8855337970971087274030) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 135250735710228) (lf 1827033) (lf 1827033)) (node (lf 3359007) (lf 7453223280784909303834) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7379454313395251101828) (lf 3490145) (lf 9003056058540317540434) (lf 7379454313395251101828)) (node (lf 1523884) (lf 9297870665461944008728) (lf 1523884) (lf 1523884)) (node (lf 5436465169) (lf 8043699252721969889338) (lf 5436465169) (lf 5436465169)) (node (lf 140753663492272) (lf 1157540566511796298) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 26939175854089) (lf 819734301515366416) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544570728486) (lf 9298239962830412316700) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16577667287) (lf 9298122896727891165262) (lf 16577667287) (lf 16577667287)) (node (lf 113643749955258445145505848) (lf 738667307118788620) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10404369013426366930954) (lf 837765192699297838) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228309039) (lf 8043681228427855724584) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 17248124940) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105593) (lf 8560181040999756775438) (lf 2105593) (lf 2105593))) (node (node (lf 125906229469349) (lf 1144034165206794330) (lf 125906229469349) (lf 125906229469349)) (node (lf 12101532530700077023240) (lf 8855401021365870575662) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1990885) (lf 1044923634571608090) (lf 1990885) (lf 1990885)) (node (lf 3375401) (lf 8560235090792355086362) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9887797121270329483274) (lf 3211631) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819226791) (lf 6862900449926877265948) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 9150566947541339553850) (lf 14027399313) (lf 14027399313)) (node (lf 1675405039931916340) (lf 1157562559563251828) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1269907) (lf 927825091357073432) (lf 1269907) (lf 1269907)) (node (lf 8120639513) (lf 8043591150937750011934) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 9298276022413756923988) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 111060070252556) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15944730714125) (lf 1116991671687995444) (lf 15944730714125) (lf 15944730714125)) (node (lf 516145) (lf 8855419032465845207080) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 1157516373229092878) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 1044919782924828692) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 9297843639466133225488) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 7822320306140008218676) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108013067185733798) (lf 11141390374) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3350935) (lf 7748524313849688014884) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1204357) (lf 3506497) (lf 9076743930354720194596) (lf 1204357)) (node (lf 100617059360903) (lf 7379409277394614468624) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416455883) (lf 9371864822732938641460) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 1157536166049300518) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 8855148809891132719132) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157712302146) (lf 9372026955618059157562) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028021) (lf 76974940848136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46732801155093) (lf 878288799225069596) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 9297996769550045495326) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 9371927891819419615318) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936633724986) (lf 137448349712396) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736280076) (lf 1116992771199623222) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 9372026945722454507560) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 1157533965415399438) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 11140382740) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 135253218738246) (lf 13355835527)) (node (lf 57727649128457) (lf 9298077826646756917264) (lf 57727649128457) (lf 57727649128457)) (node (lf 114362968260748) (lf 9298276004821570879540) (lf 114362968260748) (lf 114362968260748)) (node (lf 9150666052579048063176) (lf 13557309514) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 25840603766799) (lf 3473785) (lf 25840603766799) (lf 25840603766799)) (node (lf 168229171806260) (lf 8855247889082935050268) (lf 168229171806260) (lf 168229171806260)) (node (lf 64327672045651) (lf 9150666034429723279432) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440148023) (lf 91268592222216) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14429708423) (lf 900806791725080606) (lf 14429708423) (lf 14429708423)) (node (lf 16845889723) (lf 9371927861033094037534) (lf 16845889723) (lf 16845889723)) (node (lf 51133398212635) (lf 141296773898254) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245789) (lf 1125977980355641358) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614550798350) (lf 1144024264971190339) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 680003) (lf 9298276000423524368428) (lf 680003) (lf 680003)) (node (lf 17114587343) (lf 141298384551956) (lf 17114587343) (lf 17114587343)) (node (lf 3326229) (lf 1098989367538040852) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92918464454789) (lf 3490135) (lf 137455463252086) (lf 92918464454789)) (node (lf 128104984289417) (lf 8043483061248158040088) (lf 128104984289417) (lf 128104984289417)) (node (lf 122609439695047) (lf 9371909859828724056118) (lf 122609439695047) (lf 122609439695047)) (node (lf 7583948847) (lf 909835981346619425) (lf 7583948847) (lf 7583948847))) (node (node (lf 113811198697607) (lf 3383707) (lf 113811198697607) (lf 113811198697607)) (node (lf 103366442524836) (lf 8043681221830785957916) (lf 103366442524836) (lf 103366442524836)) (node (lf 65426781003847) (lf 9298140910026889052236) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 639588114242846732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878685320454280) (lf 1116985074618228776) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091067) (lf 8855256902879259574312) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 1157560353292206088) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061709118619838) (lf 9076545759876487626766) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1319057) (lf 981902372551442499) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 9298077843139431333934) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810641) (lf 1157515274522755098) (lf 1810641) (lf 1810641)) (node (lf 3195173) (lf 7305658335394219212826) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1812045835) (lf 3228003) (lf 1812045835) (lf 1812045835)) (node (lf 11879686309) (lf 9371765728147973521432) (lf 11879686309) (lf 11879686309)) (node (lf 5436416017) (lf 8043708259921224646714) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 1157552661676752978) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724190736521) (lf 981863889644314640) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322663) (lf 7379454321087469649950) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134471) (lf 9371927887421373104206) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 1044912086343385100) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407060603027) (lf 963865983540813870) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 9371864816135868874792) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 1157540562351046668) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 8560235084195285319694) (lf 3219847) (lf 3219847))) (node (node (lf 810742502202318980) (lf 1144046255204073539) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107668906183) (lf 9298239972726016966702) (lf 128107668906183) (lf 128107668906183)) (node (lf 133056343867586) (lf 11007172644) (lf 133056343867586) (lf 133056343867586)) (node (lf 3195187) (lf 7453232293481722200100) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 115459861659686) (lf 1597587)) (node (lf 1035927981531660455) (lf 8043492064049366286352) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119860593516738) (lf 8043735278220454035508) (lf 119860593516738) (lf 119860593516738)) (node (lf 132506789404873) (lf 1157552658723962918) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112710479093893) (lf 3309941) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 6641584557038233780252) (lf 11879702701) (lf 11879702701)) (node (lf 133605361361107) (lf 9150503904843137646664) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461493) (lf 78074452492296) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1243039680132513813) (lf 878304192388087836) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16711622825) (lf 8043699237328807100446) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 9298276023513268551766) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663513306) (lf 9076707888363561631756) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 846764701413228684) (lf 927843783054745658) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548449) (lf 9371765739143089799212) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 1157540562485264398) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 15570108436) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3195219) (lf 134153975529546) (lf 1122313)) (node (lf 101716168335525) (lf 8855364976076177129488) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 9297996782744185028662) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 14094180434) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43432789794827) (lf 3195259) (lf 43432789794827) (lf 43432789794827)) (node (lf 1482805) (lf 7527091322972686172188) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 9372081006510169096264) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684412239320891446) (lf 127552476479496) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 963857191877623942) (lf 963857187447791646) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 4094124085) (lf 9298275992726942973982) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 1157502079175065608) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345000124) (lf 7305604285601620901902) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218076303) (lf 954876376337989699) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630279) (lf 7600878309163263246382) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 2105364) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 1108000964973576212) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261111941) (lf 3490139) (lf 9076743949046417866822) (lf 110512261111941)) (node (lf 8560081976655523119240) (lf 6346391613663047041048) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 999913480378728646) (lf 9150666024534118629430) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 201218144714798) (lf 1157552660871446598) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 927837190414786694) (lf 684626312694005776) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134153036538020) (lf 8043735265026314502172) (lf 134153036538020) (lf 134153036538020)) (node (lf 12618104422856315822150) (lf 9298276018015710412876) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9372063017957968232630) (lf 78074720927756) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 50029859676187) (lf 918828887084392492) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 7600896320263237877800) (lf 16980091053) (lf 16980091053)) (node (lf 120410684874907) (lf 141296639574028) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 115458251046926) (lf 2105473) (lf 2105473))) (node (node (lf 160531650773029) (lf 1135024762163740739) (lf 160531650773029) (lf 160531650773029)) (node (lf 8486430125394151096454) (lf 8043708253324154880046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105561) (lf 10805788698) (lf 2105561) (lf 2105561)) (node (lf 3326245) (lf 127553684439066) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033385995) (lf 3178857) (lf 5033385995) (lf 5033385995)) (node (lf 12684992653) (lf 9298113859841822457880) (lf 12684992653) (lf 12684992653)) (node (lf 14027448521) (lf 8043735281518988918842) (lf 14027448521) (lf 14027448521)) (node (lf 1126035163149394130) (lf 1157562557281550418) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 97316510998665) (lf 1143993478645571600) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655833) (lf 7379481342685233922078) (lf 3825655833) (lf 3825655833)) (node (lf 16577716439) (lf 9298276019115222040654) (lf 16577716439) (lf 16577716439)) (node (lf 9445854497302812360920) (lf 84671790792716) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120409073868947) (lf 1135002771931029550) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292335) (lf 9150512894450206359592) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1157562552583929868) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 9076842997451894620174) (lf 3285391) (lf 3285391))) (node (node (lf 1026919682631049348) (lf 1144052852273938499) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1044953874766045382) (lf 9372080992216517935150) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 134155989721252) (lf 1157540563961659428) (lf 134155989721252) (lf 134155989721252)) (node (lf 3326259) (lf 108862657576996) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 11074117765) (lf 3375433) (lf 137450094542886) (lf 11074117765)) (node (lf 1384489) (lf 8855220860888101011472) (lf 1384489) (lf 1384489)) (node (lf 6241755211) (lf 9150548929844295155764) (lf 6241755211) (lf 6241755211)) (node (lf 132506789388489) (lf 1157560355305472038) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918820095555379332) (lf 3252619) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686313) (lf 6862963500321660567580) (lf 11879686313) (lf 11879686313)) (node (lf 133605361344659) (lf 9150512912042392404040) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513076) (lf 891787497707831304) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282224793) (lf 981891931620196380) (lf 12282224793) (lf 12282224793)) (node (lf 4094124059) (lf 8855364983772758523934) (lf 4094124059) (lf 4094124059)) (node (lf 14564368537) (lf 9372026973210245202010) (lf 14564368537) (lf 14564368537)) (node (lf 1144052310303523002) (lf 9224416948942327840780) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 990895282853224588) (lf 1080966172667043898) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 9150503889449974857772) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 1157560353694859278) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 909835981346619412) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 134154512400466) (lf 40134926082057)) (node (lf 101716168335497) (lf 9372026932528314974224) (lf 101716168335497) (lf 101716168335497)) (node (lf 43435743043599) (lf 9371846809433940754486) (lf 43435743043599) (lf 43435743043599)) (node (lf 7583932461) (lf 17248878696) (lf 7583932461) (lf 7583932461))) (node (node (lf 9961593105863934074890) (lf 3309947) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7852236853) (lf 7379535384781250838556) (lf 7852236853) (lf 7852236853)) (node (lf 134154915848402) (lf 9298086866831360507980) (lf 134154915848402) (lf 134154915848402)) (node (lf 140204444672183) (lf 7453376393276635529224) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 963870386419810438) (lf 1144001175226966046) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 4094074909) (lf 7895990182247599030312) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357895706) (lf 141296371138568) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523833463) (lf 7453223274187839537166) (lf 8523833463) (lf 8523833463))) (node (node (lf 1318945) (lf 1080977167783411779) (lf 1318945) (lf 1318945)) (node (lf 1468216364308684866) (lf 9297996778346138517550) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 729121) (lf 141301337702420) (lf 729121) (lf 729121)) (node (lf 3293467) (lf 6125057707475405668378) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 9076897073632771997770) (lf 110512261243017)) (node (lf 12550791341) (lf 7526983234382605828120) (lf 12550791341) (lf 12550791341)) (node (lf 1712209) (lf 8043681238323460374586) (lf 1712209) (lf 1712209)) (node (lf 925777) (lf 1126008769299300422) (lf 925777) (lf 925777))) (node (node (lf 9346855575561) (lf 756683906732064784) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228309031) (lf 9298140883638609985564) (lf 4228309031) (lf 4228309031)) (node (lf 14564384979) (lf 8043744299713359953998) (lf 14564384979) (lf 14564384979)) (node (lf 2039929) (lf 8559928838321111941132) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 1135001672419401772) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 7600959370658021179432) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 1157516373094875148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056881) (lf 137448483930126) (lf 1056881) (lf 1056881))) (node (node (lf 95119098552453) (lf 1117012562409111619) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 9371873826633658515502) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 1157536165243994138) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260711) (lf 7453376403172240179226) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217707533) (lf 3244397) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243471) (lf 6420178592157042720796) (lf 4228243471) (lf 4228243471)) (node (lf 16174948557) (lf 9298122885732774887482) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 1157562558757945448) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850316) (lf 810731500307120152) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 6862999530218191224862) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 9298140914424935563348) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 9002749775282748817420) (lf 2056315) (lf 2056315))) (node (node (lf 981886983818403986) (lf 900818886352986164) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325167) (lf 8855401018067335692328) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 1157509776159227918) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 10334978068) (lf 3350935) (lf 3350935))) (node (node (lf 161631296618535) (lf 7379382255796850196496) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262142083443769480) (lf 9297978767246163886132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 1125990077601628196) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 134151425392676) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 11208302727) (lf 3539273) (lf 111063962566726) (lf 11208302727)) (node (lf 57727112241161) (lf 9371783738148436525072) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 9371927873127721943092) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 13288874054) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 6715425576528734748700) (lf 16174686377) (lf 16174686377)) (node (lf 8929206032956583854226) (lf 9150548940839411433544) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040562678857908) (lf 1125974681820758024) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429905049) (lf 1144000075715338268) (lf 14429905049) (lf 14429905049)) (node (lf 11585104751533025091610) (lf 8043744273325080887326) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9150562459341049888920) (lf 9298276037806919712880) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 8389615677) (lf 945833992576466958) (lf 8389615677) (lf 8389615677))) (node (node (lf 52231030431771) (lf 981894683016511560) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 8855419034664868462636) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 141297579147284) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 1107994367903711252) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92918464454791) (lf 3359063) (lf 135255500439656) (lf 92918464454791)) (node (lf 128104984289445) (lf 7379400274593406222360) (lf 128104984289445) (lf 128104984289445)) (node (lf 100948774286038799349235726) (lf 8855364996966898057270) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 200118633070636) (lf 16510099574) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 8855274910680699322396) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 9371900864724097204300) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310421687) (lf 9002920909869565952008) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84628054252200188107194376) (lf 927833887450095656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 7379508369780556333096) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139083) (lf 17248092168) (lf 138003542139083) (lf 138003542139083)) (node (lf 8523800671) (lf 9076536752677232869390) (lf 8523800671) (lf 8523800671))) (node (node (lf 270353) (lf 1144027563506122819) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 9150485876150976970798) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827025) (lf 141303753916436) (lf 1827025) (lf 1827025)) (node (lf 3408159) (lf 7748371185964799000602) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7379454317793297612932) (lf 3514795) (lf 9076843034835289964626) (lf 7379454317793297612932)) (node (lf 1523886) (lf 6641584554839210524696) (lf 1523886) (lf 1523886)) (node (lf 5436448841) (lf 8855355991966666555450) (lf 5436448841) (lf 5436448841)) (node (lf 140753663295664) (lf 1157552661139882058) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 44531361898505) (lf 837748700024881168) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639143) (lf 9372026939125384740892) (lf 12416639143) (lf 12416639143)) (node (lf 122609976631495) (lf 9371909873022863589454) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955257345633878072) (lf 9395404812) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404369013426501148682) (lf 900815587818102830) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228309023) (lf 8855337967672552390696) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 891789696731193356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105585) (lf 9224263827654508593166) (lf 2105585) (lf 2105585))) (node (node (lf 125905424130181) (lf 1117024657037197379) (lf 125905424130181) (lf 125905424130181)) (node (lf 99135754527527676485877768) (lf 9150548926545760272430) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876163) (lf 1157552657918656538) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 9002956948562189631514) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9887797121271134789642) (lf 3244399) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11745419407) (lf 7379409283991684235292) (lf 11745419407) (lf 11745419407)) (node (lf 16174948497) (lf 9298140900131284402234) (lf 16174948497) (lf 16174948497)) (node (lf 1675407238955171892) (lf 1126035157578367094) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1728659) (lf 927848735823216664) (lf 1728659) (lf 1728659)) (node (lf 12416639157) (lf 8043600158137004769310) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 9372062998708729348180) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 115458116829196) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025429) (lf 1135006070465912884) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788214909369626001440) (lf 9150566937645734903848) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 9529729038) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 1098962979258581012) (lf 3514795) (lf 3514795))) (node (node (lf 96218610196615) (lf 5829873768000938803216) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175256455500821782594) (lf 8855337974269622157364) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1908841) (lf 11141128230) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 7748542328248197529636) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p40924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231c3fc43cb87520f2a8a5c8bf0f7545264189147912e22ca8a2c26d0129450e2f685e6a28316e42648855107f231c41f4875915a21d23b1c76310ea18ea5f4d0f303ed2f263af875b0eb22fbc5f48633179144fe2e985c9003a00445aac01308592d4e2e9839d0736022c07b4b4d8ebe1d745aa8b4d0c022d4a59dc66b167544f64298812a27712f416981368eef1f6c2448777106d44e600d80cca26f43243e8511d8ebe1d7488e5135880a426c1db51338eee1f6a898c7db077644be3bb8814a25b0e9c837478f91621e3a895c4e7005604da894c01503d5449e1d18437214d43a687481faa1bb0b6c86e90d2a24b0e8c3af875d0c4e18a41ea8217076e07dc891c81310a61f62890c7eb0ede447e3b68002989f1d7c3ae86050c0e313a889c3a72225447630286071a11446e07f8010a227131c837c3bb0912203c458882e9047225c411497f8eb61d644bf87130e1e1994334866d20dd1d863b08002a0df0c541c481f1072e0bb43af8759222639b416d906ea2270c54889911b05b639ea88dc3a705b642e46df5113862a444a88cc635171d1f3e3bb87cea22f0e9c24350ef80ce01fa842c39707220b2a5d3c003210a074a3cfc8ad0f3d25fe4bf85210eb61d6487785e10e220c545d387731c654456033817d02b930fe3248645187d1dce2f085db0eba1d6c1d387730912121c25e84a30d2a442c889c2ad22231fac3b7910d90d24432887c2cb03d944361d385d8a2171d743ac82d305b61b3c73d47738bc2176c3ae875b106a1dcc3f682ab055e1a5c71e5109897a1222883c4c721cd441600e8010a2070e9c33a8673055643942434cef90a620d25d3ce33074e43145d34beb859630aa5d3c3150b9217042ab85210ebe1d743ad8759055644048818d1f1a4a19143218beb19de095c2038ba70c6e333a881c3a70cee43fa87ed0fd0bb144061d3867921ff176424390fd90d243ee4418832a1f3203c3b3c76721e321942ec50ef92fe43bc334870d21e238ca87bc75f0eba1d646298c4f0c863102878d0f1074e1764432876704be1f4c87ac27303f543ce2ec87d311622192878c2db1c8143be4bf875d0eb61d64388831521de0b4c16d86cd1c8143be5f890ed874e38ca875c3a317e1439e1d38489055a439641a88530fd942be13a81fa92ff14840f8875b0eb20e5c1c483ad0cda1534388831512fe2cec1769095215d41be5fb82ad130a262c3f3864520dd433645887e6a16b08740fc50afa0c642bc5fb8e62a15f42bc5fb8de2a15f01bc84f840517ee36ce21a8e5497ef0b6c5f8c5d9216a0ab259dc75d0eb22abe27486ca92ff19b42a6875b0eb21c44857831521ce2fc4336854d0eb61d6438890af03e2148418a897f16760e5c1c48bf705da17242e9842907220e740ca8db31bc239846b58dbb083205f45574db3857a36cc6cf90cd00de42f25fbc66d0a9a1d6c3ac8711215e1d745fb90e4a1d31f4c3b387e70559437e0838dba97ef0eb436480ff17eb435424e4bf18cda15343ad87590e2242bc2e485d303e20c544bf8b3b08520e441d683970712437c16590e717e20bb436480ff09392fc63af875b17e22fd43198bf6a1cf153416982db21ce36fc73d8e63074a42e2873c66d0eba1d64872c4e90d9d438620c90bca1bf42bc86ac5cf0b9212ea857c31512fe2cec2ed83ad0eba1d6c2e7839d072e1a5434b848b09220abc85790d5000a078400a825b028e09cc87090dea1c705f408750e185a604ca86fc2a721bb07ec86dd0650fcd43562ed831503d6095c00880230ba6170422990dd21aa0b6c86d50dd8eba1d6436782d321b70a9c3f387670fa607ec13a8d82a15f0abc10b81d5215e096a86cc7e721af1d9c3e981f8a1ab17242e984291cc6365c6b6843904ea10645e050af862a09cc0fb87d30ece1f9c1554b3b8ba6172421190ae92ff176c1cb839121860b244bf8e61219e2cec73d90d385b60ab259dce6103e21d7c2e985c107360e5c2fb85f1089e394c1268b3b1ce210d432a8b6ca19f0e948624ded90d217624bfc75f0eb6433c6f682bb21821f943f587630ede1f1443485d912f625fc868c63503a5433e1d285d910d21dbc3f590b92182368a866c4191a9d432e3f290c9915a1f12857c5c9073a0e4400b826d215d431e86090c5a16a1762861c75d0eb60e5c1c882c70d2d430615d82aaa17f22b43c450bd874a100a85dd067104542e615e90b78bb20aac85ac8692167220c3f550b181ce006c06750af83260272856c6a917d942ae35490a98d4e33c2852c06f2149429e84f8404a14b176421a886b21471014850c85310492e0e0138010967737cc10e8e708ed71d7c3ae875917122e0c3228b3a8807100c411876b0ed31da4001509fa0e6208a84ec3bb213741d441050998eba1d6427286caa12f0e942ec50958b9e0e741cb80ff0056139c1e8909382660044848c04d028d423e0fd907da0fa1f4a846c5d910d6422e3b98771000542260118010a10f000c842c7c5115a1d8203fc17d00fd420e00d8010a1030eec83fc80f20fb1d9c83dc765000541e62ec83bb20ef219483ac8b1101d41ce3b5907190ce17625d6c75d0eb62eb45e9867517a941be3b387d303f541b6673864519c141ae27384a0a0d318dc31c8d14a0cf225c433506591621f4a831c3a3074a392a610c75f0eba181c3028c20a0c3174c2e783bd07dd) (ReplayFast.packedGroup 6 0x47063ae875b0b9e172434b86990cce12ca3b7c7590ebe333432a876ea2c7174c2e7839b072e010c8b14cbf805a094a566c7590ebe33343ad8b9919a51df62e9839d0736015407d476f8ede2b343ac875d19a21d6c66985cf0b921df433984bb197d464e3ad875905b63a04631c71117930ca44bf477d9c6e1d7c3ae875919a22d9c17d8631106607243be4acd9c6e20cc3ac81c90eba33443af86710ede2d9c31882fb0efb1d643ad8cd3072217241ce8197159a0cfc0dd85cf072e1df45148bc9005e47025e4c75f0eb23334234828b0e9e0e6c1c4822b0fbe1dec3cc880301c60dfc04f827705062f223bec75f0eb23334145875d19a21d3c2e9839d073603ec0178053045629b43f085090efa229c36f476f8eb21dbc603875b19a61d7c66681d5173318d45cc48338bd61d7c3ae85f5046618a23b7c75d0eb21d6c1578e370bd626b43af8ccd0ba60e741cd83970712472c34b85e10cc6199c3148245046603ec1768a29091a06fc14685d9055e1d6c3ae869909461d643af8ccd19a618d45cc8339135a3344434876f10660a9463182571792464c2428e32a39f0e5c1c485f50be2384c73d82ed239b0b6c24651cb8eba1d64668875b19a619d471e51c990c6176285dc5d9217610028e0c0312381470e3dd88bf0f5147060a38a6ca2330e5c1c882d098a70e6c1c8801103c23146009827098871d7c3ae862900ae189a40dc75f0eba39c46f982450c6318c42ed862e8d3f222440d46998d3e177434c4aab820e04145554c39802e004261bc0bf17dd2fe61cd8397049a094c5c7c01521052d2e0e482d09437174c2e4842c891b123486a8a1a960309140f5448d8eb21d7c628875b18aa446458085e90eba1d6c3af848d0c4e178434b8631072e0e448dd4b018eb21d7c628875d18a6123461b8ab58c0238da50dc759188617242e987590eb631543af8c51091a30dc3198c39085a01c43ae8c530c020e5c1c88635171e022c0498a1b156a2c0417d82f7169646ec5fc448d8eb21d7c628875b18aa12348e64d4580560042623c0fd0021299e33385e6891b123401787590ebe31443ad8c550ba6173c2e4863523ae2e3c8e08a1b085a0fe403880930bfe2ad45808c43188e474c5334c47891a00bc3ac875d18a6173c1ce83970a12470a533c75b0eb2315419f85750ebe3144234828d037e1d74629874f073a299a580c75b0eb2315419f85750ebe3144234828d037e1d74629874f073a19cc2808a678dbe228445187790ef61eec3cc8859030e03842dc8149033a027c8c58b00891b174c2e7848d0bfe0fe43ac875f18a21d6c62a91cd0eb21d7c628875d18a612343018b4b00aa286c02b8a6723aa47442e985c9085a1d643af8c5108d21d746298509037a01c44c6c0e50f2f1e643bd87ab027912363ac875d18a61d7c628875b18aa26342e985cf0b9218d43198b8f1872475c6a2842d00e2022c0498a1b156a06fc1468575067e47243cb87790f76061c0c491cb096613ec2848c4714ce123489f91cea3af1d643ae8c530b9e0e741cb82fd23aa470a6a2c7590eba314c62185010eb63154339875f18a218cc61c8635171e1d3c1cd83910dbe228c3bd879923ae350c8e08d45143617a4146869f0d2a47242f0827103aa18a28ebc7590eba314c62185010eb63154339874f0dbe228c3bd87990ebe31443198c390c6a2e3c2e985c923a210b48e4c0710116286c0df91c8a3ab0bec17e8b4b00ae299a8e9c67109754746145828d1696015450d51cf8b9e0e741cb8146a39b18cc61c51cb82921d643ae8c530ebe31443ad8c550e9e174c2e785c9073a0e4425d81930ce22ad436f817d114618d4319877b171e30e43cc842d0116286c14691c988d203928e3c5311cb9471645f88bca387051c53351c18ba60e741cd808b01f546fe33a91afa35e37ca3d8c7810f6146f604991b2a377075416351b9809e00428dbc8ad10c546d62e7839d072e00740a351b38b920e741c88196a3630e441c4897f065546be15c8dbaa33f19b48cf51ad886a39628d5c4890edb000c41988830ed946a60d58172a34f174c2e7801307f11e164568784a34b43cc0fd51a3800e17241ce839102e646860408196a33f1d6c3ac870f0aa225fa897c7db225e0ee28cec4e72321466e0159190a33304040085197857e074a8cac29703aa092a8c9c4fb0eaa0bc41ae86a706fe1b748b58802a3230ea41e9518f88ea0fc28c6c5c108a9462e1c485c1036905960b28010a313070c0c951658b72459425651878b721d044628854a30b070c1a28367073d460e33285e6a303144c25a46618ebe11ec3304d5d9ab635741cf517f8ebe19828becda31b420e7a8bdc80106fd45e632a864ea2ef126c24e866d0ab52bbe8bb80ab01522bba8bbcb0b014e2eea8bac5f5042945ce33186cc8d9f1b3c2f086d2a2e31794008516f8cd21b2a8b6c78110c145ae3bd88a2a2d316e43dd88bf10ad459e0e18587012606528b2c85710bb22fc41c477f8efe21742dc48c5918e2312804d0090a5a400a8b1c253005a0fda3d9c8970f6545866f48de7073d457e2e283f89bf3189437a4a5b94ba19d452d4df79bee37e41cf47f1914a1fc28aec6690bcd456e0ea915986920b228abc5f50bcd4556289847507f136966d28da7073d454e4118830a2a3214c45b514f81721f543c8c8970f2145361d5840e8ff3)) (q (ReplayFast.packedGroup 6 0x1e0c3bd87f3822a044c68686a709191e0e026804b23bd1dee8da921086730bdc0dd8509020604ea113c75b0eb21d7c691875d1a4201c49058a71037a142417e8227184a22f43f987590ebe1dec5968ced241629c40de89e90b920e741c881930292059419c8011190e22ec0b383590f06345c3de858f03490ce63ad87590ebe348c3ae8d21044e309433a83390fe633b44f4874f02ca004464381671a2e159c37e87249113377c36c8de28fc322243f04227844e1fcc1cb8391210a0b1c2f6826d03d50cf60de91f4844f089c1cb8391058e20cc11881d5067934ce3ae875922e5301e3338694867b1d643af8ba50fe6089c67689e90ba6173c1fc8cab23c617ec1e783d1067a0494008433d8eb61d643af8d23067a1dec596822719da1d74690920b14e20bf428481bd0e9e123410a835f180e28dc142803306fe04f440187ab914a1eaa603c5d3073a0e6c06180f88fe71d643af920b14e20e6c1cb8391002e004c60387f304aa17a486f4c078eb61d643af8d230eba34842e785c9072e0e4469947f38026482c3af875d0ba6173c8e991a707e217cc2f486288ef733b4905875f0eb21d6c69189e90eba34841cd839707221dec0908011002e004c1638c250cea46bc8e085e9234e09548e9477b844e1d643af920b14e21d743bd85f90d9a198c335875b0eb21d7c691875d1a42173c2e4839707220b2c25a8c068ef7123467687590eba1d7c690920b14e20bf428481bd00e21d6c69189e90b920e741cb83910fe6004400b82c7184a1dec0c988bd95be15d40818189238604ea3bdc75b0eb21d7c691839119da27a43f98011072e005c1638c25067222f4009875d1a42482c53882fd0a1206f43a785d3073a0e6c0d580f9146e350409d8d731a6e1eac16c80dd0ef647fe401837e9a831d7c3ac8ced13d21fcc0088391072e005c1638c25241629c40818adf011a023c555cb990edd1fce3ac875d0ebe34843f986a7024634323f9c0fd0fe505862e4839d072205840c948bd8ebe1d641cb8391002e0b1c6fa8dbf057230923f9c22703e21d643ae875f1a42482c53882fd0a121d6c691874f0b920e741c883891556064c3388adf0db615d419f889f11421e0c3bc87f3117a0b7439283550dee0cac643422799da1d7c3ac89e90eba34846a0801101fa089c59681210246123468686cf0d4e378c70b897f23623a0418e8c86844f1d6c3ac875f1a460e446a08ced13d2004407e85c9073a064c56f833f241629c455586710eba348417e8509037a1d3c1cd83970712486c3bc87a91002228409e86df0db600bc2ff86a104a60bb45c3848d044e47fa90dc75b0eb21d7c69183911a8233b44f4801101fa17241ce819315be0cfc2ba920b14e22aac33880ff037a01c43a785c10f7622f40c38725029e1bdc2ac8d1695571d6c3ac875f1a461d7469085cf0b920e741cb839101fe03f416584b50326309467d8aab0cea36ea6a0c7590ebe482c538875b1a461d7469085d30b9e17241cd83970722005c009824b23a6469c1f885f30c5217a4699c4bb05a2301e67d8c07184933b667680230ba60e741cd801d01f133b600e87590ebe28dc9058a710056486c6558033004634cc6a0875f0eb2174c2e08455087a33b290dc02b0b9e174c1f8521987360e2490bc1ff050548560de813f01ca484e3d588a50f31482e8da92130fef1d7c3ac875b1a461d74690874f0222482c08a811301fe03f45968adf1a1a123436784fb0d4e0bc41af8de31cda053c0a69103190e1b6c8d888ab05ba1e043fb5213a41a48463af875913d20042907c8c70fe548362e7839d072e004c0a3520b8b920e741c880fd032545a68b48186a41322a4903c85f0f5d481672084c71c65477630291dca407393c21a8e5ea403009400851ff86be0dfa0c4c33f031147f617b86dea3c734fc71183d71c6d477e3af875923be18048f151df8ebe1d648ef8caaa3f747dc42a51f98f56229442c48518f0221428fbc8c70f7947d609f91c3031147ce3f388939162224a8f8c31d17e147be3ae875b0eb2198c36586cd0d2e12f416982af090a47b687282a8a3cf1d743ac91e6a3d717b434b51e98eba1d641cb838905da198c2fb91e789e21b2a8f2c39b0722025c13851d98ebe1d6c3ac8caf0c6632aa5ccc75f0eb61d645cc91d91a45478e3038b86a3c317b40f651d1971618048e851df8c062d828eec0351a85476e3ad87590eba34943af8d230ba6173c1fc8caf0c0200cc6a151d98c6e2ea28ebc0bb017a47565f7864719e52e663af87591731474e3af875d0c621d646908a71170e32ac30391d1806e350a5ccc6330c722e923cbc75f0eba174c2e7839b072e092c1f885f50c4d1dbe3cb8b990bd21dbc8e5c391072e437e16391c099a30e441c481fd199b03f4649c32b04bd301e33a90de97331d643ad8cd30ede1d74668839707220b248df8c0696cf0e5c1c882c6959b1d7c3ae85f5047618a2536c7810f3928a61cd876f0eb21d6c669875f199a0e441388b988f2f1d743ac8cd10ebe33343cb8b670c061dbc6f8839714511e5e3b7875d0eb233443af8ccd159a0e6c1cb82550f2e324c3008df114530e446dc82c70572301a3cbc39107361dbc138875900e200bc3ae8cd10ebe333402a8057145229b40df828d08d2039428482fd0f2d1dbe3ac875b19a61d7c6668b9904da1dba1d9d0f90765) (q (ReplayFast.packedGroup 6 0xfe48ed8caf1472478c01380f883971d643ad875d1a4a03642e985cf03960fe450d41cb8eb21d6c0e58c2b0eba349406c85d30b9e1fdc3008603195e2e2c1f7804f00aa06841cb8391237602523fbc75b0eb21d746928a290a120bf401787f715c529c6009801094531d6c3ac875d1a4a03645398a2900ae2e2c3018e3694531d643ad875d1a4a036450dcab5195d1fde0dd86710d271d3c36f88a910be1ebc09e41cb80a20abc8e040518eb61d644f885ed0bd22c243fb8b2714521a4c61580511752072c571911b0eb61d643ae8d2501b2174c2e791b514e6040c6dc86010c0632bc5c5804307f1072e593875b0eb227c41ce85c90722021c0c98a39020229c400840518eb21d6c5148693185617b42f487f7164e2c243ae8d2513e20e742e985cf0b920e6c1cb8391143601440c981010022008400f83ef049a072a50dc75b0eb21d7469285d30b9e0e6c1cb825507f2072e5c591df143501463fb85ed0bd22c9c13080950eb61d645718a290d2630ac3ae8d2501b22e1c65786011be236e40e58103171601445394b878bda17a43ad87590eba349406c805514522e2c34986031856286e0e58df08fef1fdc50d4b278eb61d643ae8d2501b20e6c1cb91a7241a004c6578a7304aa4742514c391072e17b43ad875d14512c262f6875b0eba173c2e4839707222b7e2598a2895b3199c8614aab8cc617a4546c5f10bcd185630a85e694e300ac00e80d90eb61d642e985cf07360e5c12a83f71716477465741a18342286a51bc4e7025d28a616386989437286c55549e980ea1dba45ec1bd05fa142409d92090dbd22ee8738e6c87a70ea42e985cf07a60f3419cc5f307f106863fb81a107520ce462388a183c2470241cc6630bcd1eee0d5828283430e441c481a10656286c332897f0752036455587bb0bf617cc32a8e0e8f771fdc2f341a18b920e441ce819507521d6c3ac87f30f760684450835d1bca20e45718ad90dfa2b121aec35d15b22b140ab8a8c9143174c2e4839d23161e04212483987521fcc3dd81a104be097406c87590ba617241ce839b07220e2421482710f02462c141883310020d761ae8b09029e3202400c6551bbd06862e48391073a065406c875b0eb21dbc206863303422b8c68e815519151fde1cd83910bda09c23f9c75b0eb2199438847bb8b9217042ad85590cce097412f87bb0ba610b23dfcd691bbe05f46dc47bb87520e6c1c48339081617b422485e70f0717ec141478187521124207477b875203fc333906a8ef31e043e1435d82aa0534593433987360e4413842279c1e0b6c73940d98ebe1d642e4839d0722089c06c819715bd06866eb84191aa50476178835d06fd036e24584b281b303641138a1a81b30364113839b07221dbc1388b9881b303643bc80db023a00543ac875f13d2173c2e4801d0313446c259411d802a1d6c3ac875f1a461d746908cfb0ce6140408e88390aea12b208ec75f0eb227a40828a71236a1fdc00840dd81fa0caa06dc75f0eb203643bc811d19f6174c3dd85cf01ba062406d83f883131d643af839d072e173c0a38a71020630942e9839b044e03ec51b8cab23a606840ea8073174903763ac875f0ba60e6c1ce822701f628dc3ad8d230aea06ec2e480dc823b1d643af85d307360e7411380fb146e1eec3ad8d230aea06ec2e4811d01bb062403a80dc823b1d7c3ac85cf073a0e5c082811c83431d643af85d307360e7411380fb146e173c1cb8d2f006604760a38a7081b720cc2e985cf01b60fc206ec42d1451036e2e785c9073a0e5c0158147096612ec07f84e723d204ca06cc7590ebe06ec113875d1a421d3c2e985cf0b920e741cd87a911420364538850905fa04f409d802f020a03ec67d8a37006632ac1fc84bb0ce217fc36f40d99142089c3ac875d0ebe34843a785d3073a0e6c06e8d0d09f6036451b80fb117601440298b870c620bec6b48db90dba05f406d40d98eb21d743af8d2101ba343406c82fb023a2e1a06cc7590ebe036461280dd1a1a1d643af874f11421d7469084fb0b9e0e741cb8391028e068400a878305a219c436f41a1a36a0e5c3ac875d0ebe348427d89e90e9e0e4400887f3059619c436d411d873a0e5c2e78147236a1d643ae875f1a4213ec42b875b1a4615d40dd89e90e9e015c0258cab08ce16e42ca8b2d0222004206ec7590ebe20043ad8d23067e06ec3ae8d210e9e046408a811f023a2cb424682f106be0dfc3ac875f0f7e06ec113875d1a42174c2e7839d07360e5c0a380dd067228dc02880f7117618c404f8db91ad205f40d043398ebe1d644f48289170e012c00840dd8ebe1d640298057146e0a245c340d990021efc3d4875b0eb21d7c691833f0376089c3ae8d210e9e174c1ce839b05ee0ce4538877b0b5a13ec6868119023e2cb4246835f06fe06a404f80f7146e03743af875906fa03640d48119165903763ac875f0eba34843bd8505195613ec68685ad0f520ce453882f710021efc3ad8d23067e06ec113874f0232047c596848d06be0dfc0d4828901ba2e1c02b8d2e9177014402991de81b7215c3df875b0eb21d7c69185750376089c3ae8d210e9e174c1ce839b0d4e123408b8b2d0b2a16e40d1809f01b603dc51b47f38eb21d743af87f31a411dee3ac875d0ebe348417b875b1a4619d43a788a10db61b7c3d4833914e2173c1ce8397028e) (ReplayFast.packedGroup 6 0x543ce819715c6036406a80410eba34944f88caf00ba18041228c470f7d1e7601780d908d20a340df8075075e1d6c3ac875d1a4a01c4072879d1016207c3d78caf0c0214141ef47af80ea0104028875b0eb21d7469280d907d636bc2d98e710c062e2c02b87f68b671d6c3ac875d1a4a01442e785c9097634041cb83910f350626028875b0eb21d7469285cf0b920e5c1c885b3002e06246dd84bb1a021e6e33b8bea839719ac84c41898eb61d6403883e1195e0e741cb85cf028e29cc02080510b9206240e543e18eb21d6c1ce83970b9e051c539875d1a4a0f8406c45b38eb21d6c1ce83970b9e051c53980510b920e440cb85b103972ad4571407580a21d6c3ac839d0ba6173c2e4839b072e0e4403a80f91472072c0a3819714e62b8c2d8810317d516c66a78d3701ae35ca0e5c75b0eb2072c57185d307360e7403a80f90b6228e21f0c50908d20a340df8601006603941f0879d1016207a2d8c7590eb60e741cb85cf028e29cc02885d30b920fc425d8caf1a0200cc0828d36839701043ad875913e2072c008808f011a2c245d441cb8082001c3ad875913e20e742e48391188e064a0c4c0510eb61d644f8839d0b9e17241cb8391028e064c5398011020246041658d01020e30aa03ac75b0eb21d7469280d9005e06243008603195e2e2c50d805700aa29cc51c81bd05fa1424234898d0eb21d6c06c875d1a4a06243018b8b039608c403a41cb80e203643ac875b0eba34940c48601195e180c5c5805714e6072c19ec0510eb61d641cb83911b760b446d182bb1855072e028875b0eb20e742e483970722065c1688ae3020630aa0c4c8a3143616c43ac875b031228e40df802f067a217c3cd80e30396388a19ec7590eb6228c45e8a1b005e1d7469287e300ea07c411d8b8b05f608a20c4c8a3143600bc028875b0eb21d74692839d0ba60e6c07b805500a601c45c58a7305f606f428481890b6634045848ba9010e2b8c082833d027e0cdc3d78c2b10be44643f181c904552c263ac875b19a618dc06c45b380a243520c4c75b0eb21d74692850900e201442e785c9011602245d48ae30676062419ec1050ade0cf22d8c02f00a21d6c3ac875d1a4a03641ce85d30b9e17241cd85b30b6211a42308a3919a603dc02a8053011602240388b8b14e62ea457182fb06760cf455ac105031128a66dc82d1057e30aa50dc0d90eb61d64145828d1716015451c48a3914622f66c98e4f03971d6c3ac85d30b8210f40e548a38eba1d7c318823b00eb174c2e0839b071201d2349c0510eb61d643ae8d250b9e17241cb839105a212ec61586771a01072e22a8cf2831312ec68040418b820e24020801f0042174c1cd807588aa0a0c0c44041805601d42e9839b00821d7c3ae85c1071218c422a921703131d6c3ac8cf30d26036203ac7590eb601048f18cae808301043ac875b00ea33ca08ec85f0f3501d63ad875901b20e6c1c4864717de00a414140518eb61d643ae8d2501b21d3c33881cb0bfe01448da8a73037a0bf428486df114622943cc807500e2047401f8a39051a11a40728033006232bc5c5804119e6486434940418ba617041e08454807f1d7c3ae839d0ba60e6c07c8041007e18c208ec07500e21d6c3ac875d1a4a19c402891b514e60bf40e585ff0e9e142436f88a3114a1e640de80d9013e03848eb8a3881c30a3423480e080eb1d6c3ac875d1a4a19c402891b514e60bf40e585ff0e9e142436f88a3114a1e640de80d9073a173c2e48391032e2b8c08e8a39051a11a40c488bd013e009c07080e300ea00cc669918f195d22f606c87590eb601442e985c107360e24015802908aa0a0c8ea46938c8e2fba09ec1bd0279062600e8050823b0e742e9839b01f6006c07b40518396047445e80510eb61d643ae89f10b9e17243498a73188617840c486948d271d6c3ac875d1a4a142417e811d005e06f433881cb0bfe1a4a45ec11d005e072c2ff80510ce21d6c3ac875d1a4a27c406c875f0e9e0e742e48391000e004c8e0819715c606ec45e8caf0c621194282804b008e29cc51c82fd051a1b7c45188a50f3203940398c53175122f63ad8759072217241ce8013032e2b8c0dd8015005e072c2ff86710eba349406c874f073601340248a7314720bf4284828d08d21b7c45188a50f3203940398271175104760e585ff00a219c43ad87590eba34943a7839d0ba6173c1cb8391028e29cc08e88bd23820fc40d087f7002e0b1a3fbc7590eb629cc4f8839d0b9e17241c88c4703262b8c08281891a010a1e3ae87590be21b2a08ec75b0eb21d746928671073a0e5c2e7814714e60bf40e585ff0e9e142436f88a910be1ebc45188a5100601443af839b071232bc31886270bc217c42f985f50d2e092c8ca81db17520bb45cc8cd30eb61d6462a80d9050e1d746928a730a120bf40de89f10e9e0e742e985cf0b820e6c09e8033147203ec07c808900222b8c07f833b09e6047461b813483971d6c3ac875d1a4a27c406c839d0b9e17241cb83910396064c0cb87f71436051c5398a29195e18046a18033147202046234a298eb61d641ce87f7072217240e58197032627c48d38c4694371fdc1c885c9073a072c0cb81930eb61d644f88013188d1fde00e8a1a83971fdc00e81ca8fef1d643ad87f70395286e3ac875b0fef46d4539875b0eb20e742e985cf0736)))) (q (q (ReplayFast.packedGroup 6 0x170407f8023002212f41c883890656097463582730bfa0e5c1768759073a174c2e4815110262acc22780c9018604b4906819505b6386c6e58d570e6e0c741ae8ac5143e101c4f44ab387220e2419585e10bb61d743ad875905b6386c6e58737063a01046448c6d086a381c8a6848b0d2a31c433991ce9027178c07f8023002212f41c8838906560e5c1768e811bc60c74409842f0192334c0968067241a35b2409ce810746178c409840f172610d473148139bc6178c2e485c10ab6102c0488d6d0ee3019c846415187460e241cb82ed0ebe123469387371c3637940fd8b490fb2214c40987710776000c321806702a235bc0468ab29a4f3a0470b8de3063a43a2635c389072e0bb41c8825f0656040463541a38eba1d642e985c107360e441c48d9b1b0e0e8c697828308aa097c18a832b0346363c6938d371b4712f46a1cbdf0d9d34de1d18c4e9a4f178c290852b081e362a3e1c75f1a6d068e0a4825f0d42349c2f185e10ebe1d743ac84810202350c3648d1d0942362c0b6843515e22ec42ca81a30f86202c42484cd09f635ae6788bd31a9f19146744bb18ebe1d645d88bcc9a871d743ac8d4189d21b3a69bd0e9187e1232697cd171b35344613990e899431d743ac80d91a2218046504c3b98761a9466d4d098ebe1d7468486a518892cde5c48b370c8a2dde3af8b769a4b36cc7314cad9c9e39cc1138c9da20e399a62ccb890ebe1d745f186fb169a320c3038c5897c71d7c3ae875b17c52dde5bb911d19392e263ae875901b2477c5c4860519592ef6383914909112cde3af875d166d2ce65f28b390c0e2ef2691c54f2345348637c906e9a3b178c2f0854f094131ae0d5802318d614d268bc389072e0bb46be8d971a1b1cdc8e64d0581fa06ac09b4b7b8eba1d6406c8d110c062dea680c0fd035605e25efc2d317e12cde5ef8b370c062f7267dc80f17d533ce25e8cd299db12f483c4cd3874642023b2c80f11621d92659c4c7189f43f42444c358bc60e742e9839b004604bc00880cd241a30ce02280fa96871d7c3ae8b43189e30cc3018c34995f20d42444cab87463a0473782db098e1ddc0fd4c8b85b637d400a8d46969343747404b479c1e089c8744b438ebe1d745a38b490c022d0a643d0f303f131ae2f1801116df0e742e78397025a01140a34b6d96da2dbc3008b5697131d743ac91df171131869018c558e6e1942451c75d0eb2228a5ddc75f0eba2f4c5e8860117752ec666f864519b1228e4518c550d4a1a8c5d84c558eb21d74451848d0d4e2f82629c0230356034a621c8b110f930de1cb838905da089c2464c2fa26207ea5bcc60116f130ae68286fb1a0d309643685d897df00540084beb897a0eea5f1cd1f170a181c6544bb38ba6173c1f74ba98eb6123461686f9185d2e9637f86fd00812e665c98ce70df633925c9c75b0eb2319c63686f918d52bd63ad876f18c21be462e4a178c86285c0548af49717174c2e085fb089d2e1e324864701b12cc64339096964f03643238be29613106451c4af18ebe1d6458d8b170c8a2bc2571ccc7198a18d45ca4ab587aa29ce2ec9077076d28e63b7875f0eb632cc514c643172618d465b4a1b9776326c3228c9480c72bbc510406180c60014030468d8376041417c813e8d031a0434685e693e30d340cb498d853203da45ec59d0e99228e5d990ad17bd214632686030d590fd623f82a101f10fce1f985cd07e920761a887309037004c0c847f788ea15e42eb47e388fa03da3dec75b06161a1c37841978386065a3cec66915191e6e2dd85bf08511e5628685a108de175a3c1c39307061e0a29ac02301950f862dc91fb03510b460dd858f029e069429a88510f85014617e85090b7247e409d40418eb21d6c3ce82d10082027c3ad875913e203641ce85c907220144017801b01ce004451c83e1037e0a3423480e315c61e540c9816502c2059c463814919162cc468e87bd06b2163c0d3405180a20e5c1c887590eb6173c2e484bb1a021d74692879b0eb21d6c1ce83970b9e051c53980510b9212ec68082d1008227c41c88dbb020a2b8c0c987af8046311a168c013002e0b423ced1b307c22b8a349c6690e210f86028875b0eb2173c2e48397072212ec68083e102122faa1f0c75b0eb201442e785c9097634043ae8d25072e0e443cd8dba867b44bc0fc41cb84fe097a03ac5f70395010602880751b2a01043494075808201d41f0833d07d60b46028875b0eb20e742e785c9072e0e4416881470d2612ec6158a730f3a36ea19ec3e1008201443ad87590eba349406c85cf0b920e6c1cb839105a21ebc61586031716095402b833d097629cc3cec1071a010f861f0879c8f5f01447388df10eb61d641cb839114511e7606c875b0eb232bc232875d1a4a141403a83af0c020f7c40e885f11520104028874f072e0e44168869323fa30aa1f0c75b0eb232bc1ce85d3073600bc07c8a3901ae0f822d9cd951b261b646cb42878cd60a1a0c4c2fb045501060e4807500a21d6c3ac875d1a4a03641ce85d30736010451c80f9031232bc30085b310350626028875b0eb21d7469280d907d601542d98b8b0c0639c2020c07500a21d6c3ac875d1a4a03641ce85cf0b920e440c480150f3a065c571804107d612ec2d98d011ce236ec6b581090c0601cc6158b8b03aa2ea2020c75b0eb20e442e4839d0312) (q (ReplayFast.packedGroup 6 0xae40e78d03a1960aaa088c07b04fe009410685fb0bf21d642f0875b189a1c44194870f04b617042e485570b9e13cc2fa875f0eba0e742e9839b11462e1c088823104da0fdc07d80cf080e478c68191d90c8a34243518ca69a071d7c3b786451919044603d85fb0bf209fc2e085cf09e6001c01285f50ba60e6c1cb825518da04441f7805b01822ec4666d2051c4531b603d827f04b600941cd83910196039c1384c4d80f617ec2f185d30b820e441c48c4d04fe0094636825f00220cac66681ab18a6032c691844e999b0e441c4807b189a09fc12f832b0bc631b401280110bf217ec2e785c109e606ac64fc12f1866032a64cc1d718a20952626c07b0bf217d46264c6d80f60e441c4827f199931366cd8d931b2e30c639b8c6c96b72ddc64f860316b52e06048842c968b0e8c711486d83a61f162ec91b70f8901ee2f0875b0eb201ec388870f065225fc1e987ef0ffa21b456c854d212e381a56cd1111c150f4e18a85e10bb61d743ad8c9880f701ec2fb85e30bc217242e08397071230c41768d2f004e00445a284e7093a12841e983cd089231ac2ad43d38bb6173c2e483bf15b20f4a5a2c5e3004e00442fb8389072e0bb42e485c1168a1124207855916df06ac5b74b458bc6009c00885f317f217dc1c4839705da2d1463581ab078e2dbe5b780cc968b17242e085550bee17cc3ae839107120cac5a28e811ce6378c624906d063a31f43018b50968b0e441c4832b0b9217042aa85f7072e0bb42f98b811c3639dc6f28e6f1cca14b416d8b44970317dc1c4839705da17cc6248c4d044e340c5c04c4b8caa364a624cc49238e376a624c52f0a56375a5a2c75f0eba312c624860316892e063ae875901b2346c3018b809a071d7c3ae86a90d4a340c6898b7f078618146524c3180f617dc6978c3101fe17242e0907381fa156261ec5c90b82156c080855498631e0407f8c3097532ea45d28c4c986303f42fb875907220e241958c311c36372c70b8e0b063a1cdc2978c8098630e441c4832b0bee0e5c17685f30ebe1d748398e771d0237947378e650a5a0b6c2468c4b1892190c3008c3d077e30c2839c5f707120e5c17685f320e641b46268655044d31363ad848d17521bec6265073974a2ea416d8de30a62398a836c75f0eb6036468a86fb18f541ae3af875b01b21be4675407b8bc2176c3ae875b0eb201ec3888315065225fc70183a3218a326615582af0d2e384c15e8da696e32dc43028c989be31c6c2ec8705228e219a6d9c6450c8630ba6b7c5d30b820e6c1c8844f19af033c63cc08304e130be1d18c2e94371d7c3ac8a1a98ef1d6c3ac8cdd19be1be466b48138eb61d644098ba518f21be463b4d57912e21fa6a5c52d19ad350645687c5039d2d363af87591cc639b421a852b1699347668e91ad1cc934767408e6f1bca399462dc52d222530d639b8706985718cc3b74bcf8c0e33a25a6d06d179d204e3ad8759185631ca0d1c70720e622ca03dc5e30eba1d640d18813186a008c03d8e4d074e316c36782d31a0e03f40d58011169a04ba683ce4d074e39648f88dd498b739341d380230bc612f43648c5b01fa06ac008812d1913287c0b98c718a42313a62dce4d074e39646ea852f189d01ee01185e30eba1d641d1807b01fa06ac0088c5b0d9e04bc1698b4c98b7178c01180fd002206ac25e86c9025a30cc066842f0f1130ce906839d0ba60e6c6194b4d943e05c4559c31517e1287e90691b280f730d42f8875d0eb217242e08559143e0b4c36784bd00f6178c3c4842f086a103c72e8dd70a5e34da3c4c3a320f101ee25e839107120cac12f827304ba09842e085c90ab20e8c01185d30b9e386c73b8e6f1bca316c00381151b862acc3c4807b00be2d3410f8d4a9567386c10b8be88f1339dc1d185d30b9e2acc03dc3d507ee0ee402c880d01aa039c4568d6f0f12019c0be807a98b739dc70d85e307360e5c1c8838917f22ecc0088ab3169a087410f8df7002a352a559cb8915662df40ac852d19a63994217914c96fb1d7c3ae8ca31a26181c5be4ab38c8634dc0ac8cd2943f0e441c4832b04be09cc1d18a1f1aae2aca50fc39107120cac12f82730746287a61ac5f10eba1d646388c351cb2393c1c883890656375418e80ff18b531c63ae875918e230d661a8d4096731d7c3ae8655167130d608085d30b821b2468e81ab089e30d2638c5f10bc617843ae875907220e24195825d04be09cc27486cf05a603fc24e8c891a0e355c7078c711b95355e1d191a49a4f0c746ef4d078746386c6f28d6f00ce423a644c5db0b9e17241368ac498e30c7462dc5e30eba2fe45d98b4d18b218143018c5a98db195406c4ab3a3e2372a409c1a30b9e17041cb838905da204c2798ab318d7008c6824ab38b9e170427989e90eb217242ac8ab318d60b6c70d8e0b1b961cdc263852f1a0d31ae2e085c90ab20e441c4832b0eba1d6c7408e171cda378c297831d18fe31f43b9d1030ee52ace1c883890656097c139839705da2acc69348138bfa0e241cb82ed102604042f1839d0b9e0e5c01181ab002204b4635804b028d31ae3af875d073a173c1cb90910c61204e4f48389072e0bb42f185e10bb60e742e785c91026008c07f8133002212740a38ad9802a2b1656c84ba95670e8c2468737143f469470d49e987120e5c1768e591caa343470148138bc6) (ReplayFast.packedGroup 6 0x10e459c8e5f1cce103c290822721cd2d3e58a807b013e02ac2fd838907360a0c3af8759170e2de258ac07b013e02ac2fd838907360a0c12d85f30bc60e742e98397162a0934129801504da008400880f7169e2ec45b6c3c3022a016a5a7c07b013e0e6c2fd8389050617cc1cb824d0bc6094c01080150022097c2fb83bf078e0bb407e91b11c2e383c65086551a112c5603d809f015617ec1c4839b0506097c2fb85f30eb21dcc5d883c31456383c739827517ae1cdc5e48e769457286c3af875d14562e223b9c07b013e17ec1c4839b050617dc2f98397077e0f1c0608e0f1ce609d4101c2ed114502ae2e0807b013e1dcc3ac85e10eb6080c38883290b921c3c2ab85f90b9e13cc1ce918b199a02aa515cb3716da2eea055c5e30b82174c03d809f08aa102c2fc85f5015608241008257173630845bd843d0c86342472a40ab80f6027c12d8b7f16a602ac58a80a71455080e2e085d300f6027c3b984550bf217d4101825f04022f3c5df8111176631645c48643169d2f3e3b9820304be08042e785c10bf213cc2e9807b013e11542fa8bcf17660304610c43d1c9d2f3e3af875d0eb61d646328cd919be336c66e8b690c061bec73b4b099876337a101c5cf0b821dcc2fc84f30ba601ec04f84550bea178c2e4839107120cac6108bbf005203f45d98011040608241008257026e04cc5a18b8902da4834354914d085235b43b58b091cc5080e2f18029002217d43af875d04b631a41018b8916722e1c3228a1b179e2cda634c02918d93136025825498430e441c4832b0b9e17043b985f909e6174c03d809f08aa178c61082090416095c5cd876b081e05bc0b6813698430e441c4832b0b9e17043b985f909e6174c03d809f08aa178c12d8bb10ed6102c2078b5302da2ffe5bf80ab815602cc506477380f6027c1c4839b0ee60a0c3ae875904be0c5461084bd0d9e0b4c5ff832923622b641564bff8eb21d743b98c21097a1b3c169807b013e0e241cd828304be0c542f88391065603f45d98bcd17fe2ce48748e0e97ff1dcc2f88bcd17662ffc03d4c2180f6027c1c4839b0506097c2f0875b0eb2308438783290a4246c47018e0b171644b2610c07b013e0e241cd87730506097c2e085d308aa17c43ad875907220cac07e8bb3179a308459c8e4f1cee399c1d1843d17ae34845ea4c2180f617c45ffc27517c3027c1c4839b050617042e984550ebe1d747078b8b14362e2459b8b6d8c8a2f3a59bc75f0eba2db23b9c07b013e0e241cd82830b82174c22a839705da173c279875d0eb61d6412f8315166e27a45ee8b45022210f413a88a317ae2f4c5ea8e6d0df21dca59bc07b013e0e241cd828304be0ca459b91b117152f7604f838907360a0c2e085d308aa173c27989e9087a2ec25b8c5530e1d2d3e62c875d0eb62dc437d8b4f0c0631a2088ce5902223a025a2cb451c2d2f362f1839b072e0934129801522092e6e3af875b19b2337431a8b9a977f393c73984c71ccd2dde3ae8b76966f17843ad87590e1e0ca429091b11c062cdc70b4b8b887a380a5bfc75f0eb22f345bccbdd0c862f825bbcb7d16bb2dfc3008b5c96b70e742e78397000a00540a3812e968b380c2638e0a81831d740608b5a966f444c70548bb8e6e1c6c020476b887210f4725415b8e36394a088c4c71cdd03063ae8b77223a2de203dc5e10eb61d6403d85fb189a1c4438783290a4203046c38d77074604442a690a51b15044662687590bc21d6c38880c100f617e46cb85fb1b0e0e8c3878521062a176c3ae8d8f098e122441a88530fda0aac15786971ae60af46ca40c18eb217843ad8c4d0e1e01ec2fd85e3073a174c1cd827f004a096c0888011018215345c58d6f019e005413680fa8183178c03d8025022200442fd85f5176609fc12d87590bc21d6c626870f0a421c4418a85f90bb61d7465382d3040603040f080151689030665382d3189a1d642f0875b0e221c3c03d85fb0a420c542fc80c11caa481445d40c1818201ec2fd85f90eb217843ad8c4d0e220c543878521194e0b4c10185f5176609fc8f18bfe818331343ac85e10eb61c44194807b0bea17ec13f8111176617e42e785c109e6329c10183150e1e14841698397004a178c0088c9f022e06642ed875d0722004c03082c701821a5c15687ed10a61edc3b58ddf0f7e056a3b5c39707220b1c2e785c109e62e2459b86a30ed62efc9028c211ca60aec6f54bbf8eba286c5c38bbe994f170403d85f90bf6173c27985e3004a0444008827f04b617d4636c39b072e08340eb8255009604ca088c0ff000e01ec13f825b004a1d642f0875b189a1c3c2908711062a17ec2ed875d073a174c1cd83970722044416982030242044c06980cb085e31b413681ed01f60b2c02f869507aa128c15687ed10a620d465391171c99329e3f388b1101e32761d183b698db31343ac85e10eb61c44387807b04fe148418a85f90bf617d42ed875d0ba6173c1cb839118da0b1c1fb8b458d2e2d148f18bff1b7e42e473d4bff97fe32747274bff8b9e1704279875f0eba2e2459b86a30caa329a088c07b0bf617e43ac85e10eb63134387852104fe096c01285f50bb61d7c3ae85d30b9e08340888e731caa39b468d823103aa0fdc6a386970caa0f5c73d8ca922022ffa68dcc4d0eb217843ad871100f617e410b827f04b6098418a8df51b7e))) (q (ReplayFast.packedGroup 6 0x382c6e58e0f0eba174c2e785c90b820e441c4832b1c36156418e852f20da31f430083ef18ad073615d81cc8fb700fc3ae87590d9a1b2c16984bd185d1e4e5158e768417214c3c94205807e1d7c3ae85d30b9e0e6c1cb824b07e218ba0b5c39b072e030489f824a818300fc3af875d0ba6173c317913f07e102ae0608b8880870e8c1d38e4c807f00fc2fd85f3008501ee50f812c807f00fc0b58201040a17d405585e307360e5c1c8825b04be01ec0808c99002101ee2e085d300f6027c01f845502d6080410285e30ebe1d741ce83910712462c5a9832b16f61dac5a38011166a08245dd8a211435010e0b580ab01fe2f3201fc0ab00f6027c2f185d30b820e6c1c484550506097c01f876b17162f248d8403f80f6027c1c4839b0506097c12d85c10ba611540b580ab0bc617842ed85cf0b92010c105810117920ca483187db007e05b4250849f024e00440eb8ac48fb717c403d809f07120e6c141816b042e1d6c3ac8a331c2e398c7408bd717aa07dc03686f90fb610143fe8826807f01ec1c483970be20bb404f839b050605ac3af875d0eb20e742e98baf007e091407c8a2e807f0e241cb85f105da01ec04f839b05062ebc0b5875f0eba1d64125803f145f28c450d86a5187d00fe0b5807b013e178c01f80470021082e1c48397008617c4176807b013e0e6c141825f0b82174c22a91b11c06385c1d18b7911464272021c07b013e0e241cd828304be096c2e085d308aa05ac05585e30bc2176c3ae875b0eb20e741cb824d04a62c5c13681d503ae03dc34b8a2f236204045e48011008609d45eb8bd51776082a517c09f07120e6c141875f1c1e384c5788655175a029c5174b1782d601ec04f8b4f17992c2e0108bee94432c2c0538a210c0228ba585cb170c022c2a519c2751c2d28c658d80a71465286e58c80a71461228e3ae8759114642a424648a38d461aa4620420b9736383a104c39d0ba60e6c07c801301ed05ae055807b013e178c2f0875b0eb2174c2e0816b0bea17ec2fc8455166e393c7398c21168e286c139820904162f3c5e488a31cee0ca438848a39c9e1cdc4518c60979f01ec04f839d2316377c0358cd315b312f409b4a1b82d617d42fd85c10ba601ec04f8455166e17e47398c21168e2cd42f1875904b6097c50d8b53065239dc39b80d916e62f5c0148011041a2b6451980a723ba2bc408b806096a717d42fd807b1842393c1d185e10eb61d641c883891bbe0cac035870f16f614848538e5e968f03fc0554b3782d617ec2e085d300f6027c22a85f9166e395421e8b3507852cde0b585fb0b82174c03d809f08aa2cdc5c483c30ed62dec21e87371cb12cde59a816a91471234442913d11452cd62fd85f5176505ae03d809f07360e24141816a9457349c5a34a17945630ba451c3a30eba1d6485583ba87871d7c59b83c30c0e180c64a43c38ebe1d746748605192d030659a80c082d702ac03d809f0bc61d7c3ae8759073a096c1e188a30be617dc70b8e7304ea2ce41df83d30872398c2058bc916a6462c50b816a91470f0c03d809f0ba617044518bcf1c2e17c422a8b8b07a6383a5e7c8a30786097c055807b013e178c3af875d0eb61d642e985c1233e46c422a8bc920c61dac5eb83d317aa2e6c2f886311caa3a0473183d50df201b489a4b9b80f61dac83180ab233e1d743ac85fd1c9e39dc72f86f900da101441088b1101e1f4c1dd90af156b12f416986ce91470f0c03d8b9b1c06385c1d185f117162ad45f043c387862f3c45186a1072e0e2417648a38156139c4514bcf87861a8403d809f0ba617041cb8389179e11545c582ed175d2f3e1e186a104be02ac03d809f0bc6174c2e0839707120bb48d88455175e1dac5e4c54f081d2ebe5d7875d0eb22f5c3528bd2878701ec3af875d078617cc31883d51736380c5c58b7f874629ca5bcc07b0bc21d6c3ac839107120cac6e5870f16f601ac29084051c0d28ae3518c408ee7174c2e483c584da10b21e1c6a104be02ac03d809f073a0e5c1c48b7f05da2e6c7078b870ee62de45158329078a0f0c8c58b6d81fe04da3b9c3bf16da1dca5cdc27500f52dfe35085fc96f702ac2f08b438eb61d6459ec54d0e1d22664418898916b220c45a4b358d522d0a56cc39d0ba60e6c04180f687a71d7c3ae8b3517a6180c5e842038eba1d645eb86a317a505ae06c8bed0c062cf2055c16b097a01ec04f80ab0bf60e241cd82830bee17cc2f1839704b62b64101824d04a6075c0108011079a2d3c02b82ed0269080e03d809f015617ec1c4839b0506097c101832907a5080e05585f7071217ec1cb82ed04060f1403d809f07360a0c12f816b097a178c1ce85cf07220cac07e909296f31d743ac8b8704ea383c70b8e1b0e6e0364678860316e52b6603d809f015617ec1c4839b0506097c12d85f30bc60e5c1df83c9040609340eb801101fa0f4e8d88ad907a5080e03d809f015617ec1c4839b050605ac25e85f70be60e5c5b682751672080c7394b6d872e0e247078e1717121aa41768b42969f0e742e0838901fa06d258ac55312fd05ae03d809f015617ec1c4839b050617cc2f1839d0ba60e5c12d825f162a2d3c126825304da075c01080f7002205ac5b6842f17fd05ae1ce85c1071205ac0da4b4f962a10bc03d809f015617ec1c4839b0506097c18a85f70be6178c5a783c3170e) (q (ReplayFast.packedGroup 6 0x2f5c1e983ba97af0e8c87c4b8b8e6e068a5bdc22700f6177c0f885d30b82453422a8bb317f238dc72087371711089e37b807b0bba07c401f875d0eb217242e082271c9621f436686cb05a612f459d85551c9a341c2958a210f7521f637b8bd0844f01ec01f822716762e4c3b3c5dd0eba1d6401f86cb0d9a2cec094812b024a17242e086f70aaa12f416990630ba6113c2ef839d07220c548d8817300221d9c3b58bff234203323b3c03f0bba1d743ac8bd687a72e1c8d242278dee17242e083d30ab646c411343d387a6418c2ec88651162203c0f88389072e0bb42e985c1089e1bdc1cd876707760edc25e88a307aa31ac73982831a5e09d45dd47678ba6170422781f10ed6480c6978bd304e6314a1e9cbcf172501ee01f85c90b8201ec59d8b8b0756179c334876710fa103c2ac80fd18b207c403d803f167617042e48b8b0756179c33487671cee21f4207855901fa39642e985cf07360e241418d9b04ea10f45dd83d3156b2ebc1fb487d807e179c3348e591676010c2e985c1085e115443e8c4104bd21f601186690cc639f48d880fd035600445f08c33019609cc5bd90cd15691d9e03d803f17160eac2f386631676010c3b38e4f1ca61764432886710d222c444b888310fa21dc3f58c690816104432a871b0c7531a62178b7904be2eb6139917896f30c545d6476780f600fc5c583ab0bce19a40f88b3b008617242e0839b07122de412f82830ece103c2ac80fd18b306ac632476784be09cc217876696f301ec01f8b8b0756179c59d80430eba1d6418a91b101fa3164207852102da31944e0843d1b1e2fc45bc8d3698b301ec01f8b3b23622e2c1d585e7008610bc62c4c65804600440668c6198662f8262cc0fd0756174c2e08455004606ac0088be11866032c620c2730ecf1d9c55a4be1825a1b040974b8b97c201ec5c58e59187725fc610c3290d252e2e5f085d30b82113c03d803f03e22cec02185c917161a4c73785551cca1eec73b8de50a5a46b461047bb87360e2407e81790f76097a610c75f0eba1d646738ce319c2180c3228be88d271d6c3ac869297172f8403d803f1676010c3ae8759062a46c41948e65235a2e2a5f0cbe11c9601ec01f8b3b1c9a14ac72785c90b821bdc2aa8c210caa41b2610cbe11c9601ec01f8b3b1c9a14ac72785c90b821bdc2aa80430ebe0c5432a8df113aa20e47294bff9b16363c29590e697c301ec01f8b3b17c22e4e2e485c10dee15542e9844f0f861dac21a8d8b1a0217242e086f70aaa1d646248dd720da0c743218c808f872e4c5d287c297c3170401f8b3b0dee174c22780430eba1d641c88389062a0cac07e8be10ed62e1c21a8d8b21d2008c16986cd16de45c25f0c31513831d743ac85d910ca22c44078da3077526f63ad8759136a26f437c89c097af33b43654b998e3639c23e1c75b0eb22e623c9c0d90caa30da03dc7c30f2604041d681f10ba617041cb838905da2f5c5e4854f08aa008c0d5801100f605ca5ebc1f107120e5c3e1803f075a179c1768667233e1d742e985c1089e2f5c7328e811cee39f48d682db0db231025ebce4103e20e241cb82ed1a19089e2e985c1089e07c41c4839705da2ea4113865501b241b439b8d2520d51e4e8d881f112fe27a41c487c30736097c13982830f262f4e1d183ad0bb22fa4432821d043e22c43e981fb01fe008c645801097a339547278c311cb11f0e2e985cf17a20fbc5e98bcd0f86097a5e6c1f107120e5c17685cf0b8213cc1cd8bcc97a725fc2e485c1075615543ac8bd31caa396439b8c4913b92f4e2e485c1075615542e9844f0b9e13cc68e8c49133e26d41d889c897a3173c2e084f303e20e6c1cb8389179e0bb45588b49979a097a558c1f107120e5c17685cf0b8213cc02185c9072225fc2ac89e904be09cc3c9825d17a234746f28e8116920444655840d05b605548b38ab097a317042e4897f0ab207c41c4839705da1d7c3ae8ba905b6378c736831d0a5e31f463d860317d1287e0d5802302e204bc50f8010979f173c2e084f303e20e6c1cb838905da46c43e18bcd98d60a0a3e1c1f123620ca42e785c109e627a41c4839705da0c543e18bcd229a14840b6816f195a2f3c21e8c6b1a5d2f3e0f885cf0b8213cc5e68389072e0bb41cd8c53026e34bc00e827504a60f4a5e6c1f107120e5c17685cf0b8213cc2e98c6b23191f0e0f885c113d20e241cb82ed0ba6113c5a68e8105b61f0a5a6c5c90b8215540f88389072e0bb46868b4c975f00748dc4bad85560af46d84b9b875600fc3ae87590bce1b3436585eb05a612f40b590e70a4210325c5cbf10bb20b4c43286d3116233ea5bdc31505560af46e14b7985a612f43694ab58eba1d6440787d307762ad40fd4b538bd605aa5a3c3290e252cde70b8e0307461d6c3ac85cf0b8213cc7058b450776203c45887e7105e12242428521166e0aac18a8ba50e26386a59bc4a30eba1d6c15786991c261b6433c8d0e966b0eac01f91250bd62cd4080854f02d6103259ac03f224a17ac1028389072e0bb43af875d0b9e170427980fd003a0044099804b009a18ba58dc3a3240a0eea58cd14f03f52c5e3ad875906522c543894af18eba1d6c2e485c112fe46c42ac87db1cb237547298e4d158b0c742978a2f98fa440c63f47db807e44942ee87da945741fc1db4a21862a439a50dc03f1676) (ReplayFast.packedGroup 6 0x1fd65b483ab166e103c2908b0907461fd421e8d8f1966365a3fac07b16d20eac59b840f0a422c241018c411776154c2e08389073a06d42e784f307462c6c736906f09861fd4332870d04be097446481fd17660f0a464ce7b005239b401f85cf0b920e5c109915b1b7e12d415e84a918111fd601485cf0b8213cc3ae875b0eb21d3c1ce839707221c4418a8bb317e20f0c5b982d306c204d43a088c9028e36fc45282310fea37d416382dd05720bc46054b1b8ba6173c1f78bb096132da41d58b37081e173c2e084f3040601ec01f8c3f18822c6c584870d0bcd31065b483ab166e103c29083a300f62d146278e0a987f30cc70d4b37807e17042e98455085e2cdc61bc22705a609fc12f831521d530ce13f825f07220e2461f832a966f01ec59b8e0e9777366c21e8c3696d3080c1d1807b007e1d6c3ac839d0ba617041c4844f156a2da41d68c69189630cc33685e70e1e1c442908551062a06d45dd8c4d092a2f7c5dfc029007e0e6c1cb8c4097770e8c5df4bb191461d7c3ae83c316e607f45d88bbb0d46353a619c3a31d0239dc7328d9b00da30cc202852118da33b41d680ff094131b63af875d0cce39f436c865519d131a61d6803f07220e245eb8b1b065619b458485e696d301ec1018ab50ba6170422783a30eb61d642e784f31462312c61b8c6906521c4c12f852116d2228c5dfce631b2e01b46364b698b9e170427985d303fa2da45df83ef07852da61d1875f0eba336c66c8b690c0641bc7334c69840601ec55a8a3118960e8c6348e6d1cc6365c6f1806d0a5a31b6619840498d3080c2e985c1089e01ec55a8a31189630dc3ac875b0b92155c38983150b9e13cc1d18c4d97be228a61bc5cf0b8213cc3af875d1d0239dc08888a319b62ec466c860303fa2da2518c5d30b82113c01f875b0eb20e742e4839b04fe009411380d3019e2f5c10881210aae30dc387825b0bca28c261bc5d30b82113c73291ad0b8217242ab85cf09e6399473781111a963792584c03f07360e5c13f8025044e034c067825b042204840ec8011008e095255ac5d30b82113c1d1875b0eb2173c1cb83891c2e381c70d843505da228c279866d0e1e14842a885d91b9621ac03790a29147228c3ae87591611080e2e985c107360e441c486f704060eb455a8c3717120cac12f825d04fe115420580ff0ee600a45584c418022084c09681df18992dce3ae875901b233c43008c9a956b1bdc2e08b730ba6113c10183ad00f6310458d8c4b0f8630f429083a3156a397c6c9806d214d2c6e01f827f004a089c069812116352dce03d85d30b82113c62086f707220e241958bd718962dcc3c4c4bd0f11318e0368cd296e701ec10185d30b82113c62086f707220e241958bd71896040418a83a3156a397c7398d9300da1cdc5b98521080a3166383915110492dce1d684a10936199c86a4ab5875a0e8c55a87371cc631646cb4ab58eba1d642e985cf01b233c4301860116e62ad464d4c5980da30cc202865520d5312e3b584351b1531063ae87590ba6173c7078e171c0e1cdc21a80d919e218041f78c9a97130eb401f85d30b820e6c1cb81011792115413f8025044e30fc12d8211002204a40eb8b8898670e8c84f4b8984aa011c0654b1b807e0e742e9839b04fe00940678259042228c600880830ecb011c07d42038dee0e8c2e985c90b8230cc1d58c3718822efc014820304be097413f8455081e102c2ac80fd00222ecc04887650e6e131c5c48d8f03fa10f44514203986e31040148bbf18660eac2e785c109e61bdc1d185d307220e241958c3f01fa1154008840f04122ecc0b68137025e483410187659b2e35b421e806500061d9458d42038eb21cdc2638b891b1e07f421e8a310405310661b8c330b9e170427983a30ba63104409825f0a4209fc22a8c590eb2036466f843d189531061d585cf0b8213cc37b83a30ba60e441c48315065630fc22a840f0a42310462cc7371cda365c21e906e98830e8c3ac8cdf087a2ef46c74c3f807e09fc0128227042233440d58c9f002130de03d8e170e6e1e4a619c5cf0b8213cc37b807b0ba617241c88389089e15545e78bff177e2e4c1958bd718620e8c7368e631b2e10d4295806d1636426c2024bff8ba6170422786f707220e2463b88130ed610d41958d8b17af09fc6294bcf8b92170437b85550b9e13cc5a28e07086a31da5e6c029026d2ac613883d381220042113c27f004a0852055c3ab0bcd01ee3ad875900f6177411380ab18c63962055c0ab007e01ec1d1875d0bba1d6436682d307a61b2a055c3a3044e01ec2ee81f1072e0e241768ab1233e3a048c98a1701fe02ac1e9c4bd07a502ae113807b233e39dc2ef85dd03e20e6c1cb84a10a9e2ecc8d880ab04ba07641264a17891a1d7c3ae85d30b82113c7328c3f235a285a558cbcd15622c5c4bf4ab18b9e170427981f107120e5c176822700f6177c59d8c6b179e2ac25e6c5cf0b8213cc0f88389072e0bb4113887d179a31ac59d8bd38652097a59dc11117ba34ba43ec97f1a39089e03d85dd007e1d743ac822710fa1b3436582d3097a2cec0218e4d16f717644358bf110a62e94657422780f6177401f875d0eb22f5c0f8839b0712089c12f827305062dec5e98e730e6e30da5bdc07b0bbe2f345584227844e46c45e781010a9e2dea5ebc6cd0d9612f416983a307a7))))) (q (q (q (ReplayFast.packedGroup 6 0x380c34983ab0bb2219445887d30eca11546c382830816103c13a825f03ee15640b7821701811d960888e4d0086080c7018693075601ec5558e530bb221a444187eb10d6214c41a876510262de4217827315e21eec07e85212212287a349c2030222396472680430ba617242e0844f1c9615542958e590d261b4e3af8759137a277432189d48d2701ec5558e530bb2219c4348897110622cc3f58b790f861eec8368dd50c860c7438342038ba6173c2e485c109e61b4c34983ab1866115410146938da6044472c8e550e6e39343ac85d30b9217042278e4b0aaa1a4c2958d8719ce09fc59346d393d2044603d803f0ebe1d743ac85d30b92170408887670fb6115436983ab081e1564175802901fa1b3410985dd13832dcc31349b584e2096a369c03f0eba01ec3af81110eb21d9c17586cd0bba189c1ea86d3097a1f6c0218c4b07651f6e01f89b48ecf044403d89c11c361d9c6cd843d14591d9e4e08e1b022239bc3b3807b0eca204c21782730fb52706088807b0ece0eac02185d30b9217041cd8389145e1154141840b081e097c2ac831502de030410b89c1087a2e1c5f48d7c945f1d9c1d5811100f6008c3b2842f145e03f40d58011010609cc3ed8e00810700fc3af875d073a174c1cd825b0a6a020c07d8047009218ba517c1110ece1d94217807b07562aac3ae875b0b9217041c883890ab20cac12f82730fb6382c7098ac51b951d9601183ab00f60e742e985c90b820e6c205840f0ab203f40d580110182033404287649027008c1d5807b07220e2412f8315065603f40d58b9b0022318429a4767822201ec40987671c36366c6258a2c8ecf0e241cd8813050617242e085550ba6113c088807b007e1d7c3ae85cf0722097c625832b137a03f43b385dd0c4e2abc3144a2d84ea1f6a50dc2d30559204e2e985c1089e044403d83910712204c70d8e65235a1f6c139825f18a60caa409c1110046174c2e0844f00f600fc3af875d0b9e0e441c48b93065606ac06688130ece177c313862900aa0fc23b3c03f1c021d9c2f34813835603f42f28c64841312f462741118ba6173c2e485c109e6204c22a8a1b02220eac101c40b081e15642e985c9005203f4008842d0122483412e816d025d04466258203022239946318d9a8407312c2e485c10aaa01ec2e984550b9e13cc021839107122ffc3e189bd04060c54195802901fa00445ef8209005200fc4518213026639b46cb823b241a14ac6a38d6d01ae28b250dc5c10ba6204c22a807b07360e441c48283167634bc5ee843d04be2d141958275166a2d32409c5cf0b8213cc50d83ab1866173c2e084f30ebe0e5c1c482ed1026386c740811105b612346d98c4490270e241cb82ed0b9e17042798a1b00f617241c880231a0a1564195825f10262d148a682731752008c682803f0eba1d6c21782db224a39b46f185dd0bd214bc18e8a2f22152dce2e985cf155f2ebc1f84a1b8ba617041c88389089e286c0e58bd70655286e2e485c10aaa174c227839707120bb450d8a179c363a0416d8a1694370e241cb82ed179e286c21a8d0d1cc5286e2e785c109e61f0c63591b08407398c2638e5c80f700fc3ae875b0eb2286c557866d0e1e1c442a6831520c601ec5ef86cc80f7080c50d8aaf0eb21d6c336870f0a9a154483185d30b82113c3888315007e0eb42f3807b1c060e741c48e5518d2361c0da8bf1104a0b4c24a8bbe955f286c01f875d0eb22abc5b94b6b862a098412e4a1b80f6080c701803f0eba1d6450d8b6b0cd20bac3664b6b9436080c5b58d870b82174c22a8e4d0086173c72a84f3104a0eac20785210aa6375403585d910d621a442988830f6e20d43f5848717120c543f98b7a97130aac0ae81091b6120963ad87591c961dac03688a30bb20b4c4358bf110a60c5441287130a42101250dc20316d6361c2e085d308aa3934021803f0eba1d6472c85d910d6214c412883516e6286c1d5840f0a42122424384bd0d96198c5bdce53095236c250dce4b0ed614ac50d4b7384062f425b5c07b0406380c59ec03f044e0b4c0218ab303951a4e72c8e4d0eb217242e08e4b0aaa1dac2958ce684071a4c1018b378eba1d6401f8aaf8cd62aba50dc06d08091fd613f802501a51a4e101807b007e1d743ad87590fea19a4349870f0d9a1b2c18a852105a612f417590e71c151fd6101803f0eba1d643fa8a1b166e12f417586cd0bca2cf25b4c43d20f12cf62e085d308aa0e8c59e840f0a421764432886b1162214c4078835077610f42448d8e967b0e8c6259078966f286c101875d0eb20bac3674b098a5641ba50dc5c10ba61fd422a8203074601ec1cd83891c36382c1418d7d087a097c18a8a1b097a41bc290852b229a381a50dc75d0eb2350a3fac03f186e1fd41d58203074601ec50d8e1b1c1606ac07e802300222c2425e8b1b19122f8258dc03f0eba1d6436682d316f52c2607e875d0eb21b3c50f82d315651fd6101803f0fea26d617582268feb17242e085550ba6113c03d875f0eba0e441c48e0f1c36382c703852b172610d44da8ce119c60cac30180fd17f22daa101c75b0eb22da43fa82030cda2cf2101c7f516d2080c03d85d30b9e17041c883891d0239dc70d8b891bca0cac12f827f08aa366c21e806b07de33cc5d847f596d20eac59b840f0a422c243fa8e731cce364c464c43d2225) (q (ReplayFast.packedGroup 6 0x11ae429846a8f6f214c3db47a590a61e923c6c8530f191e1e4298786901322944214807917e2132402c8c71095200e441888c8f6b220c3da47a391061e8a3ffc89710ed1e2e44b878a8fe722c443847eb915a222a3f1c8ad10dd176643585d88b7321842dc47df90b616e23edc8590b711f4e42b85b88f8721542dc446b905611aa1bfc80706fd1dd6402837e80071dd40014485874e1212244c3a7091106960dc81a4834f06e40d340e3837e038a1ddc3a3077506a60dc81a88f77070c40d408d811a27c23cbc75911791e263ad881c8ed7071c4c64767838e1f8a070c1bf01c11d96015919c8e9b00fc8f3474b8a26463a3a4c30723291d1e00b91448e8b0c1c8ad40fb838e03ea07ac1c701e903ce0e380f281f3071c07c40f7838e03da0c8c1c30321063e0e1818e832b070c0ca440b8756102a32fc75f0cbd19763af865c8cb71d7c32d449d875a127224dc3ad093512661d6849887a30ea41e843cd87520f321e7c3a9079d127e1d6849e89430eb42504147838a051a204c3ab081110361d5840c8e671d6c39946f58eba1bd2398c7590e991bce3ae86f28de31d7437846ef8eba1bba0dac1c103691cbe3ac874a8e5b1d643a4472b8eb21d1a369c7590e8918be3ad8730891b1d6c39744878eb61cb2207c75b0e550fd60e383f4876f00fc69943b3869a459a114c22906fe200c1cec8a50fbd0a1e38c8714840b0dfc2dc916d1011080e2c38422839b17646a0886283271ffc1bf416b86fe202c404415b83560332088c0272321031e073809881070e8c2638b0880f71764833887e808701ec021808309d20a1a041ce23010601ec01f8043075a19b42f385eb0eb21d6c387854d20c6174c2e0844f233e1bdc55a80ff0052031c62590f11162203c5f580430cda03fc03d803f075a179c2f48bf4818f0e6c1c8827f0022335c12d40c180da449a041c07b018e020c72c8e550e6e0104088816a810717042e9808308aa031c02183ad00f60e441c4815b1792102c195825f032607f407f80c0832701ec063815b00860eb42e085d301061154205839b10660e441c48bc906560974138809104be064c90c911a832701ec01f875f0eba174c2e7862f0426007c1f8415b818e020c6258789008603fc03d83ad0b9e17240c985dd0bd2056a0c9c07b02d720cc01f875f0eba18a4566879682b712ec24e4083818e010c1d6807b004a03fc008803f044e09fc61981290105031e06389e8822317a40ad40c780860eb42e985c107360e441c48111018e11541418bc91925031e0888043075a01ec1c88389018e2f24205832b04ba03fc01180c10022075c0b540c787120e5c176811100860eb403d803f07360e440e6854f080e0cac12f825d018e030c0648193002204b409b920d0926080c2f34193875a00fc1ce85c907360e4400384970326179c04b82038bd609c20e6c11100860eb403d803f0ebe1d7420680ff01822d4c4e0415187460cf2088c3a3022234bc3b58ced0ba617042278389072e04441768d2f0ed6054403d804307360a0c0e685c90ab6097c0b68c3d007e228c70b8a33026e449400e85eb040907361c4839705da0e8c1c887c30656040467683ad007e128445185dd1c2e28cc892415187120e5c1768a168223174c2e0844f00860eb42e4839707120bb40a8855b187a04420a8c389072e0bb42e985c1089e010c1d68151020204420a8c5d30b82113c1c4839705da010c1d683910656097c12e82730766073425e80ff004600440a882db1c36080c70343b39d02398c101c4350f85073645184351cca381c16d8ba88223008c5b78010808700fc3ae87590222010c3348c3b0d9a0bac70040438222010c03d875b0eb20e742e985cf0b820e242798203039a393436983ab076e11546c3840f0a42154c6ea81b500d61764435886910a6220c3db88350fd6121c0148b89062a1c4424685dd159a0eca369c1110406073472a85cf0b8213cc37b80430ba6113c51888251b0d0736088807b0406010c0e682d31566123601f875f0eba1d6c3ac871104be17740fe8628839b0edc2e08389073a073408883ab0ba611542078553036a080c2e784f300f600fc01483b30476084a1dbcb3d0405073603d82031066173c2e084f302221bdc021803f0ebe1d743ad87590ba617242278a31189612342ab83290e221fcc12f825d0bba0984313862907aa085c0fe88a31cf637d40e683b70d2741d43e3448d8406044437b8a310b8201ec2e784f300861d6c3ac839d07121c4c3878315065217740da8acd00522f7c1d9c39d0b9e0e5c0a381348407173c2e084f30222174c1cb838905da080c72a8e0305b625fc2468b17089e228c87b86430d463422101c11107120e5c17685cf0b8213cc2e9820307560ecc22a840f162a385c6be843d11450ece101811107120e5c17685cf0b8213cc021807b18d625fc5a28e0b18e200fc3af875d0eb61d64387914d0bba10bc31383d50765080e0888389072e0bb42e785c109e61bdc1cd8ab510fa0ca45a4411180f61d7c3ad85d30b820e5c1c881111cb2080c34988331bd61d94369845507562aac72982c905761c6c0208c230c863032369c1110eca361c72682031cb201ec3ae875b0ba617242e0844f1c96155429586d30ed61f0c6718ce5062a440c5558e528ecb1a4c3ed82028d270444021807b0ba617242e0839b0712) (ReplayFast.packedGroup 6 0x17242e08391071206940a4855b065641b20d2c65501b21cec03c8dd31a56141422f871d0e9e1f4c0d2914b0dee195406c80790df21c7438f85650e3617242e0855501b200fc3af875d0eb61d647158e3d0832199c34a81871a8e1b2c56887398d4639022b2c75f15a6061c20c8e2a834b01e438e85050e9e117c3e191f70efe181c31c871b0caa036437c86f707aa1d7c2e485c10aca27942aa906d02c6390459087390349279603c865501b21be43af89e502c605a459083650349279603c871b0caa036437c86fb0dee1d7c3ae875b20da39043518c750926351c34a8e3c8acb22a437b85c90b821a8436d82f70aca2cdc2aa45658ebe0e5c1c88b77173e46ec60c40798caa036437b875f0eba1d6c3a785c90b82278c68f850513ca155468a8ba50b1a31248e48c85029221d431d863d08be159403c8add02c635f4595407983760cec03c91689afb06e41b28d7c9b0747dc0d24d7d834a35de3bc85b893cb1d6c3ae875f0caa347c4f2803f166e179c3338d739c821b6471e4d6f9a2a2e94642407780ee28d26b2c4bd09111aae39b86aa99e700fc6b28cf297cb00fc2178d6517c92d265a48640985f0b6c6174d6d9c0225fc7224d6b9c2625fc73e41cd874a07326b3c21d03ed359668e83ce9a9f08c40f54d4b857e074266bce3d1c6612a46d74c21808601d42e485c10aaa30842ab4c1f8eba1d6c3ac8c1b183a335c60f4d478b921704245855499b333641554d43843a073c89b81f69a8307dc899887297ff085c5ff4d33804229c20b2c00b000e010c1d485c9072205948c4488991123782697d191097a27a64f4914c968719b45a14cff808219e467f4d27a322124c8a64d25a27a3272691c261039d34861d585d30b9217041cd914d0ab21ebc0d58d07019934761cd8389004e00b41414d1b8b9e172424584b09a1f09d40fb4d0d80d6422a684c05501f1341e02480fa9a0b47143e94cfb82e20204065481d8d2a128c40e4cf397ca1d7c3ae87591ad533c689981fa99db14ac2444be78c862f9a5edc8991bd92f6670d82db1d012f2e3af875917b62f643218bca8d830f4436084e70cdd339e6f988711b75339601f8449019e1df41e7407d80ca01f2671ce6d0e6e39ba66fce770e6e39ca66ec02d0495336e27886ce99b3439488b4cd78df6440a666c1cf1967435c3e34bed84622ce25f2cb870ebe1d743ac8be50c862fb259cc01f04210f0e59c8b87078532be3228b5e82c30e6c1cb8255049a007c00980e7012e00440b080ca995b0c143794cab868a0652653c5770ab532860648c98993f0a5432f4c9b805a085264cc3750369325e02b830d028d325632a8b490c7d324e6c08d830bad322e352860a991319b42a88101093d320636c860a98ef0f543154c7181a60334636c29301f5100621a840098d3131c1dd4c658a22051a631c725238a45ea630c2d304252ef62f5824507d62ef40f583cf05362c5a405c2db03f11fee40587fa989f15440808b3c989b10bc1dd4c4b871a0e4c1654c45875a4662620c349051e0e7a61fc2af186530ee6b38d65073d30de16d81f498670b6c1544c0d88ee45fa605c4191df1302614d865e97ff0abc0f64b3585b607e410b8b3497f322643eb4b35966a07b25eec5f517b92fd61eb8c9c97d7131c1dc4bdd846608425ebc883109d2f461218bcf858647825dfc4790ed52ef62f5824507d618aa5ddc2ed02592ece25e83ba976317cc1e74b9b89ce1d941e8846f17352ea600980f697370f4459e83e716dd2e4e336849f093a134c5b747978e2a1c441b9879697131c5c38783470e652dee18286f096f3087c0fc4b738a4212f459e4b6f8a7615142eb4b5387d63ab25a6c7150e660e043984b4990ea47225a2d0c914612cf633684a0967717d411c82df04252cd615782a8966310044118b30964f11dc32f4b1788e2197a584d13d07712bc685982ac959b19543064ac59fa212a47bb4ab589521212559c6650bd2179a557c4a3222d28ce39a87129463086c0e74a2fa1f228b621a83ba943f10d41da47c18f820dfa50bc5211a0127c644c884693d3148424449d58576074a4e0c2bb055126f610d8be8931b1cd438848c787ae0ee245fc6d90cf9216642c85d8917b422c3f682a891670b0c11791e091630af415448ad88f203e2452c58906a2065a451c2af03cd228621b8cd2912f0abc155488d89523e12445c225039d220e25e842f232121fe29683cf07a210bc25e840522a6213a43eccef0f9921de1a7873290e30ae4433486f89520af48f6848490d70f5421783ce80fb035c3b4878b00f921a615d88678552219686581d290c7085c139821090c3224c357485f8db212a433e485b874e000a42cccef0909215e3329142909b0ea4426485588321002429c2ad0fde209a427c52d091121360158c46909710dc1dd48478d62122439a85210e2d210e15281d2906b14841434777874e1dda415c3ad212920961d38bbc80a306f402842d18ad20b4240ec3a723dd206e1d691768d1b140c34648138bda2282407c75d1bf11b7e3aa86de8dbb1d5436e41878376061a3a0c7510e811b6e3aa86da876b0e8c1da43b987460ee2072c1bf01c904fe0de813e827706f409d47258ea61c92200c3a508010ffe1d283fe880b0e94202480b90be213a3fec85f108d1f0642f87c080071ff400147ef8ffa1fba3d3c7fd0f4d))) (q (ReplayFast.packedGroup 6 0xf0c5eac7590eb6177438785210e220e948388823065210140378dd297970e946464b7d81b20f0c0218b7d18ea39125bec5e91c6e172410485c100ea15542ee803f0eb21d7436580d916fa1be47224b7d8ebe33841de8b7c978b177401f875d0eb21cdc37c86fb1cf61b2c3668075097a0b4c8738e6a970f01bc2024b758e1e14846464b63841217743ad87590b92170424a8c3d0aae05bc38843c384121d7c3ad85d30b92108c1e1876f16c6190c66543c396ea174c2e48cc1087210bc02185df007e173c2e0839b072e0e441c48419192638dc6ae80270786469c8c883f90022039c09180cc96c7174c10485c9084630ac5948b75198210e45c3875f07360e5c1c8838916c62f1471b91610ba617242e785c1043a351c6494b758ba608242e484231982010c594875f0eba17a431883eb17aa30ac21c8b87085e0e6c1cb8391071245842e982090b92108c1d2875f1a362f2c6418b749a37177401f875b0eb2174c2e785c90b8238f4649871b004e39148c88d1b0e1d2f2e2e985cf0b9217046b58d3f179535ae1d28c829a9f45ac3ed4c839c7a320c33c863910d92f5621c8b87085e1d7c3ad85d30b9e17242e0804117aa190c5c28de91a7f324c69f821b1a8f09fc70043c3807e0f3c68e83c29857190c615407b80f63152695c02d042533ce6f68cdda1660aa2594c209165238aa660c2091c552ca62f58b291c6d32fe3ac875b0bba1c3c29083a50c86323684f83fe965317b4104875f0eba1d6c2e485c10caa2ca471e80431746347c36c8e4100ea32347198e450aaa14ac68a4ba3872e0e6c1c48391083235742f68e3d0ebe1d7431c871b1c8a323472086d904da2e8a646c7590eb6177438883150e1e148401f875d0d961b3403a84bd05a6439c7194b298caa174c10485c9084617ac2f6875f0eba173c5948cc916c6181c64683ef1c7a1d7c3ae8cc90b9e172436c8c83096232e603a8e4099071d7c3ae8cc90ce632e2594c75f0eba1d6c6658b650c06333a58dc39b072e008466e474d874e43fa104cc83165209843a683a70412195458d90710ffe451c31d8c8b8822320612e840d062a14843824b1b8e9a082432a80d90e6e390432a80d90df23202104c74d041217a458d8be78e3638f258dc74d00821cdc7208b1b0e992f56020875f0eb62f9c5ea4c8584e6096a104cb290e9a08240208737163639ca104c3a70bba00fc3ae87590c6a036439b86f91ce608243654c079cce17a47354b299652301c7194c83965238ca418c5dd007e1d643ae86cb097a122441887ff19021902603c74d1636301a640c75d007e1d642ee86cd05a61b2c25e86fb21cd2c6e1d385dd007e1d643ae86cb097a2c6a603c74d1652301c62f8c758e6e390262fc0d90c660102603cc070e6e010438d8c5f0bd238f262fc0d90caa38da60cc2af09461a62603ce6d074e2dc25ccc0d9008219545cc4b71a392325443a8e730c8217a438d8e7a8e9b1d343ac875b0bba1c3c7224b15805208423a6c74d0a422ca42ee875b0eb217242e08b710ab21c4458a831521da010c8e48c250bb21f8c3f78cef180e30642f5803f17e20b4c62f8489097a31d46b5802d042618741e84c75a18237a262fce6b218237ba60cc5d919de30943f791c90fc600fc5f882ab05a630647368e0b1cce39ac01682130caa085c6404c198ebe1d743ad8489222e306432a80d90d5239ec88086771a3d30667388e7322021aa40204c078bd200fc3ae875b17e20aac16982af0d32128c88b8e6d1c16399c01682130caa085c64580d896e32dc4722474d8bba1d340214be5a1e642ba5b8c5dd0eb61d645b84bd98e6e20925d2c3a321192dde10580b8966f007c0084b2b8a9e1032594c03f16521d940214b299652139c0214b2981fe177c2ee84a1007e2b74008854f0ba6173c2e08389165217a4021844907a206d41fc804d025d2ca607f85dd21aa127256ec02b00851ce603c804283e700b41e8407980f207cc73283a50e720f5459482d3007e00ac1e883cf09e22b745ec4b29a1e2224c01f802b07a212f427886af1d0121fe01f897f1b96382c703806f10fd182e136801703d507ce0f98b290e720f542e985c117ca33cc22980270ebe1d7432a83a5007e17242e0907121e2355c3f991790c1609cc10b8bd3042225fc2ab8dcb1c1614b468941f396520ea439c83d5007e174c2e08e5d0caa2f9467983a708a6009c1e884bd0bce19a483890f11cc6355c3f9889322f2182c3578273042e07cc1088e0696530ea424749e1807e278256ecc9b15b7174c2e0827f08a52b4600f8ad08d4b1a945f84ad1802a08c402f49e5802a353a4f0c3a90bcd159601f839b072e159239cc0791c8a010c1d4803f0bce19943348d728acb0f3c0108cbe891f00fc0d2c66d0bcd01e63af875d0eb61d3c2e985c90b821bdc32a80d900f21bec37c871d0e3e1c6c0d285650a0a108c4d48cc518be15542ad85d902d205b40a490a115962c442cb848f0e72301c7304739837642f41ff806908b245a2247c75f0ba6172421185c1198a155406c803f0eba1d642478d470d961ce4660456581b21d7c3ae85d30b9217046898c831992156c0b4816d0852052456d8b2900e20d942cb81871b061ee20d2c0790e36195406c86f90dee1d7c3ae81a51a2617242e085550eba1d7c4f0803f0bce199c71e41a580f2195406c86f90dee) (q (ReplayFast.packedGroup 6 0x584247484d95ba00fc56d8214903b2b24587814d18b91dbe3af875b14522c440a78aca8e7329d4576815515d51c7e073805a8a030ca412e4413862a0aaa104c06903b30e9484641a7841230420b2c04307522b7400840d9808605844f040758ba6172402180d9084605843af803f0eba189c1f5839b072e18a437b8e2b0b820edc39b81650496069c72081cd00ea1554719852b04da077a0d3c5d30b92010c21183b70e6e1bdc2e081a7082607620d3c1650ba6172402180d908460edc39e873b02c21d7c01f875d0c4e38ac3ad874f07360e2429285310df2332c66786450cae190c5e38cb7050603241de809f1626330c0dc81a709f635da0b2c5d30b92036421183b70e6e20cc0b28de8876f317c3b741df8ebe1d6c1db8b95174218cc5cf41658e3e03644198043072e0e442808e4100ea38cc0b28e3d05920aec60f41d98ebe1dbc0ec81df198a095c3228bc28e3f010c715852b1c8201d471945018b92010c37b85c1082732e42aa43b784c21d7c3ad906903b1036602180d900ea05841d4803f08260edc5338e7a876f30c41db446b843e07da209c71b0082010c06c807518e90ede02180d900ea39cc1db88bb1ce10ede02180d907520bee0b0803f14cd036671586f700862b7401f85c90b82155406c8e670a560edc66f8c5f05f50ede6dc875b072e0e440b28e7105961c6c15e8c1c85f70e9483888231bda43ec57a83fe82cb058401f875d0eb6198c40e40d982c21ce458d80430ebe1d6c0b28c490caa036437c8ca9234e21320b2c5c90dee17042aa8e2b074a1d7c3ad81650caa03648368d1519c60c5438d8e6b17be0eda0b2c1610e722c6c2e486f70b8215545788e2b00860ea456e83a5007e1d7c3ae875b0e9e195406c906d1a26345439b873b0e7a1c7c38d871d21e237b42ec8b630fe643ec28080110c1a059417d848915a61b6c25e81bb115222ac8c8877f02d610bc209828908d52c6e2e486f70b82155458d8e2b074a2d745948d6896bb174c2e484291c5607345ae4b63874a43fa5aec75f0caa3312594c0690832100a58dc5d30b9210a4715875f0eb60e6c1cb8391071214ac7338c3b08321dbc37c865519952bd62178d6523212bc63af875d07360e5c8d38013002e329465182550c062d72571c01318892b7e8438a30944f1b6432a89de93ab0c5457848a789e20bb2418c75d0eb2336a415cc7f029a2b5a2b2c4e709410f7e3c780b684c7229c66442098c6a2e320efc75b0ede331c37d8af483b31d7c3ad8ae2839b0e6c1cb8391071210646ae4161998208240b08b7504c607340ec81df0b9e18742e983f900aa02642f68e371c7a19541ef420984c6058430e81cd0b9e174c1fc823107de08242ee803f0eb61d642e485c1072e0e24387871106523084176882b0aad07360b0839704c60e6c30e825500860734027824d22c608242ef85dd007e1d6c3ac83910712096c12e801115b646445b1870f01b9073613181610c3a17bc1cb839b04aa0154027916316ea1d743ad85cf0b920e448f29189188a2b7a0b0c1611981031e00980c682c305842f58209074a098c10b803f0ba617040218b1b079e114c0e6825b04e609fc5f48e00839b05841318261042e17ac1cb839107360e240e69160878743240e841618412098c2e985c907360e5c41885ed084609341e182630412174c2e081610086114c2b2416187220e6c1388397049a177c13f8160906320c471b48a78eba1d6c6678635172d20c671e82630bde07742e982090b92108c3af875d0eb6173c32a80430a0a2e8c6118d1f0cee12ec67c45058ebe1d743ad8ccb199219d460143df8ebe1d6c1cd839707220e247228d5d0e36106466543c384c60824021856515b6096a131c8a704c618dc32a8b29198238dc2f48de91c7a0e9461287cf13a9098e1048e2b1062010445386450caa19641e18043165208242ee803f0eba1d6c3ac874f0ba617041d283df16ea32dc5e38b65199e114c1de80c905f61b2c6618b130d4613ec2c981b906ca37d436e889f115623140b5874104c62dc21efc83104121d743ad85d30b920f7c2118cce87bf1d7c3ae8631106208243ad85d30b920f7c2118c9087bf229c32a8d2d074a20c402086450cae0f0c02183af04121d3c28283df0d3e41c465f88231cee0ffc39d85250fbd0f7e3ad85d30b9217041ef8423196e2f1c5b28453018600d451348a790620f0c02183af0412177401f875f0eba1d6c3ac85d30b92347c6758b8505f62df435086cb077a32a45f185050dba229c34f8bc10846332a5e0c45f07b12df63ad875f10620f0c675875d1a3e01040218b2916fa17a472086a31a1641845f18e3696fb1d6c3ae875f1a3e01042f78e410c621a8c1de8d0a96eb082451cc5d30b92108a418c3c300862ca42ee875f0eba330441885ef0c6228e406c8b751c821cdc5ea8e4496eb00fc3af875d0eb2173c2e486cb00ea0ef42588ce919aa19cc71e4a398ba608242e484230bba00fc3ae875b0eb2173c319876f0c8a2dd43658075077a12c45e08a39196a32c412b86730e222f1473e4b758c66174c10485c908461dbc63a8e45074a17743ad875916e920c666085d30412172421185e916fa1954319876f106232fc66f483196fa19542f486350c66174c10485c908461dbc33880430bba1d6c3ac80751842301c3878e770df220c25becb7d1982) (ReplayFast.packedGroup 6 0xe9c722804300821c6c15b8b990df62fc41698830856f01e4709804300ea058401f875f0eba0e6c1cb86290c4e0fac10b824b17d209cc13a825b1b2a09b40138ce480830e9c0b0803f0ebe1d741c88629042e0adc02080791c8a01d470990710ffe451c5f4864504c50e467228075056e39c432a91c920e221d48a38262856f01e4722804300ea0e6c1c491c910ea0adc1308641082210342058521089237c414182f7862a097a15bc079008601d4722839b0712097412d8315050637c422485212299098e31e863b0343098464540dd80ea010c06c83ab007e17242e080dd0892009c8a6840b079e349c2ac87af0356348404280cc81bb01e4021807507560e6c1c883890506096c12f832b01fa037459582631a8903761cd838900f2010c141825f062a382c6c7827521d20b4c16d88311cd901e603a8043075600fc0168079042a084406e8cd10021037603a80d900f2097c1c48391008600b401f821506560b4c12d82610422173c2e4839b04c6075c5958271241a16cc25a8cd70cde1a841cb83910596391415b8ce680f3010c016807501b20eac06e80111c8a173c2e48397072201e435086630cd6068490684b10596335c71e82b78ebe1d743ad874f0e36010460a8cf919fa29bc39e86550cb20bdc0de85090dba22ac15b816a8343036403c8663008600b403a83ab01ba00440d080d90cd6198c722875f0eb6174c2e490d5085a335c71e871b173a33e431b8cbc834300b406c803f0ba6173c1cd839104e220cc00a81d707f21b041094079808600b403a80d901ba09fc2e785c907220e24214825d062a0cac03c866f0a9e139c25d849a80f305848e58079008600b403a83ab01ba00440b0803f0ba6173c2e48833002e00540d0842d23820fe420681db07a2148410984bd05a6439c671442980ea03641d5801107360e44131840d08522cac33785b3102609c2214c0d90b9217041cd8391071206d42ac849316b604bc906827081bb0e441c480dd085212042e485c120e610a4282848101b219bc03a825d0e1a09fc5a78e450eb60e6c1c8840d0b6246f42d9817504e220cc400852f0edf20ac592470d885212042e485c120e60e441c480dd01b201d420684290a0a1204337827f169e010c0168e450ebe0e6c1c8825d237a05d42d98271034220cc37d86f918f62af432a87be8b67058413691ca8a0b0364331850517ce3912282c0d90cc610a428280fd0b651a9660a8a65020a2aa22d9c4811c8a1d6c2e485c107220e241958de10ab214bc18e8c7e8b631d7c3ad8d6e8a0b03643318429000e09fc1cb8391059605843af875b0ba60e6c1cb83910712141415e82bb22fa20cc0f681ef1b7208c4136865501f216c451a45058b9e172424084b50eb6335c60a448f829e2b0a214c0ff1c650bee032908a84c7174c2e48b8083bf2edc5dc86f917690736677888e82cb21f488b407980ea0eac17d407580ea391402183a91472123c0b280790b9e1724259801702c21d7c3ad8b672382335c0e68daf1c7a0af46088633182907363ae875b197a32ec8df8c0080f30594003804307522b740b0803f0ebe1d743ad87590ba6173c2e485c107360e440e681df04e2075c0f085e7002a18a48e08669032e0fe41e7842f04c61c4c12f85210aae09cc0b88199035601e471583ff10421e3c2d9806d0171098e2e7816507220e6c13880150ba61d743af803f02c2075c31483f900862b741948257042221fa0efc1cd076e010c1d48e2b02c200fc214850504ca179c12e83290e1a077c13186a51b8e14b46f742638ebe1d7413146a5807e058402183a90bce199412e8329236219a471586a50a5a372c41988888a0b0edc3ae8b970a0a1a96715804307520e940b0803f0bce097433483150d4a39b2282c75d172e0edc715804307520e940b0803f0bce0974334831506521c340ef852d0d4a378a214c39b072e0e441c48c3b00860ea47158161007e179c12e83290e1a10a46a941cd839a38aa214c52d03bd05960b28a752366174c2e4842900860ea456e8e2b02c200fc3ad87590b820e5c1c880ff01fa155c4bf85e70e26199418a82cb039a14143b783d114522b7401f85d30b822b6c426821108a604843be853494531d747098da715960af4602476f808603f407f8add024a0ef4426887e8a0b00fc0b080430752179c332839707220b2c3ad87590b9203f42e080ff0aae1c4c03a8add23220494091850504ae08546b645058b9217042ab83b70eb6077c514876f0a0929d602183a915ba38ac0b0803f0eb61d642e985c90b820e6c1c88a7501fe03f42ab897f2312179c3898665062a2b841e79191024a048c56587f5042a084c12b8d0901292b862e480ff01fa17042ab8e2b074a2b2c5ef884c9597173c2e484b50eb6382c7098dcb1b4e14b4254910319ed29d6565803f02c2010c1d485e70cca123c71583a50eb61d642e785c90b820e5c1c880fd0aae462425a82cb0e260c5453a8ae11b6e42e47354ae1872e0e441658e2b0eba14b46cf8de109520af46094a758eba33d456a8c1b0cf229d2565c043075238ac0b0803f0eba1d6c2e785c90b820e5c1c8848f0bce199407e8557231212d41658d1915c233f461381091b3e14b46db4ac98b2e0d948c340798086058401f875f0eba189c64780791c6d29d60848dba8a0b14146f049e1a1e222ee3f98acc891f)))) (q (q (ReplayFast.packedGroup 6 0x2a742e885c3072a071c1c785d50b96052c16382b915f22cfc05081fd0196324a5d5c5e90dc218b254ec395038e07040e18399038a34ec018812d175629fc549824b03fa032c6678a9c975707140e08d3b025a00c41ca81c70732040c6658b3f15f2092c0fe80cb1756333e0538d7899970e541c782c681b717442e580da95cf13a4176414b800e00142e883950382070c1c785cb07320e1c0e28d5d1bfa34f400b8de7049636ac10d8a9315ce29840a581051b9e2d640b980db025d33261818212980b11cc6024cc7860e0bfc1094b658bb6090403a826b16c933162978488998706ac68080fd198305c465fc57d032d32f61f58021079d32ee2f285df0d2a1a6c1a5830700e904f617e8509027a484c0714cb9875217142e383ee996f0eb41d4850d09e532d60538363035132c62f280090bbe0b1434b834f03dd32a6180829103fa094a652c2fd0db5328e00e813699370e9480f4c978a5e445a648c5130a160f42647c5bb0b8e114a645c4490815320e2fa862a98f317e48ae4c758a1e1bba631c02905ca085262fc47d01f1317623b8c9e989317d41094b7784260dbc17f803e95a32ddc442442b803e00545688309060610ac0f64c4184da0972568c0590ece2b4261ec3f907a130c61bc85ab036930ae2bd862e984f00140f64c2388ea457c2164c218c5e1a7260cc2671831307e12e825f04d6099c60ec27d00e92dc62fa82330bd60c2c1828b7103d9306613585f5046617ac12b8bdd041e00141b381ed05fe01d25cdc26d17353056238865a982717ac3ce4c0798021cba41cc5ed10712e6e12d825d07362e6a5e3c585178d301614980c301ed300e2dd842c98030ddc1b6825e90630dbc4184be786ee2d0a5f1c71317ab1c5c3328732978f17245b3862e978b169c5e1c3730e592f06205914d079e4644554c59915512ef62d28c9897730e6c1414b9b802e09b43058b8d173607ba5dbc71b0cfd2eb66828724974714ac88b4ba18be600540108bbc97370d045cd4b9f865205da5cec25d04b60da45cdc29100e92e662c38196972f07bc18381ea972b005412081ea839b445c0e688be9727005412081ec971b09b400b860b060e07ba3b9c02d0ee52e0600a823117012e168a685790859203640687e315992e060f5834903d92df6278813296eb08cc2fa81eb16e300141094b6f805a46425b3c34704b92d960f78b6386820972215c5db0425109e21585c7084d2d761a2825c96b71b3436a850f0de92d3e4429178968f0d1404a4b45861e186c12a4b438b4e1cc2597c30d02592ca62fd8c9a9637146c64b4b138c4a0952588c5f515652c3e2a68b3c95eb097c1a1825a95e3169c3974aed86422bae0b88ae1869a097256ec23b16712b2e565914c95b71cdc3584acb805a102c3b98aa98a1a0ada202c43908092a3e2029153091129d619487130e2e0974332887694df0c8c12e4a65868a05a48c44a358bf600b451a4a5f84b60d9c51cc301111128d6108830104be0d9c4bfc97f04bd28a6137825c92ff096c444c297068601d243fc5310e0d213611985f50c5920ce106883186ce097a410c26704b5204e01287f6901f071c0e2801f002a08c402c4801838e07043fbc27f019512962fb84a48f7f086c0fb8795968a1f423c9c4710efb0a548bf47738bf60f3a3afc47b0cb51d7600e8c468eb7142c3acc5a101b11d3e29884048e7b0a6463c470d874a429a063c0e70026031c04b834d23111b0607d86778526096a320c6bb16f5187628786f28b6f16bc2da85b70df60d6c631461581fe13a4335849c8c1f0c3c40745d7820613f409d45d38b460dcc363872c8b9f097c12d8343053209c22e4c34f0c5d170628e8311028d16ce28e85110d9d16c6286851b0265141630e8614898b45fc317860f15661cca253c013032d129601584f1232110a628e86f4876f297c5a08105151d04d62f581e8826304c40058134873f1534206439b84b60da412e43978af215fc24f4391813a025c14c80f8807f00fc6204389807e2e6a167c03f17250b3601f8b6e856f00fc3fb42b3807e1e520b0c03f2309036601f85d680eb00fc1cf4043859e0e2c16640418026008c0a1871e807f01d40208b431c66010401f816100ea0eac2f386691c82010c06c4263992a43c41308c4301bb2eb412d40d9808200fc0b080750756179c3328e3c8087037418a82b7094e12943ad80410eb21c4c290804300ea097c68e827304ba0e9c06c803f02c20eac2f3875d0e9e17041cd83891bda43c485990fb1886122413184bd098a06d41419191072210bc19782b3220219dc3278651165e195c32c835b037208121c8c0410cca00fc3ae875905520b4c35486a704261d1461442b78eb601043ac80dd062a1c4c290874c81bb0e9c020803f02c201d41d585e70cca2d0c2e785c9096a03743ae87591bda2fc485986a90d4e33fc15540dd80ea01045a1803f02c20eac2f38665074e335c42c40d9808201d43ad87590aa62d1a03cc42f0815010603c80dd0082010c06c839b02c21d7c01f875d0c4e0fac1cb86290496085c1d38e45071243c42ec906519de098c1418d1704b6343c3b98e170e6e0eda131c04300ea00fc22480271a5d036606e848101b2010433783a700f2391403a875d0eb61e4c66f865520e230942ec87ff228e1fbc67782630df61be41558c19222d010606c866301ba) (q (ReplayFast.packedGroup 6 0xb724c9c28d00620be432a82288f83071c50e85d50732197c63d828d03862af419f8995038a29ac0e08b03132606dc04f827f0f821954612913303f638345558e1499e3172c1c786f70c5e1dbc5838c67038e28742ea83990cbe31ec14681c11606070c55e8c7f067e165c1b281c514d6264c3a885c3036e345422a809f04fe1f0438d8c2519e238423e0c2ef0f8206a268ac399070e1124141871b0382071473c84f105d604c23b7c1c103861bfc37d876e960f07040e186f9091f123c5834d13898e2ad262cc06f063a14c43a7873718b1342e005854d073e12642bf8d0999220362682c377050617e43984cff851e09c267ec88d1fed33e61d38eac99ef0e9c81a4c3d99b630f267ac30919d7145c0a34ce784fe0842672c57d0329338e0498b9899c30a6407d4cdf80d6000a5efc06d17bd336e1e8846f2321335e206846d22993356238917e9997447c3d190b3021e324e0aa82aa97bf0e9421c90a69793001c8d44ae58b561cb254ec3ab17912956140827b00e928e634a830b0d390ce62de85bf23220ce41e64a218572284e0e9882f96d60aaa3c2c36703de28e48f0475b88da19b41cb866d167a1d6c24f416f8026420a068c381064e30045f140b1a0e2355c8bc40a18142172c2e180d10902155c2aa81c303820ca405840a3814601940368d62814736240348d4c814305bc29080d10146101c0508a130142028c21780d1038207142908785105d284e21781c7038644b425e8a09012e356a504c1c1038a0014003812e905f019c1d587af1b9d1e160028007105e44b20b7c5d50b86028c05083af08a90286050816f14121e12508c27318a91e163c280651ab528260e381c1102505be05080a3080e071c0e18097000a20043c280a10baa170c051845500d6101c0e181c7012e001c002809b01a20704290816f04ae29520b7cb2905ee0b4c0e081c5105e439a050ce1f1bfa028c2038c8b07320e1c141816f07320e1c1418395038e070c04b80170026092c6f380a1038e1e1413a8d3d0436284a050c1c10f0a09d40508d3d04362b920b7c25f015a05bc453c39503820e1c0e2802b025a229c09740ad815a01940358d50815b35340338d7481472a7405680a31c69280e0fd82ad059309cc17b40af80c2016c00a824c81471e1405180ad0baa0e648bf800120e2355c0e381c10caa45e405780a51421052e0e381c50026052c02d40ad859202b41d580d1090217442e181c10b96071450482d314052826098877709e603f42f98ab30ab1280e06880ad05920eac24085c3072a172c1c38a030382070c0e28521141217d40148ab3025e156425e8a2102e128261ca838705d9280e07e855916220bb2417c4bd025d1dde0968131005613ca164c2c91406102a3a3c77703ed0b2605685d1072a1bc40e381c30e8e0b240e381c30e8e17441ca81c10baa0e6459f8ccb10260fc412584b18cbe18c2056c3ab038e070455585f1015a179c2f58a37059338ec2e5838f0e66034424085d10962170c1ca81c30baa07146498de700d6373c2a98e4305921c6c15d86a51b5502b6252852101a2172c2e184810cd2156405685dd0be217441ca81c70382070c2ea8399038a03f44128be1003a0fc43a3824b0cbe18aa056c4a5015a20960e081c5005203f4175812c815b071c0e080ad1ac2019451b8d84815b071c0e080ad1aaa019451b8d7a815b07040e18a9d015a0c54058c0fd02e102b6000882f01462f7c41240a3838e070405680b101462822412c669038207146cc8131097a44b43248824905f07040e2882f21d233461698130905f17742f884bd0d661224417907520ca0ee40fb8ccf87aa085c3164a9d838e070451b4a038baa172c21640d181a2356c7178067153a280a665c1c7038244e2646d123193930ee2e881c70baa07141f78060967f071c0e08af9804e1124066414b804217440e385d5038a0fbc0a5806081a3034450185d10b8617542e58c931c5e01ac54ec54f1b9d034650181c703861d1c0e080d1153a09cc13f826115f2101c51b4af9838e070c04b80131a7a379c3df8dfc953b071c0e081c3012a026c00284070199280e5018e2694d321941554a03940607040e1806f00da35d46c6810102e20c5403680691a9a071c0e187471af200046b882b9216d280e2e181c703821754501844f146f008c0664a0394060e540e381c1071e0e641c38027019628dc034806f14d2289461d4a69838e07040e1809b012e095c0038a5582e2373a501c1c70382008c06685c30baa113c51b81c70382033421784110a42280a51bce5b144b07040e280ff146d288e33585e69407000464649f78e362d22068c1c70382070c06580d1000a101c04b47858ba2170c2ea85cb1925052e1ca839904aa007c12640db838e07040e181c5000a001c0a58a0313ee281c6d5810514461e1406d8173144a25de0a78dce91f304ec3fbc7ab23fd1e160e081c5025d052e6d58d5b002600142e885c3038e07042ea85cb038a25dc52a87850142052c3fb8c928f0b001400380170026071447c8d3d1bce29a418a908b0fda1d843c2803b042e086c1128dfd1c6a17d410982d305720a9a534c1c5038229540e18a3f02e229a40a68dce92ef356c0098017000e001454e8af9057207140e0812d05a60e541c782c712ee22f257cc005000e07140e08d5b002634f40968031002e) (ReplayFast.packedGroup 6 0x41e03985d507321d5c081c65f18f5039603983170582040c0e28a6b03862af40e38a1d03822c0c0ef85d1072a06dc1c785cb07320dfc8bd91ff023a481c0c491c5073a315c1428b5100621a3463781070e661bd441585ff0c3e08ac63d81c908d218d40728b9100e209c2142c073062e0b0408181df05090c5e0e08b0303860d941af835d06ae30b2160c1c300e62af40e08b03071e172c19b833f17f61cfc4154285838a29ac0e18abd038e28740e08b030ba206dc1bf917b240e47140c48c570c1e041c6378503020a04ea0c4d207023a141c19741078ce21a1441585750e49040e0e38a1d05120a345a882dd18f501ce0ef81c7038206dc0e1876f020e05341998a0f00e616b42da85af0a0613f42838509163a2c7c5868b23020604fc1ae8189050a05ac144828d15d20d6459042858ba2070417c82f515d22bf4345860e831317441ca81c1119a230c3a086a10de219c434284c4827f170c1c386b50e61040e0e081c306aa0d6c57f835706b901ce0e08107029a071c50783330ede0e540db81c3071e0a14574803105120be4160835d15822c843ab8469062e0d5457f83571646180c039921501ca040c3cc8afd22d60e7436f81890ce22d2a039c2f9051200c40e081c3071e0e64038807302fa1ce409f82710f5a07243f08188862f0be4144803106fe1fdc08e831685831dbc17c81c703820534507828900620ccc0db85d507321d441ad87f706fe05f408e80e508d2119a142c1c1020e05340e38a0f0ede077c0db81c3071e172c160828506f60bbc17e82f515fe2c8c57e82dd164211a41ab835d0d6e1a8435d8b1f0b261d04465877f0f821cfe34387328d6f07040e1814d06ae0d740e38a0f08d20ccc2e881b70f7a2dec3e08b250e2619c473f872511821cfc3bf43578b860e1c35b8730850b041c0a681c11262070c142835706aa0d6c5798aff06ba1a4634886758b860e1c33a469183fa170c1ca838f0b960e641c3862f0e661c8412687310d8a215a33ac73116aa1cba142c107029a071c0e08a0f0baa0e64142828d08cf197c5904285820e053416081c70382283c199876f03be17440db816b23fe0dfc46187ab023a0cbc586828515fa119c591860f0ce21a1c3e084c58e4a2c92233c107029a07041428afd0ede071c50781b705820ccc8ff87ab06fe04741978b0d06b22c840b5883d11860e3c2e584670e6619c43488b1d0ade1312142c1b7020e0534160833323fe1eac3b78103050a04fa262c1050959119e0838333029a077c0e081c30f822c9439286750c6a19c457e87450e710d662ea83990c4645fa197c03308ce04fc18bc17d01c90b060e087570eaa2c8416e8b22850b0704083814d038e283c498876f071e17542e5839900662c3414287570ea62c842628b24850b041c3b78103066606dc47c41078ede0e540e381c1036e070c1c785cb07322a145028359050a2b5c3998671062e1a1c3428aa5159e0cbc17a81070a0634a43fb8a9505ba2b4c14691ff0f561fc409f82c1005e00cc0e48b13158d1fde01882890fee04fa18bc5cb071e070c1428ad70e66070454283590ede17541cc8ad5103a45fc5698bd5062e070c0e38a05051a142417e87550ce2170c0db838702d622ac5824bd583860a1456b85cb071e2a665ea862e922f199438b481d8386172c1c7862f0e66199448b87170e43170c1c38aab0e610a160e081c3150a0d640e38a050ede175419a881d15aa1c842ff82850a120bf43a981c3072a06dc1c7816b11561b7c338867505962a92390c2fd0a122a643a981c3038e28140db85d5073245fc569828d02d60dfc08e92070e321c843894b558cd21c52390c1c3073217548bf8ad3118622ac0e38a0508d2142417e8753122a070454281df036e1c8439285b90ce619d40ce8c2501c204ec3d390e28e4314242e183870e422c1665286a10e612a660e181c10b8617541cc838715321cb41ae8b550bfe45fc5824b558382070c54285970ea6071c50281b715822b4c146846902d6081445587210dbd2b062ea83990cbd2a663a981c3038e28140db85d50d422b042ff86dd115605ac142c285051a2a646048ad29583077c0e185d507322d5240ec71903861dbc0ef85d507322b04389881d16ab45fc73a8b058caa2b4a40ec1df0386071c50281c1160a2b4c3198635103a2a645838d49006600c4563862515292c1e0e385d50b96071400e8b070c4a2d5402c4b07838e0e3c1cc81c500c2016c1228c50960b070c0e38a05038a0b7430f8a9500c200c46a44ac18e3217442e18395070e2b0439686f10cca1c52560c1c1038a1adc35a813083bf170c1c386f70e5e077a3edc7db10121332529c1c103862c140a78ac0891f07040e1848e947b07040e181c5147a053c5294a5981c205f409d47c1829a15d4592476f8382070c0e28a59029a291a310c75505fa14246a786dc85bb17541cc862122fd077e2e5838f0dee18bc0e081c306ba1dbc5838abd18fe15d4581859706ca071453581c7143a1d442e181b70baa0e6432f8c7b0c8a11a432181df18ce0b742278453013e1f041f04993a3ee06a23e0c4fd0a0e31cc1de8c5685bb172c1c786f70c5e1dbc58385d50732197c63d8643038e287414686450e6e070458181c3157a31fc19f859706ca07145358751036e0e1c67887c1050607c44c98b5103fa30b41778193241e))) (q (ReplayFast.packedGroup 6 0xf9c26d83d08f731f340e847ad851e0a0a3d5c5770afe10323d4c5150ddd1e6603780028f130aec61947858a4210323bfd13d19de1d723b7cded0bb243ec89e875d877610bc4f4475b802644123a7c21b146207dc3a4c26119091d162a6839f0eb6453239fc57701b11ce625e85c88e4b00841f583d08e470aa410d83c30fc91c7e27884b980560f4225bc4b90b8a12da36fc3290e2d1b6e89b81d0854f0c5416982a68d831f3c3f78a211e391af6295874c8d7744cc5f886b7859207ea35ad0c92166284a359c41304b91a4633e868f897a0b4c346c6d70da11a2e36b86ca8d0f1cd436a468384de29ba340c31d0a5e439a33ac42101b119062ac80308c430c742978cd88c3f2aa48a646118a9a0e7c2108b888c1f104420645d7802a2d922e4c3a710b116e603688a08b6f06e456445b5800a33ea1c4c5f307110cce2bf8332885708c421545af8bda1e122d6cacb06fd0b461af82d08aeb0e8c001456580261d7217ac2f50bad157e13e88328abb33843604537946a2ca2284c2791041141e009871e81cb17c407240e18be20382128c02519cd093e1288393049d140e07f8564898b17ac5ba448f80de1d3a233c5eb1099077e01481de833f0db40cf4429869a338a1cec02b14490dfe2fd8b6e86fb17cc65e437b86f22b920f9c5fb03e50d8e1d18c9a86bb14643074359862210a21abc50f0c810d562c285c8867b00a459d408d8b06023219dc5890f110cde29084bd09410cd61098215045e08b460e433389660cbe2e6842c862f0d3c2c0862e85fb0ea42fd85e6858b17b416281e885f30aec15c8f2285df157c2dd855c85bb12a43a642c184ea42bc32882859aae1f520efc5f905d608520eac29f0c2233520cfc70b033716743974189895a21743d44183829a2a920c0c5f90bcd05fe38a87130cd22d0a0b5c42f0e1904fe33584e5094104f62ea85cb0756108a08ec5670dfa14da083c31f0ff21ee2072c5e90dc2189a070c5e90dc218a2039cc430c9901462638c2e806307040e181751b9e07040e285c3070e038401887310d861b14098403181ca19c40708073038601440188157038e07040aa89ff15822a1c234828d0eae071451d890503be06dc1c785cb06ba2f8c1ad862f151619542b383350e4a39d446088c30bea17cc3bf816b1c32395c27e850705f20bbc19e40e581c2178403981c300a200c40ab81c7038205544ff8ac1150e11a41468757038a28ec0ef85d1072a0e3c2e5873301ca2a2c38a835d0ace0cd41ad8655020e39d428485f10de22a22070c073038601440188157038e07040aa89ff15822a1c234828d0eae241c0e28a3b03be17441ca838f0b9603843998a8b0ace0cd4072835d0e260d6c32a8e75020e13f42838509150629fc54486f10c321acc2f34107838207140e18a3b0ba206dc3e18205118a0bbc17e874114f62a243508b7a81cb172c1c787330ce9038603981c300a200c40ab81c7038205544ff8ac1150e11a41468757038a28ec0ef81b70ce203845458567066a1c94460877f0a0613f42848a8115062a24345813f14f20d7417a85b681c3172c1c7862f00e6070c028803102ae07040aa8ac1150e2f8c0e181c10b960e3c3178665038e27fc2348907038a28ec2e181b7070e1cc435085e70d021a0c5408a890ac61954310407380a200c40ab81c30382055448385c3071e172c1c3858b0b1a2a0c1ae87310e5e1b1c35e86c314f6179c38a87330d1e0a9453c403180a207040e1803114fa054c492908c806303842e5838f1532071c0e18051029e28045608abf08d20a340e080e106ba1d44039858f147a077c0db848f0e26159c31a86330caa2a5c55c8e750062294c17e8509040a1dfc39188a90dbd00c60e381c314022c1c6a4803300622adc3128a9081c3070c028814f0baa0e64070865f157d0386028814f0386038454d81c71402163c51e85c3071e172c1c387310e5e0394350866914a61424083856715861ccc3388ca5113e47dc65a40e180e601442c7814f147a170c0e1838f0b960e641c387310e5e1a8433480e514a61424083856715861ccc33880e1194a341444f809f1325041e0288a3d0a120bf40e381c3029e280423487570b1e06dc1c785cb0efe22a436d867102071ccc38a40e5838207141ab813f026103860e1890f071e172c2b3856315862aec340873280e7071c0e18051029e28044878a3d03820df41b2819b06c60d7c1ae8a9b155a2b041ab8abf14a611a409e80310d222a42028c0730baa0e6408181c500e629ac0728c7d0a120bf4083899503862af40e38a1d03822c0c1ca81b7071e172c1cc828d08d20144415862f0e66199408e80e1066e0cec0bf818317f62e4490a868f005e00c45a881d50e92455c12a411d932a071453581c7143a070458181c306ca066c1b1835f06ba04f45da8c2d0e4200bc0188ca916a103860708469051a08141bf8181240e04ea070c28d01c10146146850905fa0cfc02880e1833e06741bf811d240e2962028c33f0aea11a4146850905fa08142dc819b14da03840be805081cb041c03981c514d6070c55e81c7143a070458181df0ba20e540db838f0b960b0407282f905de0bd45a88c2d17f60b741ab8c7b06ba11a42cb81890e661bc4307882b0d42315c2ba8507159106260e28a6b03862af40e08b03036e19c4345868718de20ac2b785031759) (q (ReplayFast.packedGroup 6 0xaa415588bf0cfe19f4242911705a60c5438c86d7097a14843044b239f8a2c8c7964b5187462d44032908c957303747818edf01ba0e8c25482bd01fa3bbc55c874d02b242e262bcc57163e31ba5fdcff719fa3ee415e8bfa98df03f47dc8c6780ce2e92630c7d90fda280a62bcb1f18a3037477a4c2d80d62ae260ec0dd1e023fd42f6903d1f1e0e8c25482bd01fa3f3c5fdc06715712f560328ba4976b0a6c8bf4b9185723ba258fcb1f17222b5a5d6c06721152e4606e83a32116019c5648ede96a33c6c5918f86963f1a2c565c0fd1eed2afe07e8fce955b057c3db87ec95371fb41554a998a9a453252fcac91fc5098e65987c881bb03fc06e8263206e297c6208315074642e47c64a5f84c6037481b8af71fe522a632a821f1a821832433c3a30d771aec612480d8576219a3fec5532299037607f85ed01ba098c7f941678ffa22a206ec0ff14be17b413183af01ba027c591880d0822403c32a821d02ce3e343e4c2b903a1059e3e387c920ca1ffc54c8d6681bb297c2f68acb04c610f41d18f8d0572059c7e6806b163e2e9c443826101b9059e1d783a3155a10342058167157e152c078845494bf03fc13185e907462b247d64a138f9a1fb4509476f8572219a304c7150da2411a131c26304da001c07e8c410ede280404e841104b609cc18a8a6b0bda17ac1d18a9b14be18225a5cf531646404a52fc3a32171182612d82730bda17ac1d1903d0162182421e8a5f1ea52a6e7c78f91184a472432a80b10fde21d431d842f0556453429091008edf001c210840d0afa0272304cb4b2172404a131c2630ede0e8c2ee860916a233f47fb8a9b1bda0af485c82dd1ff62cee40183150a420a1e143867e8d170e8c564460984c603f41d18b3b1fa1098e2f48b511fea098c1d185d919de44f421e875d0162131c13982751ff2077c7f1426387461764677913d23921f8c32a83af0bba176c4068411192a098c130842f0eba09748a684bd098e0ec40cf8ff90d1618225a8c3a315921dba59cc2c905552c8e0058a9695430e8c686486f90de0b6c7fc476f8ede3e441d18b388edf3e141d783a31646472461287e322662d447c3821d15421dbc68783b1155a20325a8c3a321e2310c5918dab14be2b2c5a8876f04e6131c0ef8f9296ff11dc32d4b7b843a1f343ec8b75839e1d246b34b6f84e62f4a5b2c5e91fed2d8e71a85e91c752d563f687cd14412d4621e91789697001c6128be911471fbc10b88a305552d0e10a830104212cee5798fb896732bcc7c24b2f8e6a1942592cf91164717a47c74b2181ce016258fc3a319bd2c762908cd89627039c04a4b0d842e202a583c52121cd2c161d18b0380d6423257fc2af03a12bf640a88370eb92b3e09c810c958f03f47be4aa1843a2b3254bc80114bf176c13f822704a2297c0e54a958f9e1fbc5094a7384fe077a406ca97081610bc5678ac70bd229cc54a80ff1d5a203481a4a73881610bc7f98101154229ca574c211042a0c0412a4ac7959e0e8c5638ae895ef0e8c5794ac795e640dc080839f1fa23e44563904495e70aec5694ae987463fdc7f98101073e3ee47c28ffb063a42e256bc3a30bb12b3e54b840b085e2b5c2f48a9514e62dfc1d18ae907ae37b48e490b3159e3e3a574c3a31bda472485990c914423a52539c3a31d4629cc7fa4ae584fe096a54ac0e7152920361eb8225101a327256bc40d0a422b5c1d18ded239242cc8648ae514423e42572d1c921920aec5094ae385d61b4256bccfd0e992a5e5658f4a943b287431f482b8f9e20aa0b3c007081a102c54a847301f20e441c68167152d2b561758212854f0974153821295a737b435a91c8959f43245104acb87463cd478d8ac9a39237b486490b314412b1e15c831d216d2b0e500825c952b001c55f8099012e0d3454a4ac1857a043255fc007081a059c04b4abd863a431a55dc7ef11712ae60018ccb106e445a550c0e7000e103455080c68f73422c3dc4ab78f9e352a539c3d714e52ab62088262954b193c1428d66954315f404b4a9b8a5e1d3254cc7490c7d2a568c4809315292a5e8c48089152b15f42064a918a1612ca545c0950132161c8c44a8984d20972543c59b194d2a1625e837e914300b41be823b1672084c1ab88a09507139c1e84a818cea0364220840a94ff177c6994a7da29a102c2cc85790ab129ee2238674915b0254456809c94f3002c00383eb00bd29ae0e181c701292966401867e94a71fac8e44a3d8f0e1f3251ac5c708a90d261a48b62944b1c6c3824a1d8ffe1f22349c6931939219e15488670fce098483290f504b5281640a83b893d30d9c03a4675883e19d20c1c44709be0ce20abc5dd0bb627a20aaca0502ae29e40aa8afc82af055c0c14a0595422fec0a78af694030d148c4448d8e1212324f4c4d319221272246c34709191d668a68cd70eb1265601482df165e084a4c9c07505c2243a498c5bb0b7a12ea492c01f0425243e11b8212919b007c57148cb893a232c25048a1877a228446648f9852603e2466c3bd162e18c2465c5770975026e1a1809a91870744460ccdd0f9522ae1bb872e91430a54318489f857620f242cc113002121363e687ed107b0744419c21718c20aa2415c7ef1441208618786f4903b01bc84647f781fe12723f8cc250f9e086c518874917d11f8618e8df08f8314fc20647bd8056) (ReplayFast.packedGroup 6 0x7d2719c3e7056d38ae66e854115012e0e1d5801095d30ea45c14047808e2ba2711c21d199929ae00b8a6a9c370fac3164e1988f6302254bc025152d385e2f488a096ef17ac5bb48a18bea22826adc02d1ab52c461d58b10924b17d411d8924900300942fa88008e93086c3f387e520ca43240fa8749146138562f585e69be70ea4555411188920442665c027199537566ea8df29c1b003c00580071c19384e1f680409c1b2ddc11985f5067a0e3c0f6885705952cd68998b349be741d48328c9d18ee07da0acc15909112e0686482d31be6073a400c80104fe072c128825b064e08e44444a03898e0b6c5018afc93cb2e04407823113ca099c70647f984920c4a357c69d0d2a0abc36b82a923e61aba18fc7f9063d31261198c489c23142c3684e0f8b4622aa706c55f00e9382e3168e07853e197a701c0fd1ef13806263848497b3131c5ec4df98cc602aa5bbc5f516ed37d633186e10d29354e85988b51aa60aaa6f9c2170419354e6a987048303198c0c04def86ce0caa6f5c5bf0ab1020e21a80829bd314bc8254de5898e331236fc6df17a52dd683290c916e9378e39b8700970f14b45c34bf997f22b6a369c5a30da52f5e2968837104e2f5c5c34de185b61dba6efc26119c7338c12e4c77842e31da6edc27321b9375e10e8c369a2b17cc82a46b78d6e434a61bcd1521a60c5412e825f04c209cc0e79137186d34563f387e520ca432468a8c3686f30de43984d7385b62fdc6b98c249bab194c3274dd3801e460a6e5c2db215d371e83e90ae99c314ac56d8ce10911370e62c888317b136ee2ec8cef109e14b40378dba9b7f0ae46cf4d8b8cc6362a419c8330f9132962fb8ca49b7712f40b591909b73160c2594641870e172c1c7832b0c8134be2fb800b01fa34ba6dbc2bd0c41287650e81ce9b6744cc3e78b749b63348c12c4daf96d6074a6c5c6e11b161a5c2c084b29643002c0038b20918323043e44da781fe3eba3fdc7fb063d28462178a109b470f9c37586269087210c0fd4d9f8fde1f3c005883c996732cc3654d9b8dc20394316829f162d366607e8f809b2f37b436ec89915b5059e0b386dc9a7f13c469f4d9599b630f42de845297db203c5f64d9380da01a47664d8f8cc6362e370869a9b0f09cc0fa4d7d801e2aaa6bbc26d03dd35ce89986b69adf1b843654d6d824a084a18bc69b062e1a5a6b5c69b0d2e1c9c2594d6987c6197a6b2c32504b1331e0078ab297db2e045f6823113ca084c0f6828f06de331c03a4bb7857a2eda5bbcbdd046607b45bb81ea9ac7331c01f4ca58da21b2c65291909ac31c543878d5d86da1cc25cdc585085929ae5cd826d14d5356e400827f0a6d352616d8c608c3b1a7434a830b0c3934be69781df1a9212942d48c989aab1eac24c4d538e320abc34e4d518bee457228fc1a70c2e147a6a7c7e50fd622fa6a6c2610a0135262528d2f0192077a6a3c5dd0bb613c43684d4186ee2bc269fcc310da9243e16f890e9a5f0bac2788d2f0e3d34ee18a82ac9a5f084c58d81309a5b09b46718c409a53176c45085ee9a4f0d140c74d2187a20d743684d1d857a33ca1e1c2170785346e11287c886930d2466382c69a33113422280d89a17002c2ed919119b617742238d0a955b2ab41564d178aa610324c9c27913252dd610e8b749a2b1d240e746df97ce154c36f4d1180ce3b4a682c26104e6350a4c9c27d132533ee32a8f5c99e3176c0058cca931b1c644c64ce799ba152429f8a8095a32b448bc48a191421c92671c25b062a3442670ccef113533768a68a7b0819335626c83e907a1187e59f861e9997112459f8bc0997b453464d840a996b02848464cb38da232961b98af09937101c3b98aa906fd31fe1f384d907a131f6132807c8c3f322c22487730c3e0dfa63dc4a9222d31ce32e875f05420a7c02e481d860a1bd220bc6551549037607f841701fa315c06e83a3103a40aa637c0ff16952f5607f8ff295ef12a47c5468f8a5a1d32345c52d00de10ce21a870c882f10cc5ea8417074617742ed8acb0bb237b4677880315ee12a415e82dd0d16344c2e4867d19e614ac347904695ef1f4c2f684308fa703f47dc468b857a12a42ee8ded05ba2cec85c443381ba105c21983a31fe23e2c2f6902f095217b481782bd0bb242e43d2831521c6310477e44ad8952172220bcaf7082d10ce07e8fca886303f47e844178d16314407e80dd1f163ddc037852d0746176438690bd0e9a33bc2188433082e213c25f84ad10ba36b46d487d298af03fc7e64c5181fe3e3260ec2bb152920ee34f883a97f740bc2f4902c821706ec0de810a968f2d1c5454bd580de2e92200c8270801104e2098c40976717b47dc40dd81fe0372501d1330fde280a346c2bd0555037634680dd1dfe2e9403380fd1f992d460358ef0969740dc2f68ff2965f10bc5d94b23a06e17a481a4a1380ce422c5094b1f80ca3ca2570c27315732cbc36a488f90ce223a3f0c265232d1a3634685e90bd62c7c1d187e11f0a03f45fd488f82fa2a8a433c18f105b0d1457047e18d1a2c7c2f58c508ee314bc3f0468d963e307462b85ed157217b41d185dd0bb620b407e8771174a019c7e884a9057a37b42e48867100612f426382d30cfa1a347e9477187461dc47bb482d8bda17742ed80fd16a22f545a584a9057a2c8c87186210f4a1e7c3f6888f105a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120e2e181c10386172c0b981710652155209ec13d0052120c1c783991561120e07e80ff038e070440982611b9e36046d58e2f00d60ae41d38ba6885317542e58422884f0b6c43443fd875635121e4c5c30baa0f2422a40b38b8617542f9845480c7071c0e08aef00c628540598a0680c7071c0e08062853300ac5be4259831e08541ba80748377145c09841b7980a01820c7c213052208520b4c5110a2e12720b1c29d01f505862f58b0082530dc409940bf804604ca044c01d0259021e0438fd71bd24122043c08720a214c47ec40878a5a14ac7ed40499252004201ec03d037a06ec0df8087011227cc0c7804901ce02fa024c18f02c206ec0de81bf007a02244f988f1010e04a4522801d0aca004400a8049147e06dc0b4847908e629042058a43079a058a0dbc1bb037a06fc4f9816d06421cf40db8c0504b506de0dd81bd147e2914521914d079a0ec42138d5f1c8e1064520418f8242021a0b4c0f70ed60a4c12c4161837606f40df803d011227cc478808702c204840b4416181ce03bc0b04169810e06ec0de81bf007a02244f98371017e30c40da847f149a16a45248643148502fe0dd81bd037e27cc47880bf171e173a0b1c3b11abe10647234089810e0dc414c8163011205a4241818f017e0d1412f416982c60a64043803d036e022469381688113021c0b1829906e200f40de80e701de02240da81610b3e16a41d588fb120223fc1fe8e2482c70a64043803d036e058c21489ff02d30dc412f8293017e1d9c00e805f060205a2214c087053206dc1b8816304be02fc149801301ee171c253838b02d10a660438299085215f400988668afb00f40de81bf010e234400e81210021120e0da85bb0f7510a60b1825c8533021c1b8803d036e0a6400984288533021c1b8803d036e0a64214c01d00b20c047e14299837a06fc1a68015094e09c42148589053627e44fe863313f505861b881b5003a04842df8ba90021021e0de803d037606e451d8483068a021c2c4833b06524622043c1bd007a06ec0dc8a3b09060d1452e808702c22e6452b4161807a120c0dc81bd037628ec1a281bf13ea06dc2be8a4f053239b40b089e9002a0c1452885af1c7115f601e81b9037a18e452e4087837a06ec0dc8a3b037e27d4044808714ae18e45274483807a20c40df81b9037a27d40dd8a3b036e09740b4834d1cda0c1417f8301002a47842418a511c71120e2c4873285cb0bfc5c9416984be0974149834d00e900f608b8303037606e401e801d022605a43d082e5120e004223fc47f1cc90b962c188590322065c1a28aea82d3292c046858316ba129a01ec11f037e06e401e8007002601145258a0b141a219c17288d5093632fc0b48aea85cb06fc0dc8a0b1496001c241857d1cc20b92241c82d094d0b960df81b90afa283c2418e2c807b06fc0dc82e5141624b401e485981de021c0b0825c85cb0b9446a83ad10b127fe043825c91ab38b46d484a91c710b9617285df10b3044c88242e5837606fc0dc82e513fe241c01ec03d10b10b96416811305ca23546bf81970b121a7400e917091ab044c0dd81bf037229dc18181b7201239ac03a836f02c2415446a4e6b84d203bc04c48d585ca044c18188d50bca198c12f8b3706de0bb246ac1bf03721a742c4833b003a462400885011cda23526bfc1bb037e06e453bc9ff120e3eba172c1b702260c0c0dd81b9058e0b9411e807513d20dbc82a8e6b120e29dc8418d7f04ea37ea82ac26d04b139ae0c78cbf02f108f6133823d03d50b961728e6aa013007408981bb037e06e48048011120e022446a50099706109a3d0c1bf03722354008478b8f161e827e1c34d00ea0a5c14c80589f7b17ec5f64a5b8a9a1c5a528c1bd0372296c5284faf807a0042525c1bd037606fc0dc8a3b008a27fa08dc11b0021291e0de81bb148e292c37c8a4c93d30bfc4f44f5d874e422a6dbc4a91b6d39de62a87371ced3c8e175802904253ba62f985e69927324c88b4ecd9d9a3ba4296852f20653ba681d853120553b367ea8fcd0a563f2a740ce811f863efc2958fbc9d034024298852f1ffd342668484549cff00a40964e5d8f56397273ec471193d39ee2bc84070ab539de38388b5110139c673882ee9ceb403c80984a91f0d39ce184812c9ce315642bc840a9cdf0a0c147825c9cdb0a6404382709cd7142403a4e67804a08320cac5890329399615080f69cc709b40f34e618cce127a1c8c5190ddd02f604b8473017a0e4272fc5e1081a127c250857f1cbb142c3ac4a2b87ae28aa72dc57709162a42110c22103a11bb6376851d026604bc1b882ec9cb314ac3804e5782e2167c0bb4e55897a1b52715c28f1c552bfe10d8afe8dbf1b7c3fe4e538bee20e2727ccd70b0e10b26cdc5f11b35264e2fc89928ee30e9c3b845d7847a175a4f2c01f13c939361d28c249c970e942ec4d0b9a162c3a722c3a321151e661d287989c870e9c8d54e41874628aa2dbc7510b6d16d600385b4871300ac1c441a58756069271ec3ab22b92fb600f8bec9b4717cc6d14c5781fa315a5d9cbb31fa11846336861088570e4c215490f803a243a6fac5e91be938de1d681a499ab17dc66a4c7f8be631fa283c01b0a0d1ef62f987bc8e4b17cc392471f8bee1c7a715c1790f2b0dd414147499c56152c66e41f584361d24156831504be097413982610f2a) (q (ReplayFast.packedGroup 6 0x71450d8e7e896b012407f84b48afb0ae4460413d9ae235e409e88c0876b15f41da44b58382070c0b94483897a0e8c416424ba242092a1fbc43d19a50f2602480ff072a07041c381c5000a2824573812c84970aa415683150062153412582b91b820c746ce424b872a0e3c1cc83871bee0c746e2413d9ae20ae46bc40db8afa334a024ce2f0092184c1d783a30ba20e540e081c3071e172c1cc8387027a120c0058029003a036c25a82cb07920c54018817101420fdc1258da51a6a368415d855784361ee2125c399072a092c25482bd11e22d046e48d39043637121fbc5d10baa17ac6d583ef0f4212a415e8bfc8793120c0118029027a012430985d1072a071c0e0838f0b9612d41658dab09520af41fb88f114320aac57d8dc91aea1f9c05480a70ecd036e241801d004600a400580db0c260ebc1d181c103860f2465a817287ef0af448043c9801a17442ea8399070e155c2f883c905060fdc3d0806380c63602241c13d01b6012430985d1072a0e3c2ea85cb0732120c00780fd01ba12d416585570be245fc6d584a9057a23c460886551bb9155e8ae86408907184c06d81c1038a04b42ab8641025e1b1c16984bd17c201241d185cb090602845c445578382071439044839c86422c29087ed1a7600c2057c395038e0e640e2801d015d04f60248e3a81b7184c1d788fb01b60ebc2e181c703821754409845481b701242e88613075e07140e085c309e604c449480fd05a623ec01481c7019a036c6ec8d8d1cd236d44588aa10fd9036e30983af11f604f40e281c10ba2170c2798131125203f432080dd05a601242418e0d229a148406d88370fde27cc15444838c260ebc0e281c10ba2170c27981311252172c02480fd05a6155c0188315055a1fb4677890701b504f630983af11f600a40e281c10ba2170c279813105a6282409e8031062a0ab43f39075075e17440e385d5038a0fbc02d87a1114d04f630983af038a07042e885c309e604c449480fd01ba0b4c47d80490b9614842ab840b09060c5412f825d03fa162409e8de689070ab43f68cef1c5e036e2449117098e39e42548dbc8093184c1d785d10b8607040e2804901fa16bc02480db003a003441286131556054206dc049104a198c07e8613075e07040e2812d025e1b2406d80ab0905036e07e85d1072a071c2ea8399038a177c2f685e907de036a390c12d025e12f416988fe8093190430983af0ba2170c0e081c510b201242d7c9290eed012630983af0ba2170c1ca85d507320e1c2d783ef009200a4011801d0f42094c8bf84550506018c6bd8d311b22087c5af8b330c8e2d5a0a8c3af0f420e8c39040498baa174430983af0b5e0fbc3208859072a071c0e08399038a04b417580490bbe17b406dc24d00c21e8400881c7038a018406d8071003101260e081c50c822164096812f0d9238f40e081c50c822164096812f0d920bac2ea85d10c260ebc2d783ef0b86070c2e58557230600240a887a1009224444bb899e8b5f190442c81c1038a234409682eb0c82216446885f10bd2199430983af0ba217541cc80ab230600240a883f10cbe03920a8c5c30b96155c0188315038a070409784bd025a0b4c3098e2f02a216bc87348d18be217a4320800d2305216630983af01ba216446888fb0be2374a47dc5d10b860e540e08387038a13cc176813091a3003c2fa918290b3174430980dd0016001c33283af0b860e540e381c10baa07141f7805b0f42216427986f3026235ac16982af05521f9c83a88a79c5e2fac71f4859875e002c0e38007038a17542e883ef00b61e842e584b301ba0e540e183991ba617e41298dab1c6a34f46fe821f152629840828b588e4338d469e8dfd043e2782309ce2f074e23ec453800f01fa190470f86130bee1c7c27883d510b2085c39089e11c691c86370872122dd21662fb800b000e17440e381c500b235f461e46139c3e38bc45380fd11f60e9c1ca81c1070e071446882ed026212f4309484f85ee0aaa309c3a711a221641ca86410cca001c2e885cb096638fc6e78dfd109e0abc4f9869b03da1bcc3098cc6909f0b6c61987e70fda4194677884f1c4e42bc59f8d8090b30e541c382ed0ba20e3c2e585ed096638fc6d58dfd058e27cc16d885891a3003c46885ed13e62b4c6f348d18bf62342453c8a71c3d24a62e885c3072a07041c381c509e60bb4014812e914f23ec71781c1038a00ac453812d025e12f416985fb0752004447f8641125a24a24f9cdab0572379a496c2d30ce20c5415690e710ae460c3f290c9125a004c6d58de71a7a346c5b1492d8a4217542e5842d081a241e6e7852d1c4d23fe0e081c302e205cc18a8b0691f736ac47d88ff120d24a601885210142390a483c0fd1c5e07040e181c512023944015812d025e0b4c25e82a90fda33bc244852102e5240607e81c1038612a40b88173062a2c7247dcdcf1c5e23ec47fc2bd1c7523ee1c783950596172c2e884b511e212a471d48f18382070c5518afb029e053466c48d58bf60ea48c148d1a30619062e1864090b3070c0e28bf314c6041454f4151838e071402c805b042e0f540a8482d800628123ddc3a5083242ea3d0ce1f1c6a0f5c69e457d887a15f472447678382071483a9065077607ec25e8cd08e7b007402d45af9c0a38242968dc88b130e541c78007221d15f621a84391b09) (ReplayFast.packedGroup 6 0x2a0e03383a300912a060cc8ad894f7001c0028a778bee13942508a63893a464466d859b0aee324406c4a618052083233bc3410ced29763e18a57907e132a52ac59b08da0362528c267180201d2378c5190de1293e2f9862d1ad218a2526c29107260e141da4a4b8dc2198c6c785810d2d29261d48ee8948b14547084a438be235ba520c2bd1a9e30ca3b6c3a50ed928fe335849f093a14e426a80d882e705e40b98345173128f606188f88ed70bfc12f876b04b928ee2fd8d2a9437177c50d4a1f853a03ca50dc25d04b607bc5cb829111e1286616d8b788d270f5c349888a942b28f401c4a0f8a0234145e941638a6a058c06943ef9cfa18c202fc05f00b211f41f74a0d8bba176c27486d0824f049c0bc408d991215442808329011a05da4fec25d04b60c9419089fc941700ac1e74a09886a34947254a0789b60fa425c4a058aa62e7a4ffcffd057641324fcc5dd0a9e27e4250424b8bba13a4125861493eb139c4fa49fd84f201d24fdca530cf9055e0ab84a093f317742a786c9093d27d62ee84a10056055a4f9c29318bd1d062c9874093d300744dac0fd1705267e1a08dee8ba3007c2e84993800a02724bfc5cd0a1e07cc22a40f7852603da395c2750e6e256c4c583770e5525de2cd8452920f0cac1b4825a890f241c243472d86ee1cb2298c06f0a621c32496c2db04c50e661b3839892530eb41d5859d0aa92446006800f0b52168409746618686188e1938074853f0a7c311866086730fc42268338920f0d3c5b3411b8b3e06d2089c113023524065e487ae91ff15fc23a80d881370d1404d48fb8a3a0c4437847418d521d02071c46901c523de26f80ff0ef6167c09748f186820da403a48d18a5642f2460c2650832195450e4679a16643ec45a82ab222e19e438248a784ce0e740f348898ffa154c194817e90b3142403a832508a1058e239816290ab019c58f482d836206ac064882584be2bd4195480f8d12335c273802b0892111c24d87ab0ce911be28c846f01b116962d284f28f730f8c06c4129825206d23d0c2bd1f091e5e67e8ff28eef0ae415d8fb0851b0fac38f40e3851a038a3b5c36f007d1d9e2cd83388eb317ec1bf8cdb0b3603620e0c12f026e145c0e04749804606ac09747458046071239fc02b150514f606e85e6846f17cc01587650a06139c1c387bd0b361cf466d853d01b1013e17584f10bee0ea41bf81f3005a08546958011009e08dc61e8625015e350436742378b7a146405788ab0d9d01ce32a807321e108d611a823700e91cf624e8a8709411cce1f5802100b91c86295870c806300c46b146c980623972363c0310eb11a260188e5e8cef00c44f446758062342212cc03104b119060188e328c3700c43a4461380622dda2ebc031193517560188cbc8ba300c44c945cb806234622e1c03119cd16be0188d0a8b5b00c466e458980621d122adc0310ce914de0188a7a896b00c4540433580620cd2249c0310bad120e0188cba88a300c460f442980622952201c03115510f260188c18876b00c44bf439d80622e721ccc03111110e5601885ac871f00c45e04389806214da01fc031007d0e1e0188388859f00c416742cd80620b3215bc031056d0ace01882b281b300c406c4075806201d20abc0310bb646442cd8cdb093a055c39f424b8bb600a417582130da2186c18786890a2a1bd20d7c1af18e1071e07b876b0ced07160d58c6b038704bc0e0c303028d05862fb86ca82a319b424c414b82fa2a9a09ec01502c104161d3908c81b714ac20140b3820a23da057c6690da102b615d88c2814701a442a40a18436074204bc3a320fa07da024d1150f661da2018c03100920e7470f406385b622c2018c5d50ba201241ce806307de025c056803100520542018c5d50ba201241ce806307de025c05687a10062028407f80a2815b071c0e2873c814707040e28483025d025e0e381c10792204c0e081c5009203fc002812d05a600c450484bd073a018c05083a3012e153c05187a11059028e1d180a2812f07040e2804901fe001409682d30062282425e806301420e7404b8c3b002a085c06d813c812f0e8c3d0907f076a287c6c44063809203fc0188063079207040e28005025a28242748493012e0eb416985f50142170c0e081c3071e172c72287ed055a0c540b8855b15661ccc3cb409785a602841d1854f012e005c12540978a9e0b4c05083a3012e028e00a824a812f0eb400c85f51c29018e02480ff075a004401881c1038a008c0318131097a02841cc4063805201242e880ff075a0e541c3812b05da19ac55588ca8063012407f83ad038e070c1c78387006212d4195866d167a127c25e84e90146018c0a583c9015e02cc8a68429012e02b41ccccd3087a3602057c5d10b9602ba0a5c04901fe19b424f83ad0ba2172c2fa80af956612ea031c04901fe0e3c1ce85d1038e07042ea8399038a0fbc0318089015e0184407814b03fa26d2031c38f00620e1c25a804901fe0cac59e84e901460e742e185d500c611548a6406380920e3c0188387096a03fc1958b3d09d2018c051c04901fe0e540e381c1070e071401188131775018e024839d0f42175407f8387071e00c425a832b167a12f418a83a30b86070c1cc84510772204440a90b30b120f240318257115a028c00140638f4217542e883ef00c5162602480ff0382))) (q (ReplayFast.packedGroup 6 0x296c2f485eb0a3e0454169849517aa3fdc1d38d1c8a0b0e9c6df8c24892b147c0a482b901fe049207cca010b8e03e208ac14914b617a42f5851f0bba176c007800b0426063c10a82170a0a08e430b86730f920ae409c80430f9607cc85986a50d1a0c546ad827d022a09745de8075092a0d340aa46a593ea2c8a339c5dd001e296c00585db0426141430b81490a3e120415c81248c2f296c2f485eb01ba3fbc5ea81f319fa1ce20a9c7a519de12a463d810f02a63d722d3c7211f29147e06e8f890a3e3e4c2d3804f1f0d169e5658c510a3e3e4c06e8f8909e20e9c00580dd1f12176c8c8842f0a3e3e4c2ee90f11b7641946218f8b19e23c6c857827505a62ae228fcc51074e147c7c382db01ba3e242ed800b21e241948578f1b19e23e2c6dd8aca8a3f2b2c62883a701ba3e246ad8b031e3512161d38abe876f2a5472641a7a1b22702092ca5b0272045459183a715a5048e16d8722822b1ef42f484b70bd6010c2ee85db001e001c54a88371122048c08a81130972466c39286190a0a185c0a38d4714760e2c0929039201e0b6c46141258952069c33f90d11821048e54a8891106e1ef42f485eb008604943e590b3055622c418a831d05a6069c81d81230b863934815412384be097414782610bd212dc2f585dd001e09c4433834f0246141451d83b7201e086c5a941a78f9642cc3e687a50952324c08741238bba176c00583d1079e1c7c0918be702aa1c442908165207504962ed800b03a2074c3f0821704c229e412e825b024a0f441e784bd147a121455a8efe824b29e42f484b70c32185c0928eff0952069c33f412584b609741b485db0016121451e89f301d246446738125062601d45378345068e3b3417786a5183619cc6074485800e2d1a09cc5e90bd603742ee902501fe03f415d90211f92010c25b8f89095236dc8148a95106e224463d84850cfa19fc290852d097a1b5c38c901f0e1e1c548a6840d0b4e0c5443290c11df61fb43f2855b0f4a432456081d30272098428f48c38576001c43488c304c2099410d8e87151628f412d4bd79e6a33c47f84bc18a023ad23ccc79917ad2afe2ed800b1b75296e55f8bc1062a097c06e90230bba0e9467b902d0202339c7e785af17ce0c7452d9040957f2afc6848b031ea1342606e902319e240b455f80dd2046176c00580ff1b7640d2682c06d21152f0607f90351f1e341415587ef01fa3f3c06e90230bb6002c5e08f5119e22f5c8164bc181fa3f3c03580ff206a3e3c6828bc10555341615e82b9207a17b47fa468d8d1a3142673c5db00160f3c2ed800b23224534201840a99bb3e2c81782b90bda3fc266cc21f1a1d189e705862699ab241c12e4cbf8a7203620cdc6e114861b441b9819a997b1a5c34e8515195932ee1d884f907b532d612f868308510ce647f874b004e0ce25e6c2eb17991d662bb8c910eb1326e37085e90be20384316847b07e1058e0118162867316fc19c480f81fe203a644c5e91b152da61d18b6892ff14644bf4a5184d62942520c4a91481229e1c988a68e8b03f43a241af8b7e06ba638c5e91b3523de1d18dec82cb12a40b2423781fe08da027cd2f009d1d66016875886cb00ac47b41a986ca06a2173cd2f05cd0236003808c9487198c5214a4b8bd2292a3a4c0151f791d0607e874886c30d843a0453d801e14f262fc59b1cf508f600a823c97db00545f64c3b8bd2368a60fc5e91b1d0e1e07f838687330c041cc4afb868e2bea53dc66b14f529562bc8a5493f304044fc49f581fe27d247fc51311fd12362bd848c95bb17d456e43798b560de260cc02119a92ff636885a30d992fce07e812e9773008400a8b8281b70e9c20c806901b5201e1498bb88d37010c4034597858e1a6a0d4c59703512f26286847d01b1210626c80d8900f093c189431f900e21020c9c31f03252f067ae87ec97770b3459e4ba98b3e0dac0b681b4973f168c6ae4b9d8a9245325cccc010e6106f60de859107c12e5e2bc859901b12e4658f8eaf043a3a9a584c59b0a7e110406c4b018bee13941e548658576099443290c095e32c2456b4ad58056336a173c71f09e217cc01582eb03be2b5409b862506ea2bc2170c2e705c201d2574c01315d103de4b488e708f203da51fcb01057a0aec76e45af8bee0eac33584e50bce16bc6598a3f0a72355251fc4e5088e11042fb80d908de14541e8800b147d2df623b8c0896ef0e9420c8c9496cf19541ea875f128a27823b1d1c90caa1d8a5b1c66b094105960b2919696bf0e2c13789fc96b300b42fd821085370a6c0704af1894a13c42fb80af15e21b3a5abc43d1a1e09d43ea8d570c9d28ae1d18a2a90ef0974389858510ed2cfe29580c0966704c409980fd03692cbe0078e56963f3a8c7fa821f1fc51ea61d18fee8d0b1a143d44b1d8a3a0c443794b07989607a2580cb911ded2bee3848c2a8f370adc2a4879a956f01a485e48bf857e22fc10e8ab711212bbe1d391c895d709d40584ab189e217dc3358ab10c29218e43180b082af17740ab4a5394a622fa024c067009105ee087817b02ed2b9e2ed85e10d352b66221840a956300ac6488c3d19b61d9407f82370a0604440c185390ce92aa62bb80d8832f24046808345032d2a9e29082dc954700ac2fd8d6d03e528f62398a3c953f314c5978c6a952710e4058440580da1012543c59f1931) (q (ReplayFast.packedGroup 6 0x15fc2594abfa29a2ae62a18cbe956b2e5c8a64a9382fa3e3253fcc0d176a0e34545440981b210b42cc840894df086c58f460d843e1832533c3e701b11d56116822f00e90c161ab83050de20f42285c7570ea61d5468f41bb8a1606ea249c30119520a441b784930499212e263884a94bf013428d83f894bb1f0429f832310ed296e1d383a52055275680b852b201d021e04390211f120b7481243918f56144c06c403f84f60a0401f839092fb01bc0368ec892f71cdc0394759805a1d62461caf500e9224625e80ae911f275412f488d874a341243ec0dd0bbe005459b486b897a31aa2e9c5d3178a4642433c0271889218e2638afc9067037453f47e3857220bc5d347e180262e0a3d2c1ff0796009c2f980210f06094a3d0c479172d1ce601180d28dfb0c1c47846ef81162efa36dc34f19fd1ade184803e828f0c240a343b18b220ec427c8a5c8d2317b453346738db22f6c3564485890a2f547f78ff50ce617c45018ff88d1b10f4720467d88960362339cff50bea3f8a310c2db0d6d147e25784d5093112165ea87d3090a3fdc7fa85f3198e3fec297851f085e112479a8d7d1ff20c7473b827304ea0e247f1451f8be6002c1c744858f422234338814909023fd43108ffb0f7a3e1402184b70b86223c77a44178952105a10ac3a70bba176c15e84a91a3a1a4455a42118426085410b82730421105e1d38c2c854f352c43e8ab4852b0c346644211816221ac4f041dd874a01b484641a7852a19720a6c83f0991052e16d81a68273087433e412581fa3f4a08ac2b91a061f2206ec7a501ba052c09c8739022a121407f8b4b201e2c8c13a8416822b03740a581390e72147c08a800100d63094092810110562d2a092c82b1765045628f81150f4a176c00581dd03920ae40a68d9f110e049413982110d1a0852092c5ff0bb6002c32a9179085e0f3c3af812483bb03740a58c6e829b176c005908b174e1f343f682610f92085c1534125869225ea06ec14b01ba201c0a58c5703ba052c09c8739024a09d407f900e824b04e439c806b02921214092814b18a22f5415e85eb14b645e405888870fde2b441558315029a097462081e310ce2432242c14b02721ce4217843919ce1f8a0eec0ff03b90e46478825c83bb052c628812502963fcc2f58a5b0caa04e439c80dd2042182433885db001607741e78ce7094a1d7c8159039072210e436c8ce8876f0e9454941dd8caa0af42ff85db085e02c48bc83a5110e40ac3f784411162196c169897b03ba084a092c0fd039219c40a5813901ba314415f8043076e0e9407f90212056339c22381250bfe1214807804f20721b644be897f0ddd121615f8139090a1ce2092c0ff0296314415f812518ad121613a821d0db6359a1dbc14b02721ce45818c568297121408a83b70a3e052c28f8485022a0edc1d381390e72176c00586552392309483890c90fde355c339864f085e10e46738cdd10661f847f8467da10e1f22339c485076e18261398388892b01ac08244858a3e0e9c2428495202617b452f4495876e0e9c09c87390bb6002c13a8c250f9e44cc3f78dcb144212546dd860914b602c42178ce7094a40c2304c5eb16c912161d38d1d0bba176c16984a9057a0e9c16e8c251bda172429087ef100612f4155867f0cfa0c5438c86fd0dae1a9c30443b782721ce41d38b0310c504e654b8138829712a4339413982960e9409c83b7211904e609c84850f2703f47e246a58f464432242c13902960374242900a8d1b0b4c10b857c876f04e40a580dd00de0edc0808fc91ab63f121dbd0211ab6403a09cc51f02720edc10e814b11221f221dbc0ff02721e4c0a583a516963fcc61287ef0d1a0c54620825d1dfe09845bb41398f26296c2f58bd50f2604e43528c51057e0edc0a547938f26230c53781398272296a537c793043a29ba461c7930296185c4614a6f82960e9428f87c58f8a1f22461c7930296296c4618a6f0a3e0e9461287cf05ba12a46a591970a56172410d8261097a1c945e08ea094df296c2f48430918712140a548918f9e39323c9c14b074a1e4c24ac4950fa617b46128ded0fde200c43180fd1fa2147c15e8a41116212a433e8fd305a61b5c6a3486381ba03f47e447938a3e052c1d280dd0bb6002c3c985ed1b763fba3f2cc430c9d1e4e0a5852d05ba0e9406e85db001636ec812414b8a3e1e9467880fd1f96027c3f28bd70bda17ac8178a5b057a195454b900d10c642cc45882ab05b60c548188c4104be09742528efd10ce1e4c0f1814a90c744343f147e58fca1e923f0c5ed205d1e9606e87e11fde03f406e880701ba3f2428f83a70bda409425485ed204a0af42ec90b90f4a0c548718c411df51f8643187e10a3d218e06e880781fe40823f2ccf10fc21f8e07f902a8fc30e9c56447398fc23d3406e8f4b0e723cd42f68f530bba03fc07e8f4f1e5a147c1d38db7221a0af425482dd21722cec7ab47e1874a03747a585db001603fc07e8f2d1b763d3a39cccf10e7227d47a747398e720454673838904e60e9c21780b08e730e9c6788f43184a1f3c39c821d0f92147a39cc48114b617a47a980fd05763cb4092851e8e47096c4038a8a8ce70e9c2ed800b239217243f184bd07a246441ea842f10c62b3230bc3a51b663092282c06f03b1045628f85db022a12542828c56892b296c2f587d2822b) (ReplayFast.packedGroup 6 0x387481490210e6e1cec81384e10cd613542ad8efb065a0f7422b846d08ea08b41aa83950e361c741af90250916153c6fa8fc90766408c32a89a11386246427f817d22c908b64aa822d12a10d7e37c835f13a50e561ca89e287bb0e8c1d390210a7e40a45cb80d90b0a161c1cb81011f123f240be89150df22472196c47716fa2e5c06c89530b0a1be44ab40e381c614fc2d18c0681c70e744ac80e316fa279a071c53f073a25641aa89ef074e0e8c071902920421c6c8128667065a1b2431f432d8a7e0e744ac835513de0e8c07190290e3a1c6c1d39021006225242038403091626fc4d389c508b6181427f83d9107612aa071c39d12b200c44a48409080e100c2eb89bf134e181407180271762139c67b40e38c0a116c1d186ef11de00d41ee881f14da038c054832d126e0a3c3ca44098a7e0e744ac835513de1d4c0188949074e0e8c3c089db0dde159c47781bf08d245341de89a70d9200d430289c507ba13fc40c869f10ba1f7c255858f0e3624dc75a811900c10e761d3839d04c2096c62e84b50a7e10244558bc700620e8413284d709c640ec7f98737207217dc41c90370e36278c32a8395206a0ef42f5862a89c7139c1ce44d793de18d44f344b5873a139c1ce840904c2096c1d380311dfe107c21084b5193e143428784ed0c6240d21cec39d0a7e135c130825d080616641d183a72042153c0188b970ab611dc77d82651fde241c1d1838b06820b1409a90230dea13b226bc3a30a7e40a41308031229a335c5e386c904b616841ce855b01b23bec60282651fde135c00380dd03d5135e1d183a720420e5c73085dd204a07a4894871b028e0fc4754884111d90e761d183a709ae408215fcc0904b502ce15f890d016625e21cac9ef0c8626ea1afc6f90c8626ca196c64310c90bc63198954845b14fc321864712b2383c4a54115863a0452100c0d711d100c601884e704020f1c29f83a700621024603812b09b613c481c822d0892322c53e81ab0f4108b639b83a7201e085c7a782751a1e25c43ea82910506355c1c0838306ea31541ce8937085e02a420586ef11dd08061e3853f074e00c42048c07025600041d184bd072a356c1c4842f08820ef4139829103fa09f470384e71c6238b47a784db09e2036481c87ab0e6e31544e2898b134e279c442888109fe119432a8659041622641ec903501721aac34f823906be0bc43ba832d00e904ae29f83a709ce40ea018c53f074e0e8c810902909c613a4813812b0f5208b480580290da6097c12e872d03fa09f410080310e6e266c37ec98b054a2602369c3a3074e4084274902702561ea429f90290f72096c36982910dfa1cdc4c0893d85723e223dcc3a3074e4084274902702561ea4116900b005214fc814829704ae0e648ba87b8845b085c61b412b87460e9c81084e9204e03fc1d0822d201624f40eb826d00223bec095801d00463aa47a58a1f05b6035c46e493d84ba096c18a8dda845b0e8c1d3902109d2409c29f9029046608b43dcd0230da619743dc4903802e2e0a43cc101159516ee32189328b5b2c5c593840a881316ec2df85bd0b3216842d6840890cb191c4b847a18f021e8457c4841920600cc4d243c7878e296a3dcc6550c071cdc4f3453f80fe0d8c52d44ed89da277c4d18605128d13b6276893d0c022512276c6070c06268226fc715173e1c3a1b1c4e706c5069e1d2902d205e289c818407f86c601fc29f81a70cda137c272854d17122e7c5a644eb89d621020d3c363074e069c2789038834f0e9c1b1807f0d421ee40d38ccb191617cc81a8c750caa2dfc4ef41a7874e3d3c3dc86a110ca0e9c1b1853f00fe00ac27684db0b86036477f88790ee62ec4807903518ea09d432a896d034e277a43cc36300fe0e9c5e483e507c63ab463a80d711d51ee61d3886500fe40dc29f83630db240d42f984ed09b61ee4505486586c614fc2d08441166d215e13a900e8e4f0e9c60a8a27206914fe1b183a700fe171429f8b3b0e4e178433686691e9e40e45bb914d0b0a10bc3c6900f04ea0b6c87482c1062a28ca3c6c53f229a17145bb85c31dfe40dc015838917ce09f413c887714ba0c5403a886505be0cd47f9472786c614fc393870f0e2a13c45cf47278a7e1614206463f81fe127a1b1c3a70746408407f83a50746162480f407f8c7e01fc1b1463f8e4e03742c483a70746408403fc07f09e218fa393c3a10cca179c03f86c30c7f168c5cc407f80fe18fc363c0ff0b1118fe03f83c789ce0d8a03fc3a7074601fc81041958c9225aa03fc4db09da01fc33283a507420e9c81585c3176a1c5c3888eff206a154c29f8729032a03645bb83a71f9a195423b8a93123101fe33283a71722104452d85c31dfe01fc80785d70e1e1c9c363407f874e0e845da90350caa000450e8ff310ae17dc1e390390ffa3f345df863f10f21e3403f8f8c977f0c541308ddb04b52876132821d14392ed62f98ab29723296c5bbc40b161210325b2c40b081a110455c4b538c12403a5a5c21d12592d1e0be890a91cf0e9c1d2902b0f02071c47342938f5e314c06682931a0d2cee64585790f012cde26d80d8859b19b406c82cd09c61282569c50309ce17848cd4acd95ae10f469247598bf612743ac84a094cf17cc66d8a6707a12b2e2a78688959315048a64a6f97222c7c537822520211afe35f8bc29583)))) (q (q (ReplayFast.packedGroup 6 0x3bec06b88e111c6065427c840307b106f60a680af01c6022c54c914d0a8622ac0de85cd08ea11dc23c841f07960f3458085f3004e0e743c186f309da3abc7a88f0101ae0dca0dec08b01c602bc0a681bd0222009c2f085f3079a45543fb41bd81c602bc1af80af01c60dfc045914d0a862a7464c8ab909ea2a642bc814d04e623fc32085190a3627cc32d822d062a09741e2828f06aa0ecc537824f0506142c46b8945121225044a1893f124223d41a984690ade02a40de422d99a243a47a190110caa0d2a0a6c02f015e038c0458a99074608b41fa902907b6115c2df847711560ef44d8899d09f205321dec3a707460ef41ee84f91976100e2c88a57102d0fd601083cc87b702bc071808b15320e8c8148c5d157e0e9c1d185bd09ea22ac0a683bd08b20f6c40b883f07ba164426543dd93a2190c4e543bd934e190c4d0414d874e0e8c4df89b1133a26dc39d87370cae05341ed422d815e022c23a83dd074608b455c83ed077a195481143dd87d22afa1decc5d08ea02bc0458a99074645342a18ab911fe22ac1f489e720521cdc100c615204d022e05783bd074e0e8c810808b18ba0804071914d07ba008439283e9232233dc2ad85c30bee19542ce903b0c0640e21eec0af01c60e8c1d3902106fe022c139820107aa403c67c88a9206a17cc8cd408b815e453404583a7015e080423a83a32042038c1bf900f07ba3d3c13a896311b202a4491859f0c8233dc32d865512d50f7601380ce81170ef4045825a877b080423a80af170908061d383a3204202bc071837f201e0f34010802719f23d3c13a83bd074e0e8c81080af01c60f340138f4f004233e41e585f319ee11dc23c841f1dfe195410043bd874e0e8c810837f201e0f2c1e685f319ee196c32a821f12d625141cec2910f490e5628984b286e7238c474864311dd0d7e01583cc869726dc49980a911d106fe1a881bf0696238a0dfc751074e0e8c0df835f136e26bc234856d09ee45021afc0a90b750d4647289b1015224ba1a5c64311d10cb67d0831d1ef10b061a5862e845b4534057c2c1015e101c07183a3074e408411682d18942126c333893085830e8c05783a7204203fc05783a3074e4084203846d01c62c3c5b184a1093640a481386670afe409420780d90e3614544e789eb0d4e1a8c4c486bf13dd0a8660682a114fd08b61d183a7100d05f607f849a815f101c40780ae81eb1cdc0be89d10d4e262a057c0af088e101c20882c10c1203d41168cf681eb0e9c22380e3058211247a78609005a02bc37b840708da1c945338cf90842161407a8efe858302bc37b8449088e0e9c203846d01c61044160853701b23d3c8078eff0b0a09d411690350e4a33e407ac0f501ae239c46c88ed11561be447742c1815e112422383a7080e038c7a7900f04ea0e9c2368411045a40d439283e719f20b047038c5d07ea23644af803512710b061d3903507ce13d42e286f7074630ec81b840f0e3627644b789cf134a278c455858b08ca27bc1ec8737029b053440b422d8dee10bc2ff91790caa305443d89d312d621d4455863b0df2279a0cac8e911c21804475417d93da27343548986829f27b44b6864513bd040e1c0836d020502be203880f015d04ae7ab827304ea0e2480b40af815e11241d3903b1e9e04ac0a7827516a5053e2e2814f07662b0a0a7c42f000211241d38f4f029e1cd43288885041602e40cc8407065203f40bc414f880e05f4194814e82fb101c500814f8e260d445f1412b829e0e9c81d812b01fa2812095c0e3080e02bc2e2812b074e40ec2248447186212e4015851b026204bc1b980dd1c7a1cc20a7c0e3080e02bc2e2812b029e146425c414f8582038c20380af0b8a04ac1d3903b22de065481c817d029e08b20bec17d12090b060718407015e171409583a72076111c0cc84b908de45bc0ca903902fa08b6489891f0d46246a0cac9db138e0e9c4eb916f0d4640e20bec449074e3d3c05784f5085e038c000817d201e07cc30483e715a233da0bec569074e38c471683a5000209d405c820b110a1944327858d0a66201432b87c2825711241d38f4f2076111c21785e10bf617dc807903904ea05f438b812b058208b40ca86df0369065613a8001032a24dc49786a9163108b618a83a71e9e403c13a8913045a247a160c315074e3d3c8078275138e276c116c6a921d106561d3903b029f053c53a8fcc82570e9c1b4836b06ce04aa0bec3a706f21cc45f383730257248c4b4890b05a2256a057c447074e101c23680d90b0a203c81d80af0bc217dc6b040af874e101c223846d01b2203c2248f4f20761614095873508920e9c7a7844708da10bc07183a1097200ac0be90390e8638f402780dd201e004416082d3015e2ccc30c8a5e82fb1a845cc412b874e1c3c38986690cca0c5481c878d201e09d486e40e382fa04ac0be83a7032a08b42238407077a038c1ce873709ce40e426c84eb065a16141af86f90e36274c81b865518e240d21afc95713c6276432286ff12de095c4cc422d82fa038c1168737025508b60ca817d0a7e0e9c116903909d62b2453e422d89a62ad20cac17d073a14fc2368477045a0d54095847708da038c39a839d032a08b41ca86430c8a1bec4c7825712c5065623b846d01c60e744f18955136e1bec4cb8257032905f607187510e6a0e7429f83a70746) (q (ReplayFast.packedGroup 6 0xe9c81080e320521cec322803308161034095814f105a2b6455c84d509ea027c35089cb1266132442487790351053e0a683a3025609cc7a5827503be402a0a6c12b006601542058273074e0e2464585af02b504ae02a827300660e9c0a683891916053c0ab873702560e7c0adc8571e9d055e019805508161104139840d04be067c12d89ad15f630244f7863313cd053e7aa82752029053602a82730066103412f819f062a1484205842f074e0e8c810902701c640a439b8707115e310c3258033135a2bec31989ee810b134c5b24055874a0e9c1d1901f2056139c1d283a720560e8c80f8273074201545ac900d04ea3d340138113010a17dc5114085874a09cc1d1901f00aa2d6480682751e9a009c042837901a611340ab4085810a0e941d1901f074e40ac11b83a5206209cc1d1901f00aa2d6480682db074e40ac13a8f4d004e044c816814d0c8a1cdc819825f04b60c5413090d31c461f9c7f8906504ce2de432e86611d560b944c2414d874a40341d3902b0742252410f821d1d563fc4056c0ff171d02161d290310746407c1d3902b04e601545ac900d04ea3d3401381130bc219b433383d104b640cc81782610e6e0b6c213898b1fe20c141338a4f1c32069a02ac3a5074e40ac13980ad201a09d47a6808500aa19ac0a64055874a0e8c80f900d074e40ac1d08055029b05348184055804e17dc53d816107a21b5400885190c4a048461e80550195053610b880b05b60532042c3a5015a403413a8f4d0746407c0138273029e02141e8844d0bee055e6ae825e829f0e941d3902b0746407c1d0814f05b640c407f8baf1561053e10b81f9029b223c3eb40ad874a0e9c81583a3203e0e8401685fb03e6044c2f3829f074a0e8c80f827316520b4c01685fb1686085c1d3902b0cd619b433390310ba640bc378814f0db240b411980ad1fe1044e06e815681ef03fc89540e380660e7a062c033081902ce019840a814f070c09b408b85b61caa019c033014e11b40458c8f0845029e06280b3074a00cc05383a3203e0e9c81583a101fe00ac3b2812f026e0f342f98a5f022503160538033074a0e9c81583a3203e03fc015876515a60f342f0859f11fe1272059c3a50066029c1d1901f08ea0d7a053c033078d022e01983a50746031480f84e7018a03fc01983a51f16031404583a3203e113407188ff004e11b41d080a7093a206c2128a670cce219c61c8a5f205e023c7f880430165038e1d280330746407c01380c5011611b40f983d1201a17842fb85f3206240b407184990af2108a071c08b074a00cc1d1901f089a009c062846d0742128c2bf842501b212bc7c5902f117e3fc407f8c3881bf03fc01181c0818b00cc52d408b8066022c52d40bf8bc202bc379838b06163082057c5e115ce0b0434a40a98046056a053c5790afe126a045c033074a0e8c80f84e7074a00cc1d1901f004e0e8404291910bc203fc23a8397093a1094289816f0671021601383cc806700cc05780e301162a6454e83a3010a02fc12f8af504b60cac3778c0106ce029c4b1896712e2248c4ad88d90d5202a47aa84a51e95029e07180af0066021405f808b153a2a6412f8af506560d9c12d86ef07460314471892b014e3d2c0158b6c818b02bc0458a99153a00cc12f8af50656300412d8b7d0c92191c4f340bf810a00cc057825f17524532042c033015e1ce401980af01162a6454e81b1104900ce04583a1029a00cc05f847918da02ec042911a817f00cc0de80af01c6022c54c8a9d018a0e8c8148fc9063a061416980ff017d03160628033013e02bc071808b15320e8c0de9029153a3f240a683a501be0c744c789910b22117421f88291012061407b83a707460b6c268418584e60e8c87480f784fe402a06fca990746453413f82570a8622ac8058ce305b60b4c81385c10d9d031601980af01162a641d181bd20522a747e480df018a453413f82570a8622ac805837319c60b6c23b82d3204e16cc55f40df863a237a062c033015e038c47288cf146e031427e88e30b22022c54c8a9d07420e9c1d184cb01fe04cc4248011133e1ec446d82f511a6161c0478caa806702bc071808b15320e8c0de9029153a3f240a68273032a00cc23a83f1229a146c543831d01be334487488dd01fe04bc103900a81bf038c057814d032a06f41d18f4b01162a74019874b229a2a1c7e48a9920520c74290847507e2146c2de8273000233441568aad0fd222ac62e819d0152451c73b89bf037e1c12019c0af011600cc2a1914c806705340ca80af01162a7464c80330ab603da019c0df015e022c54e8c99029a06540de83a31e963aa428e8185045a00cc4ce80a9124d08b647980a911f9065623c88f881bf02bc0458a9d193206f41d18f4b029a065447c80e3015e022c0de83a31e962a7464c8195157e13d40a68ea9153240a47e4800106a2061406f822d126a4534290831d155a0b4c3538c070d9e409a116c3a70746067405484cb133a26e4422869f07b217fc300877d136d06160de83a3015e038c7a5835101162a648148e211c3a0e9c47088e308b20ec438e8bc711d903de07180af037a0e8c7a58351029a3aa40458a9920522a747e48e211c3a09cc1d38efb01ae23844718459076214a40c280f711a633941d98b5c832b05341d181bd1d52038c05783a708ae11dc23c841f06a2) (ReplayFast.packedGroup 6 0x3fc1d280330746407c0428055017a17842fd85f7201a40c409f81fb0faa355c062864f0c9a1cdc8198363093a021401983a50746407c2fb90310e6e40cc1b1842f018a17cc000875f06bd00060428033074a40c439b903306c61cd40008261029a0f7434286a313bd031601983a50746407c2f98655205902f61d280330746407c04284e7074a00cc05e81132066031480683a3203e02141bf81f30eb210bc3358667206206441698a3b16520d746a080f483230004130805504ba0c5462a82ad0fde221a089c3a500660e8c80f808506c6044c71b40c5827e377c00040bd800209841d280330746407c016900d027e338a018c2b91f15000606283a5006600047f883a3203e02f480685fb005a02147c5887105a628ec113803106fe336c0b0c45312ee0b42062c3a5006600047f883a3203e02f480685fb010a03740808e371f163f2c81982b9063a29a2000c3a5006602f480683a3203e17ec04280550002139c4fa84b9233638dc3a480c5085e40cc75590311ab629ac7a68efd01ae02dc105888518a902f61d28033017a3fc40b0808501fe06420b0c195074a00cc05e8ff102c200cc1d2808501fe0e8c80f802b07423e2c0088ab11d5627d402a813f03f61f5c85982a9055a22c41578315205e199c11b849d205a32f410f868504ba097c14781d70cba2d9c2764195874a00cc1d1901f0056021407f80bd1fe2058409f80550742256c4a680f702660dd40c880110d6e3aac0eb8f8b12e624ec15e821f205e40b42f9869083230e9401983a3203e0e8458540bd82c2015401983a5027e07ec3e890c90746407c05e8d43146240b41f58eaa82c3015401983a5027e07ec3eb88990746407c04284bd0a7e13948198adb206104fe1d280330746407c04284e7074a00cc09f82db206104fe062813e82af1674653413f874a00cc1d1871f203d031604280ff074a00cc1d1901f0bee2ac430a84a5027e2b541f4859b155102f61d280330746407c02a81f3201a350c518902d0e4a3aaa059c6cb103a1b52045c4e701fe00ac05340858066296a03fc34f18561032019c08507460e9c8108033191601fc1d38085006638b47188f4f2076102c206842f088e1484603808b201e17ec1c480b305a607f405e8f23207102f602a803300021cdc62a8e77135a2524442888711020c6c18c820b0fde226445a80b701720aa435886ad1bc60a2423182f30b2a13ec2b88204816702141d3808b201e01fc81d80330816111c603802b071209f42068521085e17ec109803107a201541d3804f166640e428d80570e6e39dc0a386fc811702141d3807f207600cc2058447180e1034290842f00aa022c18a8ba91cee43a481c82d30bee13c436a86cf0262198c2e0872506b1022e04283a703e201fc81d8f4f0742097c12e828f05060e041c18831011617dc05980dd0bce198c81b8c5118ae0af418e82cb12e9022e1d3903b011640e2059c25f03e20974147828310620dd401580ab89e204da03fc033081600ac1d38441088e01fc01987c114ce196c5bb80ab1a2e0214059838903e625fc0278c990a3640e409780dd11aa1c9c81b40b3810a0e9c67b84f50066103437b8055201e02cc4b0896504be25ac2b583150e162ea423090e912e2248c16d85b6816700cc68b8c990166146c28e8143028a13b41488252816701fc09882d310621eb467140ab8066345c03f8085081610343d58441088e2c241c8851503e602ac64c802b14ce19d432d8cf709da124c0dd40ab806610342058b090a2a111c22083910f56345c03f808500aa257c4b680b30156001401080bd14ca097a055c08500fe00cc20587ab0882111c02a839112be1034584851512da299c33a80ab19ed02ce0158055074e299c33a80ab1e263f740c88b471f5902ae02a86010c0e25ac0ea8938810b00cc0558c8b073e00cc20680b302ae031405580330a86102c5b28085095e123412e4157818a00cc055840d16ca097c257848c8167031401980ab1656015405982f712ba103457a849117520cac418912a816702ac0598e7d029a111c042c03301562cac64c828f088203145b28085072207cc141883103750316019840b006603142a180ab08822ae45958c8b02ae05820c2c38d0505058626984b90bc21fda0abc4d307420efc1e0851b0226179c24b8129825204ba071c36d0e5d02ae019840d08160584055825d15f60532055c03316560e8c205840d02ae3f2407190290a4210bc02a8261015617a42f6831d20461ea46a1900b04960612055c3a30066102c206815716563f24071902902c2150c290842f00aa301c055848b063a39dc8138a43204619544b58257132d02ae0ab8667015600cc206853901c602bc3fb803316560e8c205840d1f92038c8148521085e015435c831d030b39dc813416188e239f415f41578066102c0b08e7d02ae096a0b0c0e3090e055c0a6c033029a058431a86391351058601989ab0c6e278a0adc31d0555055e071848700662cac02a83a320523f24812871b12de095c18e8998829f110c33e414d8066255c178894e82570c04099405580aa09cc0198001074e0e8c205840d04be096c2908315033e04ac350814d1c3a388481080e3165640a47e4814f15b22ae427a84d5105a30240ab89d1135a1c1c49b89e7116e165423087b70992057441f85730f85055e0a683a300aa))) (q (ReplayFast.packedGroup 6 0x8847dc83310c2e3f547e4843500f609cc7bb819f21660ae442743318c063ee46eb83b085b3067c2dd83f0844303947dc8607044217e42eb42219f963ee43018e4d0fde1f3c37b822084470f5c50442219ba237347e98f7705721f241f8822105520aac11182d903270cc40c946178bf63f12304c82b1c99181e3018fcb0c2e3ee2301c5b71f72174c7be42cd81fe0b32300c2db0915176613a8c548b6f03942fa8fb90b6e175e7ba85d3881e0ae435a819e8b7742cc41745b781ca0e5c2f88fd28b6701a477745a9886a0efa1b1cb6b08e106a60ef82eb005234bc25280ab0b523282072c1a901ca3f2c53983628b4743ec0cf41a981ca06a42d18fd31f96101c89e884b1e5a0e66113827f04a2072c1cc825a8b473f2407285a31f950d2e036870d0696390a2d7c2170b21168e6ad83628b3b0e9c426459588721c822c8c45d081e0c548648db08b1f08ec56e88a107d60df42f48e7d0c55092e2958bde83533f340d4824b01c916361d387ec8adf0ae414e456d886e2da438684bd0a422d8a1dfccd316e61c3218dc4bd073906a67e681a91fa50a760cf842521661f3c41e41a98ade06a40728fcb1f723f5414e856d1f910a767e78fb91faa10943e784031126310c072873706360efa023c81304fe094414e8047002115ce21287cf033e42cc44f457185a60f6a2b7c0e51f9638dc54b836383ba3cb20d4c1a906c63ee40728fcb1fa63f247ea856d8806310c21287cf086a31541398b15042e0efa0d4cfcd03523f4a1e1c23b1c3506a607283631f723f540d48fd105760d3c1e1840e8353199c0d4456990c2100a1b1c36301ca3f2c7e48ad7100222347964567842e2c822abc4350e4114fe15c847081cb03947e245338f9e1092294ce6f04bd147613a813e87430984238429f874e2a6a0abc2b905510396072829f1f710396072815709020e847e58ecd0a3a14a47e8451d8a3a3f52294c2dd1eed1476203840919de451c35e8ced094612f46fa8a430e321cd472c42a7a1f62abc6a9415781ca0e847dc8fcd0cd60a9c7e7821d05e60b4c62b861509d212840ab86d4854f3f2c7e6866b1f720a9c7e48409080e208c89e83c11d42315c1d68435145a028c25e8eef094205bc29080c11e5910062ba8400896f128c30a42a78cd608da116c3a70fb103961d08fcb045a3ee4072829f9f9e087428e40e58cd20a9c7e4840f219203947e882bb1b5e0e92072c403188641d4334829f0e6a10d43258c9d0ca60f5407242a7949206a406e8fd1057614a47e882bb090201b40348f2d1dde009c5748043096e3ddc5628ea1043615f41538b4105a612f46904529878a0a34750429f8dc217a40d48a430d9a3f2425e82d3053d14762718f768a330f1c201450f88062dd420740018002294a286c00115bd142e000897a89fb000468644f580021f8a09cc001027113b6000867289d7000457544e380021f12270c00113790846000821089af000450944d380021d8a024c001009113460008abc899700046f841a38002068a264c00117c901ce0008072896b000445e44ab80022eb217dc00105f5125e00086ba892700046cb449180022c0a246c00118f9122e0008d1c88ef00048f8447180022e9a237c00119bd11b600089f688d300045a440b1800202c2231c00113c101ee000807a88c3000464a445d80022e2a22dc00120f5115e0008760887f00043b444278002447a212c0011849103e00091c888130004838440780021762201c00121e1000e000800280fb000403e43f1800221b21eec00121710f6e0008bf0874700045fb424984920162116cfcd045a3f2c1d68fb9074638dc06e8fc91f9e087432a88c1086a2d5c5528eef1e5a09cc0b7825b1d42098434943a3874219a41c8422d874608b47df83d91fbd08b600083a307423ee471b8fd1057633cc1698615141a128c11643d980022bca1d1c3a31f990f2e23d865e878f310c6ea40a1800230943e780a0878b00042ab43c180021fc21dfc7c91eed0ef639284bd0eda33b21d9c3b307a10ee639283b3897a33b21d8c001043a30943e787c91f010e9e000908a874b000486341fd89ce07f207ac02701ea0f421d0c3a11fa50e8e2f48e3687430e5c7e2439d800228ba1b6c36d033d0e5e0008d72872300ac273850301fe298a1b9c2db10190db685989c086c70e1c7e640a1857602821afc21b05b60bca1aec12d177a04ca1a9c6dd10210d462fc8f22869f00045ac8a3b04e60b4c03d8d97069710bc542431b842e2d6451d827305a6214218cc4a915de1fac5db430b84d610a2182c7c70f9641948598b3903ed0c0610f82f285eb000416d88bd21160abc3ec8b0d23c107e636b81f885e7000464342f198fe3222125c5f90cd60eb412585e685cb19ac165c5eb15190b062fc853c857f000410d87c48553000467941f9a0ea07e214fc00115ae43c489e81f9a0ca0ee466781f8845b1b5c103c00113f508160008dc683fb199c07f802b14c61dea0eac3ad0d21070e6ef8e2281eb03d41e741bf8bd629220dec8fb0c5906ee2f68a6a835317a452441a785d624920cfc0011bd906762068cd7173506564418e428323145c289805a82fb139c0be414d8a1e1b8c376413f80022fa2089ccc102f103d626985ca818b275480640bd8cd6127c3648b62810b0f5c646846a80ab00048464033800219e46f64001810a) (q (ReplayFast.packedGroup 6 0xa2676f82891f11114e80f8efd05123aaa21fc5f1175510863608424878b0b4c17182e919c609a403a4361887a09d41e3432f80260df439287330b4203c422942b7892200d42828f4c85130ea4699422d845a2862068cb4b1e39024e1d48bb4808301bc0358d10806b1b1c01a8ff301a2024c3638041006a3f32049c5531a2e1ff404980c681a31b1c01a8041051207c40688fcc8513031c02080350d8e3bc4798806504ca14fc7bd4035851200d468b87fd0aa60adc049c32917a61404064809302e9023e3d7808f12010ade0f880d19a2e10842a9832917a603445448282840b345c50280930a0100d601a82051f710a2606380351f72031c102c03503ef174c7bb415980ca0152063c0fd1a2e154c0b981ad17a6140436d8888806b00d41028041029207dc3418159018e3fe47c28ea300822b5c201840f19de1fcc3f582891fea19541eb860c85130eac3ce8aab042a3fda063c14f0b8a031c07380131c2610445458ff504c211820fbc041006a07dc1cb8ff884570f5c10f8462840b01043228ef483ef3fbc06ac5f7199502de1f482b6806b07dc0208f3500821bdc2378afd00d639143ec820505aa12f4169843f0f2215d444381f11a1e10f413a82171c8202e405b83d50332035401a8289045617fc1978a6e845708ac3ee88c506c21942182c4bd07e907de02081f71e6a3fbc2e181f1040a18ac16d87bd1ff2306458f42bf85a6125a150c5f71c7907de02081f709223b2a0fbc0410292215402a415395ae04e6677913d098e1d72081c5f3199502ae242853c808307c40a480ab075e12d40fb814f0b9a01042a6866d0b120e7c29e80070016040c15085fd09aa147c24c86110a2a145c27086c50e86093c34d868300ea10a407482690545040e2a6914d0cda17342e28139078a040c3084041896a07dc0a980ab029e3e3415f9035043a1f243e388bb07aa0f5c0208eac857f3e3418282bf1d5913860738190878b15348a685bd0b9a17142f881390e621842182ce13029f053c205914d0a92156a0a7c44b029e156c3e041f78d8e054c7a781f7096a1a0c0a981f1029201ac30c8fad05720f142388ec304c2004c39141f782a60eac2ff8f4f00d618e41b1903916461e720a9c0ab096a054c0a481f10756056427084f5057207dc53783050f9107de341801301ce05bc545826114d2074c18a87c704be32d483282730282159c0fb44f58a1e3e3a270c3ab0ba63e4c3ce83c101ba12560b78e9482a702ac1d5815902a6125426bc5d31e351256550849482a7135c78d8f5505722aac5aa81531ea5135e2ff806b15420d8c3f684d70f3a13d459244d796aa3e4a25ac645096905660ac82b2896b174c76f415990c6131c16d8d490fde0ab4677815889630b6c25a4363874e1fb415d8363218112565bd806b087e1e442ba8c6115fa0b4c25e843d04ea18cc3158e41017202dc757821707aa066406a832f803a01740038ca2838f10f427540ab838e0cbc2e180ab199612c42fb83c1072e3aca055c4950156124428783c11d21125619784e1038d02ae19781c70b8602ac60c8495072e3d52197c1c7015607c419784d71996009c64584490f0217cc2908a6f0c5a11d423c83cd019e09cc25e87468c5b2cec2168c8a865f071c31b80ab0042135c645844916761e04290832f01b21e6c23c83cd15f2033c25e811904e6018410b8746865f322c59d832e89af071c05584d7092a18b226bc3ab0be62acc2488ecf05f2135a316cecf0c6a3d42315c06b0c5912c61f48040838f071c320435f803a2e0a0e3c4b10756071c1af863f22ba03740b7862a838f0eac2588ab3204a071c77d464580ce0152321c21d09c514ce29981ce896312c4320c50f204518fe1cb90268c7301ac15944b18be212c2315c3c11d5112c681382db127a0aa21afc4911e9502ae05586c7096217cc2fb835f0c5618d477f4637888e2e72315cf1320be13f603382b286bf17cc2fb85c309fa40e41af8eac89fb0fa481a861900823d3a102c06b040912c6363902085670e9c6a441398bc2176c25786eb09321a5457382b30e520b1c1c98307096102ae1d58139156606940558e3d09fa41341b9904e89fb332c71e84fc8a2300843f044fd9e9e01ac1d387d91b9640e2055c1a5075604e406e80ab0c563d6c27e8f0b02de0f0475c44fd8272069405583ab156609944ff83f0815702ac270c7bd0b8502ae1d58ab3199602ac7b48ed5038f0aec13283f0815709d405581c709c23a2a0e3c2fb0f9a1f643a78ec50576135a055c27500d603742ee80210e4a0fac1be842f0882071c1d3843f040a1f643c882d303ee02e410b819900c214445bb8a55033a02ac26f4139834a408466581391c7a13f47b38f6b043a24b478f44fd9c7a0eac2f3866504ea18dc6b384fd0fb118de82f905d05b6372c86d89c08273332c09c8f4e8c6b019c2dd413980d609d409c88330c6a08b46b3463580d63b0c319c21b0c5b08b4687413984ea01ac06e85dd0c5a359c3ec82fb02723b92316c06b1996052410282d305b600ac82f8d3f015518ae1d58ab3209a01ac3158e3d209e0b6c15d84b48c57037415d83c509ae3ae47858625803a1f8230cc06b0b7506960d280dd0b11185e034870c8c070c5422e45d79f7617dc7e045bb874e2dea1d8c5e121f627c2198c0e5066217e430385d71f6d0cc67e98fcb01ca) (ReplayFast.packedGroup 6 0xb6c0e8c2f317fe0aa20d1c31d0745055e62c833082370e442a881dd023601a40ab83a901fe00ac0088017072e3b6208dc391034619b427380ff0056140c62785210a8a04a40b48bbb02360f940b583f4834707441fd877b0a42199c11b81dd1eae3d547a887370a160b240d141d183ba15441fd8f571eaa3d4c39b82db09da12c47a841578aa2055c1fd808d0a0a181a0abc15703a217dc0fe415783a215441fd81dd06e6176c2f981571e7e3d0439b82db0cce10242018493228e224c25e86ad0dae0f6c154831d055e0cc434b81010e3212842908de282af15440ab821d1c9a1f3c89987c910163c920abcf6f05b6055c790437383fa074625985f70be615440ee83731c9a074479f8f3d1e820b6c2b341d1a2661f3c2a8821d03a20aec4058f7286e73dbc79d83731ed915a628d81288ac70aec00045518ac615422b3c73709d9158e1fd84958bf612522adc01718890e462fb866b072115460ee8f4281ef00ac07f84e70576270416980f702660dec1ac8c290d52305a293d0bf08ad0d560118218842300b4108419b8be2066a03fc35500fd02be2ed80ae8a3f203c56943398a260ce228cc5bd12fd14361c688a689ff16643b344f190fa2792272c66b14ed13862fa858e89ab01a44be43e18012286a018c1c9006106e60dc83e0891f0c74429848e89670fec24ac4e709290f0e2f983c282c3139c8cd8ad502c112c627385f3092b2b543b280ff02c111c61d487af09e21c7c3a0804d08b3146c3a2443f887213aa149c293006a00c47f8443b87ae118a149c031052510060188ff2852714143e941f983562bb466141bd89d2185409984a3159d0236080808c8327125476f4165874e2d52085c2b9053d00c60b2810b02ca00c43048f8e821700d40854165806200d481686431f15042e2dd8a0f00de088205cc4c71a6d00c601880b9006a06f40b2819301ba003c3ce806f08b60e9c22b90650fda1e7c3108da70572042c0e9c06f0aea221c40a8435080228b43868e4108be162c29384f90fb61d5c3a8864a837b059401880b9006a1a2c0c94165806202e401a8165032703f4110416580de07e2091c52d00de1c3205cc03101ba003c01a80b90f3a048c0c982db1bc2338c13088691f4d048e06e800f0f3a40c481782bb0f12052c09187ed042e3aac6778165203e344c7c5416581ba17cc53c83eb037902e601880dd001e00d405c879d02ca064e07f905282cb00c416d8035017203fc3b78fa2817300c400780dd006a02e43ce86711c52389481884c705b6318489e8cef17d60eec700848908b213fc21d85630ba6459205cc00f176a407a038c3790e2100c60388031017214041308bd304e618243df8e94817314041308bd304e600d43df8eaa80e300c4038832917a600d414980b900e22f4c3048f89087e100a05cc08d01720ca4280826120563e2c8178a1702c902e61948bd305261404130808d07da064c05c8f8d0572074c3e3843fa0ea28b425e82ce81730ca45e98293032609cc30485e9017217c421a8518817302e47c9419382921bdc7c48e1d1c42064a070c43f1c320382167c1ab0e822bb40a0842885270df457480c90aa1065e4808583032d08660d5829283270ae4207819f0552432485982d705aa1f240e982ab0432064a07acefb051a3c12018c035044201c407a803109aa19b41d682cf1d56086c1d68f8b04c60b4c16d90310be22aac2748615148a232a167c5ff02de3bf47c5806705720d8c2588bfb0f3a40c2018c031006a0884282902a856f0d8c75840f5806a088428280f5006a00c415b838707823aea07ac03100e200d4815901f0be60df41f58725088a19b407a84e5059e14ec2c084de87630b6c671826110d2333410d8ebe806300c401a8505044109260338efc806300d40188249084a1f3c89983b084930f2c15582b907823a62018c035044201c4018806704923bf2018cf5d0f9a1f643f6803107620aaa1e5d0b3033d0ec618a825d04be09841398842856f0f0475b42498026092214dc24705350926341802301ce2a2c13482b70282092215bc6830c4632d2038c035056e088407e8070851301b40328efc83f30374007879d074e0d8c3ec87ed0c42409c5da90428173131c16d83a30806067c2b48315076207e2038c0b900e239344158f1a81731384038c035056e088405c83ed00da01c444683cb16aa3a545d2828887db174c7c543a18a0209841f840b9806a0adc11080b9074222341f643a1817200d415b822105723bf403283a10a010fb63e682b9033335340e940b9806a02e4771806d006a0adc1108501141e098477383a70a1a11c43e687d90fda3a141578a3f039e18842f482171dd617c421f8c1f149638dc1f684b2817300d415b82210172086c17d87cd03310f2e28082610a1906666918500817300d415b822107963a5401a82b7044202e45078f8e817300d415b822100ca116c3c7851f1f1210dc1948bd304e602e40cc855195da044a28fc003104e0df421780a28797283c7d28bd30a020a3c130806505f60d8c3e687d90fda3e9c0e78621042e3ea407083cb087d049e1948bd31c561402046c3ad0aa2313c0468329024e004228ac003104e10d45c344f594423ea2270c0351e99135603785a8823719b4015850309ce151424e8129038233ac1c1811a896b12f424cc1c10939121689987ef0c41))))) (q (q (q (ReplayFast.packedGroup 6 0xc7434090d3097a1f9c3929065216a40b2067c1a30a0a0524022900d036e070481782bb019e3b34819831d02b61fa48a38a24819f141481781a30bf6055c1d48c7920620e64067902d15ee158a0e0d00d0bf60ea48c19033063a138481685710421030e06180ce836f40343a48ff08347141406e802f075e101c255845282d701d413e8c6282af1414022902a8223434c6198315055e097412f8b930615030e39283eb06fa030c49240fb8ade3e3207bc7ef1669034e88a8f86819f1c941f5837d124a08ec56e811f065e06da045c7b3081101fe0b584a4809b1004807404581fe139c03f8027009a0114224811119160f342f0833909390116067804501163f2a067c04d09ce01fc3a080d308b207ca045c07f004e03fc2728045009a03dc04580cf038203ec0ab903081f7011480640f7809a03dc03f802701fe139402281c1019e03ec800905709a20e4207dc3b10346400a07bc04d038201140678387203a08747f3404d80fe03fc1d48b8f00fe009c07f84e5009a0114273872501f603da0abc2db05e60e8a07dc4e700fe009c2248781092a322a07bd031201a40b47f88b4b1f15011607b81f1008a055c069c07f004e03fc27284e7075206ac3d7874118d60c0c176838506de0d9c06985350b6a111407d415782ae01fc01380ff075230e4285805482af0fec1664045875201fc273802701fe139407b81f1008a2e3c0ab404583561ebc3a08c6b02820114176836f0a69055e03f84e7004e03fc27280f70e4a033c116819f21660fec1d483312106055c18e83a31ff24304821422d9f2a411c8208b4b1ff5055e2738725019e03fc03f80270cce1dec24e873d194e0f342df8a5f06c9046e2db87bd0e89013627381f306fe03fc03f8027075200445d7804d16b2032409740f782ae03dc1fd80cf00fe009c07f84e509ce022c80b90150382404c08d90110be61ef43b2842f0e8a31647e2411b8e6e1024276914705a631ac7e2831d0235070606780ff09ce01fc01386670ef6127427f8ca703560702045c4e700fe009c1bf822d0f7a2f74064808a89771d04635830308c720c4176415780fe139c1fd80cf070e03dc01380ff09ca405c80a8ea708c640442f987bd0eca10bc3a2815688c73f8c226ce4d0f9e346c7c343e585a631aa116c0ff09ce01fc01385fb06fe07cc61e844d0b8a324428d8741103503de07f807f07522e3c273872500fe009c07f84e5045a010c1c390151fc6404c80880cf00fe009c07f84e51c9a1b643f780f6870f356c03f422d81fe139c33387591fc605f62e98f86819f01fc01380ff09ca139c1d4866d070e05f46278759019e3f2c818900d205a00c47f88c39171e3bf475580670459033e07f807f09ce19b424e8b3d0a42313c01383a9019e0f9461c850b1196144c0b583cc87cb139c627817d059b141419840cf875203fc03f802709ce19b424e8b3d0a7614843ac8c4f070e13944fa84af059a172c1e683d507ca11f406782730a2e00c42318c390a3a142c25d451da07e22a475944bb8976438478044bba17a10948998a190975118e53784631fe9145e8088fc500de118c85e821714de182c605450b80de16ca25dc4191d0d030e11d8add023e030a258cc390883037453543e3802e35da1e1cef500d23fc2179c31d07c5060e139850a80e71954039898d0c7905f603f84491531046e39b887e81a3385c1e140c38186018203fc07f023611044fa802b01fe139c06885f317421ef42b38ad50e7e060c55c812902fa33d458d81ec80ff0bcc07f802b09ca046c06884e7161e11040c28bb91706147c03f81830ace078429c81290bc22c7424e816923d612ea179c11b088227d401580ff09ce03442fd82f2830b096c12e8369030a241a24ac3cd0a8602da223c44700f602c481f444781624102220c54f0a3d0bce2b38ad50eca1cfc3a4861307f2111c2b4411b85e6046c7a643919562416a179c4b107221104179811b13ea034428e8407042e182c17d8f0e8883151417943e3a0b2122c7d542f38236034427389f5201a17ec5f6802d0bf636541bf421d89a2406a0b0c44107c61dca068c2f314f6001c08d849501a23cdc79f85891e82159c43c86890b763ca2068c49505e629ec00380d102c229ec28b85670be6103c7b790c9043a1f247924517800e145c2b385f310f21a24290845d063a3ccc5a58f188a2f001c2c485670be63dc45a58f2682c3058453d858f1e8d05860b080070b1e159c43c86890b763caa0b0c0070b12163c7a440d182363d8c0b085f30bf63d840688f4489930ae478e449585e612542648517075e15142b3842510f211bc2eb45178a2e29ec2c78fea8a2f145c0038403188617fc2b388790d1216ec7db45ff800a17ec1c48a11071d145e00385890b1e3fb2264ca7b000e046c80081610bf615147f3449585e629ec00384950a2e09d453d84c9027e109416d821d08de159c2f988791fc1145e13a811b099204fc16d821d1a2a058224ac2f30a2e12522ddc521063a117228bc0070b12001427385670bc221e4344849d0a8604a428b8b651572317c23a83cc8b1f17ec2b34551871215441c74567800e00142738ad50e7e1d94223851f0a9e15a455c449582361254806455184e610bc03d454585b61322281c2b902b512ce18e837387960aaa085c31d02150bce07f83a91a8908de18a83da83fb) (q (ReplayFast.packedGroup 6 0x5aa0dbc91710ed069e07e8330831f198c15388f682971be41534121801609fc12d85cf15ea032c1388a4d02422982025c2f300963fcc7f8843502963cd40c78ffb043a3cd40368bd304e606dc2808bd3051e19a479a85f1034e049c141852106ee0ba472a912c834f09cc0d3833d04fa3a8c03a821f16be3bd20c7c06d086a1c847f9414b9fe210d40a5818f0d160cc20c7c32917a606ac6808aed0a4210a489682e310d5052e7f884351ff614ac89684bd0c2e3bd410e8a731fc606ac6358aed078902162ae80a880970bcc1d58085006a031c1548fe31f72176c54b82eb03be0d440148f35031e0d745c1806b00960fdc5a28890810b3fcc1798ffb010a3cd40a5862502b23bd20a5cf35049e3f8c0a58ff50be209d421e840316d2125c6218361097a0b4c32885dd0d0d093e79a843d075617e417581df04e6093c14642cf865e3bd2146cff7005210f4058877116d201547fa8fb9051a019419e8ef516be0962127caab01db02c47fa40859ff60eac179808502de3bd47c281891f7206ac07684430896093c06c854102e61032127c14309ba1d02076d14d18a602a4564854b059e03b426e80d8810b0bcc5398fe307563fec19c842f0886112c603808515563fdc2038771092e44f47dc82d310d60eea042cea31fc60ebc7fa824f14de0fcc32d808507ae32bc5b043399ff6102c8a684110a420ce41818ff686733a8c53983ab15563fd4537843a865f019410f430b8b3628d42ac416d835a05b4294430389962dac2364033862a00ca179c2f31fe6098c7fc83031fe210d462d8fb906522f4c1398c2f1fc6072c2dc8f348607054c7fc40c7840a031a179cffb1ff23fcc04181531fe10aa601a8c791fc50a4e21a8530850b01b42b641f39b960a140f9408f811e0a4a0cbc3ad032e127a14cc6c909410a4e2a781ab02e62caa047c3ad0a9e023c595428d897a2f34131426585a621aa131cff3098e3fe2128c4e916c508b6335870d066e334a113c2d31501087e06b83df08b50876091833083130c740c442118dd6189a0fac4c715b507ce21e85d8838310f4634419980ce109a0c4c52f0091052e21291331e6a3364751409780ce087c1eb85751c82025c43986470c1904ee1eb8acc823722345aa41118bc2354a023c06d018500ee015811100760fec0238eb30436138c7c9403b81ea044401882db033217cc08d821b0296202c13187d90fae1e1c677888d216630cc1588f1b1f2a2e8c67684f7097a0f448c883d507ce172c01d8561031204ea08dc5f302220b6c01880f507f6011c75a852b038233840f984bd023507060ee8e8e8333044416d83fb008e03d40f88a6f03ea00c475a852b1c9a16448998d86822300ac0e08199022107ce18e8dc2833303d41fd8047033207cc80b41fd80da06560ca870c83e717cc1fd8799080e16dc677888d19da0ecc7a184bd07ce1d120ccc0f50126404c15d85f307f61e6421285b70f9e06620e0c11101ea17cc0168573038215bc203888d1f2a3e4c78d852b069e09fc2d741c19002024c0ee8f528223044407d844d2021055e0378f5c82230fec0238ea701f7356c01685fb0ade101c4468f1a81eb01147f9807180e20f0402283fb008e3ab2067c02d0bf6030e15c859c80e301148078ff30bf607747a78251044e085c169857d1f19013603880cf008e01347e540018952000203fc56f1f1501c602383ed1fe1015e80382db0925011e0618047009b005401083a9188d011e02680c300ae011c0e080710d420ebc03f806901ea3c0203fc28d208214ac03f4071808a0a3481a404780ae0134023807101f604440ab82db00aa0aa403482b91dbd055e82380db1e0904467fd83c3077a3fd207dc04504123bfa038c1c10185015e02380c30752159421281d91b660f0a026c0c3008e03ec03880210752015c01881f1008a0ea40268ff50e4a024c3ce84bd1fee21bc7c2407180420ea402b8031004201141d48401052629c47c28d51052600c47fc8a411fee199403840fb808e030c01083a901ba2fbc01880dd00420ea45388ef50a020ca413085dd083211a441a8ab68187011c06780c3066201147e680fb1dde142c0888fd508322342088cfcf0752055c0f985f71fa610fc79690cf022107ce00a915d03fa3f4a0d1c42904bd055e07d850b1dde0ea406e8b8f08322cc421c8f2c81f700841d4844114e101c61948bd30a0233fc576872900e1030e5d085b680e721d40394047808e033c7e28021075205f47f18057802a311a023c5fb019e068c3a480e5008e03f402b404781f6068c06185fb019e1d240728021008a0ea40e081f31ff23fd41e1815723063fec2ca80471e69055e0ab8ff683e71d242fd8021075207cc023c0fd0356011a0f9c5fb00420ea42b785731dbe3c6c7c880690872460c2d341c18752159207dc1a30e9201147f985fb0042011407d41a383462a5c06e8021075207cc0d18a9701ba2ba477c8f8704ca0ae41f841a381ba068c01083a9038207ce5f78fe2838300841d48a711df201a4132853f1f0d068e43e80c3071209cc0d181b79e6a0edc7fa41a3871209cc2f786710c123c6c1db8b2482af1e5c7c28001857a000202bc71f06a20bac02b8298819f068c0ab85050752033c2fb915d2066179c331902f1b6e3e2a067c0cf034614140ab9031036e3fc400a81fd206106de16d80312066) (ReplayFast.packedGroup 6 0xe2413c827d0bf600b41c78b5f0c3601d41f3851904720fba142c5fb005a0e3c217838904e601941978eb50aa20ea47598aab056d09c600c8270809f013c7c942718bf600b41c7842f071209cc027844684c70d14456411b8aa6345c727817681870af442f40198042006406180ed884a24f454a40c3801e037463c800b0bf600ec8c180c30ae640ba061c0dd001e17ec8c1800b018615cc7a940c3801e037463c838904fa18dc39885fb00160e3c13c8273230603f407685fb071e10bc061806b04e1030e06183631f21006600c8020819f02c47b34019823600b406785fb071e0e2400c8511050a0e2413e86370e62098a00cc38904f209f40638637193200b45c185fb00321a0c4ca8074850b19a460c8e3d0ba22c2469483230e521c52138c0b11f9d098e1c4827904fa17ec016838f140e243c5848075033a0c8c389422180ca2d42067c11b019e03ee07d8f4c819f046c0678055057205960368f8a819f0594067806b074208820b2c0fb1f15011e01685fb008d046e08d80c71f123d2c7e4806b02c9046e7c48f4b0236407a076c7bd02d62ddc58480ec84b3023479740f581ea40aa06fc43501bd028e21a80a284a3131c42342498796140a11ac025004209fc108c25f04b60c541308210845b01bc124421d8bc60e62108c40f17020f6a0dbc32d08b905ce18a829e82d3039c009805882c31f94201415d8bd20842057cbf903f50086057802081a303fc128402180420574116804d006a3f8c068804c81db0c8c0db40d18baa10bc1c4827301da03443928b1106ae24920aec15d02d20574116802102e605847f883890baa09cc21780ec82c33fc40b083890baa09cc13e8279085e098c2e1868307ce146403a8c9f050906a61c4838f04e609620aec22d004206a41fd815d059a356c5e982731fc629bc09f415d87f6356c0ae80270be608743cc8330843b024c6ad815d06521e5c50b874c8353356c0b9cff1006a3f8a0aec15d006a3fa2064c0c902e502be02580ae8223011411a402180960084057c0451fdd008611680af009a08740888ffb004206a42488f3883533e1479a8db7063a3f8c7fb8275031243a477a82db10663fe402bc5f71bf1008610e8ffb045a02bc010804d00ae17ec1c4838f04e610bc13881a90aa2401a138c31d0a5e39dc0d48ff88223087411680af009a11248a680d51ab614847fd8fe31ff20c748698abb186902be0888057015e3ce42488fbe815f04447fd821d1f0a3cd4035831d0a5e11bc7ae8427106e1fb43da80af192d087602b8fb882233fec116802700ae04247408331063a05747f8806f084e1a3c0ca84a30f2e176c088415d81ea3ffa084c02708921e0427f8e70815f0574084815a80af02bc1168ffb00ae0ea420385651dea0bec79a4057809a1124645861f0f020354290854b016e0fd425e85a30912015c7f4414585d60872057c22d028a03d47fd852b17be3cd4116814504e23fec07a86bd033e128c3cb90fb19da12f401380fd0e8a1d042e2814d0a3602bc1e8427181ea3fec6ad852b06963cd20b6d0650c4105161168ff104e20a3414a861b075200ac07e87bd09b60a9c21781450e3e16c415f8fe2828b03f4154840d02da04bc09b814508c50aa61e9825b04e6111a153c4db01fa00ac8a683cd02da146c0974295803200ac4da428d9916332c3c080d50206176c2f08521178e109489987ef051a3a947f4900714324012146c74d09461e5c7f18ff9187e1a72138c5fb005a356c1c485d5069209cc21782630baa0e246a0827904fa356c01685fb0c362d7c2e28519192201d473e862f0d3209c433782fd0bde0f9c142c2390c6109c617084d90d9d098e79a82cf1d45096621780b0845b012c7f740df80d21eea048c3af046902061d680ff2111012e02580810d8e3fc421a808d1f7201bc2408bd5077d020604883fb086a3fec04085310661020604880810096040406f82851e69037e02581010122020421a83fb045a0f0c08083ad02de13a430a81ab01bd02060488ffb010205a60ee8f34814f11cc2ae408187f610d47fc8c591f7206ac011804b01fe0eb41d78259078629c47c280811fc60b6c090848b097a3fdc3a080a70cce05a2040c1ab075a1ebc3fa881308e602042278547120109660d583ad0f5e03fc669870d097a1484480817909360d142c184a701bd0956036824f8b720cdc38640919fe2012c04880bd049e012c04880bd1ff63ee418e80bd1f7203fc12885210c2a132c7fb84af1572101c2558ad9083e3bd205ec1010a9e02f2048c0911fe2012c1d78235049f3ee45828f34846b04042a78a9d19ae11542d082d08123012c11a8ff1011e0eb407f90891ff63fe47dc873705660b6c242831d00ce338c45c87071dea02443c2423580963fc411a8fe2811f04040474235804a072c13f839904b62bd443c85f506560e0c1c2855f06d6095413880e71025087e0328104824709cc091421d8bf200a45e68133052a09620c7c4c716d1053e206914d19ae300c22a4123867a17d463183b5162904861a98a2c81570c542b8404b809602ac7f884351fe6048c3e940ab831e3fec7f980dd001e0aa41318f85006a3f8c0058007095a3fdc33280ab080e2da489e8f35118e072c0908ea306460c9c0a780e7046a050c02c418f9fe61f4c06e852f0ee20c747fb8bd9031e3fe20b5c33d0bea))) (q (ReplayFast.packedGroup 6 0x3a820bdc2bd02f63c1c251825081f715341cf8cd702d603ea103c0670a4e43ba07dc66d0a9a03ec0a8819d0e1e1b0c2fe418782b23d520bdc48b05b6185478241079e5a02f47aa407983be041c817817b020e061c77e901f20560af41d484a9044a3f2c01580fd002201e418c903280f30af42548efd044a3f2c280832904d601e466181ce830f05ec083902b1dfa12a415e8186820f0a9c104817b020e3bfa08ec521062a0a1a07bc4a9057a067c21282dd095a0f74103880301ee162c27d867f023a0c7c2674187844a043e18c84a9057a067c16e84ad09160f743d1880309860b5c087867f067e1fec08e410789521a3c25486bd057a0b740cf848b07ba148c3d1880305ae043c33f833f020e061a0bdc299205e0aa414c902f053205ec0468fcb0c8a02347e582bd09161094248839705a61e9c76981651e1d05ee14c817b1f960af4022848b084a0b6c3f7827902b6019c2ba904a82f70a6415e848b084a101c16982db0f4e09e417d82b1000a05ec81842b185320eb43d78f4c84f309e425b8f0e854f082478142998532077e13680171a5a0a9c1528c8503bd0aa615e82a7833e42cc2094299808a0a6414ec425046a3bea14cc29905390a7e10b889703d10a765d280691e050a6615e848b174a109416982db00d200e43d381651e090a562ee8a6a850f19a4143428d804630e2061cf511e9e3c6c7a980c3042a3d52145caa70f010a1601181970356396c24c427984a23c42138c2511e0d09561288ef2844b08940cc40e9932602640c580e900e9094638d8a59033d093e21e8b4e816f11243c08c8b0a42152405b83050911092e12280e1027908fe157837280c740dc7c6806320710596011817a80f3001c22b879f02ca12a403c41758e2e0de40ba423b913609cc89e8c4d18a5076e64481db193508e62748228846b01a400142298cce05a42504085810a11e405442258f46438a110c3ad05c9078e15781e30d65084e21480750362029a020c04109aa3f2a0cdc4290335029e39c80a70a69066e0cd825a842306ac89d41df884a228c09f40d18a4203420eec06d00d23b5a01cc3fb051200e2017c037005e3b3a0e7c2891e99046e194811a834719840d141c185a607420dec267047e2c1a0afc22102bd00fe01f825a82f30c940d6817881eb09d407a419b84be099c192807482130114084415d8b9a05720cbc0fd032d05a6331819a8037006c0b4403b839200ea038c1c900e1063e2158018830308d400c417b81fe06f20b5c57f085902fe2ed80be82cb216c41b8c7a82c30c845144157a28e378a0a2c5bf085900be0338f2c80330064017804a82730af420b412381fe1484030403d81da067a017c02f09ad00de03580651ddd00be01e8019006e00bc5d2806b00da019419888cd0ba63b8a01ec02f007a0154036902a807b00bc01b801900aa01b401e85f90806174c83a81c11f5100f600f856f02c900be01b80190246007c01781f1087a04e40a285f5124a2b74169803d04e6103c204829d07b605848648d5705620ad418a87570ca209741ad8261039e0a2c114414580aa01940a483ab003e04e42e98ac714e23b9a09cc43d003e10246ab917904e60842091c05500d607da052c4c9055502460ab8406807301a4767403789ae02440b580190072029401b410d886e0952063c39d066e10ca052c10100da10dc333824e806f024401c816b003210f4333810116d2067c2078407097a1e8c864913d0942127464e854f09463e2c15c87c9021a00dc755403983ba006404880a5018e40ac091818f2062015401c86630bf240b43708b69097a2b8a091c43d16d2102425e84c71aae3b040ef82eb0bf2198c5704039880e44f43c38038818f024400c83ab00aa031c09c8145155640e481d843d02450516203913d0f0e00e481a41398756051455584070ba604e47c94145875619c420385d3227a1e1c09c8039207e2c940c04123824601ea063c5d31d29029600c809102d6031c0a24039844a0f5c01c80a5193905162808bd300aa05142fa8ab3001a15bc7d185f51566003428082610652199420384250ba6100c67787cf1126073c10b80e104260b4c1288fa8828b09cc130817b028a174c7d2417b9d7a10f405840c78122199400c816b018e0b0436f41458d26222c11283d7014a2852048c1a903ba0f64817816b003202440d483d9206e00640bd801902d605245af815320862da425e8431028905ee11c823b0822102c2178f0300ca0cbc091817a84771234781423995ae39142128065183a3a32113c00b0b1106a617c82d882f740f45158eb082d7174c02a8f7700d63c6a0afcf3100ce3b5207dc66d0a7a162207ac43d065d006600c802081db1ed485980f480f314840bd40618cce0a647304019803203b2023c41100f20cba00cc019008e018407d40f5a1f6013a030cf5700c203d41738f5481eb17ec0168550813710bc1c4827300ff02c47a84061805a17ec0d48f50809f0c742978cc501360ab2023c04f008a03d400c8047049600b42fd807e808f40cc0238f94809f09c402787251c2e08ec49283eb1546047c0308c830c4a11fa027c2710032013a04dc22702bd013e142809b0bf600b41c7842f071209cc03d804f16aa05ac11c83a700d60b9c7e9416b85ce3c1204dc5fb005a0e3c1c48a3d04f23c1c3de816b0a6e09bc04d825c8473) (q (ReplayFast.packedGroup 6 0x11c77e85ed205a023c04b8f4d1d5601e600a8078811b0234082902a815f01448198055045a0a247e58f4d020240ac070903105b6131c0fa823b015d03860288055045a3f2c1448f4d021e011c370824b02d2014402a822d1f960a247a6810f0be2040402387af03b617342de80e102b9043e81680470bda08ac2038eab227a005403181d105a603f40d58a9f15da10a2080c05100aa0a247a6822d1f9640cc0878101044240c2080c101075a2e3c02386670bda0b6c01181ab050a065c24c8521097a2b6c35788950e32055a087c101075a2e3c755822b20590386227835481bf011c00a813d048a0bd4070903080a3043c06f805081c70ca4680812680a310d43458eef02a2038c782808302ca0142071c68b1dde011c2f686e10be2059c01c80e302d300246588bd10335038e2f886e10cc610d46098f070a5644b425e80fd004605a45218cb3171e34040d780e282cf1a2c777843508b6155c1e3816596de3c1a0a8c68b1dde011c2f68f01020a0e741118039097a3a1c63580150381051e16186e5062d043e10480471dfe35643338435021e334c38684bd0a421284003810105ea074c777410f808e199c1d6850b007202340808f07171e3a1c1158f01021e00140a38f0505b604840d584b4828f011c080808d0471046e21a8bcb066e0e72087c3ad211100fe5e8803f04ce29340f5408f85f609d41274079847a018c01fc03f04d6068a01fc03f03dd018e1208bce808f07c403c808f008e005c1368a6b0736096c2ed8062808f01e4047804701473b7c02a839700ca3e4c06a8f1a811f023c03c83a9005612c203cc1df008e3e240518079021e037407b410f8146011c2f580b68147011c0518f88820f0e7c2a6866d1c6e335c0ce871502d6054438786c3173d028e02380a31f2103de00a835e814701e4051804701ee005476f89e90c8a3dda07bc047140603dc1d580471f26304c05b40f79dbe3e5420387710efe0bec24b8f77097a0f9478d40b79d2a08ac7c740a380f2011c0f880a301f6098405b8047020e1044205840d085e148407b8f94820f011c2368f9481f708f400a825b04ba2e5447881ee814701e402380a30822102c206842f0a4203dc7ca839f1f1903de203871b099644f4204840f08060c5464e83bb0ffe451c3f5906504be097427c870104e609842c981fb027e18f416d82d5054a181426681670cf5028e023807903e2028c05bc0b701f63e3205bc04702ca3e32051c047090e3e54203871b08da0c0c89e84090806098429087ff228e419412d825d1902453466b863b04e60c54216842f1a821d5c0fd813f0e0615842e28587193a0eec16d82170b2613e423281e90fb6051c523408f808e3e2c0238425046a3b7a03cc04700f23e2c204882301463b7a03ccf9704123b82031cccb0506312c286404783be01e404781f100c602dc2f581031742043c1308f031d623d4c13a804700f902de0318079011e011478180f7020e2ee42038cef05f63d4c3c08c8b167602dc07e8deb0859041e201840720ca0bec7a9903d1d62035450c904281ef011481b4063811e041c03c85eb03e2040c087826100c60ebc0de84a9057a05ec128831907f6015407b8065005e001c08d8f56837b0c641d58f070f3a04761cb8f04820f018c0478079020e05ec145811d04c206f208ec05508c201947a8410780f2023c031817b020e04740dec25d062a0f7208ec0dd03ca0ff2083c079011e018c15e811d03e2043c130810682f71044553840c823b12a43c080d50a423c140e68f00821f096c12e836905060a445834107857a12a40bd82a108c2122c16d8f1480c701e40478107008a067c20390b305f6018c06a8f4e820f011477f408f80f2023c08390251df609e415e817f0531041e03c83ab011e041c2f5810f140604743ce9042823b023c0878f03050e023c083810f00f23c0c2f581bd0b5a052450190430862080410f8f52821f023c087811c84030eac16585f10bd62e3c01181ab17c22bb42e0819b048618a208ec08f00f20eac08385eb14060474100879d1e09080615e84a904aa36dc783411d811e01e415e84a902fe09c2083c201204a047410081070c8a3f42143d04503123f42083c201207a01e4083822b1d610806047811d057a0804143829989523f2435290e2850f01e4047820104f205fe19487fd0aa62f4c0ce814f050205fa13cc31920510946877878b21c5043e25482bd044a043c03c420180f2023c08e84a9057a0894087c3fb021d0476781808f09520af47808a41221a0c6478288030e9a0f7408e8f0682f711840bd41f9861a07a2064c0c90221023e04790371e0601e41cb8407208612ac05e8fd08193153c59580c91539041e00a89e8811f041c0478eff080e12ac17d83dd1f9a3d3c18a80fd03f1023e03c822104020e5c0c384070956023c7e942018c023c120b2c2210cda15341cf8cd7033a05ac26f8150820f041c0b2903482f7094478b4165857a3c04245819f080e0e5c16987a305f640fc0b28f50820f041c15e819f080e42cc155831504ba09ac77f84ab05f63f346618f4e820f01e4083817b034b19b42a6839f19ae06740b58151034a1c3c36184de82f70af4814848b04a20b6c2518200820f01e40f880fb057a01e41d5817b033e100c20383972166419425582fb0556315c0838315171e097c139846b011e) (ReplayFast.packedGroup 6 0x3402e826907560a8c04c809508f6080a021c00d0756004c02180ef051e0a4402e8099012a161c23a84228087010c01083ab0bc601d40b08a2901ca0c5404e80af874a12447a9409d875a020403a826f002628a41a2809d06820d1c006800f0bca177c057869d029a2b02057c07514520d1c1a0869680b30e4c1d685e50bbe0c1c24186970b022a42021c5e30bca004c06582e30da21374028800f028202bc5fe82730bbe0164061857b0aee010a02cc14104e6003400980d9021e016206cc14104e6003c2f285df002603c406c818d02ee095c04e857f0b0a010e51c80430626043e10b813e8203070c3bb40cb801a0ea418783110dd21b9c02f40c3875a17941d585e30aaa24a42cc86d480af004c214826f00ae0972052c00d06de0dc406540818bbe178c5f68180803300642f685eb033e43ec40180c2805f0204017403f807e1414052403f821e3d4c0a4802f00323d0c010810105b20e5c28782b91e4a00fc790410f821e008433881a8821f040456b810f1e4e0f7418a8c4109563b6a087c409228e10943f780091e861c6c087831d07ba132c790852109a6068408e410f846617ac18e83dd02b6043c1578c26823b183c23640a5829204047b2831d014a3d4c1ee8f1c814b00bc010819f21660292017c055037600ba087c31d0c26312400b82d31d8e0ab4033858c820f0974262867703d104161ec80208203040402286c71eb2141412c4101820219b41ce84bd189e3cb4037808e82031b1c7a640fb87ae3f3a07cca6b030103d6096813718ca0c240fc40e19952058a06bcf4301ae3be206fc2ff1ce5034600b826d188222b407c8a8a817f08c443e84f1002a07b40c782ff04fe399a05bc509016d02f61d582270962069201ac009006902de22883230c4502be00e82e306b9028e15e8172812f00247f780312051024e03c8020811b11c4198404f80ce013a03cc1c9030205f2031cef900ca3d0a02bc3451625014601880478042002602381bb00a2015c051800880af014400480470bda015c7c48f9314060b6c7c681d5020e21e47ca84771eed015e0238057049601447c48f8f00c601e40e38f1a80c7002402385ed00a2015c1258f8f0caa3e2407d826b04c2005403186631f2a118420788f7038e102420888751e36355c205863d012e10a42178f8d05ee052c325405780a200241d58047155602dc7c440518012015c0288047011a02bc33286df018e199436f8093008a17b422480270f02322c03c84110666308c1e6861d0e321c2412e8261040e134c7e740af811a002402b8051008e02bc1cb8186815f0114665810319162cec199842d0b9a02fa046c11d00af002402b8051811a0144004817f01a23bea046c00900a205fc02385ed020e02343508a031a92038405e408d801201440bf80470bda041c04680bd0c8a3f4a046c05100120eac60980af001201440bf808d018f00bc02a408d80a200241d58c13008e05fc03c8645011a3f3a057c0471e0208ac0e38e8700f23b3a040c87903a9014604080510c7d020604080af00a2002406380df14063524070c4ab1f99037e81c8fd30312411a063c0af00a20e5c0a48009008e049407b8eb3045640fc05680f51ea902b60d58aed014e044c0cd825701590206004804703aa21e433380af0bda014406382db1a9212141598ce3095622740178fd50e6e1ab404086d703c20c5a063c009008e075443c8fd3208e0c740918a82815f002402880af017b3bfc5018f04815f0144004804703aa21e47838eef1e0a0c7424288b9024630d2028c009008e031c02880bd01be02bc8148fc90312408206fc1591e9502f600480bd018e0144068c6451f91031e06880c700a200241d580471556410481a81891f9e03f405780f71ea203d475740d18012011c2f680c700a20eac555866311ee2e942038409092e019c03287ff05ae03447e6802f1faa37443bf80230456195426184bf1d42005407d8063047a31cc130826b14a201d421484610c7a06c417b841d0836052c0dc8b2c81a3002402380af045603f407b8e8e818f014400483ab008e2aac06380bd20823f3c0cc831d0f6a034488a40c780a2002405e8ba500ce00bc04b808d84563a82028cefb0012011c1d58aab1e02023400480470bda198c02884110816103421785211e0e3bfc47b80b10e9a09cc25182f71aa50146230826104b60974139831500a1023600483ab008e2aac2f681f1017a037c063826101f602340c240df8012011c1d58aab0822102c2178f01045613ac74380971d9d031e1d58aab08c23c0202bc0470bda015a03cc5ed00f102be33180af04b60974140827b064201d416186e523d630ac0ce40af8cc617b413581470335023612d8cd504f60232004c397001202bc81840ad8bda0b0c12181e88013011c0dd81d900d2002405685f3008e17b41d4804d2306011428580391e0e3bfc01380c7000e37cc78282db19c212f43de81c4818f0ea43d740ad83be0024026805500d23a1c78080ad00d20c0416d8f04815f0024056c3a91ca6011a047c0ff018d00260ef808f0012407a04bc3ad0159023e004829c811b0e2c12982c480a3011c2f68425027e1fbc14f403f81fe08e2004c051015e002411682891f963d34194850104d6330a004cefd011a3f2c04780df1d56002407a8f4c8013011c2f682b32062304c004803e811f)))) (q (q (ReplayFast.packedGroup 6 0x2fcc22c84b8801f000401583a90022005c049400b90b20c84228400780c60152000c0010012001c07e80ff00163dec2e98fbe80170004004800701fe31445ea8031057212cc81d40078002002401080fd03ee001c000800b001e002401085d309223c6a005c0ff0012008401880fd06623b340268009004200c401a800b00de3e2c755903304360452005c00b032a00c47c5810b206500d601085f700760fb2007c0ff006a002401080fd0892332c3c08b3b020603540848a7d07ea39c42cf839507d22be4075805302620b4c0408cad06da2b9c81e8f911696410a000c00100f23f8c07e8fc501ba29ac04a4007812201e4003804b01ba29ac048800f000202563228ef88123001c004804b001e02440188007001e025c50180dd0ba610240cf8f931f2a451c297831d09a21c1438380951f21025e0188f8b049240ca007c007012e002404d802102a6025c07e800f0ba6366416c850f05762b1c5558f7e813700240d3409780021e4a003c00101fa001c7e38e030012174c7dd400780023e248058009012e09247f740018152060400580070c2603f405780370002175430f809a8003037407c80ff030203f401b809d000e002c3098f4b014a29cc4598000815f03740c08a6b01fa02ba054c18101fa03741d780a914d602be02a850b045a3f2a054c0ff0302027400580fd01ba03e4052822f05be031c13f820c814b060428480b700be09fc57a8212813b037405f82310c150256331814a808f143c023406780ce022e0dd8ef881130c7429780791fc6132c809808b0376034c77c4087833e200c87d8a6b042a3e1a040c6770ed501ae2848019046616b408385f5046618a41e48b7108a1017e0a7830b081639c42bc8144806f0064535809f018d006606e85ed00ba2a5c01b805f017a006403590211f92409409c8f8880d700b448180c680bf00dc02e8a9700be3d2c022801880bf017401b887d0bda017c75480450101017e01b805f008a12447e4405f8392017c7e68fd517660c647bb405f80ba00dc2f680dd00be408481487712049017e035802d0baa0e24481842f04e60cbc2138eff01da3c1a01bc03700ba2a5c01f842510fa17ac2378ea101f62b3201fc03f1e5900de02f805d10fa2a5c2f68037003204ec040cead1d623ad43b88ea0806f01742038425016e08bc54b80190fde391401b81e3002e398a02fc05d152e17b42f5903d1f9e3d4402f903502723e3a02fc5eb00ba17b481e8a971ea23f3c06e85dd017a410418e8b69066e132a02ec0091f8a17b4809805d017a405c18e83dd1f0d01762f5805d0012402c203913d202223dc87d85ed2026037480780f71d4e0f5c64e842f229a148463d8f8680bb00242ed8ccb1e8612447e2405b804e0ea405483cf08fa0862000d02520463e248108001204d016611f81e880af2dc4314400d801a1d6a028c2092019010e11b825c8037006c7a1403d82de00362ef8a6b0019006e21e84392031003600680810752004e03c804b1fc90036021800d00a2039c2f285e30026006c02b82e30282032c02d88ab0d99006e07390b1105a14d2006c04301ce0eb404083a9003605040a1805d00b206ac2d2800d075a0ea41d58ff1203e40ac8188031098e0bbc76689c8801b0eb40d583ab0bc60394006800f00de01441bd82ef1d9a27244ee89830d5240e401e904680b30eb4006800f0752033465185a109e5006e0738081001a003c00d850700b632dc099805900bb0294176405b801a06cc48880cc8087010c02d83970042101c2e9888d1e49016e01083ab080610943e787ef02da13d202cc00d001e0504095404380860e041c182c700860ba41c185e50bc6016402d8c0116b5016e1d6808100860144010800d001e17942ef83ab0bc60e6c18b814d00ba1a746dc805a80bb014401083ab0bc60cec02dc05f01ca01541d5806b00de108202cc0430736010c0288021075a0eac2f1805900b6017402fc00f035a0c940b8405d81ca0bbc02f837506d2055424882f880b7014402182e900b200841d585e300b6171c0c680e500ba017e12f8315015d017600785df0bc609cc1ba8c9f194612f402e813f18ee2bc202ec3ad07520eac043405b85d20e0400780c302f2462202cc5e50bbe1b8418b40438026010c02d805900be0174461405f8086096c13082af07e2008202ec2e30282032c3fc40598086096c02d801300b2017404a84ef09ba06d402f814104de01d202fc081001a003c1d4805f01120b8c1264095801a003c2f285e3012a04a409785bd0b5602ca04ac3ab00a20eb417785e301ca00842f2814106b201d48ac86d1069a0d0c08b82d30202055202ec05904c2016c02883ad0102003400785e507520eac2f1801300ba01d4126834d068605c459781770aaa171437a805f022e0464368405d801a17941d485e300260b8c0a080cb0da2137402f82170a66008202cc05b001a17941d485e3002609bc03a82e30282032c36884dd00b2017a02dc051075a00342f285df00260e341c980ef00b6025414d829700ba32e416383951841025602d80ef07260e3404a800d0bca177c00981910dc6165a04ac01301de025402d8393071a01441d685e50bbe0b1c6dc833b0d39016e0778051001a17941d585e30026027414b8247013202542c384230b7e173423a882100b61cbc366811f0d950276009804301de) (q (ReplayFast.packedGroup 6 0x3e2c16d81f3086a04842478f1b097a003c198401380060024010801180623e52003c00b000e0eb400280030012008401880111f1e3e547c880531556153c7c98f7703e613f401f8f1a802301141d68f9b1f423e740298aab0a42153c0db8f9e8017000c0048104800f000c00480210782000a002c04700070154049800700061424002801300222a5c43e800b00660104136801704c63352008c007002a09b400b860b07c60f84157801103fe006c82a4015800e005400285090006010410e8025009900560098005000e000c1c1838b171a0cac0e58040802700140038003016e08bc005860b00ce0102005c007071600142848003152e21f40688040800b001c28480050bea08cc2f5860b001609ac1e4801300ea09f4107837100c1004e2f5805716e23864233400b800e00141198509026a131433b825c800b001c284800b15ca004c002801f002a22b40c580190eaa079c157825d00370c541b9401984fa359200ac013000e007c016800b15ca000c00a8f4d00ca3c34744813b1e11005600f802d00d201b40ee8e8304463b42009c0070016004c2ed89fd04ba08bc18a80588027001c005801307160cd416980428027001c4fe800b800e002c13f821d009a075c02d400b84da000c01c81ce800f024c02a8003201a01a404580070016403a003c013002a001c001900d0a2a3f1200ac003201a01bc7e2401380323be48098f87095201e4001900d004209b428086bd202d001e003900a80170114805801b0016404c333804500064034039805d08223d0c00a806900263be413685ed002e156c5c68099006a02ec6b240158016404c333801480373f14001900d00de0a4c01e901680170114009800b0cda405c14a866b0006403421a801b202a3be462c80691f8a06ac01b806101463e1a00dc01b001619b480b82950cd6000c8068d931e8610d46ff8dfb1d4e405477c80d718b210d41ce840700f60304598858b0982082c13b8525082a1f0c6c180b48037002c14a83ad008a000c806802f0036364c3dd8ef88033000c028400b800640340058069002b000c047900c8017000c80683ad00ba3d0c0318ef880070054001809314d627e400c40038006002c0278fc50006002c00a86c7202e01dc8098b2b082211b4130806b04b501de027800300160054029854f1f89013e001800b01290006000804e80e7000408d406b80020322031c00105190186000811280bf0004114405d80020432029c00100c101360009200807f00040c9403d800216a201bc00115d900be0008b8e8053000401e40238002328a008c00100210056001900f001700540c085090b5a008c03580570015008e0118181002a03e405f8509005200dc02981a50b5a03cc088802f090e3d4c2078875007e3b4467d8f5f0e3618f403b863a806f060404f8111006d00a60c08023002a03e405f804d001601747a78029204101760318180809b008c0c0801501f200dc029804d080d014e00081810a120eac029404d9eb6057c72240238302011430f85d50712008c2178273006e01ac0674015802a0602014d03502763ab2001c003030200a400ac5db002a0062014c04d0902060407c80bf0052002c0524025804a2b940eb826b0abe01d2014c181009a017c03e80f9045e0174014405f8902060403980f9009a17e4539805f002b0054005407d830203e4026809f006e053c0058521045e0d4403e805480af08bc2fa805680fb019477d88c91e0901ce0c080b7002a060405b822f009a0eac63c80f90bc21b7c01b802900cf09fc16f8e668053053c7aa852101723d2a00ac38b00520052031c22f00bb09fc02dc1cb0156399a029c02524022b9413f81d704d6157c73382df00e901360c0861f0baa0e242178273009a052401b806b00fd01360c080230c3e00dc7964023801617ec016838b002b0b7c19a40038002024c1d5800720160054008804d202606ec0298aab202a218c01180630005014e0008093000e402c00a83ab00224044203913d01ee008c7538f43087a2fd2026c0010126001c8058015075600440a99015010e101c01180631c8900560498481000a005c00a8ea71f0e013473a80011df2404c15e82251f8a015424585c90422018a026c093009a3f140338054809b013480883d70126005c0298f4300c61a32029c093002e101c89e8c9d085e0214205404d8002024c00b83ab15564054431800300ce018c0568fc4809701141784035800a03a2019c45103010036000800c801f060425d40078002003c0038521229a10343c0842f08223d0c03c8fe317723a9c019825b04e60cbc77c8295037e02c4808403384c209b403e8ef8800f01148078007006a405c04981bb188200cc80940358002081403c8fe300ba29aa003c0351996001a024c07b0592117201acef9006a3f142f990110bc23e1c02583150091012e022900f04be097413982610112103c0399016806b17cc80885f7202a178436f9017006a060c12f40358bee178436f90170c064052007c001201a003c2ed85e10bee17cc2828fc5009a01e47f18a6b006a2f7c7a1802b03562bb4053819b0226037c12b81e901c203d201ad00d008a14147e28521018a0ca40ba88a50e29003e000900d008a403c007804d006a148429680c501c63f1201ac02b008a403c0fe8f431df201a42828fc50356016c2178a8f097a) (ReplayFast.packedGroup 4 0x30d2007c4250036101c00180091d3a003477582fb1e4a040c0078f9f097a1dfa00dc485000500660018009004200c40028fb51f66067c20182db2166419415690af09260c7479084bd001e3df200bcf811ef2131c0fa83bb05a610bc8a68a7d1ce2167c01140139d3a3a4c6f28e968023000c0188f83000600c42019065081e43243a78e9f001a3bb42488c671e4e040c7d0400b800e3e3400580030012008401d80030016002401080111f12020c7c940118022000a005c013002a14ac00584350006002401080170812100c1ce882320ea130c25f86bd07fe327422f856b1b5a36a474a80a122c9005e0058013002a155c59f80691e3600a476f4015800e3e32005c003000e002401080150016004c00280171f12000c00480210026067c87d83b901423a5200bc0030812208c295840507f600247cd8f210bee009c3cc808c8017002c00380030012008400ac0711f31002e0018013000a002401080310a5610240cf882321f610140058f9b1f623c842fb8663004e0ecc24480db097a3b9c6528cdb00521b8c1fc400b802614ac0018409104610140cf90fb15de432400480211f123c6c7c883b9004e3a5457f804a800f0054003800b008a00140018009004200c47c78f891f223e2c7c9831b00bd005600986a1000e011400180091f12))) (q (ReplayFast.packedGroup 2 0x461d58aab07b23e42007c77f04ca125a003c015000e000c00480210032000c0188409081e067c20187b3219242cc87d90650e9e003c00880131d3a3e0400e800d00023baa009c00f0006100c83a819f113243ec2049147002617cc081802b071e10bc024807b0a5e09d478c40138026005c2978de5065a) (q (ReplayFast.packedGroup 1 0x2401085d300163e2c0018007002a00140048021006210240cf840707821ecc85990fb00223ed474d801d001a3b9c00082fb1efa3c8406a800f1f35) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40924 : (runProg 6 (evenMask 217) (s40924,get4 s40924 0) p40924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s40924 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3615,Z7544,(R u1 Z14 1)⟩,⟨Z969,Z4757,Z969,Z969⟩,⟨(R Z1894 u53 53),Z5618,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2645,(R (R Z6412 u34 34) u98 98),Z2645,Z2645⟩⟩,⟨⟨Z284,Z3822,Z284,Z284⟩,⟨(R u85 Z1188 85),Z5066,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2083,Z5746,Z2083,Z2083⟩,⟨Z2978,Z6712,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1444 96),Z5257,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),Z5852,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6995 u34 34) u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z678,Z4467,Z678,Z678⟩,⟨(R u96 Z1643 96),Z5411,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),(R (R Z6130 u34 34) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,(R Z7200 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R (R Z7734 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z1002,Z4860,Z1002,Z1002⟩,⟨Z1959,Z5647,Z1959,Z1959⟩,⟨Z2672,(R (R Z6535 u34 34) u98 98),Z2672,Z2672⟩⟩,⟨⟨Z302,Z3859,Z302,Z302⟩,⟨(R u96 Z1247 96),Z5116,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2135,Z5778,Z2135,Z2135⟩,⟨Z2999,(R (R Z6783 u34 34) u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z550 75),Z4191,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u85 Z1500 85),Z5303,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2295,Z5870,Z2295,Z2295⟩,⟨(R u54 Z3175 54),(R Z7047 u74 74),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R Z745 u11 11),Z4575,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1659,Z5501,Z1659,Z1659⟩,⟨(R u112 Z2432 112),(R Z6178 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3415,(R Z7264 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z174,Z3718,(R (R Z7758 u34 34) u98 98),Z174⟩,⟨Z1029,Z4912,Z1029,Z1029⟩,⟨Z2004,Z5684,Z2004,Z2004⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R Z6564 u34 34) u98 98),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z335,Z3878,Z335,Z335⟩,⟨Z1333,Z5145,Z1333,Z1333⟩,⟨Z2197,Z5803,Z2197,Z2197⟩,⟨Z3041,Z6861,Z3041,Z3041⟩⟩,⟨⟨(R u75 Z599 75),Z4287,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1546 96),Z5345,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2330,Z5996,Z2330,Z2330⟩,⟨Z3234,Z7094,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4648,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1798,Z5551,Z1798,Z1798⟩,⟨(R u112 Z2475 112),(R Z6230 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3465,Z7409,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z192,Z3764,Z192,Z192⟩,⟨Z1095,Z4942,Z1095,Z1095⟩,⟨(R u48 Z2044 48),Z5723,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2892 u118 118),Z6620,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z377,Z4011,Z377,Z377⟩,⟨Z1395,Z5190,Z1395,Z1395⟩,⟨Z2227,Z5828,Z2227,Z2227⟩,⟨Z3080,(R Z6908 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z645,Z4387,Z645,Z645⟩,⟨(R u32 Z1579 32),Z5381,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2348,Z6066,Z2348,Z2348⟩,⟨Z3317,Z7146,Z3317,Z3317⟩⟩,⟨⟨Z926,Z4712,Z926,Z926⟩,⟨(R Z1844 u34 34),Z5576,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2512 113),Z6340,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3512,Z7477,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7551,(R u65 Z23 65)⟩,⟨Z980,Z4776,Z980,Z980⟩,⟨(R Z1919 u69 69),Z5625,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6422,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z288,Z3830,Z288,Z288⟩,⟨(R u32 Z1218 32),Z5070,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5751,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2986,Z6723,Z2986,Z2986⟩⟩,⟨⟨Z478,Z4127,Z478,Z478⟩,⟨(R u96 Z1451 96),Z5267,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),Z5857,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,Z7001,Z3141,Z3141⟩⟩,⟨⟨Z697,Z4507,Z697,Z697⟩,⟨(R u96 Z1647 96),Z5416,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),Z6138,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,(R (R (R Z7248 u34 34) u74 74) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3683,(R (R Z7740 u34 34) u98 98),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1014,Z4875,Z1014,Z1014⟩,⟨(R Z1974 u118 118),Z5651,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2676,(R (R Z6539 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨Z309,Z3863,Z309,Z309⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5125,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2146,Z5784,Z2146,Z2146⟩,⟨Z3018,(R (R Z6839 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z557 75),Z4216,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u85 Z1512 85),Z5307,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2305,(R Z5887 u74 74),Z2305,Z2305⟩,⟨Z3191,Z7068,Z3191,Z3191⟩⟩,⟨⟨(R Z749 u11 11),Z4607,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5508,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),(R (R (R Z6193 u34 34) u74 74) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3433,(R Z7270 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z180,Z3724,Z7769,Z180⟩,⟨Z1035,Z4917,Z1035,Z1035⟩,⟨Z2016,Z5698,Z2016,Z2016⟩,⟨(R u55 Z2807 55),Z6570,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z346,Z3883,Z346,Z346⟩,⟨(R Z1355 u89 89),Z5160,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2210,Z5811,Z2210,Z2210⟩,⟨Z3045,Z6886,Z3045,Z3045⟩⟩,⟨⟨Z618,Z4311,Z618,Z618⟩,⟨(R u96 Z1556 96),Z5360,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2335,Z6026,Z2335,Z2335⟩,⟨Z3260,Z7106,Z3260,Z3260⟩⟩,⟨⟨Z883,Z4676,Z883,Z883⟩,⟨Z1810,Z5558,Z1810,Z1810⟩,⟨(R u112 Z2479 112),Z6298,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3491,(R (R Z7444 u34 34) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3771,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1124 85),Z5002,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2050 48),Z5729,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),Z6642,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z382,Z4035,Z382,Z382⟩,⟨(R u75 Z1405 75),Z5203,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2231 75),Z5832,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3088,(R Z6914 u74 74),Z3088,Z3088⟩⟩,⟨⟨Z654,Z4403,Z654,Z654⟩,⟨(R u96 Z1600 96),Z5391,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z6080,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3321,Z7155,Z3321,Z3321⟩⟩,⟨⟨(R Z931 u81 81),Z4720,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1853,Z5583,Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R (R Z6364 u34 34) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3557,Z7494,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3647,(R (R Z7591 u34 34) u98 98),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z985 u81 81),Z4780,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1924,Z5634,Z1924,Z1924⟩,⟨Z2661,Z6438,Z2661,Z2661⟩⟩,⟨⟨Z292,Z3849,Z292,Z292⟩,⟨(R u96 Z1232 96),Z5077,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2116,Z5759,Z2116,Z2116⟩,⟨Z2991,Z6742,Z2991,Z2991⟩⟩,⟨⟨(R u75 Z539 75),Z4152,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1458 96),Z5281,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),Z5861,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3153 u117 117),Z7015,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z719 u74 74),Z4531,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1651 96),Z5459,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z6146,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,(R (R (R Z7254 u34 34) u74 74) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z158,Z3701,(R (R Z7746 u34 34) u98 98),Z158⟩,⟨Z1018,Z4880,Z1018,Z1018⟩,⟨Z1978,Z5667,Z1978,Z1978⟩,⟨Z2680,(R (R Z6543 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨Z316,Z3868,Z316,Z316⟩,⟨(R u25 Z1309 25),Z5132,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R Z2183 u98 98),Z5789,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6845 u34 34) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z561 75),Z4236,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u32 Z1521 32),Z5312,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,Z5958,Z2315,Z2315⟩,⟨(R Z3208 u118 118),Z7075,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u75 Z767 75),Z4627,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1770,Z5526,Z1770,Z1770⟩,⟨(R u48 Z2462 48),(R Z6200 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3439,(R Z7280 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z184,Z3741,Z7781,Z184⟩,⟨Z1039,Z4924,Z1039,Z1039⟩,⟨Z2025,Z5704,Z2025,Z2025⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6590,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z350 u69 69),Z3976,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1359 u74 74),Z5179,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2215 u11 11),Z5815,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z3049,Z6892,Z3049,Z3049⟩⟩,⟨⟨Z626,Z4339,Z626,Z626⟩,⟨(R u96 Z1561 96),Z5368,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2340,Z6042,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7131 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4691,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1815,Z5562,Z1815,Z1815⟩,⟨(R u112 Z2483 112),(R (R Z6311 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3498,(R (R Z7450 u34 34) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z247,Z3794,Z247,Z247⟩,⟨(R Z1147 u118 118),Z5053,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2064 112),Z5737,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,Z6664,Z2946,Z2946⟩⟩,⟨⟨Z392,Z4052,Z392,Z392⟩,⟨(R u32 Z1420 32),Z5227,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2235 75),Z5836,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3101,Z6939,Z3101,Z3101⟩⟩,⟨⟨(R Z665 u69 69),Z4419,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1604 96),Z5395,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),(R Z6102 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3325,Z7162,Z3325,Z3325⟩⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨(R Z1866 u98 98),Z5589,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3566,(R (R Z7523 u34 34) u98 98),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3653,Z7597,(R (R Z87 u74 74) u98 98)⟩,⟨Z990,Z4831,Z990,Z990⟩,⟨(R u54 Z1934 54),Z5643,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2668,Z6446,Z2668,Z2668⟩⟩,⟨⟨(R Z296 u69 69),Z3855,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1241 96),Z5097,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2130,Z5766,Z2130,Z2130⟩,⟨Z2995,(R Z6756 u74 74),Z2995,Z2995⟩⟩,⟨⟨(R u75 Z545 75),Z4175,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u25 Z1473 25),Z5289,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2285 112),Z5866,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,(R Z7038 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z724,Z4547,Z724,Z724⟩,⟨(R u96 Z1655 96),Z5480,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z6166,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,(R Z7258 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3708,(R (R Z7752 u34 34) u98 98),(R (R Z164 u2 2) u3 3)⟩,⟨Z1024,Z4903,Z1024,Z1024⟩,⟨(R u55 Z1993 55),Z5679,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u54 Z2754 54),(R (R Z6557 u34 34) u98 98),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R Z326 u3 3),Z3872,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u25 Z1315 25),Z5139,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R (R Z2187 u74 74) u98 98),Z5798,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3033,Z6849,Z3033,Z3033⟩⟩,⟨⟨Z565,Z4259,Z565,Z565⟩,⟨(R u32 Z1532 32),Z5336,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,Z5970,Z2326,Z2326⟩,⟨Z3224,Z7088,Z3224,Z3224⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4639,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5541,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),(R Z6212 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,(R (R Z7401 u34 34) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z188,Z3760,Z7816,Z188⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4932,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2035 48),Z5713,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 (R u54 Z2844 54) 55),Z6600,(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩⟩,⟨⟨Z356,Z3995,Z356,Z356⟩,⟨(R u25 Z1373 25),Z5186,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2223,Z5824,Z2223,Z2223⟩,⟨Z3054,Z6899,Z3054,Z3054⟩⟩,⟨⟨Z638,Z4367,Z638,Z638⟩,⟨(R u32 Z1575 32),Z5375,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R (R Z6061 u34 34) u98 98),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7137,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z922,Z4703,Z922,Z922⟩,⟨(R Z1839 u34 34),Z5568,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6322,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3505,Z7454,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z267,Z3816,Z267,Z267⟩,⟨(R u85 Z1175 85),Z5060,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2071 112),Z5742,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,Z6702,Z2965,Z2965⟩⟩,⟨⟨Z404,Z4083,Z404,Z404⟩,⟨(R u32 Z1430 32),Z5237,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),Z5848,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,(R (R Z6961 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨(R Z670 u69 69),Z4443,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1608 96),Z5405,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z6114,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3331,(R Z7193 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4742,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1870 u98 98),Z5597,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2616 113),Z6400,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3589,(R (R Z7529 u34 34) u98 98),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3616,Z7545,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z971,Z4758,Z971,Z971⟩,⟨(R Z1896 u53 53),Z5621,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2646,Z6416,Z2646,Z2646⟩⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,⟨(R Z1199 u119 119),Z5067,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2084,Z5747,Z2084,Z2084⟩,⟨Z2983,Z6713,Z2983,Z2983⟩⟩,⟨⟨Z471,Z4115,Z471,Z471⟩,⟨(R u96 Z1445 96),Z5263,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),Z5854,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6998 u34 34) u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z679,Z4496,Z679,Z679⟩,⟨(R u96 Z1644 96),Z5412,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),(R (R Z6132 u34 34) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3341,(R Z7201 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3665,(R (R Z7735 u34 34) u98 98),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1004,Z4861,Z1004,Z1004⟩,⟨(R (R Z1971 u98 98) u118 118),Z5648,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2673,(R (R Z6536 u34 34) u98 98),Z2673,Z2673⟩⟩,⟨⟨Z303,Z3860,Z303,Z303⟩,⟨Z1250,Z5120,Z1250,Z1250⟩,⟨Z2136,Z5779,Z2136,Z2136⟩,⟨Z3005,(R (R Z6796 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z551 75),Z4199,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u85 Z1501 85),Z5304,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2300,Z5871,Z2300,Z2300⟩,⟨(R u54 Z3176 54),(R Z7050 u74 74),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R Z746 u11 11),Z4579,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5503,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2433 112),(R Z6180 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3417,(R Z7265 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z177,Z3719,(R (R Z7766 u34 34) u98 98),Z177⟩,⟨Z1030,Z4913,Z1030,Z1030⟩,⟨Z2007,Z5692,Z2007,Z2007⟩,⟨(R u55 Z2795 55),(R (R Z6566 u34 34) u98 98),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z336,Z3879,Z336,Z336⟩,⟨Z1348,Z5146,Z1348,Z1348⟩,⟨Z2200,Z5805,Z2200,Z2200⟩,⟨Z3042,Z6863,Z3042,Z3042⟩⟩,⟨⟨(R u75 Z600 75),Z4291,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1547 96),Z5353,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z6008,Z2332,Z2332⟩,⟨Z3250,(R (R Z7097 u34 34) u98 98),Z3250,Z3250⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4659,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1799,Z5554,Z1799,Z1799⟩,⟨(R u112 Z2476 112),(R Z6232 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3467,Z7410,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z193,Z3765,Z193,Z193⟩,⟨(R u54 Z1113 54),Z4979,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u48 Z2045 48),Z5724,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),Z6624,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z378,Z4019,Z378,Z378⟩,⟨(R u75 Z1396 75),Z5192,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2228 75),Z5829,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3081,(R Z6909 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z647,Z4391,Z647,Z647⟩,⟨(R u32 Z1580 32),Z5386,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),Z6070,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,Z7150,Z3318,Z3318⟩⟩,⟨⟨Z927,Z4715,Z927,Z927⟩,⟨Z1850,Z5580,Z1850,Z1850⟩,⟨(R u113 Z2513 113),Z6344,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3514,(R (R Z7491 u34 34) u98 98),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R Z7588 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z981,Z4777,Z981,Z981⟩,⟨(R (R Z1920 u69 69) u117 117),Z5629,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6424,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z289,Z3842,Z289,Z289⟩,⟨(R u32 Z1219 32),Z5071,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2110,Z5752,Z2110,Z2110⟩,⟨Z2988,Z6724,Z2988,Z2988⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4135,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5269,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z5858,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3147,Z7002,Z3147,Z3147⟩⟩,⟨⟨Z705,Z4511,Z705,Z705⟩,⟨(R u96 Z1648 96),Z5417,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),Z6140,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3375,(R (R (R Z7249 u34 34) u74 74) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3694,(R (R Z7741 u34 34) u98 98),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1015,Z4877,Z1015,Z1015⟩,⟨(R (R Z1975 u98 98) u118 118),Z5652,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2677,(R (R Z6540 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨Z310,Z3864,Z310,Z310⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5126,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2157 u34 34),Z5785,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6840 u34 34) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z558 75),Z4223,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R Z1515 u89 89),Z5308,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2312,(R (R Z5914 u34 34) u98 98),Z2312,Z2312⟩,⟨(R Z3205 u118 118),Z7069,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u75 Z761 75),Z4615,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5511,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),(R (R (R Z6194 u34 34) u74 74) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3434,(R Z7271 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z181,Z3733,Z7775,Z181⟩,⟨Z1036,Z4919,Z1036,Z1036⟩,⟨Z2018,Z5699,Z2018,Z2018⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6572,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z347 u69 69),Z3885,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5161,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2211 u11 11),Z5812,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3046,Z6887,Z3046,Z3046⟩⟩,⟨⟨Z620,Z4315,Z620,Z620⟩,⟨(R u96 Z1558 96),Z5362,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2336,Z6028,Z2336,Z2336⟩,⟨(R Z3261 u119 119),(R (R Z7128 u34 34) u98 98),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z894,Z4679,Z894,Z894⟩,⟨Z1812,Z5559,Z1812,Z1812⟩,⟨(R u112 Z2480 112),Z6300,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3493,(R (R Z7445 u34 34) u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3773,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1126 85),Z5007,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2053,Z5730,Z2053,Z2053⟩,⟨(R u113 Z2933 113),Z6644,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z385,Z4039,Z385,Z385⟩,⟨(R u75 Z1406 75),Z5211,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2232,Z5833,Z2232,Z2232⟩,⟨Z3092,(R Z6915 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z656,Z4407,Z656,Z656⟩,⟨(R u96 Z1601 96),Z5392,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z6092,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3322,Z7156,Z3322,Z3322⟩⟩,⟨⟨(R Z932 u81 81),Z4723,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1854,Z5584,Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z6368,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3559,Z7499,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3649,(R (R Z7594 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R Z986 u81 81),Z4785,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u54 Z1927 54),Z5635,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2663,Z6440,Z2663,Z2663⟩⟩,⟨⟨Z293,Z3852,Z293,Z293⟩,⟨(R u96 Z1235 96),Z5078,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2121,Z5760,Z2121,Z2121⟩,⟨Z2992,(R Z6749 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R u75 Z541 75),Z4167,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1463,Z5283,Z1463,Z1463⟩,⟨(R u112 Z2279 112),Z5863,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3155 u117 117),Z7016,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z720 u74 74),Z4535,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1652 96),Z5473,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z6148,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3388,(R (R (R Z7255 u34 34) u74 74) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z159,Z3703,(R (R Z7747 u34 34) u98 98),Z159⟩,⟨Z1019,Z4882,Z1019,Z1019⟩,⟨Z1988,Z5668,Z1988,Z1988⟩,⟨(R u54 Z2748 54),(R (R Z6544 u34 34) u98 98),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z320,Z3869,Z320,Z320⟩,⟨(R u25 Z1311 25),Z5134,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨(R (R Z2184 u74 74) u98 98),Z5792,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3028,(R (R Z6846 u34 34) u98 98),Z3028,Z3028⟩⟩,⟨⟨(R u75 Z562 75),Z4239,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u32 Z1522 32),Z5330,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2316,Z5960,Z2316,Z2316⟩,⟨(R Z3210 u118 118),Z7076,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u75 Z768 75),Z4631,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1786 u51 51),Z5529,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2465 48),(R Z6204 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3445,(R Z7281 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z185,Z3756,Z7801,Z185⟩,⟨Z1040,Z4926,Z1040,Z1040⟩,⟨(R Z2027 u119 119),Z5706,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2840,Z6592,Z2840,Z2840⟩⟩,⟨⟨(R Z352 u69 69),Z3979,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1360,Z5183,Z1360,Z1360⟩,⟨Z2217,Z5816,Z2217,Z2217⟩,⟨Z3050,Z6893,Z3050,Z3050⟩⟩,⟨⟨Z627,Z4351,Z627,Z627⟩,⟨Z1572,Z5369,Z1572,Z1572⟩,⟨Z2341,Z6044,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7134 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4695,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1817,Z5563,Z1817,Z1817⟩,⟨(R u112 Z2484 112),(R (R Z6312 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3500,(R (R Z7451 u34 34) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z261,Z3800,Z261,Z261⟩,⟨Z1148,Z5056,Z1148,Z1148⟩,⟨(R u112 Z2065 112),Z5738,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,Z6668,Z2958,Z2958⟩⟩,⟨⟨Z400,Z4055,Z400,Z400⟩,⟨(R u32 Z1424 32),Z5230,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2236,Z5837,Z2236,Z2236⟩,⟨Z3103,Z6945,Z3103,Z3103⟩⟩,⟨⟨(R Z666 u69 69),Z4423,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1605 96),Z5396,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),(R Z6104 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3326,Z7170,Z3326,Z3326⟩⟩,⟨⟨Z941,Z4733,Z941,Z941⟩,⟨(R Z1867 u98 98),Z5591,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2604 113),Z6392,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3572,(R (R Z7524 u34 34) u98 98),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3656,Z7609,(R u65 Z115 65)⟩,⟨Z992,Z4848,Z992,Z992⟩,⟨(R u54 Z1940 54),Z5644,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2669,Z6448,Z2669,Z2669⟩⟩,⟨⟨(R Z297 u69 69),Z3856,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1242 96),Z5104,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2131,Z5767,Z2131,Z2131⟩,⟨Z2996,(R Z6758 u74 74),Z2996,Z2996⟩⟩,⟨⟨(R u75 Z546 75),Z4179,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u25 Z1479 25),Z5291,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u112 Z2286 112),Z5867,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u54 Z3163 54),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z738,Z4551,Z738,Z738⟩,⟨(R u96 Z1656 96),Z5482,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z6168,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,(R Z7259 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3712,(R (R Z7753 u34 34) u98 98),(R (R Z165 u2 2) u3 3)⟩,⟨Z1025,Z4904,Z1025,Z1025⟩,⟨(R u55 Z1994 55),Z5681,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R (R Z6558 u34 34) u98 98),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z332,Z3873,Z332,Z332⟩,⟨(R u25 Z1316 25),Z5141,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R (R Z2188 u74 74) u98 98),Z5799,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3035,Z6856,Z3035,Z3035⟩⟩,⟨⟨(R Z588 u11 11),Z4267,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1533 32),Z5337,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,Z5974,Z2327,Z2327⟩,⟨(R u55 Z3225 55),Z7089,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4643,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5543,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),(R Z6224 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,Z7402,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z189,Z3761,Z7817,Z189⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4934,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2038 48),Z5714,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6602,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z357,Z3999,Z357,Z357⟩,⟨(R u25 Z1375 25),Z5187,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u75 Z2224 75),Z5825,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3075,Z6900,Z3075,Z3075⟩⟩,⟨⟨(R Z641 u9 9),Z4375,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1576 32),Z5376,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,(R (R Z6062 u34 34) u98 98),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7138,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z923,Z4707,Z923,Z923⟩,⟨(R Z1840 u34 34),Z5571,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2506 113),Z6324,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,Z7460,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3818,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u85 Z1177 85),Z5061,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2073 112),Z5743,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6704,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z405,Z4088,Z405,Z405⟩,⟨(R u32 Z1431 32),Z5240,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z5849,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,(R (R Z6992 u34 34) u98 98),Z3109,Z3109⟩⟩,⟨⟨Z671,Z4455,Z671,Z671⟩,⟨(R u32 Z1628 32),Z5407,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),Z6118,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3333,(R Z7195 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4747,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1871,Z5603,Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R (R Z6409 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3595,(R (R Z7530 u34 34) u98 98),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3617,Z7546,(R u65 Z19 65)⟩,⟨Z972,Z4763,Z972,Z972⟩,⟨(R Z1897 u53 53),Z5622,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2647,Z6418,Z2647,Z2647⟩⟩,⟨⟨Z286,Z3824,Z286,Z286⟩,⟨(R u32 Z1215 32),Z5068,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5748,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2984,(R Z6714 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z472,Z4123,Z472,Z472⟩,⟨(R u96 Z1446 96),Z5265,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z5855,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6999 u34 34) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z680,Z4499,Z680,Z680⟩,⟨(R u96 Z1645 96),Z5413,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),Z6134,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3351,(R (R (R Z7205 u34 34) u74 74) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R (R Z7738 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1005,Z4863,Z1005,Z1005⟩,⟨(R Z1972 u98 98),Z5649,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2674,(R (R Z6537 u34 34) u98 98),Z2674,Z2674⟩⟩,⟨⟨Z304,Z3861,Z304,Z304⟩,⟨(R u25 Z1255 25),Z5122,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2139,Z5780,Z2139,Z2139⟩,⟨Z3006,Z6799,Z3006,Z3006⟩⟩,⟨⟨(R u75 Z554 75),Z4211,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u85 Z1506 85),Z5305,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2303,Z5872,Z2303,Z2303⟩,⟨Z3181,(R Z7051 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R Z747 u11 11),Z4583,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5505,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2434 112),(R Z6182 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3418,(R Z7266 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z178,Z3721,(R (R Z7767 u34 34) u98 98),Z178⟩,⟨Z1031,Z4915,Z1031,Z1031⟩,⟨Z2010,Z5694,Z2010,Z2010⟩,⟨(R u55 Z2796 55),(R (R Z6568 u34 34) u98 98),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,⟨Z1351,Z5147,Z1351,Z1351⟩,⟨Z2201,Z5807,Z2201,Z2201⟩,⟨Z3043,Z6866,Z3043,Z3043⟩⟩,⟨⟨(R u75 Z601 75),Z4299,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1548 96),Z5358,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,Z6020,Z2333,Z2333⟩,⟨(R Z3258 u119 119),Z7099,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4671,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1801,Z5555,Z1801,Z1801⟩,⟨(R u112 Z2477 112),Z6294,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3488,(R (R Z7413 u34 34) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u54 Z1114 54),Z4989,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2047 48),Z5726,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2924 113),Z6628,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z379,Z4027,Z379,Z379⟩,⟨(R u75 Z1403 75),Z5194,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2229,Z5830,Z2229,Z2229⟩,⟨Z3082,(R Z6910 u74 74),Z3082,Z3082⟩⟩,⟨⟨Z650,Z4395,Z650,Z650⟩,⟨(R u32 Z1582 32),Z5388,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z6074,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,Z7151,Z3319,Z3319⟩⟩,⟨⟨Z928,Z4716,Z928,Z928⟩,⟨Z1851,Z5581,Z1851,Z1851⟩,⟨(R u113 Z2518 113),Z6348,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3553,Z7492,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z7589 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R Z983 u81 81),Z4778,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5630,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6426,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z290,Z3847,Z290,Z290⟩,⟨(R u32 Z1221 32),Z5072,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2113,Z5757,Z2113,Z2113⟩,⟨Z2989,Z6728,Z2989,Z2989⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4139,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5272,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),Z5859,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3150,Z7010,Z3150,Z3150⟩⟩,⟨⟨Z706,Z4512,Z706,Z706⟩,⟨(R u96 Z1649 96),Z5436,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z6142,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3378,(R (R (R Z7250 u34 34) u74 74) u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,(R (R Z7742 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1016,Z4878,Z1016,Z1016⟩,⟨(R (R Z1976 u98 98) u118 118),Z5658,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2678,(R (R Z6541 u34 34) u98 98),Z2678,Z2678⟩⟩,⟨⟨Z314,Z3866,Z314,Z314⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5127,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2162 u34 34),Z5787,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6841 u34 34) u98 98),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z559 75),Z4228,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨Z1519,Z5309,Z1519,Z1519⟩,⟨Z2313,Z5930,Z2313,Z2313⟩,⟨(R Z3206 u118 118),(R (R Z7072 u34 34) u98 98),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u75 Z762 75),Z4619,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5513,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),(R (R (R Z6195 u34 34) u74 74) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,(R Z7272 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z182,Z3735,Z7779,Z182⟩,⟨Z1037,Z4920,Z1037,Z1037⟩,⟨Z2021,Z5700,Z2021,Z2021⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6576,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z348 u69 69),Z3886,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5164,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2212 u11 11),Z5813,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3047,Z6888,Z3047,Z3047⟩⟩,⟨⟨Z621,Z4323,Z621,Z621⟩,⟨(R u96 Z1559 96),Z5363,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,Z6030,Z2338,Z2338⟩,⟨(R Z3262 u119 119),(R (R Z7129 u34 34) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4683,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1813,Z5560,Z1813,Z1813⟩,⟨(R u112 Z2481 112),(R (R Z6309 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3495,(R (R Z7446 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3774,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1127 85),Z5028,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2058 112),Z5731,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2936 113),Z6648,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z386,Z4043,Z386,Z386⟩,⟨(R Z1408 u89 89),Z5217,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2233 75),Z5834,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3094,(R Z6916 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z660,Z4411,Z660,Z660⟩,⟨(R u96 Z1602 96),Z5393,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z6096,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3323,Z7160,Z3323,Z3323⟩⟩,⟨⟨(R Z933 u81 81),Z4727,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1864,Z5585,Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z6372,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3560,Z7500,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3651,(R (R Z7595 u34 34) u98 98),(R u65 Z64 65)⟩,⟨(R Z988 u81 81),Z4816,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1928,Z5636,Z1928,Z1928⟩,⟨Z2664,Z6442,Z2664,Z2664⟩⟩,⟨⟨(R Z294 u69 69),Z3853,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1236 96),Z5083,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2122,Z5764,Z2122,Z2122⟩,⟨Z2993,(R (R (R Z6754 u34 34) u74 74) u98 98),Z2993,Z2993⟩⟩,⟨⟨(R u75 Z542 75),Z4171,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1466,Z5286,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z5864,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3156 u117 117),Z7025,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z721,Z4536,Z721,Z721⟩,⟨(R u96 Z1653 96),Z5476,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z6160,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3392,(R (R (R Z7256 u34 34) u74 74) u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z160,Z3704,(R (R Z7748 u34 34) u98 98),Z160⟩,⟨Z1021,Z4899,Z1021,Z1021⟩,⟨(R u55 Z1989 55),Z5669,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u54 Z2749 54),(R (R Z6546 u34 34) u98 98),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R Z322 u3 3),Z3870,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u25 Z1312 25),Z5137,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R Z2185 u74 74),Z5793,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3031,(R (R Z6847 u34 34) u98 98),Z3031,Z3031⟩⟩,⟨⟨(R u75 Z563 75),Z4243,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u32 Z1523 32),Z5332,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2318,(R Z5962 u74 74),Z2318,Z2318⟩,⟨Z3211,(R (R Z7085 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z774,Z4632,Z774,Z774⟩,⟨(R Z1787 u3 3),Z5537,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2466 48),(R Z6206 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3446,(R Z7282 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z186,Z3758,Z7806,Z186⟩,⟨Z1041,Z4927,Z1041,Z1041⟩,⟨(R Z2028 u119 119),Z5707,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 (R u54 Z2841 54) 55),Z6596,(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,⟨(R u25 Z1362 25),Z5184,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2218,Z5819,Z2218,Z2218⟩,⟨Z3051,Z6894,Z3051,Z3051⟩⟩,⟨⟨Z628,Z4355,Z628,Z628⟩,⟨(R u32 Z1573 32),Z5370,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,Z6050,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7135 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z920,Z4696,Z920,Z920⟩,⟨Z1818,Z5564,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z6316,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3501,(R (R Z7452 u34 34) u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z262,Z3810,Z262,Z262⟩,⟨(R u55 Z1167 55),Z5058,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2067 112),Z5739,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,Z6670,Z2959,Z2959⟩⟩,⟨⟨Z401,Z4059,Z401,Z401⟩,⟨(R u32 Z1425 32),Z5231,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z5844,Z2242,Z2242⟩,⟨Z3104,(R (R Z6949 u34 34) u98 98),Z3104,Z3104⟩⟩,⟨⟨(R Z668 u69 69),Z4427,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1606 96),Z5399,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6110,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3327,(R Z7189 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4734,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1868 u98 98),Z5594,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2605 113),Z6396,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3575,(R (R Z7525 u34 34) u98 98),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3658,Z7611,(R u75 (R u65 Z116 65) 75)⟩,⟨Z993,Z4854,Z993,Z993⟩,⟨(R u54 Z1944 54),Z5645,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨Z2670,(R (R Z6533 u34 34) u98 98),Z2670,Z2670⟩⟩,⟨⟨(R Z298 u69 69),Z3857,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1244 96),Z5105,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2133,Z5775,Z2133,Z2133⟩,⟨Z2997,(R Z6762 u74 74),Z2997,Z2997⟩⟩,⟨⟨(R u75 Z547 75),Z4183,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u25 Z1485 25),Z5293,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2287 112),Z5868,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u54 Z3166 54),(R Z7045 u74 74),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z739,Z4559,Z739,Z739⟩,⟨(R u96 Z1657 96),Z5492,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),(R Z6174 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,(R Z7262 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z172,Z3715,(R (R Z7756 u34 34) u98 98),Z172⟩,⟨Z1027,Z4910,Z1027,Z1027⟩,⟨(R u55 Z1996 55),Z5682,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R (R Z6560 u34 34) u98 98),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z333,Z3874,Z333,Z333⟩,⟨(R u25 Z1317 25),Z5143,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨Z3037,Z6857,Z3037,Z3037⟩⟩,⟨⟨(R Z590 u11 11),Z4275,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1534 32),Z5339,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2328,(R (R Z5990 u34 34) u98 98),Z2328,Z2328⟩,⟨(R u55 Z3226 55),Z7092,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4644,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5547,Z1796,Z1796⟩,⟨(R u112 Z2473 112),(R Z6226 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3460,Z7403,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z190,Z3762,Z7820,Z190⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4935,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2039 48),Z5720,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6604,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z359,Z4003,Z359,Z359⟩,⟨(R Z1385 u11 11),Z5188,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u75 Z2225 75),Z5826,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3077,(R Z6903 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R Z643 u9 9),Z4379,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1577 32),Z5377,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2346,(R (R Z6064 u34 34) u98 98),Z2346,Z2346⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7139,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z924,Z4708,Z924,Z924⟩,⟨(R Z1841 u34 34),Z5573,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u113 Z2508 113),Z6326,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3508,Z7468,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3820,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u85 Z1185 85),Z5062,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2074 112),Z5744,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6708,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4091,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1432 32),Z5242,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z5850,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,(R (R Z6993 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z676,Z4459,Z676,Z676⟩,⟨(R u32 Z1629 32),Z5408,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),Z6120,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3335,(R Z7196 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z967,Z4749,Z967,Z967⟩,⟨Z1873,Z5610,Z1873,Z1873⟩,⟨(R Z2626 u119 119),(R (R Z6410 u34 34) u98 98),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3613,Z7532,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7550,(R u65 Z21 65)⟩,⟨Z979,Z4774,Z979,Z979⟩,⟨Z1899,Z5624,Z1899,Z1899⟩,⟨Z2648,Z6420,Z2648,Z2648⟩⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,⟨(R u32 Z1216 32),Z5069,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5749,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2985,(R (R Z6721 u34 34) u98 98),Z2985,Z2985⟩⟩,⟨⟨Z475,Z4124,Z475,Z475⟩,⟨(R u96 Z1450 96),Z5266,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),Z5856,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7000 u34 34) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z4503,Z695,Z695⟩,⟨(R u96 Z1646 96),Z5414,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),Z6136,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3357,(R (R (R Z7217 u34 34) u74 74) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R (R Z7739 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z1008,Z4874,Z1008,Z1008⟩,⟨(R (R Z1973 u98 98) u118 118),Z5650,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2675,(R (R Z6538 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨Z308,Z3862,Z308,Z308⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5123,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2142,Z5783,Z2142,Z2142⟩,⟨Z3009,(R (R Z6808 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z556 75),Z4215,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u85 Z1507 85),Z5306,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2304,Z5882,Z2304,Z2304⟩,⟨Z3190,(R Z7052 u74 74),Z3190,Z3190⟩⟩,⟨⟨Z748,Z4587,Z748,Z748⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5506,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2435 112),(R Z6184 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3420,(R Z7269 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z179,Z3722,(R (R Z7768 u34 34) u98 98),Z179⟩,⟨Z1034,Z4916,Z1034,Z1034⟩,⟨Z2014,Z5697,Z2014,Z2014⟩,⟨(R u55 Z2797 55),Z6569,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z345,Z3881,Z345,Z345⟩,⟨(R (R Z1354 u74 74) u89 89),Z5152,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2203,Z5809,Z2203,Z2203⟩,⟨Z3044,(R Z6884 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z617 u74 74),Z4303,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1549 96),Z5359,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2334,Z6024,Z2334,Z2334⟩,⟨(R Z3259 u119 119),Z7105,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4675,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1808,Z5557,Z1808,Z1808⟩,⟨(R u112 Z2478 112),Z6296,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3489,Z7414,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3769,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1122 85),Z5001,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2048 48),Z5727,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2927 113),Z6632,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z380,Z4031,Z380,Z380⟩,⟨Z1404,Z5198,Z1404,Z1404⟩,⟨(R u75 Z2230 75),Z5831,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3087,(R Z6911 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z651,Z4399,Z651,Z651⟩,⟨(R u96 Z1599 96),Z5389,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z6076,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,Z7152,Z3320,Z3320⟩⟩,⟨⟨(R Z930 u81 81),Z4719,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1852,Z5582,Z1852,Z1852⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6362 u34 34) u98 98),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3555,Z7493,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R (R Z7590 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R Z984 u81 81),Z4779,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5633,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2660,Z6428,Z2660,Z2660⟩⟩,⟨⟨Z291,Z3848,Z291,Z291⟩,⟨(R u96 Z1229 96),Z5075,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2115,Z5758,Z2115,Z2115⟩,⟨Z2990,(R (R Z6738 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4148,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z5280,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),Z5860,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3152 u117 117),Z7014,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z718 u74 74),Z4523,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1650 96),Z5453,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z6144,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3384,(R (R (R Z7251 u34 34) u74 74) u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3699,(R (R Z7745 u34 34) u98 98),Z141⟩,⟨Z1017,Z4879,Z1017,Z1017⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨Z2679,(R (R Z6542 u34 34) u98 98),Z2679,Z2679⟩⟩,⟨⟨Z315,Z3867,Z315,Z315⟩,⟨Z1307,Z5129,Z1307,Z1307⟩,⟨Z2165,Z5788,Z2165,Z2165⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6842 u34 34) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z560 75),Z4231,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u32 Z1520 32),Z5310,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,Z5956,Z2314,Z2314⟩,⟨Z3207,Z7073,Z3207,Z3207⟩⟩,⟨⟨Z765,Z4623,Z765,Z765⟩,⟨Z1765,Z5524,Z1765,Z1765⟩,⟨(R u48 Z2461 48),(R (R (R Z6196 u34 34) u74 74) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,(R Z7276 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z183,Z3739,Z7780,Z183⟩,⟨Z1038,Z4922,Z1038,Z1038⟩,⟨(R Z2024 u119 119),Z5702,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6580,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z349 u69 69),Z3975,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5173,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2214 u11 11),Z5814,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3048,(R (R Z6891 u34 34) u98 98),Z3048,Z3048⟩⟩,⟨⟨Z622,Z4335,Z622,Z622⟩,⟨(R u96 Z1560 96),Z5365,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2339,(R Z6036 u74 74),Z2339,Z2339⟩,⟨Z3264,(R (R Z7130 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4687,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1814,Z5561,Z1814,Z1814⟩,⟨(R u112 Z2482 112),(R (R Z6310 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3496,(R (R Z7447 u34 34) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3793,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u85 Z1129 85),Z5040,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2061 112),Z5733,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2942 u89 89),Z6652,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z391,Z4047,Z391,Z391⟩,⟨(R u32 Z1419 32),Z5225,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2234 75),Z5835,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3099,(R (R Z6936 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨Z663,Z4415,Z663,Z663⟩,⟨(R u96 Z1603 96),Z5394,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z6100,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3324,Z7161,Z3324,Z3324⟩⟩,⟨⟨(R Z934 u81 81),Z4731,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1865 u98 98),Z5586,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2574 u98 98) u118 118),Z6376,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3561,(R (R Z7522 u34 34) u98 98),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3652,(R (R Z7596 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z989,Z4822,Z989,Z989⟩,⟨(R u54 Z1932 54),Z5640,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2666,Z6444,Z2666,Z2666⟩⟩,⟨⟨(R Z295 u69 69),Z3854,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1238 96),Z5091,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2128,Z5765,Z2128,Z2128⟩,⟨Z2994,(R Z6755 u74 74),Z2994,Z2994⟩⟩,⟨⟨(R u75 Z544 75),Z4172,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u25 Z1472 25),Z5288,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u112 Z2281 112),Z5865,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3157 u117 117),Z7026,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z723 u74 74),Z4539,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1654 96),Z5478,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z6164,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,(R Z7257 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z161,Z3706,(R (R Z7751 u34 34) u98 98),Z161⟩,⟨Z1023,Z4900,Z1023,Z1023⟩,⟨Z1990,Z5671,Z1990,Z1990⟩,⟨(R u54 Z2750 54),(R (R Z6548 u34 34) u98 98),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R Z323 u3 3),Z3871,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u25 Z1314 25),Z5138,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨(R (R Z2186 u74 74) u98 98),Z5794,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3032,Z6848,Z3032,Z3032⟩⟩,⟨⟨(R u75 Z564 75),Z4251,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u32 Z1531 32),Z5334,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2319,(R Z5964 u74 74),Z2319,Z2319⟩,⟨(R u55 Z3222 55),Z7087,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z777,Z4635,Z777,Z777⟩,⟨(R (R Z1788 u3 3) u51 51),Z5540,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2467 48),(R Z6208 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3447,Z7398,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z187,Z3759,Z7815,Z187⟩,⟨(R u85 Z1070 85),Z4928,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2030,Z5712,Z2030,Z2030⟩,⟨(R u55 (R u54 Z2843 54) 55),Z6598,(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩⟩,⟨⟨Z354,Z3987,Z354,Z354⟩,⟨(R u25 Z1371 25),Z5185,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u75 Z2219 75),Z5823,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3052,Z6895,Z3052,Z3052⟩⟩,⟨⟨Z634,Z4363,Z634,Z634⟩,⟨(R u32 Z1574 32),Z5374,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,Z6052,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7136 u34 34) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z921,Z4699,Z921,Z921⟩,⟨Z1828,Z5565,Z1828,Z1828⟩,⟨(R u112 Z2487 112),Z6320,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3503,Z7453,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z263,Z3813,Z263,Z263⟩,⟨(R u55 Z1168 55),Z5059,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u112 Z2070 112),Z5741,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,Z6672,Z2962,Z2962⟩⟩,⟨⟨Z403,Z4071,Z403,Z403⟩,⟨(R u32 Z1426 32),Z5236,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),Z5845,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,Z6956,Z3105,Z3105⟩⟩,⟨⟨(R Z669 u69 69),Z4431,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1607 96),Z5404,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z6112,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3328,(R (R (R Z7192 u34 34) u74 74) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4741,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1869,Z5596,Z1869,Z1869⟩,⟨(R u113 Z2615 113),Z6398,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3579,(R (R Z7528 u34 34) u98 98),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3660,(R (R Z7733 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z999,Z4858,Z999,Z999⟩,⟨Z1954,Z5646,Z1954,Z1954⟩,⟨Z2671,(R (R Z6534 u34 34) u98 98),Z2671,Z2671⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨(R u96 Z1245 96),Z5115,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2134,Z5776,Z2134,Z2134⟩,⟨Z2998,(R Z6763 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u75 Z548 75),Z4187,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R Z1490 u21 21),Z5298,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2292,Z5869,Z2292,Z2292⟩,⟨(R u54 Z3167 54),(R Z7046 u74 74),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z740,Z4572,Z740,Z740⟩,⟨(R u96 Z1658 96),Z5499,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),(R Z6176 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3412,(R Z7263 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z173,Z3716,(R (R Z7757 u34 34) u98 98),Z173⟩,⟨Z1028,Z4911,Z1028,Z1028⟩,⟨Z1999,Z5683,Z1999,Z1999⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R (R Z6562 u34 34) u98 98),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨Z1327,Z5144,Z1327,Z1327⟩,⟨Z2191,Z5801,Z2191,Z2191⟩,⟨Z3038,Z6860,Z3038,Z3038⟩⟩,⟨⟨Z591,Z4283,Z591,Z591⟩,⟨(R u32 Z1535 32),Z5342,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2329,(R (R Z5992 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u55 Z3228 55),Z7093,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4647,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1797,Z5548,Z1797,Z1797⟩,⟨(R u112 Z2474 112),(R Z6228 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3462,Z7404,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z191,Z3763,Z7821,Z191⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4939,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2041 48),Z5721,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6608,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z360,Z4007,Z360,Z360⟩,⟨(R u75 Z1394 75),Z5189,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2226,Z5827,Z2226,Z2226⟩,⟨Z3078,(R (R (R Z6907 u34 34) u74 74) u98 98),Z3078,Z3078⟩⟩,⟨⟨(R Z644 u9 9),Z4383,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1578 32),Z5378,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2347,Z6065,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7144,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z925,Z4711,Z925,Z925⟩,⟨Z1843,Z5574,Z1843,Z1843⟩,⟨(R u113 Z2509 113),Z6328,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3510,Z7471,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3821,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u85 Z1186 85),Z5063,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2076 112),Z5745,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6710,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4092,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1440 96),Z5253,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z5851,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,(R (R Z6994 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z677,Z4463,Z677,Z677⟩,⟨(R u32 Z1642 32),Z5409,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),(R (R Z6129 u34 34) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3337,(R Z7199 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z968,Z4751,Z968,Z968⟩,⟨(R Z1892 u53 53),Z5613,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨Z2628,(R (R Z6411 u34 34) u98 98),Z2628,Z2628⟩,⟨Z3614,Z7539,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40924 ok40924)
