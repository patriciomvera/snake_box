import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s29151 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 131404458746023) (lf 9150422816960100646942) (lf 131404458746023) (lf 131404458746023)) (node (lf 1522263958689046594) (lf 945847192018108454) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1135041812513849524) (lf 1098960780235522070) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1171471) (lf 927836086473351212) (lf 1171471) (lf 1171471)) (node (lf 1107989974220062870) (lf 9298239972726016966702) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901705) (lf 5534653800828964536328) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345000124) (lf 1126034055449444378) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 87421443301523) (lf 6862900443329807499280) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226783) (lf 9298140911126400680014) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 5534662810227242549260) (lf 778321) (lf 778321)) (node (lf 3293467) (lf 9003074066341757288518) (lf 3293467) (lf 3293467))) (node (node (lf 1319071) (lf 8855148809891132719132) (lf 1319071) (lf 1319071)) (node (lf 14698520715) (lf 1107974028415385612) (lf 14698520715) (lf 14698520715)) (node (lf 139104396091597) (lf 7305586271203111387150) (lf 139104396091597) (lf 139104396091597)) (lf 3391829))) (node (node (node (lf 9740205152083120300036) (lf 783705504496336912) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7583703081) (lf 1134993975972691998) (lf 7583703081) (lf 7583703081)) (node (lf 1531274456747122770) (lf 141303216980018) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 136356019716278) (lf 8781695096670051434518) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 927828394321764490) (lf 1116992771199623222) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622825) (lf 918834387998048310) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 9224011622776840503304) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056881) (lf 9076743931454231822374) (lf 1056881) (lf 1056881))) (node (node (lf 84628054252200188107210760) (lf 819734305474789392) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548465) (lf 1117012562812010586) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 8781325796003048243212) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 9224435001823744327762) (lf 3424553) (lf 3424553))) (node (node (lf 12215189671) (lf 7896026204447548293148) (lf 12215189671) (lf 12215189671)) (node (lf 1679501) (lf 1157555955648282638) (lf 1679501) (lf 1679501)) (node (lf 132507192090799) (lf 7305658328797149446158) (lf 132507192090799) (lf 132507192090799)) (lf 3473761))) (node (node (node (lf 1812062219) (lf 783712101566103580) (lf 1812062219) (lf 1812062219)) (node (lf 168229171806259) (lf 1080956278002286632) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426781003847) (lf 1157552661676752978) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854496202495295672) (lf 1071947978161569818) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 114908697059465) (lf 1135019264605519939) (lf 114908697059465) (lf 114908697059465)) (node (lf 16778772667) (lf 8043699252721969889338) (lf 16778772667) (lf 16778772667)) (node (lf 6241820701) (lf 747672308289945608) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 1098987168514752562) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025421) (lf 6420178589958019465240) (lf 33537051025421) (lf 33537051025421)) (node (lf 1736908) (lf 725162012505718792) (lf 1736908) (lf 1736908)) (node (lf 1621361844068098088) (lf 8781397853597086302220) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309875)) (node (node (lf 15637881001) (lf 8043735265026314502172) (lf 15637881001) (lf 15637881001)) (node (lf 14027448463) (lf 1071939182068506646) (lf 14027448463) (lf 14027448463)) (node (lf 132507192107217) (lf 9224263827654508593166) (lf 132507192107217) (lf 132507192107217)) (lf 3309933))) (node (node (node (lf 81000834017446539126980612) (lf 963857187447791646) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65425170161715) (lf 7896026214343152943150) (lf 65425170161715) (lf 65425170161715)) (node (lf 118211661586583) (lf 1157562558757945448) (lf 118211661586583) (lf 118211661586583)) (node (lf 1130536563082215610) (lf 1107994367903711258) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 14295474329) (lf 131949851967555) (lf 14295474329) (lf 14295474329)) (node (lf 16980091061) (lf 1080966173606936634) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 8707754990291166740488) (lf 8523604059) (lf 8523604059)) (node (lf 3408145) (lf 1126029657402867762) (lf 3408145) (lf 3408145))) (node (node (lf 52231030431759) (lf 8855401009271242670104) (lf 52231030431759) (lf 52231030431759)) (node (lf 12101532535098593320968) (lf 725157614727577612) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16846282987) (lf 9076689873965052117004) (lf 16846282987) (lf 16846282987)) (lf 3227975)) (node (node (lf 15906349229) (lf 8043564129339985739806) (lf 15906349229) (lf 15906349229)) (node (lf 5436448785) (lf 127554154201114) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 1062931982679490582) (lf 66528305913909) (lf 66528305913909)) (lf 3277175)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 1071961176731410598) (lf 8043699237328807100446) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 133605092925651) (lf 1071947981584711718) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827109511223) (lf 8560181045397803286550) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 43433863667727) (lf 1135001672419401772) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639541) (lf 819754096684089396) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 9002641686692668473352) (lf 14564384969) (lf 14564384969)) (node (lf 69827243728991) (lf 1062940778772709414) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 118208171548823) (lf 7895918111459421437968) (lf 118208171548823) (lf 118208171548823)) (node (lf 516145) (lf 1080977168723214414) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 7748272099076415275020) (lf 1056857) (lf 1056857)) (node (lf 3473693) (lf 9076870049835984470086) (lf 3473693) (lf 3473693))) (node (node (lf 12148121769) (lf 6862945485923151052828) (lf 12148121769) (lf 12148121769)) (node (lf 119860593524874) (lf 88520215707662) (lf 119860593524874) (lf 119860593524874)) (node (lf 1135039063399416012) (lf 8781325797102559870990) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3359063))) (node (node (node (lf 110512261177481) (lf 954842291477438480) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702673) (lf 9150404808059149271080) (lf 11879702673) (lf 11879702673)) (node (lf 14832804051) (lf 141304022384690) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 9003074039953478221846) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 954865381221621818) (lf 1187857) (lf 1187857)) (node (lf 4228341811) (lf 954863185017077814) (lf 4228341811) (lf 4228341811)) (node (lf 138003542139091) (lf 7305586267904576503816) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162371) (lf 9076843010646034153510) (lf 3162371) (lf 3162371))) (node (node (lf 32437673631771) (lf 9297996761853464100880) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515681) (lf 1135043453995942008) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 747674506507796492) (lf 2105553) (lf 2105553)) (node (lf 3162411) (lf 9224480049914646020200) (lf 3162411) (lf 3162411))) (node (node (lf 10920724719606218145800) (lf 7527109337371195686940) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15906513101) (lf 1157562552718147598) (lf 15906513101) (lf 15906513101)) (node (lf 131957436268718) (lf 1044913185855258638) (lf 131957436268718) (lf 131957436268718)) (lf 3162467))) (node (node (node (lf 1155211) (lf 963856087936163868) (lf 1155211) (lf 1155211)) (node (lf 11363716799950966136882) (lf 8855220876281263800364) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103367511432038939215151174) (lf 1157559258746617938) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727731871803) (lf 108856349179930) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7674638256168252850312) (lf 1117005965339246659) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107771) (lf 8855364999165921312826) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 8781397851398063046664) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 1062964968028782642) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020239958028) (lf 8043492068447412797464) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12027664488512367419458) (lf 945844441561317384) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136905372803241) (lf 891789696731332620) (lf 136905372803241) (lf 136905372803241)) (lf 3424567)) (node (node (lf 1342104577880981514) (lf 981870489130188828) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 13893165199) (lf 1157559254720086038) (lf 13893165199) (lf 13893165199)) (node (lf 9445818464106941382832) (lf 9076743918260092289038) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3285391))) (node (node (node (lf 95118293049483) (lf 1134993975838007326) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633159703) (lf 8043618181331607306286) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1157560360003092588) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732019293) (lf 1071972167417741338) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 116558702772370) (lf 5829855753602429288464) (lf 116558702772370) (lf 116558702772370)) (node (lf 4228341791) (lf 918844283602698312) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 9224263824355973709832) (lf 8523604047) (lf 8523604047)) (node (lf 3522833) (lf 1126035154961088562) (lf 3522833) (lf 3522833))) (node (node (lf 105014031999119) (lf 6198817663272125448220) (lf 105014031999119) (lf 105014031999119)) (node (lf 13490512009) (lf 88520081686540) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930637) (lf 8781596011980690964492) (lf 68727060930637) (lf 68727060930637)) (lf 3457353)) (node (node (lf 3288719399) (lf 7896026205547059920926) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 130852689133594) (lf 14027448525) (lf 14027448525)) (node (lf 1675405039931916340) (lf 1125982378402201622) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3449251)))) (node (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (node (lf 1071961176664227982) (lf 8043744273325080887326) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361344659) (lf 1157560355305472038) (lf 133605361344659) (lf 133605361344659)) (node (lf 1684415537923153974) (lf 9076689879462610255894) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 87420906365067) (lf 927837185984978990) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639157) (lf 1080962875072053300) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 639585917232857096) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634747966) (lf 1125991174495420454) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 819742003801809042) (lf 7600833256674315042832) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1056825) (lf 1135023662786642004) (lf 1056825) (lf 1056825)) (node (lf 1827037) (lf 9076437672385918910476) (lf 1827037) (lf 1827037)) (node (lf 3440927) (lf 8707908153360427843666) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 9297933718055750565916) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 141296774037518) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 78068681228302) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 109962438246537) (lf 1116971880478695440) (lf 109962438246537) (lf 109962438246537)) (node (lf 16174686381) (lf 837761898123837480) (lf 16174686381) (lf 16174686381)) (node (lf 16443416787) (lf 1062958374515998790) (lf 16443416787) (lf 16443416787)) (node (lf 66528306077785) (lf 9076870023447705403414) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 44531361898505) (lf 1135009369000796218) (lf 44531361898505) (lf 44531361898505)) (node (lf 8254873651) (lf 9298140897932261146678) (lf 8254873651) (lf 8254873651)) (node (lf 16846119123) (lf 8781325793804024987656) (lf 16846119123) (lf 16846119123)) (node (lf 3227907) (lf 9076861025044543668262) (lf 3227907) (lf 3227907))) (node (node (lf 32437673615371) (lf 9298113855443775946768) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105505) (lf 141303082745889) (lf 2105505) (lf 2105505)) (node (lf 1990891) (lf 1062926485121351692) (lf 1990891) (lf 1990891)) (lf 3309867)) (node (node (lf 12416524455) (lf 8855274910680699322396) (lf 12416524455) (lf 12416524455)) (node (lf 15906480269) (lf 1157516373765963798) (lf 15906480269) (lf 15906480269)) (node (lf 1974385) (lf 1107963581577969678) (lf 1974385) (lf 1974385)) (lf 3309923))) (node (node (node (lf 24740152582149) (lf 85770363232284) (lf 24740152582149) (lf 24740152582149)) (node (lf 1548469) (lf 8043618180232095678508) (lf 1548469) (lf 1548469)) (node (lf 119311441748167) (lf 1157562557281550418) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702429936633724986) (lf 130849266090010) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14161207443) (lf 1117009263874179139) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 8043744288718243676218) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 945830694041829384) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 1126015363751493682) (lf 3293449) (lf 3293449))) (node (node (lf 17044242358287) (lf 7896026202248525037592) (lf 17044242358287) (lf 17044242358287)) (node (lf 118211393167559) (lf 1157554855733985288) (lf 118211393167559) (lf 118211393167559)) (node (lf 136355549880488) (lf 1071933684510507020) (lf 136355549880488) (lf 136355549880488)) (lf 3375425)) (node (node (lf 163831125229578) (lf 8043537107742221467678) (lf 163831125229578) (lf 163831125229578)) (node (lf 131406606491847) (lf 1157562553255018518) (lf 131406606491847) (lf 131406606491847)) (node (lf 16443662547) (lf 9076861011850404134926) (lf 16443662547) (lf 16443662547)) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 837761894164414504) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642742935) (lf 918829989951537198) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1108016361022341230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419804) (lf 1071984262045827098) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 5829873768000938803216) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 1117002667207360584) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 9076743914961557405704) (lf 14967070927) (lf 14967070927)) (node (lf 3375385) (lf 9002956972751445442630) (lf 3375385) (lf 3375385))) (node (node (lf 999903581619609750) (lf 6715326497336932417564) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 15638143177) (lf 1157540562351046668) (lf 15638143177) (lf 15638143177)) (node (lf 1639378441600868428) (lf 9224416948942327840780) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3457357)) (node (node (lf 7449600047) (lf 819742002056183838) (lf 7449600047) (lf 7449600047)) (node (lf 14027432137) (lf 135250735710234) (lf 14027432137) (lf 14027432137)) (node (lf 134706483601589) (lf 8707610882799672016918) (lf 134706483601589) (lf 134706483601589)) (lf 3187075)))) (node (node (node (node (lf 40133852209157) (lf 702640711203520528) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288703017) (lf 9150566932148176764958) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970954113170) (lf 115459526115378) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775538359) (lf 8781596017478249103382) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 96217938911371) (lf 1135002771931029550) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622761) (lf 8855337975369133785142) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 8707502788712033533960) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 8781541983078813581350) (lf 2105473) (lf 2105473))) (node (node (lf 963870386419851410) (lf 774698309201002512) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564849) (lf 1135024762298269782) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 7305586270103599759372) (lf 1826977) (lf 1826977)) (node (lf 3227943) (lf 9224416987425234813010) (lf 3227943) (lf 3227943))) (node (node (lf 161631833538599) (lf 8043564128240474112028) (lf 161631833538599) (lf 161631833538599)) (node (lf 15906513101) (lf 1157540562485264398) (lf 15906513101) (lf 15906513101)) (node (lf 69826438094895) (lf 1098956382188814350) (lf 69826438094895) (lf 69826438094895)) (lf 3318163))) (node (node (node (lf 1138699) (lf 1080947480969371672) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 8855401018067335692328) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810645) (lf 1107994370789785670) (lf 1810645) (lf 1810645)) (node (lf 136905775554793) (lf 91262820859930) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82209907429036952849072140) (lf 927853678659469379) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 137451705696443) (lf 1116992771602710582) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869901) (lf 747672307484540936) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 945864778902454322) (lf 3293443) (lf 3293443))) (node (node (lf 10404224882845128286218) (lf 6715317487938654404632) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 14295867593) (lf 137449759055994) (lf 14295867593) (lf 14295867593)) (node (lf 66528037642281) (lf 7305658327697637818380) (lf 66528037642281) (lf 66528037642281)) (lf 3457327)) (node (node (lf 128104447402121) (lf 8043681221830785957916) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920488879407095878) (lf 1157533965952270358) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 111225898279995991998988336) (lf 8707754993589701623822) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3228009))) (node (node (node (lf 42334217707533) (lf 837756396606275614) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796967) (lf 9298140892434703007788) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976631495) (lf 1157559260223012968) (lf 122609976631495) (lf 122609976631495)) (node (lf 1135045111048913082) (lf 1044943972181000218) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 12147990675) (lf 1117012562409111619) (lf 12147990675) (lf 12147990675)) (node (lf 12685107357) (lf 9298140900131284402234) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 1098953083654127624) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 1126027458379579442) (lf 3162383) (lf 3162383))) (node (node (lf 52228882915343) (lf 8043618169236979400728) (lf 52228882915343) (lf 52228882915343)) (node (lf 14362984647) (lf 1107974028146950152) (lf 14362984647) (lf 14362984647)) (node (lf 1117024664621220008) (lf 8560181039900245147660) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3506497)) (node (node (lf 11068532865974057410572) (lf 8043555122140730982430) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465229) (lf 108862456250394) (lf 5436465229) (lf 5436465229)) (node (lf 1126035163149394130) (lf 747680004065935382) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3178869))) (node (node (node (lf 918820095555379338) (lf 1116985074618228776) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107989974287311014) (lf 963865986225324078) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901719) (lf 1157560360539963508) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 1126029657402867738) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 47832447049751) (lf 7895909104260166680592) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325103) (lf 1117004866230616140) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 9076861008551869251592) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 8781695123058330501190) (lf 3490073) (lf 3490073))) (node (node (lf 270367) (lf 7600770212876601507868) (lf 270367) (lf 270367)) (node (lf 14698537165) (lf 1071945231396356108) (lf 14698537165) (lf 14698537165)) (node (lf 132507057873101) (lf 9076897039547911536652) (lf 132507057873101) (lf 132507057873101)) (lf 3227987)) (node (node (lf 97318524477583) (lf 7822257243650597011486) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 91270270042150) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 945838390623223830) (lf 139104664330421) (lf 139104664330421)) (lf 3309947))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 131403384938639) (lf 9297996769550045495326) (lf 131403384938639) (lf 131403384938639)) (node (lf 1522266157712302146) (lf 1157540564095877158) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1135043461982617780) (lf 1107967979624480790) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 25840603766799) (lf 981879282807103532) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 1080959576537169966) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 7305541231908302716936) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513899808129212) (lf 891803990382493734) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100615582834835) (lf 7379409277394614468624) (lf 100615582834835) (lf 100615582834835)) (node (lf 860289795624386718) (lf 981897976920883278) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 761945) (lf 639588114645499916) (lf 761945) (lf 761945)) (node (lf 3375389) (lf 9076861042636729712710) (lf 3375389) (lf 3375389))) (node (node (lf 1319069) (lf 9150296715071022415900) (lf 1319069) (lf 1319069)) (node (lf 15772377295) (lf 1157562552583929868) (lf 15772377295) (lf 15772377295)) (node (lf 139104396091565) (lf 7748308128972945932302) (lf 139104396091565) (lf 139104396091565)) (lf 3424597))) (node (node (node (lf 9740205152083657170948) (lf 810727102260609040) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7583703057) (lf 7379517376979811090472) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230546) (lf 141303619682354) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1117028513516011702) (lf 9076843001849941131286) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 927837190414786698) (lf 100064014393398) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1531963) (lf 7896134305132256542774) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185298) (lf 675614712641273864) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105597) (lf 9224317884044176670758) (lf 2105597) (lf 2105597))) (node (node (lf 10330573028833030774792) (lf 7527109330774125920272) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548449) (lf 9298276037806919712880) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 9002686724887965515788) (lf 1777873) (lf 1777873)) (node (lf 3457321) (lf 9003083080138081812562) (lf 3457321) (lf 3457321))) (node (node (lf 12215238823) (lf 8043600157037493141532) (lf 12215238823) (lf 12215238823)) (node (lf 15906611405) (lf 1157559254183215118) (lf 15906611405) (lf 15906611405)) (node (lf 132507191861423) (lf 7748380186566983991310) (lf 132507191861423) (lf 132507191861423)) (lf 3490145))) (node (node (node (lf 122891) (lf 819740898585133084) (lf 122891) (lf 122891)) (node (lf 1482805) (lf 1116985075021316136) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 1157554860700041298) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 1098969576328445978) (lf 2056315) (lf 2056315))) (node (node (lf 6493974569610265067656) (lf 112158642372675) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094124085) (lf 8855355991966666555450) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 7748380183268449107976) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 1107994367903711282) (lf 3449251) (lf 3449251))) (node (node (lf 51129237069837) (lf 6862900447727854010392) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 88519813054472) (lf 1630279) (lf 1630279)) (node (lf 1621357445551554600) (lf 9002758782482003574796) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3326259)) (node (node (lf 15637749897) (lf 8855419025868775440412) (lf 15637749897) (lf 15637749897)) (node (lf 131405666967751) (lf 1071945232067444758) (lf 131405666967751) (lf 131405666967751)) (node (lf 9445818464107210014928) (lf 8560235084195285319694) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3342701))) (node (node (node (lf 81000834017453136196747268) (lf 981871586225709086) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 30239992635415) (lf 9150404811357684154414) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 1157555961956515948) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 1126008766681628698) (lf 2072701) (lf 2072701))) (node (node (lf 14295670937) (lf 1135043453861691459) (lf 14295670937) (lf 14295670937)) (node (lf 12684992669) (lf 9298276008120105762874) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 8781541966586139164680) (lf 6376087583) (lf 6376087583)) (node (lf 3440913) (lf 1099009158747635762) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614550798358) (lf 963853891597418520) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14027399367) (lf 725162012774154252) (lf 14027399367) (lf 14027399367)) (node (lf 1958123) (lf 9224263826554996965388) (lf 1958123) (lf 1958123)) (lf 3260743)) (node (node (lf 15906218125) (lf 6862999530218191224862) (lf 15906218125) (lf 15906218125)) (node (lf 7583965257) (lf 141302814277658) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 1071939182068449302) (lf 68727329169461) (lf 68727329169461)) (lf 3309943)))) (node (node (node (node (lf 1196170) (lf 3359103) (lf 1196170) (lf 1196170)) (node (lf 1071953480082833550) (lf 918821193858514974) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 133605361361107) (lf 1157555957258895398) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440148023) (lf 8707754997987748134934) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9961593097067841052682) (lf 94566456254508) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825541145) (lf 8043618184630142189620) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 9076428662987640897544) (lf 16711885015) (lf 16711885015)) (node (lf 69827243663455) (lf 1071947978161668134) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 118209782161559) (lf 8043492064049366286352) (lf 118209782161559) (lf 118209782161559)) (node (lf 499769) (lf 1117005965742243918) (lf 499769) (lf 499769)) (node (lf 729121) (lf 8559928838321111941132) (lf 729121) (lf 729121)) (node (lf 3490077) (lf 9224444002425929318470) (lf 3490077) (lf 3490077))) (node (node (lf 1409192) (lf 8043537106642709839900) (lf 1409192) (lf 1409192)) (node (lf 128656686547082) (lf 141296773840910) (lf 128656686547082) (lf 128656686547082)) (node (lf 1080994218401956012) (lf 9076473702282449567758) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3424599))) (node (node (node (lf 110512261243017) (lf 963849490866397200) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 819747499614322728) (lf 16174686383) (lf 16174686383)) (node (lf 14832804051) (lf 945864784204152902) (lf 14832804051) (lf 14832804051)) (node (lf 66528440393833) (lf 9076861016248450646038) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9346855575561) (lf 981886979388497978) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341787) (lf 8855401025763917086774) (lf 4228341787) (lf 4228341787)) (node (lf 16846135515) (lf 7748308125674411048968) (lf 16846135515) (lf 16846135515)) (node (lf 3187075) (lf 9224416963235979001894) (lf 3187075) (lf 3187075))) (node (node (lf 50029859676187) (lf 837748703984304144) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105529) (lf 88520082333708) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 76969169600524) (lf 1712289) (lf 1712289)) (lf 3195179)) (node (node (lf 89464347826477860678582280) (lf 7600896313666168111132) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027432077) (lf 88520752578582) (lf 14027432077) (lf 14027432077)) (node (lf 1080995317913600174) (lf 1062927584633176078) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3195235))) (node (node (node (lf 1171595) (lf 981870486714081308) (lf 1171595) (lf 1171595)) (node (lf 1387172460931514421) (lf 9297942734051098345516) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 103367511432038939215151126) (lf 1108000967859552338) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243499579) (lf 115454224252954) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674638256168252833928) (lf 1135020364117164099) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074909) (lf 9298086856935755857978) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 9076545756577952743432) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 1071972167417741362) (lf 3383707) (lf 3383707))) (node (node (lf 14832607389) (lf 8855148807692109463576) (lf 14832607389) (lf 14832607389)) (node (lf 1468216364308684866) (lf 1157540562082611208) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 132506789159081) (lf 945832893065084940) (lf 132506789159081) (lf 132506789159081)) (lf 3506487)) (node (node (lf 163831125229612) (lf 1080949680932519964) (lf 163831125229612) (lf 163831125229612)) (node (lf 16040845519) (lf 1107974029086474262) (lf 16040845519) (lf 16040845519)) (node (lf 9445818463007429755056) (lf 9224317870850037137422) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3375473))) (node (node (node (lf 112710479093899) (lf 86869874860062) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407757334) (lf 9297996778346138517550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 1126029660020228204) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732019261) (lf 1098993765584617498) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 116560313385106) (lf 6715299469142098378768) (lf 116560313385106) (lf 116560313385106)) (node (lf 8523341883) (lf 8855401035659521736776) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 8560235080896750436360) (lf 6375989279) (lf 6375989279)) (node (lf 3277079) (lf 8560235114981610897478) (lf 3277079) (lf 3277079))) (node (node (lf 122606218043535) (lf 6346391615862070296604) (lf 122606218043535) (lf 122606218043535)) (node (lf 128107668906183) (lf 141296639819788) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930605) (lf 9076743917160580661260) (lf 68727060930605) (lf 68727060930605)) (lf 3490121)) (node (node (lf 4228243495) (lf 8043600158137004769310) (lf 4228243495) (lf 4228243495)) (node (lf 14027448521) (lf 141303216979994) (lf 14027448521) (lf 14027448521)) (node (lf 1675407238955171892) (lf 747680004871340054) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3473785)))) (node (node (node (node (lf 22541129293829) (lf 3473791) (lf 22541129293829) (lf 22541129293829)) (node (lf 1450033) (lf 8855401012569777553438) (lf 1450033) (lf 1450033)) (node (lf 981902380739747986) (lf 1157562554328760358) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1684412239320891446) (lf 9224263832052555104278) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 96216999387275) (lf 963865983540813870) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639145) (lf 8043618185729653817398) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 7305550239107557474312) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 7748524314949199642662) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 963857191877664914) (lf 7895981161854204739600) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 96718788214909369626001440) (lf 9150666042126304673878) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 675616911664529420) (lf 1827033) (lf 1827033)) (node (lf 3490079) (lf 8781695129655400267858) (lf 3490079) (lf 3490079))) (node (node (lf 1324087980348211239) (lf 774704906270769180) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12249124504285802504204) (lf 891801246435426318) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826572574799) (lf 945833992576516110) (lf 69826572574799) (lf 69826572574799)) (lf 3391835))) (node (node (node (lf 109962438312073) (lf 1134986279256612880) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879653521) (lf 7896107275837910876200) (lf 11879653521) (lf 11879653521)) (node (lf 16443449557) (lf 1157554859894734918) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950812216) (lf 9224443976037650251798) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26939175837705) (lf 102263037648954) (lf 26939175837705) (lf 26939175837705)) (node (lf 67623924949019) (lf 9150666024534118629430) (lf 67623924949019) (lf 67623924949019)) (node (lf 1126021967399051474) (lf 9002686722688942260232) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3252619) (lf 9076870032243798425638) (lf 3252619) (lf 3252619))) (node (node (lf 50029859659787) (lf 1080943083862753296) (lf 50029859659787) (lf 50029859659787)) (node (lf 9445588753034933305504) (lf 141303216980001) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1982698) (lf 1071933684510310412) (lf 1982698) (lf 1982698)) (lf 3326251)) (node (node (lf 11342766217) (lf 9150422815860589019164) (lf 11342766217) (lf 11342766217)) (node (lf 1695823) (lf 88520752775190) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 1125977980355887118) (lf 62129856946281) (lf 62129856946281)) (lf 3342691))) (node (node (node (lf 42332338626565) (lf 774706001822973982) (lf 42332338626565) (lf 42332338626565)) (node (lf 16443220149) (lf 9297996777246626889772) (lf 16443220149) (lf 16443220149)) (node (lf 135804250415303) (lf 1157554862176436328) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067229403) (lf 134148203626522) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10537345171) (lf 981902372551442499) (lf 10537345171) (lf 10537345171)) (node (lf 8389107741) (lf 9298122885732774887482) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 1044909887320375304) (lf 16980353237) (lf 16980353237)) (node (lf 3178765) (lf 1062977062656868402) (lf 3178765) (lf 3178765))) (node (node (lf 34636696870935) (lf 8855256894083166552088) (lf 34636696870935) (lf 34636696870935)) (node (lf 117661570236615) (lf 1071945231127920648) (lf 117661570236615) (lf 117661570236615)) (node (lf 131957033337000) (lf 1098955282677383180) (lf 131957033337000) (lf 131957033337000)) (lf 3408193)) (node (node (lf 1417261) (lf 6420241643651337650206) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 91270269943834) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846348531) (lf 9224434964440348983310) (lf 16846348531) (lf 16846348531)) (lf 3482023))) (node (node (node (lf 112711552868493) (lf 900812289283219496) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322663) (lf 9150512897748741242926) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 1157560360137310318) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 1126027458379579418) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 30238650343447) (lf 6346382602065745772560) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 1135017065716875336) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 9224317867551502254088) (lf 14967070879) (lf 14967070879)) (node (lf 3408153) (lf 9076743949046417866822) (lf 3408153) (lf 3408153))) (node (node (lf 999903581619609742) (lf 6862900449926877265948) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14564270217) (lf 1044923633632083980) (lf 14564270217) (lf 14564270217)) (node (lf 1639378441600868396) (lf 9076861010750892507148) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3490125)) (node (node (lf 7449468943) (lf 7379535385880762466334) (lf 7449468943) (lf 7449468943)) (node (lf 16174948557) (lf 141303753916442) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 8781397859094644441110) (lf 139104933028053) (lf 139104933028053)) (lf 3219847)))) (node (node (node (node (lf 22541666230281) (lf 711647910458277904) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 9298140884738121613342) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 141301337702450) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 9076743922658138800150) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113810124955787) (lf 95665967882286) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622745) (lf 9150485880549023481910) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278171) (lf 8781289765007005958152) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056895) (lf 9076689888258703278118) (lf 1056895) (lf 1056895))) (node (node (lf 1253401) (lf 7600842263873569800208) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 9298239996915272777818) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 7748308127873434304524) (lf 1810649) (lf 1810649)) (node (lf 3260711) (lf 8781713144053909782610) (lf 3260711) (lf 3260711))) (node (node (lf 100617059377319) (lf 6862999529118679597084) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027432077) (lf 1157552657113350158) (lf 14027432077) (lf 14027432077)) (node (lf 1648386740367253550) (lf 1107963581577773070) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3375457))) (node (node (node (lf 1006739467) (lf 1116976278525206552) (lf 1006739467) (lf 1006739467)) (node (lf 1378133375436881971) (lf 9150548923247225389096) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 2007253) (lf 1157560357452955718) (lf 2007253) (lf 2007253)) (node (lf 9445854497302812360920) (lf 891803990382395418) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 82209907429036952849072136) (lf 981896874993221699) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451705696443) (lf 1135007170112225334) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 891787497707880456) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 1044943972181000242) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033204142090) (lf 6862891440528599253016) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 14228750536) (lf 725156514947497992) (lf 14228750536) (lf 14228750536)) (node (lf 62129453998121) (lf 7748380185467472363532) (lf 62129453998121) (lf 62129453998121)) (lf 3195187)) (node (node (lf 11879653513) (lf 8043699236229295472668) (lf 11879653513) (lf 11879653513)) (node (lf 12322848423588720590862) (lf 945844442500841494) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 111225898279995991730552880) (lf 8781541969884674048014) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309929))) (node (node (node (lf 24740957888517) (lf 900806791725080606) (lf 24740957888517) (lf 24740957888517)) (node (lf 65424767508503) (lf 1080958477025542188) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068499) (lf 1108013062487457896) (lf 135804653068499) (lf 135804653068499)) (node (lf 1135045111048782010) (lf 1062958370958917658) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14295474323) (lf 119855223881795) (lf 14295474323) (lf 14295474323)) (node (lf 16980091067) (lf 981886981804605498) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 1107960283043086344) (lf 16980353181) (lf 16980353181)) (node (lf 3211535) (lf 1071986461069115442) (lf 3211535) (lf 3211535))) (node (node (lf 52231030431771) (lf 9297996766251510611992) (lf 52231030431771) (lf 52231030431771)) (node (lf 1646665) (lf 1157560353292206088) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 8707754992490189996044) (lf 16040960235) (lf 16040960235)) (lf 3522881)) (node (node (lf 11879686285) (lf 6715398556030482104350) (lf 11879686285) (lf 11879686285)) (node (lf 7583965263) (lf 141300532297754) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 82466727739414) (lf 2007157) (lf 2007157)) (lf 3277173))) (node (node (node (lf 918828891648401546) (lf 783720897659125804) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1107989974287310998) (lf 9298140893534214635566) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973401625) (lf 1157562559563251828) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245805) (lf 1108016358136594458) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1252030385236410391) (lf 8043483056850111528976) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325087) (lf 1135019264740130892) (lf 12819325087) (lf 12819325087)) (node (lf 1004422578034032798) (lf 9224434961141814099976) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522841) (lf 9076843028238220197958) (lf 3522841) (lf 3522841))) (node (node (lf 270365) (lf 7822131141761518780444) (lf 270365) (lf 270365)) (node (lf 15772278989) (lf 1157555955514064908) (lf 15772278989) (lf 15772278989)) (node (lf 132507057873069) (lf 9224479999337111142412) (lf 132507057873069) (lf 132507057873069)) (lf 3277139)) (node (node (lf 131403519221927) (lf 7896044219945569435678) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948497) (lf 141298384650278) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863572) (lf 1044917583901769750) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3342715))))) (node (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 131404458745999) (lf 837756400565698590) (lf 131404458745999) (lf 131404458745999)) (node (lf 1522266157846519874) (lf 1157552658723962918) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2023543) (lf 1125982378402398230) (lf 2023543) (lf 2023543))) (node (node (lf 43432789811215) (lf 1080958476085649452) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639543) (lf 1116988373556199470) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 7748263089678137262088) (lf 8120901657) (lf 8120901657)) (node (lf 9445872510601273245884) (lf 945847186716246054) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 118207768879251) (lf 7526983229984559317008) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 9150666037728258162766) (lf 516157) (lf 516157)) (node (lf 761937) (lf 639588116256112652) (lf 761937) (lf 761937)) (node (lf 3391773) (lf 9224434995226674561094) (lf 3391773) (lf 3391773))) (node (node (lf 1319065) (lf 9297870667660967264284) (lf 1319065) (lf 1319065)) (node (lf 14698537099) (lf 725162012908371982) (lf 14698537099) (lf 14698537099)) (node (lf 132507057627309) (lf 8559964868217642598414) (lf 132507057627309) (lf 132507057627309)) (lf 3490133))) (node (node (node (lf 92919001391241) (lf 837748700024881168) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702701) (lf 7896026211044618059816) (lf 11879702701) (lf 11879702701)) (node (lf 1531287651155116117) (lf 135250735710258) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 136356019486902) (lf 9224416954439885979670) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 927837191354318991) (lf 918836583665786938) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8254890043) (lf 9150512902146787754038) (lf 8254890043) (lf 8254890043)) (node (lf 12765696389844770185242) (lf 6124994647185017716744) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2105593) (lf 8707908129171172032550) (lf 2105593) (lf 2105593))) (node (node (lf 10268893321) (lf 8043618164838932889616) (lf 10268893321) (lf 10268893321)) (node (lf 2105533) (lf 1117024657439916144) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 9076473701182937939980) (lf 2105561) (lf 2105561)) (node (lf 3506473) (lf 9076870056433054236754) (lf 3506473) (lf 3506473))) (node (node (lf 1384489) (lf 819740902544556060) (lf 1384489) (lf 1384489)) (node (lf 14832738445) (lf 1107974028549603342) (lf 14832738445) (lf 14832738445)) (node (lf 131407411798191) (lf 891790796242960398) (lf 131407411798191) (lf 131407411798191)) (lf 3514795))) (node (node (node (lf 221195) (lf 837755297094647836) (lf 221195) (lf 221195)) (node (lf 64325255864371) (lf 1134999473530830888) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 1157555960211685458) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 1107976775717404698) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674566190327676371080) (lf 981897974504865859) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124077) (lf 9298077849736501100602) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 8560036922513145774088) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 1126008766681628722) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020239958042) (lf 7379409281792660979736) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 47834058006599) (lf 88519813251080) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598065704) (lf 9076545758776975998988) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391797)) (node (node (lf 8560118009301034123400) (lf 9150566931048665137180) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972615) (lf 1157555956185153558) (lf 14966972615) (lf 14966972615)) (node (lf 9445818464107210014896) (lf 8707809036785230168078) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3211631))) (node (node (node (lf 95117487743115) (lf 1080950779504255006) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633258023) (lf 9297978763947629002798) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068487) (lf 1157559260491448428) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732084845) (lf 1044950569250865178) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14295670941) (lf 136347898544195) (lf 14295670941) (lf 14295670941)) (node (lf 16980091053) (lf 1116994970625966138) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 9002902895471056437256) (lf 8523604055) (lf 8523604055)) (node (lf 3457297) (lf 1108016358136594482) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614550798350) (lf 1080947481909264408) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14564270279) (lf 88520081489932) (lf 14564270279) (lf 14564270279)) (node (lf 2056427) (lf 8560235083095773691916) (lf 2056427) (lf 2056427)) (lf 3293511)) (node (node (lf 1062952877965025420) (lf 8043591150937750011934) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436416017) (lf 129753177489434) (lf 5436416017) (lf 5436416017)) (node (lf 1675407239156768852) (lf 1098960780235325462) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3408249)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 1071961176731410574) (lf 8043708244528061857822) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 133605361377491) (lf 1157559255793827878) (lf 133605361377491) (lf 133605361377491)) (node (lf 69826975031351) (lf 8781541974282720559126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9961593105863934074890) (lf 900815587818102830) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639529) (lf 9297996781644673400884) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 5534662808028219293704) (lf 14564384921) (lf 14564384921)) (node (lf 69827243663423) (lf 1098969576328544294) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 100615985488019) (lf 6715371526736136437776) (lf 100615985488019) (lf 100615985488019)) (node (lf 499761) (lf 1135020364251758670) (lf 499761) (lf 499761)) (node (lf 1056849) (lf 8707502790911056789516) (lf 1056849) (lf 1056849)) (node (lf 3359007) (lf 9224471024023693590598) (lf 3359007) (lf 3359007))) (node (node (lf 1474728) (lf 6862963500321660567580) (lf 1474728) (lf 1474728)) (node (lf 128657491853450) (lf 1157516373229092878) (lf 128657491853450) (lf 128657491853450)) (node (lf 1135037413930401964) (lf 9224047654872394416142) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3490135))) (node (node (node (lf 92369178460297) (lf 981863889644314640) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879686313) (lf 8043618178033072422952) (lf 11879686313) (lf 11879686313)) (node (lf 16443416787) (lf 1157540566243360838) (lf 16443416787) (lf 16443416787)) (node (lf 66528440295513) (lf 9224434968838395494422) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 44531361898509) (lf 1080966172667043898) (lf 44531361898509) (lf 44531361898509)) (node (lf 8254906427) (lf 9150548930943806783542) (lf 8254906427) (lf 8254906427)) (node (lf 14967070931) (lf 8559964864919107715080) (lf 14967070931) (lf 14967070931)) (node (lf 3195139) (lf 8781713119864653971494) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442059) (lf 8043681215233716191248) (lf 50029725442059) (lf 50029725442059)) (node (lf 1450145) (lf 10805583898) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 891789696731136012) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244331)) (node (node (lf 10920940896786848227336) (lf 7822257242551085383708) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 15906611405) (lf 141297310711830) (lf 15906611405) (lf 15906611405)) (node (lf 131957436039342) (lf 1071934784022134798) (lf 131957436039342) (lf 131957436039342)) (lf 3228003))) (node (node (node (lf 1155085) (lf 1080949679992627228) (lf 1155085) (lf 1155085)) (node (lf 1515701) (lf 819749698637578284) (lf 1515701) (lf 1515701)) (node (lf 103367511432038939215052822) (lf 1157560358258262098) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1702429936701104186) (lf 127550328553498) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1237139) (lf 113258154016835) (lf 1237139) (lf 1237139)) (node (lf 8389107765) (lf 927843786276061242) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 9224119709167897591816) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 1098993765584617522) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853224588) (lf 6715371531134182948888) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468220762355195970) (lf 1044923633363648520) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 136904835670185) (lf 1044912086343630860) (lf 136904835670185) (lf 136904835670185)) (lf 3522871)) (node (node (lf 163830319906826) (lf 1134992876461064220) (lf 163830319906826) (lf 163830319906826)) (node (lf 14966972559) (lf 1157560354231730198) (lf 14966972559) (lf 14966972559)) (node (lf 16577896691) (lf 9224416950041839468558) (lf 16577896691) (lf 16577896691)) (lf 3408241))) (node (node (node (lf 112711552835723) (lf 774711499381112872) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107859607) (lf 837765196658720814) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1157562559026380908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366109) (lf 1108000964973576218) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 116560313417874) (lf 6862873421732043227152) (lf 116560313417874) (lf 116560313417874)) (node (lf 4228309023) (lf 9150548940839411433544) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 8707809033486695284744) (lf 8523603999) (lf 8523603999)) (node (lf 3293463) (lf 8707809067571555745862) (lf 3293463) (lf 3293463))) (node (node (lf 122608365592727) (lf 6420178592157042720796) (lf 122608365592727) (lf 122608365592727)) (node (lf 15638077641) (lf 891801246301208588) (lf 15638077641) (lf 15638077641)) (node (lf 62129722466349) (lf 9224317869750525509644) (lf 62129722466349) (lf 62129722466349)) (lf 3539273)) (node (node (lf 3154436111) (lf 8855256897381701435422) (lf 3154436111) (lf 3154436111)) (node (lf 16174948559) (lf 134151224066074) (lf 16174948559) (lf 16174948559)) (node (lf 136905641320629) (lf 7748380190965030502422) (lf 136905641320629) (lf 136905641320629)) (lf 3506553)))) (node (node (node (node (lf 40133315338245) (lf 3506559) (lf 40133315338245) (lf 40133315338245)) (node (lf 3288719405) (lf 963857190132301854) (lf 3288719405) (lf 3288719405)) (node (lf 1089988771796639890) (lf 108862456250418) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1684415537855774774) (lf 8560235088593331830806) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 96217938927759) (lf 1080959575597277230) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 9297996782744185028662) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 7748272096877392019464) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186097745982) (lf 8560181054193896308774) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 963870386017198226) (lf 8043555114444149587984) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564861) (lf 1080981566769725526) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 6124994649384040972300) (lf 1827025) (lf 1827025)) (node (lf 3522847) (lf 9003056058540317540434) (lf 3522847) (lf 3522847))) (node (node (lf 161631296618535) (lf 6862972507520915324956) (lf 161631296618535) (lf 161631296618535)) (node (lf 12249124504285802504204) (lf 1157533965415399438) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826572574767) (lf 1062927584632979470) (lf 69826572574767) (lf 69826572574767)) (lf 3440987))) (node (node (node (lf 900812294652559497) (lf 79173293465616) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686377) (lf 900812292907139112) (lf 16174686377) (lf 16174686377)) (node (lf 1777877) (lf 1157555959406379078) (lf 1777877) (lf 1777877)) (node (lf 113643749955258445145505848) (lf 9076897045045469675542) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82208726765350394861289480) (lf 1080973869248479299) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8254873627) (lf 1080963974583681078) (lf 8254873627) (lf 8254873627)) (node (lf 1810525) (lf 9076473698983914684424) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 9224471006431507546150) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 1134986279391297552) (lf 50031738740763) (lf 50031738740763)) (node (lf 581699) (lf 141303619682337) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 1098955282677186572) (lf 1908841) (lf 1908841)) (lf 3391789)) (node (node (lf 15637749927) (lf 9297996768450533867548) (lf 15637749927) (lf 15637749927)) (node (lf 61028197523471) (lf 141297310908438) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695761) (lf 7748524301755060109326) (lf 62129722695761) (lf 62129722695761)) (lf 3178857))) (node (node (node (lf 24740957921293) (lf 783713201077731358) (lf 24740957921293) (lf 24740957921293)) (node (lf 2007221) (lf 837764097147093036) (lf 2007221) (lf 2007221)) (node (lf 119311441649815) (lf 1071984265468428392) (lf 119311441649815) (lf 119311441649815)) (node (lf 138005018534075) (lf 135247849472026) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 12147957907) (lf 1080981565829988419) (lf 12147957907) (lf 12147957907)) (node (lf 12685107381) (lf 8855419042361449857082) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 1062924286098292744) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 1071984262045827122) (lf 3244301) (lf 3244301))) (node (node (lf 52228882915351) (lf 9150404799263056248856) (lf 52228882915351) (lf 52228882915351)) (node (lf 13826064583) (lf 1098966828892192776) (lf 13826064583) (lf 13826064583)) (node (lf 136355079848104) (lf 1107962482066341900) (lf 136355079848104) (lf 136355079848104)) (lf 3440961)) (node (node (lf 7315267629) (lf 6862963501421172195358) (lf 7315267629) (lf 7315267629)) (node (lf 131405532684431) (lf 10804936730) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 9003083042754686468110) (lf 16577880275) (lf 16577880275)) (lf 3506545))) (node (node (node (lf 112711552966797) (lf 918826688061136936) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968320663) (lf 9298086850338686091310) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 1126030759531855982) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 1099008059235991578) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 47830836387863) (lf 6862891436130552741904) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 954875279644983372) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 9076842994153359736840) (lf 14967038159) (lf 14967038159)) (node (lf 3424537) (lf 9224317901636362715206) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627843072142) (lf 7379409283991684235292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15638012041) (lf 1157552656979132428) (lf 15638012041) (lf 15638012041)) (node (lf 1639371844329504812) (lf 9224434963340837355532) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3457359)) (node (node (lf 61026049777679) (lf 7527109338470707314718) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 137449758998554) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 9224119716864478986262) (lf 139104933028021) (lf 139104933028021)) (lf 3244411)))) (node (node (node (node (lf 40133852274697) (lf 756683906732064784) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 981871588641816606) (lf 7583703085) (lf 7583703085)) (node (lf 64327403610195) (lf 141302814277682) (lf 64327403610195) (lf 64327403610195)) (node (lf 135805995245751) (lf 9224317875248083648534) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 113811198828687) (lf 963870381587324982) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622837) (lf 900819989488533558) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 9002650693891923230728) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056893) (lf 9224263840848648126502) (lf 1056893) (lf 1056893))) (node (node (lf 10330428900450345598984) (lf 6862999522521609830416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2105535) (lf 1080983765792981082) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 8559964867118130970636) (lf 1810641) (lf 1810641)) (node (lf 3309863) (lf 9003074072938827055186) (lf 3309863) (lf 3309863))) (node (node (lf 100067236446375) (lf 8043591149838238384156) (lf 100067236446375) (lf 100067236446375)) (node (lf 1810637) (lf 1157554856136638478) (lf 1810637) (lf 1810637)) (node (lf 1648379043718479918) (lf 1125977980355690510) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3408225))) (node (node (node (lf 1812045835) (lf 711654507528044572) (lf 1812045835) (lf 1812045835)) (node (lf 168228903354419) (lf 9298140890235679752232) (lf 168228903354419) (lf 168228903354419)) (node (lf 1761367) (lf 1157562556476244038) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 945847186716147738) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849055752) (lf 1080976068271767619) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 137451705696443) (lf 8043681238323460374586) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869853) (lf 945830694041632776) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 1062958370958917682) (lf 3326211) (lf 3326211))) (node (node (lf 10404369013426501148682) (lf 7895909108658213191704) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1671368) (lf 1157502079175065608) (lf 1671368) (lf 1671368)) (node (lf 66527500509225) (lf 8560036924712169029644) (lf 66527500509225) (lf 66527500509225)) (lf 3227955)) (node (node (lf 15637815465) (lf 918820094346887196) (lf 15637815465) (lf 15637815465)) (node (lf 14027448519) (lf 1157552657650221078) (lf 14027448519) (lf 14027448519)) (node (lf 111225898279994892218925104) (lf 9002902898769591320590) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3178861))) (node (node (node (lf 42333143932933) (lf 927828389891956766) (lf 42333143932933) (lf 42333143932933)) (node (lf 34638307680295) (lf 1135001672554086444) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631447) (lf 1157560359734657128) (lf 122609976631447) (lf 122609976631447)) (node (lf 1135045110511911098) (lf 1071965570347876378) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 14295670931) (lf 1117024657037197379) (lf 14295670931) (lf 14295670931)) (node (lf 12685058221) (lf 9150666026733141884986) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 7748524298456525225992) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1099008059235991602) (lf 3293455) (lf 3293455))) (node (node (lf 34636696838159) (lf 837753102030815256) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259986953) (lf 1125988426656464904) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 8781541968785162420236) (lf 16846266603) (lf 16846266603)) (lf 3547567)) (node (node (lf 15906250925) (lf 6862972508620426952734) (lf 15906250925) (lf 15906250925)) (node (lf 5436465169) (lf 115459526115354) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 891795194289274902) (lf 68727597867093) (lf 68727597867093)) (lf 3211639))) (node (node (node (lf 918828892453707914) (lf 837764093187670060) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1107986675685179542) (lf 981880384734838830) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120901717) (lf 1126035157578367094) (lf 8120901717) (lf 8120901717)) (node (lf 139105067180221) (lf 1126030756914511898) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1252047979033067543) (lf 702640715162943504) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819292335) (lf 9150548944137946316878) (lf 12819292335) (lf 12819292335)) (node (lf 778333) (lf 9076897037348888281096) (lf 778333) (lf 778333)) (node (lf 3244315) (lf 9224416980828165046342) (lf 3244315) (lf 3244315))) (node (node (lf 270361) (lf 7895918118056491204636) (lf 270361) (lf 270361)) (node (lf 13893214347) (lf 1098966829160628236) (lf 13893214347) (lf 13893214347)) (node (lf 139104127639757) (lf 675618011176157198) (lf 139104127639757) (lf 139104127639757)) (lf 3293523)) (node (node (lf 131403519221903) (lf 8043618172535514284062) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 891803996489564198) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 1062931982679687190) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3375485))))) (node (node (node (node (node (lf 141841429250052) (lf 3506557) (lf 141841429250052) (lf 141841429250052)) (node (lf 855780697969049742) (lf 8043681222930297585694) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410953392339) (lf 1157554857747251238) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511255) (lf 7748524306153106620438) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 43433863553039) (lf 1116987273641484332) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639449) (lf 1135002772065714222) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 8559919828922833928200) (lf 14564384981) (lf 14564384981)) (node (lf 69827243729007) (lf 1044926379994791974) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 100615985504407) (lf 7600770206279531741200) (lf 100615985504407) (lf 100615985504407)) (node (lf 516153) (lf 9298239990318203011150) (lf 516153) (lf 516153)) (node (lf 729169) (lf 7305550241306580729868) (lf 729169) (lf 729169)) (node (lf 3440925) (lf 9003083073541012045894) (lf 3440925) (lf 3440925))) (node (node (lf 1319057) (lf 711654511487467548) (lf 1319057) (lf 1319057)) (node (lf 128657491869900) (lf 1157507577135939598) (lf 128657491869900) (lf 128657491869900)) (node (lf 139104127393965) (lf 8707538820807587446798) (lf 139104127393965) (lf 139104127393965)) (lf 3539285))) (node (node (node (lf 110511187435657) (lf 918813493921603600) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702697) (lf 8855256902879259574312) (lf 11879702697) (lf 11879702697)) (node (lf 14564368595) (lf 141303753916466) (lf 14564368595) (lf 14564368595)) (node (lf 135805928128694) (lf 8781713111068560949270) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 927837191354310794) (lf 927843783054745658) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 67624059232283) (lf 927841587252805686) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853203) (lf 675614714251886600) (lf 14832853203) (lf 14832853203)) (node (lf 2105585) (lf 8781695105466144456742) (lf 2105585) (lf 2105585))) (node (node (lf 7969822190145161576584) (lf 8855274904083629555728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515697) (lf 1135039055949430896) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 9224047653772882788364) (lf 1777825) (lf 1777825)) (node (lf 3522857) (lf 9224444009022999085138) (lf 3522857) (lf 3522857))) (node (node (lf 57727112241161) (lf 7379535384781250838556) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480269) (lf 1157560353694859278) (lf 15906480269) (lf 15906480269)) (node (lf 131957436268750) (lf 945833992576712718) (lf 131957436268750) (lf 131957436268750)) (lf 3539297))) (node (node (node (lf 9597722763) (lf 918820090991370268) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299827) (lf 7600842279266732589100) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426780905495) (lf 1098993768604794962) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979451) (lf 1125991174495322138) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850316) (lf 1080977167783411779) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124061) (lf 8043708259921224646714) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 8707610875103090622472) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 1044950569250865202) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280076) (lf 7895918115857467949080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027664488512367419458) (lf 141296371384328) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136905372803273) (lf 9224119711366920847372) (lf 136905372803273) (lf 136905372803273)) (lf 3424565)) (node (node (lf 3959808045) (lf 9298140883638609985564) (lf 3959808045) (lf 3959808045)) (node (lf 16040714439) (lf 1098966829831716886) (lf 16040714439) (lf 16040714439)) (node (lf 9445818464107209818288) (lf 8781596013080202592270) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3244399))) (node (node (node (lf 112709673787531) (lf 1116979577060089886) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633258007) (lf 819750798149206062) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976533143) (lf 1108015261510713452) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727732084797) (lf 1062964968028782618) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 98966516727954) (lf 138546921832515) (lf 98966516727954) (lf 98966516727954)) (node (lf 16980091037) (lf 1135009369135480890) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 9076689871766028861448) (lf 6376054815) (lf 6376054815)) (node (lf 3490065) (lf 1126030756914511922) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550765582) (lf 1134990677437808664) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15638012103) (lf 747686058225090572) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 8707809035685718540300) (lf 1941613) (lf 1941613)) (lf 3342663)) (node (node (lf 1433647) (lf 6863008537417445982238) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 141303082745882) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768820) (lf 1107967979624284182) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3424633)))) (node (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 8043735266125826129950) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 133605092909203) (lf 1107976778603741222) (lf 133605092909203) (lf 133605092909203)) (node (lf 1684415537923154006) (lf 9002902903167637831702) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 9961593105864873598986) (lf 918829986596020270) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639513) (lf 918833288486420532) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 639585915622244360) (lf 14564368585) (lf 14564368585)) (node (lf 69826975227999) (lf 1107976775717503014) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 118209782145171) (lf 6862963493724590800912) (lf 118209782145171) (lf 118209782145171)) (node (lf 466993) (lf 1080980467258097748) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 9002650696090946486284) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408159) (lf 9224480031222948347974) (lf 3408159) (lf 3408159))) (node (node (lf 1474732) (lf 8043555121041219354652) (lf 1474732) (lf 1474732)) (node (lf 128657491869834) (lf 88520215904270) (lf 128657491869834) (lf 128657491869834)) (node (lf 1135039063399170220) (lf 747675606019424270) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3539287))) (node (node (node (lf 109961364504713) (lf 1080943082922860560) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879686289) (lf 9297996775047603634216) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 1157552660871446598) (lf 1745107) (lf 1745107)) (node (lf 66528440295481) (lf 9003083047152732979222) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 26939175854089) (lf 1116994970222878778) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959840795) (lf 963870384271835190) (lf 3959840795) (lf 3959840795)) (node (lf 16846151899) (lf 8707538817509052563464) (lf 16846151899) (lf 16846151899)) (node (lf 3219847) (lf 9003074048749571244070) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 918813497277120528) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105521) (lf 141302814277665) (lf 2105521) (lf 2105521)) (node (lf 2900034) (lf 945832893064888332) (lf 2900034) (lf 2900034)) (lf 3260715)) (node (node (lf 11879653543) (lf 8043618171436002656284) (lf 11879653543) (lf 11879653543)) (node (lf 14832738445) (lf 747686058896179222) (lf 14832738445) (lf 14832738445)) (node (lf 131407344681134) (lf 1098956382189010958) (lf 131407344681134) (lf 131407344681134)) (lf 3260771))) (node (node (node (lf 15944059559941) (lf 1116978477548462108) (lf 15944059559941) (lf 15944059559941)) (node (lf 16443187381) (lf 7527109346167288709164) (lf 16443187381) (lf 16443187381)) (node (lf 103367511432038389123694614) (lf 1126015366369067090) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1702428837122097210) (lf 129749620244506) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1728659) (lf 1080980466318344259) (lf 1728659) (lf 1728659)) (node (lf 4094009373) (lf 8043735281518988918842) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 891787497708077064) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 1108000964973576242) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 7895990173451506008088) (lf 1302559) (lf 1302559)) (node (lf 1468220762757849154) (lf 1157552656710696968) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 136355549880520) (lf 1062926485121548300) (lf 136355549880520) (lf 136355549880520)) (lf 3350935)) (node (node (lf 163831125213194) (lf 6862945487022662680606) (lf 163831125213194) (lf 163831125213194)) (node (lf 16040714383) (lf 1125988427595989014) (lf 16040714383) (lf 16040714383)) (node (lf 16846332147) (lf 8781713106670514438158) (lf 16846332147) (lf 16846332147)) (lf 3441009))) (node (node (node (lf 95118293082253) (lf 783718698635870248) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802102669479) (lf 9298077843139431333934) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1157559260625666158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366077) (lf 1126015363751493658) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 116560313417880) (lf 7895891089861657165840) (lf 116560313417880) (lf 116560313417880)) (node (lf 8523341879) (lf 1080973870188331080) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 8781596009781667708936) (lf 14967070935) (lf 14967070935)) (node (lf 3326231) (lf 8781596043866528170054) (lf 3326231) (lf 3326231))) (node (node (lf 999887088878010510) (lf 6641539521041959993372) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14027399305) (lf 945844441829752844) (lf 14027399305) (lf 14027399305)) (node (lf 68726792233005) (lf 9076842996352382992396) (lf 68726792233005) (lf 68726792233005)) (lf 3391821)) (node (node (lf 7449468967) (lf 9150404802561591132190) (lf 7449468967) (lf 7449468967)) (node (lf 14027448465) (lf 141303619682330) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 8560036930209727168534) (lf 139104664576213) (lf 139104664576213)) (lf 3539321)))) (node (node (node (node (lf 22541666164741) (lf 3539327) (lf 22541666164741) (lf 22541666164741)) (node (lf 3288719377) (lf 8855419026968287068190) (lf 3288719377) (lf 3288719377)) (node (lf 1089990970819895442) (lf 141300532297778) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 136905775538391) (lf 8707809041183276679190) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 113811198713999) (lf 1116988373153112110) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622839) (lf 837769594705231926) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 8559928836122088685576) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711701987074490430) (lf 8707755006783841157158) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 963870386419859607) (lf 9297933711458680799248) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564857) (lf 9298276023513268551766) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 675616913275142156) (lf 2105567) (lf 2105567)) (node (lf 3211559) (lf 9076843034835289964626) (lf 3211559) (lf 3211559))) (node (node (lf 161631833489447) (lf 7600842270470639566876) (lf 161631833489447) (lf 161631833489447)) (node (lf 1712333) (lf 945844441963970574) (lf 1712333) (lf 1712333)) (node (lf 62129856700463) (lf 1071934784021938190) (lf 62129856700463) (lf 62129856700463)) (lf 3490139))) (node (node (node (lf 900812294652559497) (lf 783709902542848024) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686353) (lf 918826691416653864) (lf 16174686353) (lf 16174686353)) (node (lf 16443482325) (lf 1157559257941311558) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955257345633878072) (lf 9224480004834669281302) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82209907356971112272592904) (lf 1117002666804314179) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12752224443) (lf 9298276005921082507318) (lf 12752224443) (lf 12752224443)) (node (lf 6241869909) (lf 9224047651573859532808) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 9224480013630762303526) (lf 3285391) (lf 3285391))) (node (node (lf 50031738707979) (lf 5829873772398985314328) (lf 50031738707979) (lf 50031738707979)) (node (lf 680003) (lf 134151224172660) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 747674507313201164) (lf 66528037642313) (lf 66528037642313)) (lf 3506477)) (node (node (lf 128104984289447) (lf 837755301054070812) (lf 128104984289447) (lf 128104984289447)) (node (lf 61029271330831) (lf 891801246972297238) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129722695729) (lf 8560181040999756775438) (lf 62129722695729) (lf 62129722695729)) (lf 3211625))) (node (node (node (lf 42333143965709) (lf 819741998096760862) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 918828890439909420) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1157555961688080488) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135045111048913114) (lf 945864778902454298) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 14295441555) (lf 1080983764853276739) (lf 14295441555) (lf 14295441555)) (node (lf 12685107373) (lf 9150566947541339553850) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 1071931485487251464) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 1108013059601662002) (lf 3293453) (lf 3293453))) (node (node (lf 34636696870927) (lf 819738703521300504) (lf 34636696870927) (lf 34636696870927)) (node (lf 14362935495) (lf 1157559253780561928) (lf 14362935495) (lf 14362935495)) (node (lf 1117024664621220008) (lf 7748524300655548481548) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473729)) (node (node (lf 7315234829) (lf 7895981169550786134046) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092566125265038) (lf 17247387674) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 9224443971639603740686) (lf 16846315731) (lf 16846315731)) (lf 3539313))) (node (node (node (lf 774704907479523466) (lf 1080956277062393896) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 855785096552431766) (lf 9150548926545760272430) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973401673) (lf 1157562559160598638) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 1108015258624950298) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 47832447000599) (lf 7600761199080276983824) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 1080976069211586636) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 9224416946743304585224) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 8707908146763358076998) (lf 3473689) (lf 3473689))) (node (node (lf 1318945) (lf 7526983236581629083676) (lf 1318945) (lf 1318945)) (node (lf 8560262142083443769480) (lf 1157554856002420748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639378441399271468) (lf 9003083041655174840332) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3195219)) (node (node (lf 91277957943850287122137102) (lf 7600896314765679738910) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948553) (lf 141304022384666) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 891795194289471510) (lf 136905641074869) (lf 136905641074869)) (lf 3277179)))) (node (node (node (node (lf 40134926082057) (lf 774698305241579536) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670225) (lf 1080950780444147742) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045651) (lf 141303082745906) (lf 64327672045651) (lf 64327672045651)) (node (lf 136356019716310) (lf 8707908120375079010326) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 783713206245908618) (lf 1080963973643788342) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416524441) (lf 7896125297933001785398) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195859) (lf 9076437670186895654920) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056889) (lf 8781596026274342125606) (lf 1056889) (lf 1056889))) (node (node (lf 10330573028833030774806) (lf 7896026197850478526480) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548473) (lf 9298276025712291807322) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 8707538819708075819020) (lf 2105565) (lf 2105565)) (node (lf 3326247) (lf 9076861049233799479378) (lf 3326247) (lf 3326247))) (node (node (lf 11678318759) (lf 6863008536317934354460) (lf 11678318759) (lf 11678318759)) (node (lf 1941709) (lf 1071945231530573838) (lf 1941709) (lf 1941709)) (node (lf 1648386740299874350) (lf 747675606824828942) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3440993))) (node (node (node (lf 106507) (lf 774704902311346204) (lf 106507) (lf 106507)) (node (lf 168229171789875) (lf 981877086199955496) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426915254355) (lf 1044950573076250706) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854497302006923448) (lf 1062940778772611098) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 79724190736521) (lf 1117004865827602499) (lf 79724190736521) (lf 79724190736521)) (node (lf 16778756283) (lf 900822188511789114) (lf 16778756283) (lf 16778756283)) (node (lf 8389369941) (lf 1071931485487054856) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 1071965570347876402) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 8043483061248158040088) (lf 1286173) (lf 1286173)) (node (lf 1736904) (lf 1157503178686709768) (lf 1736904) (lf 1736904)) (node (lf 1621361844068098120) (lf 8707610877302113878028) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3277107)) (node (node (lf 12416524425) (lf 8043708243428550230044) (lf 12416524425) (lf 12416524425)) (node (lf 16040730831) (lf 1157554856673509398) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107241) (lf 9076689875064563744782) (lf 132507192107241) (lf 132507192107241)) (lf 3244397))) (node (node (node (lf 42334217805837) (lf 954849988058832926) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680279) (lf 6863008546213539004462) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804116164807) (lf 1126027460996972648) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 1098987168514752538) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147990681) (lf 1135039055815114819) (lf 12147990681) (lf 12147990681)) (node (lf 12685058205) (lf 9298239979323086733370) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 8560181037701221892104) (lf 6376087639) (lf 6376087639)) (node (lf 3375377) (lf 1108015258624950322) (lf 3375377) (lf 3375377))) (node (node (lf 52231030431767) (lf 918817895323631640) (lf 52231030431767) (lf 52231030431767)) (node (lf 99135754527527676485877768) (lf 1157562552315494408) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941739) (lf 9002902897670079692812) (lf 1941739) (lf 1941739)) (lf 3211591)) (node (node (lf 12684992653) (lf 7895990176750040891422) (lf 12684992653) (lf 12684992653)) (node (lf 7583965261) (lf 141301337702426) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 945838390623027222) (lf 68727597867061) (lf 68727597867061)) (lf 3252619))) (node (node (node (lf 918828892453732493) (lf 918828887084392492) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9076653869361651826838) (lf 9150666020136072118318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 1157562559697469558) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131228) (lf 1108019656671526938) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1252047979033116695) (lf 6420178585559972954128) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819292319) (lf 963883578411368526) (lf 12819292319) (lf 12819292319)) (node (lf 778329) (lf 9224479997138087886856) (lf 778329) (lf 778329)) (node (lf 3277083) (lf 8781713137456840015942) (lf 3277083) (lf 3277083))) (node (node (lf 270353) (lf 8043492070646436053020) (lf 270353) (lf 270353)) (node (lf 15772377293) (lf 1157559254048997388) (lf 15772377293) (lf 15772377293)) (node (lf 130307900154029) (lf 675618012786769934) (lf 130307900154029) (lf 130307900154029)) (lf 3342675)) (node (node (lf 105015105872015) (lf 8855274911780210950174) (lf 105015105872015) (lf 105015105872015)) (node (lf 12470404365078758056002) (lf 1157533967026012198) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1117027414004367540) (lf 1071939182068645910) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p29151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aa37dc6c90df540de40186c30f06109281ac14d134940ce3608781084940c635386a31ef3157c7bc502f983a0ac4630502d8d4a1a8c815c2550bf940a655384eb13e1409e2638148a04b31ec1588c22a03f033c066901ea047147c1988325029940860668170a03f2f2462485250a2e30dc2368443155d40765d1852906620cbc5ab80c90156248280dc325063a100c15d501998c607bc603501785623dc280ac4050e3f001c3bd87c90d691b363f886cc8cab1c7c32a834ca027098c53344cf899e0532808c5490c81403e80782c9058a2642807c98d05a226d2806c3130c6a402e7f087549fbf3f7c0a44fed8a2e3fb2804c31d0a2e05ca803c50f0d26202c3cd50058d821d1412550038336081a800c5cf0a653ffe11281e49ffb0fac2788ff50a5a0de47fdc48f0681172e35383f70b953fe628b851906653fde35385ca9feb132426583409fe71d4c1894f378a5e3cdc0e64ff18b6616727ebcfd706253fbe2e6862082df06040b74fed87ae3fae2b185a89fd3174c30f4fe78d921e9a7f2c19b04ed3f8e2c8820c9fc31b0c3f34fdf8a1e1c14400879c9fbb036c0054fdb8306136403a814c8f4720043c047738d8e1e8c287473785a2130c2b781d9072a1cdc3d287729fb30c4c34b8fd78ea2202e406880a9fab01ac1a04fd390021d127e8c4950c7d3f3e17b82f903453f3628a851d09651bf63ef86fc9f9711f42124fc98a9a19027e3c55d0b153f160c28fa90a4a0cca7e1c54d0bf53f060a4824b0e0e1fa43a34fbf8ba614ca7dec04900ed3eee2ae85329f73135c3424fb78092002a7dac2f7056d3ece1268fb183620632249c0e7092603b27d7c7c90e5d3eb60e981cc8927124c7d44fab830a125c0934fa9830a049a3fcc2f905791c06000813d0c9e1c043cc87f89f4f0b4c7d14fa5819e002a34bc69b0d2d3e8e34e84c7062605243a98fa190021c127cfc6a10b763e7618987d10fa61d5a7cdc5d508313e6640087cc9f2f1de47cac7df0fe93e4e39487bd8fe21ef27c8c1cd0d571ca435587bd0aed3e3e35587bd0ae13e3612a818e960f1c5c0ca47ab8f5614ba375c7c90dd529be35386a3161a16545834a498d4629245374f87865e0c742b182089f0314a4198832f00e6031a7b9c7990ec93dbe0228f691e891ac635880068e671a9c3528f728d7f1afc3994f698e623d9e00386b98d761ae2357c6bf0e3d195635f8766880719542b081910d4e1a9435184030ba6195c32c8f690b4e187c310849905460ecc21e8257078e3d9c1208f710e7630b435783350ebe0d3a7b3cc1b182e0cdc7b746db8fe61b6a201c6550ac21a9c20185a694cf3d9c0cc4403863a19542b086a3064a100c5334f47866a1a9c352854f0aa20d6c0d2834b032a1d943cc871c88070ecc7a38655093212c41e383791f020cd47c68c4d08061abc3af8f8688071ddc201841b06813e3619a85610d4e09942d481e703321c7435d87651f0f0d2c1ad833c9f0330b461d8f8117b52ace35386a50a7614f45594f85866e3e127b9c53b0a7a2c4a7a3c6550ac21a8c192831d1e8e306c2eb8f729e8f309c32a8f8b1e8e12647c34f8b8ac23e2635385a69f0f0cdc1d983c7182e3e162208f6f869e10147a8c75f0fe61dda7a3c6550ac21a8c192831d14cd19563518325063a159432a8a67856e1972354c6a9000d1ebe79c81ca8cab19547b784990aca0644197831d183608247a38c21066e0644352832b063a174c61382790a5e07bc3d78a670d6e1dec7a884049ec70e841a04b4b866e100a55bc3370bbe177411f88a30805297e3cc877c913b1f243bd46559ede145c0c8852506560c747ba85cf0ba6195413c8ab717be3134624826514be11ac44e8f6294bf31341328c4503220c741958279065e2d2c1e4820f173207d41578a5e969731341328191063a0cac13c835503221a94197832b06d20d9c5a58c41038a18ac0d38a289f070d9c2a74ab7956e2fbc63c8f81866e3d8e1578f6a956f3d8c0c8831d065609e455b4f7f83de073255bc499156e1adc3d783370a5d2ade19b86a50d461cfc3bd823d156e100a533c3370d4a07bc2978a6714c61ebc30386b70ef6101238bc52f0e2e1fcc3d54f7d819a002a7bcc39f0b113d8e7b1833709323de42018f7b8ef61adc7af4f79883603341a08f778702002a7bac5651e8f1a8c7a34f73856e19627b8c337080a0904451c77d0f321d02450c0cd0231227635283371142228c44e860718993dbe2b28f6d8d46175c7a3cf470cb13d8e1328f629ed709947abc52f1eae09027b4c6a506560c7430f862108c609da55bc5e10bc62ada7b3c7170d5e1cec1204f65847a1cec3578717032d3d8e1318bcc9ec309941204f5f8f5e14ba7aec0cf1eb91b4e3f886d29ebb10bc0764f5b8d4a1a8c21885fa9eb314bc11f8f578f5e3d563e4873e9ea710bc1a04f518c163d3e3068a849497182c5854a498d4e1a8c5258a489e9b1cac35787170329117e352845f0c3d3d2e63982651841292e35386a30ada15bc5404a49949615a45244f49808e002a7a3c325063a0ada7a2c04503a13d0e297834f1e831eac79fc7f30ebd3cf62978f3703a11cb63ef872c8d671acc79dc7ad0a5d3ce62978f378e5a3cd63ef87ac9e671cac798c7f30e2d2f160f78bc49e5f01140f781d09e5b07bc62b43ff887a0ffa795cc4503de300a1ffc33707fd) (ReplayFast.packedGroup 6 0x1a9457c86a315f614a4198832f0e8e24bc064804700de26f403e84c705a6062454782890f9b05ec7e0406f8ab21c9c3518afb0d4e2bdc03787cc8e8f1c9c3518afb0d4e2bdc3a3818914ae15ac12a8c648e8f1a9c57b83e7044605fc2ac804d0d4a2be43518afb0d322a3c166828902ba257c12587450e8e1b0436186e10ea61c1c05c8313134a409c4de49a581021a94351833101c240243018a0b02ae2fba0aec6a515f2121414486a315f60b343538af707ce088c0bf8559009a1a6428b8331063a092c3a286c10dc21bcc3a980b9023e0c4c04080f102ba05d450545598e4e0cbc19281e50ab1248624281228ab315643538af70e4e1a8c57d87cd94ae15ac7c68c648ab31a9457c86a715ee248429b8ae90a7228dc4d2892f0e4e1a8c57d85df0bba2a3c57a818914ae15643e649a58a520cc419780290195248639386a515f21a8c57d86a715ee24845478a89153a06244d28a57137a15ac63280e50bba2bd254ec727065e0c940f2818a9513248412a8a8e934b248454789a50e4e1a8c57d86a715ee14a4198832f0312070c52b80cb0ab224ba526c6a70d4a06d42a84921934a1c9c3528af90d462bec353832b063a090c2ef892118ca17f460f85cd0aa231a40da8a2b9456301a490c6a315f61c9c3538af7065e0c944904a2b84f2099404a49a5864a1c9c19786a715ee1a8c57d8c53124315ac0f28a568ef71cfc3bd823d0c1610023d4c7a90a5d1f3e51b85390aa231623e6c0e513791db638288010de51da636287d08e4f1a8c353855f0b11156609f81d30ad6015403f8b7682bf070c2ab40958d4e2ad404a8a9d07c61a9455c85370d462aec2ac8a4d0ad61a6410e85bd0fa21b143d087570f9e1b0c37a8aa9206231942ef8a891662255c147817d0f9a1204072811f02be26922acc6a7156a1a9455c8095153a14dc81886a315761da42ef8a890e4e2a842b48c530d4e1a940c485588e4f24843528ab90d462aec3b485df15122cc44ab828f0d4e2ad404a8a9d0a6e12041f1818906c228ac3b68221035a1b2439347698d4a2ae45988957051e2aa43538ab5012a2a7429b848107c640c43518abb0d32319431b85690fd62a84362876906c224865988957012a2a74007801d20762482598c7cd0d4e2ad43528ab9012a2a7429b84810d462aec34c8b3101c62a245a8c2cd051218dc80287e496631f343528ab90d462aec2ef80e315112aa621d87cd812a0cfa3b7c6a70d4a153a04ad0310d4a2ae43538ab50d462aec80e8aa10ad2025455485dd20a6319204ac52916a2003c292809506ee14d43538ab5203a2a841ef86a3157615a426186a515721a64198832f203e01341ca876f0ee21b0436287cd100a16f418682230cf224842ef80c915122a9e06e8f48812b40c43538ab50d462aec80e8aa10ad22cc41ef84c316a2003c3528ab90d320cbc195831d06ce314c29c8a2b038a068c80f804d154e0e54819876f0d821b843ce87cd0a1e025449082231fc602e204ac52906620cbc0648097012a40a280fd01d15422d44007852906620cbc065903512412a9e3538ab50d462aec80e8aa10ad22d4400790310a520cc41978009008e40245f380c9173a27c44908151010a2efc55383510231407619c86a7156a1a9455c901d145614e414686a315761a6455485dd08fa12fc80f501da0621a94351901d2096319419c905384aa180a825c6a515721a8c55d85dd06722aa2823c0dd001540ce3528ab9090a255c06b800aa03b1a8c55d90530d4a2ae434c83391552177423e84bf203a14d480fc63720661f9280ec6a315760ce455484bf0d4a2ae423e85dd0d4e2ad45a8800f0ad6293481d892107ce05fc818869906620cbc1958325038a06240d18a890c060b3462c85b318de080c0f28ba3203a01d44d28bef20123f7c0ac89f096a340c43528ab90d4e2ad43518abb208e14e4515901f16a215ac2b48a4d1542062419c8a890c06177c5ab501f8d4e2ad43528ab9208e14e451586a31576412c015802912ae24840be83e7203e2a842618569206a013405e86e1209b1b043b78392a06b1a9c55a86a3157615a4818832f064a2ddc02c81e51499407e3538ab50d4a2ae48238539145600a4490802b12ae4134825851f06620c9482a833920ae407c52680552069407e3538ab50d4a2ae429c8a2b0d46407c0c48602a0af1a8c55d86a515722aa42ee90310d4e2ad45bb8b7f0ad6180c0c48a4ca0ab1a9c55a83e70d4a2ae4242817d009a413e05e90498dc61b0c37a812282bf03c43518abb0d32145c198831d098e0b4c287831302be05c44f85047a08e414c824904ea0a71a9c55a86a3157615ac52686a515720a341448a2b03122a22828c06d0015413e3528ab915521a8c55d85dd0d4e2ad4823856b149a413c5a78b570c0606242a8504f8d4a2ae4554847d0d462aec2ee86990c6e1fac36287230d4e2ad4823856b149a412c1ba8c59035a180c0c48a2aa08f40c4823504d851a0a3c515802b12ad412e1108223145600a44905049a0621a9c55a86a315760ce45508569208f2d441ba8c52a08b190c15e504384460f9c2de5041859a19e281fc2d3098e18dc33c87e5207b20043ff503b8a520cc41978073019540e635286a70aa13d6e2e88f5a9fc716e40408fe2a03f1a8c55d86a515722aa42ee86a7156a14dc54e8539145600ac1b4901f0312)) (q (ReplayFast.packedGroup 6 0xc9418e80f1019a047c00586f50d860adc3aa8ae105920ba4189821f043224cc0328a5a816f1a9c1ea8a1f016a1a94592802512ca0a3c242817d0d462c9c34c818914b60b4405b80f1019a047c08886f503361b0c541875505e2085418940b78d4e09540c48a5b016a06cc1ea8a1f004a25943518b2702c22c3c25f80d3178a02da0b0c6a30d4e2c9c52d82d107aa287c012896502fa01343528b2501ba039400589cb0e8e019c2638149067224cc3828aef043620040b04f4786560c7413d809501e62f245de862b17992f463528fee8ef71a943538b250a4a145c5e6846f0ef52f1635380b5064a0c740cd8a83038e03525dcc31302421d545d8c7e90de91aee2948331065e025c06443d58d760f540054aa19396131c574876d023d1d963aa83128d770cc455043d58a2e0cc418e902083d70aec57040b5816a04160248f7c816b1a9c0128965016a1a9c28b833106560c740b88277143e02de0798094816b02d45d886a7016e2e1c0828a83178a0f542d64105976202dc5c386a7065e0c7410483d503d502de353832f063a020405b40b597621a9c197831d016a2e1c05bc2071f8102d65d88bb9004a02d40f3810501021a943538b25004a2594147848502fa0134470800f017e0484499802d005e1bd40d2835b0d860654371871d016e1aec1ee87650695041618e832f0412079c5d88bb90d4e04147a383b303d73e1c2d340b597621a943538b25004a2594147848502fa1a8c5938699150602d40828535178a07ac0f485a90ab615845df8bd10cca19ac31b900b062502d604086a50d4e2c940128965051e12140be804d001e02fc09089330dea085c36186e301693f060f68a829f331a9c2948fed0b593cb6261850e8f0b05f4827474d8dea1fa437141058a521494197832b038a0ddc2ab41038d8e1e12069c6a50d4e2c940128965051e12140be804d0d462c9c5e4811f0bba177c3798b0f15221b04072870515d2272a012c02501a63eda080c6a30d4e2c9c3528b250bba177c58780e31521034e07886a70d462c9c3528b250d32040406981050206034450f89cb162a025431284790c160a141768bf3189a309c0958129156e2b84319901b0fde09ac364874c966b07cc60540d5856e2b82012c32f06560c9418e8fc5009a009400583310d461a9c59386a5164a1a6428f8517063a033c06b80d501a605c45878a910c06272c50f84bf0bba0b3459a8ae917de1c2c09586c7163a201c06fc4b30c8619d2012c3310d461a9c59386a5164a145c18e804702ea287c01289cb01c2037c0358069161e01bc2c78a5b0bba301e2b78c64804b05e402686a30d4e2c9c3528b250d320c9426382d315d21c143608753180e296c0128a41051a086418982ed05d202547da8ae0804b1a943538b2500560094577893304360582603c6a30d4e2c9c2638179009a2ba438286c10dc2011c007832f063a0194036893300de0f8405e8217043e2a0c52081b3040d058635386a3164e131c1f28699090205ec3ce850f09ce2c543a986e105a6149419580bd0172003c00e816112ca0c4c7d48285021602525c5c6a70a52147c198832f064a0e04025837d163a031c0a69009161224cc4e58a1f010a04ac5c54b77851e18cc09187ed16a31e9437c4b319e5a301257ccbff03de30d257bc04b00152bd60858fa895d30b4c0a44ab9819e105255ac5df2081257e363817d0df2048a3e7c6a70f9e14dc4af47cf8d4e1f3c5774aa98a1e2a9e37a87e90f3d2a8602390088dcb1b14372470d901a1c3254ec5250a2e033c066846c951f048c3b681489513185439d87dd8fe61f7204cc3310346044404c900894e31a8c352905281370cc41ac81130136402252bc1b3031928de35286a30b9a187c31085fd087a095c1218401146b228c11e46b58d6a001a515c125019a0452393c7270d4a1a8c81582550ba2173c298832f064a28ac0f2818e9457012428f851709660e32505c4a1202d26f660f8c6906560c7451549a584aa06324afc53d14811f3e29c8a3481bf1a9435180e101be180a3bdc60b16291ba635286a31652182c58c45578d4e1a942ab8b2512ca2904577853d003e2d3a35bc6a50d46036c06c86028ab310ec1a0434784ea1892154c3750679087636486e882bb0a3c824406f80de05740c541f1868e07667a0852e82bb076412a815c83b305742ac81d304861a9457c86a715ee01bc51b853904420a34026872711861a8c57d81d90bba2bd410e8c53165e19943378c6103e229c439a85610a66174c2eb8c1d18ba3104072877b137a1adc7d1872f0552072a39ac32f063a2a9c10641f18d4a2be43538af700de28dc29c81e703e2158462b81ef033e30120f8c1e70d4a2be43538af700de28dc29c8b2f02ba08841468559009a1a8c57d85a918ae07c40728fa31379087635286a700de15420ecc6a515f21a9c57b806f0f9d05760c6806f8ab201343528af90d462bec3538af70d3201bc574848107c614dc0ae8a5703122a3c2ef8b5082bb08742b582d103b216f47cc873480df156402686a315f61a9c57b806f001e00a4497817f04460f9c05e86e10d821cd40ae8a8f0312295c2b582d103b10576037802b12be00a449786a515f21a8c57d85df02b901be2ac86a515f21a8c57d806f0bbe17745478af5031203943a3c52906620cbc03f807d008e0322037c559009a) (ReplayFast.packedGroup 6 0x2d61b4802e81630c9418e82b8812305ec25287910d961c0c0a240658d4e024458e86a7063a145c03280f1066205c450f84e302561a8c59382d3098e05ec19281450e061b2c3c884a50c8619240f540918d461a9c59382d3098e05ec05b80b112ca04040a28bef0e161b1c4038090816302dc353831d0a2e0194078833102e2287c3518b270d4a2c94292851f01ea03cc58a8095016202d45878407096611bc2b2861d0cb102d6147848505a6131c0bd869906560c742ee81450e0a034c13d40b180ca1a9c18e851701e20cc40b88a1f01e603d43528b25090a02dc24c86a3164e0b4c263817b054602d40588b0f0bba05143838bd70d863dc43c18422816f1a9c18e851700ca03c41988171143e0c940948ae101aa2c3c82280b681ab1a9c18e851700ca03c41988171143e04a457080b5016225940a8810101aa012c1c087271745035606a800a81631a9c18e851700ca03c41988171143e149407a80f3162a025420380b108dd0356353831d0a2e0194078833102e2287c0948ae10d462c9c16984c70d4a2c9434c8525064a0aec32184b1016e2c3c06e80d7152225942ef8289090a03d433a8b150ffe11bc069c6c10c0a1f9431940b78d461a9c59382d3098e1a9459286990bba11f481b8674816b0c9418e8565057902c630e853281230b4c26386990a3e145c2ed8f5b01bd019635386a3164e0b4c03286c10ffe131c34c80910ace19dc321870502f60c9418e82b9028a0ad457040918122019436087810d461a9c59384c70d4a2c9405a833901622c3a05ac6a70d462c9c03286c100de1c14263817b004a0cbc1928ae900be079452d409180ca1b043c086a30d4e2c9c26386a5164a2bbc2408091161e17742124091816e019436087450e0a1a8c3538b2705a6131c0bd80250d4a2c942948331065e0c9418e8ae9028a035454880d31266031c06e800b01220adc05a8a1e81a71a9c054805501a6296a06ac5df0512092a069c189006f038c01b40b780ca1b0438286a30d4e2c9c263817b004a1a94592852906620cbc0658933016e2c3c06985df15222ba402a8a5b03120354071855681ab00943538529065e0cc406589330d462c9c263817b00ca1b043828ae900ae01bc05b8339161d034e35380650d8202dc58787ff0e0a1a8c59382d3098e1a6433a86430d4e1a8c59382d3098e05ec28f8517028a10ec21784b31892128458e40b78d4e1e043518b27098e1a9459280b18bba3f2a035c17b02910196353817b0d4a2c94379806512ca1214147811e80cb1a9c0328a910fca1a9459286a306560c74035810101c62f24587847d01620a1404a827b0b9a17ea058c32b02022f2418e86a50d4e2c9434c86330c0a09ec04a8f5b0ef501ae01286a70a520cc4197806b12660494065406b8d4a1a9c59280b7162a11e43ce870f0d462c9c263817b004a1a640358307050a02540838125143e139c2878167016202b459e406b8fca1a9c0328a910d4a2c9405b8b1508f201ac3a986a3164e0b4c0bd8699064a0c7418981010c66182c04a8107143e0ba406a406b8d4e01aa05bc6a700ca2a443a986a3164e0b4c0bd80250d4a2c9434c852906620cbc084810b143e025414282ed06260494065893300d7087c10d8a410312296a032c6a50d4e2c94379806512ca01ac35186a7164e1a9459285df048600940698bc90c061c9c06b80b681a71a9c012852906620cbc09280cd019624cc02b806f016f2e2c005406b8d4a1a9c59282890d462c9c2ef82d3098e1f32032c28902f6121408f40258d461a9c59386a5164a0134012896502fa121414780b7154202dc35186a7164e1a9459280651522177c035800b019a1adc5e440b78d461a9c59386a5164a019454885df07aa287c0128965051e1214026869906560c7407880f3012a09ec30286330fca1b0438280d3016e272a069c17d098e2ba205bc6a50d4e2c940128965051e121434c86a3164e019454885df01e20f5450f80f3012a0cac18e827b0c0a18cc3f286c10ffe1d141668325049201ac00586b701b62fbc58784bf0cea190c15981ea80d71a8c3538b270d4a2c940328a910bbe01a40358a5b0b1e01bc3938c06816b04a457040658d4e1a9405b85510d4e02dc52083d5143e00944b286a5164a02d40b0818b00ca3d1a05ac0b50d4e02dc29480d30a4a08541bb819f034229041ea8a1f0d4a2c940128965051e12140be86a3164e1a64195831d0bb606a413d86050b9a187c31985fb06a21f9c19c8b090d8601bc27583d90f3e3cb20d4c0b503221a943538b25004a2594147848502fa03c416889330036087c09081a90dee1f4c39142d18a520cc419780c90d763d240878358842b02dc012800f005a085405f80b703163e041a085f1016a0cbc18e819f0a66158c106421982fa2a3a10ac6a7016e29041ea8a1f016a06443528b25004a2594147848502fa05840918f470dee01943628a5b0e4608640d440d3804a00cc2ab4065816a1a9c0d0860514820f5450f86a5164a00944b2848502fa1a8c593869903c6034c07a8b150c3a14cc0328b0f0bba2ddc00d893300e60d02032c0b50d4e067c52086a5164a00944b2828f090a013406e873500161694032806d161224cc03783d90036087c3c240d38d461a9c5938bc901a619b45df41618d4e0f5450f86a5164a00944b2828f090a05f43518b270d32))) (q (q (ReplayFast.packedGroup 6 0x1b400540718caa065a036c06d07c61a8c1988517064a0c7406680cf153a05c451083d50be2174c15d810115cd01b601380810d461a9459480250a521494036809b162211f403885370a722bcc5228377005200ac0078221126a259c0bf83e702ba02ea04dc06d0212049c04d800a824f30bc35180cd019e2a74275410980da009c04086a30d4a2ca401285290a4a14dc29c8af3148a0ddc19c8029001e08840158afb126a259c1ef809982fe026204dc06d004e020435186a51652009419885290a4a147c1928047029a27340bd80710a6e14e45798a4506ee00a40078221005624d44b383e701330a3c2429049017501b603680250d461a945948af30a6e01c2036c0270d461a94594802506d201c429c8a4515ee002419586a30662149428b8325063a03340b881271442259c0bc8099175a01b45da40998d462884013834306560c7407982d115760d447f280a680e330743518325063a01c2036c2b700d901c615b8be300db0abc57340278d461a945948025066214a4197828d019224d4038844d019a002c0138af30ede14dc5cd80ab00922dd2013c02706ce026c04c86a3089a033400580710a520cbc198828d019224d43528b29004a0cac0e28a45031a062c29c80e317360d04055806d16e9026e19880270a2e0c74084835102e6293404c86a3089a033400580710a520cbc198828d019224d41ec86a516520094510811904ea026c0558083150e066c522818d031614e40718b7500da0d02084ca4d004e026422686a30a520cbc198828d019224d41ec86a516522c341ac810908d22884042809b97462e6c3158ba681331a8c22680cd001601c4294832f06620a340648935004e259c00e801b15e6291423c809b06a21b040cd80988137033404d44798d4614a41978331051a032449a80710036291400e8af3004e0cac1b381c4889b01c43518529065e0cc414680c9126a05fc01383430a4a145c195831d024e05d44b38a21003a006c5798a4505a20d4458686c1010a2e1c079900315750b4635186a51652121414783d906560c7458c80f509ce2f2408f86f1101a1e2422686050c561ba45de8abb149a09fa038c28d004e1a8c3528b290662149419582d1024e259c242828f00e10b461f182d088bf1c5c0cb43478f6614ba168c3d916ae1a8c3528b29004a0cbc1958b4f0a7218ac5228b5b038a11a41a34071804a1a8c294832f06620a34064893507ce088c3528b29063a046c3c2845f0a6e14e45798a4500e216441068b3f0d460b4222fc28d004e2d3c1f1c3670edd0a361468369004d0b460f98a86851b003c01383430d461a9459480250d320cbc18e8af307c614dc240835f0ed61e943ea876f17360a3449a8031044606cc2dd8c050b2207d4361428d866214a419780c7067e0cf40338073208e063a0afc5d508bd009e3518529065e0cc401380c9126a149418e815f06ee293436282071f31057e0af86a30a520cbc1988027019224d43528b29004a2bcc29b876f17362d3c0558b7482bf057c294832f0662009c06481b98742012403c415f8092002c06d8f62804f1a8c3528b29004a003c01385370a722bcc5228221005600a44b38935051e12141f387850d4600943528b29004e14dc5798539148a00a449a802b0442003c0d986c50b2201c6026802507ce1a8c3528b2912ce1214147817d0d32048c37c87a50faa16e481189cd05a2015c52e8afb03120ce481180ee804f1a8c3528b2902be155c0af84790d46009c49a817f001e01c43d286f90d4a2ca40dc8a45005624844b341b9834a40e2038c6a3004e24d40af847900e2088400786a51652009434c87250faa16ec2c886c5032206e4522828d0355009e0af8221001e1a8c3528b290052009c5228967051a05f424281230df21e9439281ac80e3003c35186a5165200941988529065e141c28283e707be24d457d80c70052009c0398071009a29144b38a5d139a0a34167821888f3057c11080250d461a641988529065e2e6c61786cb08f216ec1f383df126a2bec1d080c688f3003c35187d10fa611e44b381250d8d11e637b87eb165e30bc35186a516521a642928517051e121431a81210c0a111c078863284430094351822104462914014893482bf1a8c0af86c908f11b2e35185290a2e16441da83d716191b162948517065e0c7436246c982be046c1988529065e0334017800b0092031a0afc6a70d4a057c363c6a30a2e0c74198817514422e6c5de815117c51b161eb820f0d811b0e1078a868d831a8c5868025150e165c3518b0d0d4e2a1c2d6808717411aee3d286e68d6f088c1f380b88c6711c458c45f18d4a187a2d2cc2f177a110c6204557851a0a3c522802b12cd13ae6208bbd08862c6223cc12512cd108e21d833e87b310ec53843d58d461a9459485250a2e0cac18e846f04f62c6404a860b01f22f3210ac5cd066e08520f5c4c715d207ac33c42d1804a1a8c2b580551399092e1b4833c842b28dc20d85fa83d7201c0d4c7a50e1505862e6853281ab03544e489b7026a261a06ac0d5140a04ac56d410182020ad41578c28820f1b2438a410197ee0ac45eb40df9f3a16f206ec3690061035e01286a515ca14e451840d5825e04a450e40d3856a073a05bc0b711fa017c48c40b780ae01644c94065980a31741328c1c804b1a9c28f8331064a0094032814d1395) (ReplayFast.packedGroup 6 0xc4a3f1c7f30fc52c060f6819895ff1dd43ce4afd86ce0d5a57dc33f067a121c268852c95e70a84578c48b0c792bbe24c840495db0d6c575c41b067d2ba60f681cc8c27184c307869b05de28fc34a4a3385c228ca566c35d06992ad60e98ab5159306940c54abb84ae06940d04ab5872215b419e835b0a8517a631585e895671fcc2974ab1867a0d041ad841b069a2a9e7a88400954b3d9c3a0823c95470a4c13d424f849e3ec2550c3f501912a76128818e953707ec54cc1af033d0ebe1d78340952310e41a04a8f81560182541c2430bfd29e61f682351fed29de12b81a294e7080c0cf4a7185ca1a1251aca35080129be12b81d114bb079c0d14a5b87660d523d6c1e70f591b56055800d0d621b540304a5983ce067a525c2af147529163d587dd0c25290e2b0900094830b5c0f241d58b6e07542ba4a3f8ee6205251dc23f039e2036121880183a6063a3f9ca5f08011fc61ad839106791fa63568f3f06991f7e2dc87db8ed21e723ecc4cb09651ece19b87b282f705ec7ef461187ca1842084c17d021107ae0bd81ea8fa71a7481f47cd82f63e8a3e4c17b1f4d18ce23f86328f7f1f3401243318d3a0cc23dbc69f15691e9635290108f330a4c7f2478d8d4a3f2231bc69f0c6d051e0bd8146828b05ec0a246938d361a4a34ac69b0d291a4634d86908ce71a743394349866a0d221a6c335069902f60bf80bc817305fc05c45bd8d4216f2091c17d0245047e0be811e823b05f408e412182fa048233ac69d0ce919e634e86788ce31a7433846778d3a19da2dcc6a10b711dae3d2878c8e9f1e943b547138f4a1c4a003c74f000d1d0e3a787428ddf1d3c37746ed8f321bb236bc7990dad1b463cc86d08eeb1f4c3ba47718fa61dc239cc7d30e711e2e3f4878a8f071fa43c147498fd21d223c9c8010f251e4640687908f6b1f243ed46ff8f921bfa3d8c7df0f7d1b563ef86d48f4f1fcc3db46cf8fe61b3a3d0c7f10fb11e7e3f887b48a5f1ec4297450f8f4e143a3cec7a10a1d1e6e3cf850e8eb31e7428747578f36143a189c75906251af63ab8312800f1af400346ad8d5a001a3cbc69d09c2191425d879688030cdc2004405866e10120b1c17902c505960bc8164817705fc05d434f866a0d3a0b3c17902cd1136351844c94731a947e844eb8d4613aa2ddc1870b7511e60c384788d6f05fc35b4a378d42410a267c183099d28ce3518fb89453196453740cb830e032a062c1870189030e0c380c28193061c06440c7830e031a0a6c183029905d60c0817482e306040b845c98d4e17222e3c6a70b8d171635385c48b871a9c2e146858d461a12320c6a50c8118fe352863e8c7b1a9431e463b8d4a18ea0b9c18102e51a0e35186828d031a8c340467f8d4619fa3fac2e31fb51c863f487208f8f090439f81ce8eb70c4c2878fe70eb51eb62d885aa8ea31d44189475d86261d743ad477d8482074439fcfaf0e7d1bd62978f570f621eb43cc87df0efa1fd437a8404842314bc79a87c68417082c18c8210812b025432c859a80e30cd403847cf9e96302a04ac0950d4a1f3a513c33503b11ace34386b28d93044430e811280db1a8c03646c78d8e1b2c3644a238cca3162364c6a30d91287e34380248e8b178c58b46dd8f321b72385c70b0e89273619a83371859025635289cd149602524e6c6070c1a2a924e5cc350b6630ca3a3c62b0c251c2e3a3870a8fc31f243f047f78f921fda3a3c60d0e8d1f3e3e78afe93931ccc63947c5987a1f1463f496592ca30424c9cc2f18ba1104620498783da2cd24b2cbff0882300a385c6a50e1625923e2c44118a11cce61a844118891c2e35287c50e661c2a3afc7f30ebe0d2e19a834a92cb1f145768539146524863528025164214e451f46e98dd21b2c490493389422b6a490c6a3012a1ba43238ab092331a9c35180251636191c56a479789461a4c3cb87a5102923f633287ff8a5e193c7ca87ac8fd71f7c3e347e78d0e1942359c6510d661fd235cc0070d721c723f2c52f000e1ae43d847d1961629cc2ca8b048f9f2a8c3048afc8f9b1a9c3528b130c122aaa3e2c6a714721ccc57547458d4a00943e787450a762bc23d9c6511f2e10123c4c6590d4e2b242ca8acc8f03095c7ab477b866a10f47a1476f866a0d3c3aac0070ebe1fcc35647539ef610123a3c6a70d4a1d1c5598a990a722a6a3a3c6a70d4a289c514853714451d1635287cf14851cd6343859e8b371a942cd87350c12181c53047358d4a166c04a860b14f11c9e7b481d08e471fcc3e2471598e607bc608470b8a6e28ea382cc0304ca306a37ccc791eb6313237ac60d0ca11ba635180950dcf2a4c3228a948d97192c32480268d931b1c581864716011b1e3518ac7159a191456546c58c8a294a361cb7b03ae318a360ca510c8e296232cc5990b2e009232acbeb056a31da31ac52f1e820d2a319c17b0516048a308c01d043601543c245f18bde14ca2ddc22f018d166e5318f4f14ed155e2cd85390c21141e79981ca89d70b9c34144e787e2132c29644818d4216ea23cc3f9018d11362fc84d30d010f66351829d0bea18f21eac22f03c90cc6169867685a3122427a83eb0a590a362ad85ae8443161c1a0414982fe015c262814882bb05ec16780550291049e2e880cf0862105a084c28f090a143c553811e813701241c4406d8ba61962013c0270096)) (q (ReplayFast.packedGroup 6 0x27b40d981a0974330f41ae834d1eb61f1662882150f89227e2b88c3d066a0d1c357889e95bb0e84154489f8d4a1a9c2a881a5149a304c0cb825717a227b22b8c57107c631822b8cba1206231b42b8856318ee16cc01285310d4e1a943518c2915ba31fc31586070c1231ec2fe824315020cdc46a889f20e231425d0d03118da15c42b18c770b661a9c35288dd21452b7661485710a621a940af862118a2095c19b8ba08ae340c4636905d18ee16cc6148add02be314419b8215068e3cec3d587430f621e9c83a82430ae21504852c1a5031941d66148101047d15c663d903118da177c2b98ab50ae12b76614903118da417463b85b3004a31fc56e90750c0e18247ad8c51066e0d1c297874314be421635286a30802421411e5075a06231b482e8c770b661a9c352832f063a23743d587a70a7e0d6c1aa90750792095c4f6820d03452b7663f8325063a0ae48188c6d20ba31dc2d986a70d4a31ec315810115b9428e79d87ab0fd61e9c29f835b06aa296c1e48ff103e62ea2834c38f06b2126483450a183ae40e2803c4ed05ea401a84fc2f50d2927663d587a7161924f64be80f3127924e64b880f5127127564dd8a0902522b024b5c96b13b204bc4ea509d828e1adc3728708a13716cc6225087834a1512037d08700dd287e2d98a1ea133069c0ca42158d4a1a8c10a5097856a07425c6c6a70d4a153c1ad834a930f2e344c350958d7e073a849c46904f1424656c8129138d423e158877ca11b16a40f3908b80863cf236dc6db0119422615a8be68423084439a4a819ebe3d5411e4a75804e1a9c3518a8114e91b1632190310d460cbc192831d071a012415e81e50d821b2c3625087804a15a401350858486106c3014a23804a009c2d98a22a10716cc4424b118096029a307d031066e1a9435186870f560d1c7af80270fba1d0c44e860f080a10042ee86cb08363194588823e8f671a1c3d95081808a0cdc28f8517064a0c7432184a1056a12cc15e8adb1232165479e507f93f6279c07b8942a0fb1914502507b80920e841c550798ada15ac5624fdd81c6044a31ac3b30c6902fe02385290a4a0d0419e8377017e3f7403c49c9988a272455941f18c0e07c283bc2b11ead16b62d68c76a0eb30a45d0c1011ead261e4c38ba0948b099c52250738d460d1c7af86bf113a0744821d043080941c6195831d02be118413d506f8c0a1a4a836c1b3006541ae3438c6ea0d310f42024b1d963a15da833c7a10f513cb6606840318f528f63b0834a945f069479649218ab614ca06bca2f01ae1b2c4904a2f8d4e1a943518a3d0d96191456f8ae30a7228ba51ec6a312322c7c29c8a3d0c8e28b258fc6a50d462c7c3238ad6a0cb0cbc18e81a10411411682285b8a0c71a9c197831d0412081c1e785a6a0c3074c0e5406d864a0c7415b806ca0bf18ac307505d8d4e0f1c2d3505b83de065253dc6a31232165453d8a68950b40f43ac4a7b8b2a29ea3e8ca850d4e1a943e84a818b262a0253dc64714f527b66098c7f04ca30a24a9c95301ea27b282cc2b70cb52f7e1578bde97df308c1578bee951f00ec54746d580761b5282bcc4d0d0e314282acc610d0e3172829c2b1209f00fc3e3504b8c561eac3d38544971b07cc0f78b8ca09300347b34f3783de3cda822c7691025410e24c82a30cb54106371903f9762048a4afc95f06252a1632c86a70d4a29fc2c98a84a07715748005039807e0732086c10d02e140de15887c6a06b157c1c55033852e18fa815c17f0f3a1e6c3728bb101760c3c0915029818e03141198032a04f053416f80eaa047135416c814ca0430b8c0f2501f8456171a80ec20b041a089c0d0501b860205ca808c365067d402e2d98b1d0ae91d563aa834aa01318ac2a05005814e0284801c229019529de0f38a769f9306cc0ce41c783ce071c7e44fef88820d3a7f6c29104f53f9e0d0818d05220bf413d4fe5831a3f8e16e8ffe96af062c0c681d304862d5a7efc6751fb740f47f94fd7836a06827e8c2570ef93f2e0f68dac9f931e040d14fc584d2065a7e0c1d3031e090c1c8856f0682106c2f54fb983a62b227d8c1b3033d3ebe11681e49f4f099c1204fa3854228e27cec171014d3e5e16e822506652dc60d9818a96df2dc45b783329f032f7c5ee83329e9f158410085a8832709940c94f4b84ca08f27a3c1cd03a6062c0d28194901b203411e4f43977e08d419e83f31fed3d0623581128e7f06340c5824303a608f439f81cc9e6b08c42e34f2d8486063258ac265032e069458a4cc18386063265cc7e10e352c5658a818c986b074c0e74c2f83a6062a603c44106992fde2e38bd787da0d525e6c1b5033d2f167eb8694977f172c11a823103152ef61fa85ba976b075c0304bad86b62c325d1ccb9055e33025c5c2af1d712e1e1ba833e96f73d5435a4b778cc2195c16d868496eb0b843424b5b852e18f25abc1cf169f1cfc11f428186d20d5a13ec281062e09f259ec1a5160d2cd633185e4965f10b419f442b819e10ac20b4b27885e0cfa592c39106812c861b3833c963b1ef43d44b1b885a0d0258cc5d70a6510662eb8418962f3dcc1a74b15848608f2588c2430c0506de18c832703f606dc587c27b03392c362d9854296170da419f4b09851e1d6a582c36306a919761b383548cb71974298865a960707cc0e6419983da09a40cc47f38e26) (ReplayFast.packedGroup 6 0x307c63282b1082240c408080bf012a02c460f82b102be17346328325063a0ae41fe851f0a2e191455b84b3163d04060af83371ef6057c04a80b10b9a02fc08086651846191432383370d4a101421e87810c49040608080bf0caa1a343458325063a025405882b902be0ff435386a50d460cbc56f85950b2616cc5358acb041208340c880810792027450182850c3a066c13a8ad30aa21692142c6a30d4a2b8c30285250a2e189454a846d050a03c413581670e261d2a32ac325063a025405882b90b9a057c05f90310d4a1a8c6318c6f18421994158841195c60cdc3528f57068e095c3a18625047e10f42f08ab28163057c05f841118e6195405886c68cab195435286a3064a0c7415c86c315c5195620886548d8f0cdc30387528d8710440af80bf0c8a18c2208c0bf0d0e057c1fe908117e5057e04a80bf206210440af85d10baa1b1c3618c630d0e31a2363d06b18f11b0e208809502be175405f86c705620c9418e82b90d4e1a94351866515c62b7c36186cb18e618ac62b46cb8b664152363c6cb18411b0e192831d012a057c15c85d508221a9c351832f06562b7c526820904f229ac54a85950f9d057e20880bf2062025435386a3065e0c9418e8c43188a1b0c2e68c490572306c33282b11162057c56f852f093216542c986e91ee61b1c5358c41041a0f245c68c2c8823025405f9031004e10442e685d5189219946214411804e009405f9031064a0c7437c8411188615ac15c8c1b056222cc1a386bf149a3cac0e54411a062104452689bc88230c9418e8095057217440138025017e40c4197806f0ad619948128c7914aa104482881e48df3025405f90310df2314c62b8c410ba2288a37cc325063a0ae40128095017e40c435286e90ba21be460f8c6518d20ac43158ae48df3009c01285b30deb199463746e9a062426c62146cb8d0e309a361d05718891ace8488a1a8c630cdc63986f5184117f609589b48823025405f832b064a0c742e8841101a2308c5e4827b0576099c3744095812a16de2b185328b5b40c45f380bf0a3e145c62184b31265035e7dc81ca812b035c818809518c602fc192831d183e0ae415887890b5a01145f345ada062025405f8c1f05620c9418e82b90d4a074439685ad0c4231a434388b31e7516b605f82b11fa1035e818809518c602fc192831d183e0ae415880d70b6e079c0f98b9d079230cc0d182570b5916de8188095076616dc5f3437f86fe29aa2dbd031012a02fc15886a5008a3d143be872b04ae1c8c310873518d10dfe536864514d1035e8188c630d460cbc18e8209203229b453586450a660e0c53d40b189422faa04ac533017e0254192831d05721a9c35286a30ac6308415885b70cca31bc2fe8243016222b47ac40b1812a158c05f85b70cca31bc61082b1064a0c7415c80b10ad2035c52a8a4f0c8a0dfc52840d78d4a1a8c2fe8243012a158c05f82b10d4e06242a88c5701ae08fc1bf8f55114a3d7a2dbc0950ac602fc61082b1064a0c7415c80b10d4622c43ff86a3017e0ac452986a515c622c43538adf004e158c5998699093213843598ac509720f7c36180d70b6e0d1c0c486bf0bfa2a340e58c6f048a091c17986310eb51b0e35186a715be009c2b18b330d4a315c2a88a4d03123e1c60585fd151a29ac0f48c6f048a091c1798f9e8d671a8c4588391163902c681886a70d4614cc2b18c2105621b0c0588adf074241e2058c6a70ad615bc0128ac30c8a0dfc48c40958a6602fc04a86cb064a0c740588645004a01bc2b5837b05721e2445987ae816302fc04a86cb0b221a8c197831d0df202c410486b311320dec52481d30f5d02c637c80bf012a1b2c35386a3143e1f140584a1f817e025436586a70d4a1a8c192831d0c42095c15c8a6b15be22c40cd85b30aa23d5c60e47c5804e16cc52690548df302fc01380950d961a9c3518595016302c456f46b3945229d204ac0bf012a0c9418e82b90202057e33286a3116223f204ac325063a0ae405f86a50d46057c30f87c50bfa090c04a8c2705621be47ac40958d4a187c2c8832f06560c7450f868700de1acc13c8209012a27b61bd85328d6714cc1bf8adb0562293460e415f864a0c7415c86a50d46057c3e285fd048602fc4f682b10df21aca4f6c5250a2e309c50f8f5b183a0f8c23546f9866e22cc34386f88d6702fc3598347184e227e3a1823e8f8b0c9418e82b9017e31e4812868711661aca0afc43d017e1a943108257205a409461190171892057c61b85ad866a3d5a2b8c56320b902fe35386a50ae230f419a83470a5e1abc7b980bf18c215442a781a506b60d2c1d985ad149a304a2d6c6a7032a07bc0f385ac817f15c461e8335206231b43d587a70a5e3dcc79d87b10f8a0cf41ad80bf042a16cc63b85631f120ecc1a542158a863ee42ba40bf865e0c9429a8571187a0cd48188c6d042a31ec1a387c5067a0d6c3d587a71ebe1ed435f8fc1113e150c0d2818b03ca02fc5d48043039a079c0f98f9918ed227e3e285350ae230f419a903118da085463d833d0682106c294852506ee3d7c3da86a70b6615a463b85eb0ac6090c2d4818d0366418a3e2c571187a0cd48188c6d068e1afc353839107422e0c01f81d7039a402c0f38feb18ed08562b88c3d066a227c630852f14be3dcc1a3874318522e845af8f5b18a21f1410a908504ae)))) (q (q (q (ReplayFast.packedGroup 6 0xa6c7d44025804a3e5a05fc02515f502c601284e6812b0094168406f804a3ff2036c0250a5901960128332804f0afc18a82c0804b009c03785cf00ca009404a8c58804b009c3518325063a41640588337004e159403681010a5e297c03785cf017e019463785b3004a308c63c8499080a2fbc3068f56812b190c5268f2c80cb02c419b80270aca01b4195831d00ca095c13c8a4d02be02546138f57055e2fca0afc0b1066e30747ab82af17c50256032825701620cdc0808f5f1eaa1eac3ee87a7017e40c43a3862b087a110404a85b3139630841ab835b047a28bc2a240958162019412b83370f561f743a38441087a18ac3d3853f06b60d5c60b8f57055e2f6a032c0b1066e04043d587a7017e1a9c352806504c20a1431580950b66402453f81a520c902561308101050a18ac04a80b1066e009c2b28f6d00da14bc52f87ab0fba02fc32185250a2e2ccc0af846b13921ccc20e841f0f7e417c20285b509c2184a04ac101017e009c2b2806d0d4e1a948318a7f012a298a142c0b1066e0404013856500da1eac39180bf18e63fc4142840318210a161d980b1004e159403680bf18e60cdc080852f14be1eac3d3815f18760ed45d3804b071e068424c81a5080a0d14586426183ce0a140d18260850b079c0d1862b03ce02fc0138987050a0f243e8840318150a1605883370202009c2b28f6d00da1eac3ee80bf0a4a145c2358af908821efc3a380958b661f3a032c0b1066e009c2b28f6d00da1eac79f80bf0d4e1a9404a80651662153c1ad8285181619641f18bff12ca0d22142c403004d098605f80270aca01b438a4065812a02c419b80270aca01b435386a500ca304462e8b3d0aa102560588337004e15947b6806d0a5e297c7af86a30a4a145c5268c1d02be11ac4c990430129057e05f80b1004e1594197831d0346083402583c920d1019601385651eda01b405883371ebe3d542978a5f0d46149428b90630b3610f423583e3183a301403284011e96178c5324101a06204040588c1f017e0cdc7af8f3b1eae3d543968257047e0a141218801039504068188c1f055e2f9a05fc0271f160ecc1e7856520ba02c419b806d0f563cfc05f8b951fde2e9a05fc0b1066e009c2b2806d1e761cb435385a903ce3e2c1d9905d0d46010c0e882a30cb6126405f8c171f0a309a05fc0270aca1a9c2d481e701620cdc0368f3b0e5a074482e82af20e62fcc2208bda8163009c2b28f6d0d4e306c05f8f3b0e5a02c47c585a9079e079c5cc804317be0742058c0270aca3db40808c2d0a2e1494036846b00de173c6249031188602fc3d587230f4e31340588c410c561a9c352832b063a311437485410a7e2c4c0d2835b068a1c2c7f88a5904f1040601385651eda01bc2e78c492062310c03680bf0f561c8c3d38c4d016231043158571188a1ba429f835b06aa296c1e48ff103e62e6205fc0270aca3db40368c4d00de173c62480b1188218ac35386a5139a23742b886e88163009c2b28f6d01620f8c4e640b18d4a1a9c2a881a5004e15947b6806d189a1eac7988a4d18061c140cb40958d4a1a8c7aa889d047e10042f0874480df3dd4013c0950a621a9c05885a920c6293401380bf0562025429886a7016216a483181e71f120f3c1d9905d183a305c5c8833500861eac79d8f3f0e5a0d2c0e6835d03a62dc45a34027804e040404a85310d4e02c42d481e71f120f3c82e8f3b0e5a01bc0e88043172904063538325063a0ae4456406f80de0cd404a8531016218d47c4406f80de0cd404a85310d4e02c42d4906303ce3e241e786a506b6153c5cd835d1e762cfc396906116e101be19a80950a621a9c84680b0804f025429886a7016216a40f38f89079e4174818802718662e7419a908a804f009c0e980950a621a9c05885a920c629347c4905d0a5214945b8818f06ee0cf419f837d208d009e01380bf012a14c481886a3065e0c9418e810100de126436283a103ca0ae45294101804e02fc322806f812a14c405f851f0a2e01bc1a086c5081612ca037c0b1012a14c47c480bf20621a8c1978325063a0de41d081e505721b02013d031065e0c9418e802700de15ac1d081e505722952058c095017e40c43528699065e0c9418e815f066e02c401280270202173415c82bd18c62ccc6398c2100de15ac335866905623dac5728a55181607940398a4d1256315c11183e71eae18c4316862f04c2127c3ad42bd8162009415e85b30822169481780bf149a07bc1588bfa8b4b02fc818815f066e02c40138025057a3cec7ca84110cd219ac2b5806f064a0c7415c832f14aa19440f2807300ea12840f9804d125642744db42bd812a04042e6815f066e40c463483470e860af2208c095020217340af833720623cec1a3872d0e86104415e8c68882302c40138025017e01bc2b581cb20720ac41d08b6a857b0c9418e82b90162057c05f90310d4a307c158860f0482182c5724101864a0c7415e8100850b40c40f381a32031040605f80b1004e0a14012815f066e40c40808c6500de15ac5118f3b0e5a10440f78a4d1819104681c83a116fd040605f80b1004e0a1408090310cca4222142d0310dea318a080c0b1017e40c4197831d020231945118a4d041230340f78a6c820302c4013815f07fa02fc33285ac8163057c05f9031012a1a943518325063a02c42e682b90202) (ReplayFast.packedGroup 6 0x198c1648691138a0a3c242865b0cd92dde0aa811e8cdb1a740c1818711f606044bf81f102ee14ac1968c6b01aa13b433685351fee270c11185b3178919b60c0818312fe13b434e818711f605dc5bb89c304460f9c3ae875b0fde19b431b4b778302060c4bf84ed0d3a061c47d81770a560cb42e385910d2a204440a88171fc21d7431b82170cda26643b985a307ba26fa348c2c90d3a198c0c0818312fe0ba40c388fb0d8207c4293832902ee14ac196865b01aa31ac5bb8ff70c7e190462f89c30c0a176c2d982230d22203c40b903d0eba19d414384bf133a2dfe2fb89c096ef07c40c1818711f62dac5ae801d003626e42a6898a96d7061c0c28a130a9a00b25afc03500362d72225c79b0f16112a5a3c1870302240411189fe967b06040c18a01025626ca2fec181030617f249dc1810306061449d812b12852b464e281291431252609484c714351b060c08183030a2524094893e83e3148419186430d06061c0c081830a560cb40c280d50d362ccc59889fd124a2b644d7895909da131c59e81f10436088c10f82170d822b54516837f1e6a3fdc2a4854b0b462b5c55e8ac7090a00741f28085205507c60c189af0a420c8c321868315b2131c169818113fa13b417a818512b2061c492869b02ee14ac1968b4706261d7440b87ef0d2e18145af8ad51fee14d40f88ad70a8e2af41f284830eb507c60c189af0a420c8c321868315b2131c0c089fd09da06144ac8187124a22ac34d81770c0e121456887730c6e0f941ee8665157a07c4563835118612d7e0bb875d0fae06144ac8187124a149c19483e712ca1d6c29a84850c7e2b5a5a3c18113fa13b417a818512b2061c492869b0a4e0ca40bb828b05060a3c1438a2d15262b5c5458b3f15aa0f9c5a3863f15f6181430d8acf0d2e2b4423a8a3e968f14d42a68481157a1f542418772967f14ac19685491fed2cf629083230c861a0c0c0818301aa2ccc59889af15b20b4c4fe84ed05ea061c492869b0a560cb42c885c715aa165411183e706fe06144ac8187124a06044fe8177065a0c6c104820d0102059c549819b145a006c14580bb0dca1af20b3c0f305061fcc0b34b338302060c32586470d652cc60c081830c8a17f62fe8a02963f0e84361907a95d31ffc03646fd80862ba209dc6fd02752c4e0f9859c95f70a742fb864095f308bc06544378082001a219c433086e01b2569c39f07192b16022800695870d5c1f58358956f174c2ae8660955f0e341f4838e955715742e7867b0cbd14b60f189c90762162c296858c952b04bc11f4a8d89960cfc1f886ca8c1f0e841c4450b8aca2dda20cc2f7031e183c0c6426187d2175c13085d70832142c20b4a7f884e0cfa53dc563071d29e626984d7068129d619784f1071929b61b3855294d711143d94a65830e060c03c4a158652060418d81850222424c0894a13830e06140174961830206145558a1301e625824b1c181030a2abc50a80f312c5298e2228f7094b711042218bca94ab110c1318f70949f061c0c080a0949b061c0c08a4987920282386c35b005d1c0e3328b1c82c705140b1870d0e050c1608f8bb10ec90af61828307057a01aa514c4ed05ea0592511c2d30ce9287e3248674939b0ecc05043ef883603ba04bc3ef012d272e14c8291034127260f1818e937b12842024993805a00cc1fc85ba91df242407988ee930f0a440c6496584460f9c240474d851e1214090874d017524ce291846a923312845a547ff891e121c1ab47d183c2077403241db83b6077c032444d85c211322f7c39f0abe0cf41a085330b12162c1b2836309a617bc0f0806d0d020f1432983868f9f012c1e4838a8f8b0d44362833d09a20cfa3dfc65917ae17222e5c5cb17ae3fda3ddc22b0a5219641aa42218442180a3d7c563079e0e2a3c6c48b0c751e2636680208f0309c40d1476d8886100238ac1b316e23ec454d818d04021c540124753819a04423a5c3ed0b851d160d082fd0522009238ac7150e670a540d04715805a11e483644cd899a1a0a385c1b5052e068204bc229012e031a382c49509220cfa37cc65b0cc2173c34246f58b4e16bc374c22b1fed1b2e277806d0d8f1224243833e8d8b025427a833f090e01b2361c341071a0cf424784f109920fac03646a786aa0d64058c4ef01611a961fa80ca8d4716cc2ba469989ee406a345ca850ce919ae0c78299031506fe12681bf031919a605580208cb30fdc2e44655836618d2328c203034518d60c582dd0319149631585250a8918c617280648c5f12c420c40b1891202c230ed0330c3214ca309c39d06ca01b2307c2930b69182e27c85ae8b6b08b416b80648b5b06d42aa45a5836a062a2d0cb410b37061c0c281b3005915ee3bf84008ae3010c003453f830e0614016452d85c2160422683408a530fb42d1822b0b9114967b987ba8a3f0fdc2e1451789ee05ba285c48709cf13d4036441f8b5216bc53c819e882312c41c6440b9e623cfc1a6860b032d100e025856507190f8e5ad86191f750d26245863e868b140c284850b0c8e0bac7ef433385421e320a3c4c7207a3e8433b82b5028d0cbe1cf903486570b942c38682846f08dc06543258a660c762bd85a10b8d0b462e382c18d0615848008684857f11a41ac42bd8eda047a142c3b10679098626584d1082d057e03e8079045e0322080c0ed01d2)) (q (ReplayFast.packedGroup 6 0x27742fe82f3042e0b4c5e242cd8302061c2fc8901063a24ec0c18973035a2cf414784850d1e12f40bb80d509c2143c1668011025a21643f247cd80221f92166c6fb024506b634781810bf20c740c187ed059a06b4390c4e101a90b360c085f9030625cc18e893b0a4e0ca423f847b090627e44fd89f301aa1e8c5a389950e4218fc3208afb0c3617cc4f189e70bfa0b3414382ef0f991c863d18b47030227fc3f6818712020cb418d85350a9a273c00d828b017a1b8c35d87210faa06ac24081910b22165410489dc932b06040c38901030625cc02b833913e91e8e295832d0f451fb60c08187120214ac19683e707ca27fc4f987a38a8e3fda0d6c31d0302060c2fc8973097a061c480893b02ee14ac19687730eb2143c40387250f461bec0d689ff1fee2cfc2a389cf13e60a2c5ca41ad863a06040c185f912e612f40c38901127607c42938329064614842d882230fda176c34286410bfa14d419885690ad627d44b581ad13f226544f18287172a0ce44f9499583120ce42a941ad8302061c48085e313c606244e7801b051606b23f6c181030625cc19185211446280c34285f3084a27e22fcc521064627142fc466f8aca1be22fcc99b030e060c18e812b11ea26544d883e70446060406a869b0bf2138c49d81f102ee17f432d84bb18d631d42d98c5f16be2cf414784850eb61dcc33787ed0c6d2d7e0c3818311ea2dac5ae801d0036269c2a689889337061c0c1831d025623d44ca89b107ce088c0c080d50d3617e4271893b03e2149c1948177064614842c88695102620543b484810a6a278434185fd09761dcc2428b3d133619024f0c3230a42158437c499b8bb6203c81e881502ee060c25d86750ee60b3423f899b0bee26b24cac1810306035434d85f9030e0c7409588f509c624ec0f8852b065a06142e38ff70b2214d416086950bfa196c4088815102e12ec6358fe1132a2cf459f854716be26224cac187030623d40bb828f090a18dc3b9866f07ba1d744d582170b462652345c189133517e60c1818114310c760c08183063a27f450c8183063a26bc0c089fd0a560cb43458ad50b8e0b0484882d3098e16440c289590bf22b5c242828f0d1e061c49281f102ee03542768695102a205c3b9875d07ba085c56385a314d11ade276909e85830c8c29082c08d17061418e89590bf22b5c242828f0d1e060c4d78187124a06044fe817704460f9c51f815b05960b3c0a08a8b14a21e14319c01b031228b20adc15b07ce088c3ad831302861aec5a886b702a2047a0adc22302b50c161118485051e0b4c319815b82b60554182463385a6131c1f38223090a0a3c3ad8153021117e6347831d030a25640c189af030e24940c089fd03e2149c1948177064614842fc863305160a1c5168a8b167e2b5406a83e709da1a2c342863d066642443028abd098e120c803468b830a25640c189af030227f40bb85db0bee17d45679091098211fc345468f8302060c336c69b01a918ce18e8a3f0bf219b40c28959030626bc0c38925030227f40f88527065205dc1898ff30eca2d4481e872113c228b400d8633159e1a3c32085350359278618e8a3f0bf219b40c3892503e22cfc4f083e715a928fe0c089fd0306286617a80d48bf3060c18e89af030227f4191852105960b4c54585f9212127860c28959030626bc0c38925030227f4293817706263fcc5a8903d12ca2af4199868f159e130423f8b770eb525965a8848317291a3e2ed85f32122131c33a466d830e249410f8223145a2cfc56a431d83e2061c0c0817703061b043368129058e242c18e84ff0a12140c23f8483090a283c5038a190d1e03543c3895f0eba087c11189d11732285a4afc52703020a2c14389d113ca17dc19947878a4e0ca40c0881710121a4c302863d0bb617cc3c3468f8302060c17580d4863b0604336812903060c744e880d50d820a2c0c381810252242c16381770d360bac4af431d830219b4094818712161b040f8817703060c8c2908b91063a0c1c141828f050e27ac50c89e5167e285c1f380d507de181430d8a1109ca1a4c40a8773129217e62fa868487df06040c1812901aa061c48583e7058e149c194817707b218fc5ad89491436196c29a85db18fa19d440288070ed21dcc3478964863b0aac33681291722061c0c0890b03e205dc0c183230a56148419683ef0436085c111896b13c2285c18e85c7173216442d18a07141a035437c83e509d21a0c34a8949147d0fbe33681291722061c0c0890b058e1b040f8852702ee1d743b2880917622e5450383ef13ca17e450c83330bb617d44a487878cea286a2fcc66d025206041f789e50d82061c485817717220b1c3b28bb1172a281c5cc8a170eba1e1c40483230a422e6c34285db0bf2283c260842487df05dc336812917220b1c3b28bb10d820fbc0914b9b8cda0b1c09481f10302060c4a48a1b066219d42ef856b13ca06244b54b998a560cb42a58ff6972b00740914b9183021a8434f8a17167e28621f7c1810cda04a4191852b0a420cb41f786a10d3a285c1688a1a87df19b40c081290d82061c485801d140e090c163817703060c4c0d4814913aa0fbc5c6c339141d0fbe0c1818507dd271e2fa85f301dd257e00d821f12bd19b60c1866d138e2e0e2908323138b1a0c34285cf0d231594330466d8302060c4bf82e90d82) (ReplayFast.packedGroup 6 0x19141bf8a0305e6020c0b28713102a1a5c302863d03950b060a28bf5064614840b181ad0d020bb4160837f0c960c761bf8649150d0b061608be885db2fa41768bf10d0e29f4160c1f305822e22176cbed17d22cb4293832902ee14ac19681850c0a2f54158837f12b22b6456d82f3042e16540f7866715aa2f4c2e48535033e12043d28ad685a32484104426b879e29ea0e5c18317d22cb4048856702ee061456c89b512b62b8c25e862b090a2f842fc85bf15bd05161918521035a1a040b18bf5028a060c5ea82b103ce024429383290c7a09ac4db88b31e72072a135cbf117aa0ac4596832906361a1c5f4826b1712080c5e9827904ca1b9a135c6890d0e079c0488567030205dc0c181850086197c32289b512b6280c57184bd010a121456585f90b462b7a0a2c18103062fd45ea82b1035a2fb419185210d02058c0f38091065a0c6c0c286050cde2fa410682090102064416882ed09c2191434689b512b6280c0b284bd03961c3c388872f1f421d247aa826b0476091c0a2426b81e60a0c13542ed97da2cb4293818102ee060c1968185140a26dc4ae8ae709c612f4333859b1686006c00e8a31157e066c0da865906662a5c5708ae505da12920e5c1cb063a01541ef42d185a22b6a337c0910ab62f540f3832d063619bc5e982070a6619d439e872d03a200e41e7838e8ceb06040c2824104c62eac06686c88cdf2f540f382031712010c0e8872f1eaa08fc12189c90b362d940558b4285a32fd41918521035a1a0405b818103062fb44fe89af15b20bd427684c70cce0b4232fc8ab1e7917e611183e70fbd129611183e7090a2c220d6cbf5035a02442af8532883b157c1d3c049074e0e321efc3a716c90c760e98187030601fc5b2805900aa26a20d6c5310b9a17445ea84a5063606041588bf10122149c28c8187030a06b41c6838f074e2d94829825704ce09945d58bd3022e068c2358a49078e40720d6c181030a002401c87c704ae099c0888baa82c72fd40d685f90cbe2f540c3831d0122159c0c08183030a0ac4480890f11da23d4495891d09c6161c2c184bd05ea0b2c20e892702c605141ef80f30e12413c1c9c7710725197e191852117ea061c0d6831d04aa1a020d6c1ad17e917e6191852117ea061c18e8681094b074c7c6441d9246192c497431d863a1924322892a863b24a43258934835b061c49280b785622f52048c091015b061c0c181b88123060c0d680ad065a0c8c0f28be516ca075c0c3890f122a02dc32188f3058e12f418e84e3012102de0c383230a421a0c5fa8649122d02b60d6831d17ca061c0c280ad016e0124025841d16ca2e245a181d701060214017903906b602d4395875f17b102de1c883230a420e342b2868317ea29945f2818703060c8c1968b6503ca015c0eb80b7131e19144c8441d8092012c5b280ab171102b60c181ad17ca061c05681d303ae3ef45b240ad8306061c191832d015a06e40f240ad830606b418e841d16ca00fc25280ad10fa073c4c68731009e3d9a252c41d16ca00fc0c1898f009e129416090390e62220c7b344a58306263c0278883007e2e240418f69207110760c381831f7902b618e84e305d206b45f28b65007e02b45c481650e1e1e4c20e8f910583012c0c381810581107625d8649094902b60d68b65007e0c742718be5010602b40e687310e52297c3de85770c9210742b28bf4887f070c0c5441d97ea2cb4194817706460cb418d86630976197c25285cf0bae174c3c88bed1f022fc43ab841d087e1002168c16505a21c3a240c28f090a40321a2c3450bf107c60f3818703020ecc0f8431d835a06041918521063a1a0c5fa84811436280c3258a208903060418e81ad17ea12042fcd07d13f912060c083458c92191c50e431d8646148433741f1814a07c2168cfa102890b060f3809e83e3021c5c441ad8a4e0ca40c3818102ee060c1918521030a07c418e81ad026a04bc49b88f105822604350822307ce0b441a2859101aa278417586830d2a26144078813101612ec164903d0ed21d5c33a8481090a176c29a86411305140681f879a868b0b440c1831d035a04d40c38181025e23c4160898107ce088c3508185126e07c42938329064614841a28685130a12ec16480d50cb60bac6358c750ad2164c4bb89790a0211ec242897d130618f430b89ec8a0306040c28183126e149c0bb87570eb6202c141828f0d2625c44c1860516b50d161688183063a06b409a8187030204bc47882c113020f9c11186a1030a24dc0f881770bb62e0c4c284bb059219d4403877308fe12144bd89830bee25bc06a828706890b4618e82cd8306060439042c1863a06040c18721063a06b409a812f05a20b340c081830a560cb42e382c1130a12ec34e818711e2061449b81f102ee143c37d850112ea00742fc8983167e00d432d8b5c8bf306040c28183126e0a3c091450185a206040c1818711e2061449b87a31732260c4b4828f0036048a168c181030a060c49b8483090a25d43d18982859b06b40c0831d026a04bc0c1852b065a171c160898505921a742c8818711e2061449b81f102ee14041ee83e512f225d42d187a301aa25b44c182eb042e0a3c5e241ad863a07c40c3818102ee060c191852b0a420cb449d85f912e6240434781ad167a0a3c166850107ce0f744ff89f70b8e168c168859101aa))) (q (q (ReplayFast.packedGroup 6 0x1ac1638ff302821d7440486bd0dca061c0c080b70252242c048856703060c1405c84fd00aa015c4b589d50b0e051e0f883450ced05060c38181016e01ac094890b058e02442b3818307c20f9c4ea83a70b0216140f8896b00aa051a035c0b701220ca40c3818102ee060c295832d063606144fe8959124a0504035817b03d606b434f84850596035417a84ed02b62b5415e85350b9216442ad8311158e14a45348161042e020c35e81670e7205140fb819104f10c460bb80b7030227f40c38925030a25640f581ad0d3e12140bd81410306024406a82f502b62b54276806b0ace0f740428305043629442c181f1098e1dcc4038678860b1af43ad86e5028602e2165c18512b207ac0d684850d3e05ec0a08187124a06044fe80b702ee060c1658ad51432056a165c18113fa02dc0c18a1905950bc62e98fba859707ac0d6869f02f601ac0a08187124a02442b3817703060b2c3ae831d1012294402a8b7d00fe16040f884c70cf10b2e0c2895903d606b4242869f00d605040c38925030227f405b80910ace05dc0c1821b14a20b2c2c281f115820354263867907c213b454242bd8d3e159c3e9863715b21fbc2c1875d043629420f5c17b00d605040c38925030a256405b80910ace149c1948177147e07ac59b86410a6a037c56a87a50a8e28b401a801b16a907ae05b8a3f02f601ac0a08187124a06144ac818113fa02442b381770306035434d81eb15aa088c0ad875d0a0611fc4048acf0cf217cc56c41eb8302060c05b809115560bc406a417b80d605040c38925030a25640c089fd016e02442b3817703060c441478287035a2a2c06a84ed02f617d42fb81f1159e131c23f867903d6201c02a80570ee629444ea83e70b0a2b520bdc18512b20a3c0d68283028a0a2c516830f0122149c19483230a421e941f18ad50d020c140f8406b830a25640488527064614842ed817b15b21a040358283051e05141f181ac80d7061c492806b14a2086c0a080b702ee0af4284850302ba06a451f8312857b061c492806b14a206144ac80b70302060c3088abd057a131426089d506722b3a15ec187124a06144ac806b14a2184455e80550436176c0a0818113fa02dc293817702ba086438381a900362ec4516811f0666054c0d6869f062505ee0c3892500d6294402a821b030a25640c089fd016e131c0bd81ad090a0a3c3e48153057905ee2ed8187124a01ac528821b060a2b5434e8141030a256405b8527065205dc3208a3f0f4a151c5168abd05162594189406b8bb605040c38925030a25640c089fd016e02442938329059607c434e84c7063a0c3c10f8223145a2b543d28585035a2b0424283e100ae01ac0bd870702aa2ec408f431d859607c42638187124a02442b3830515aa161456083e100ae0e4c0c3892501220b2c0f8830515aa161456081410e120522182c4c70d3a061c492818512b206044fe80b70122159c293832902ee060c18283e7035a190451f8535146e1f543eb87690d760c745168333157a035424184ed0f390b2e0a08187124a02442c1858715aa2b0402b84c505961c2403542cb830e24941f380910ace0e4a0a0c0b701220c2c18682cf02820b2c1698a5115162b642c18ad50c66061c49283e7030a256404885670a4e02f43c286bb08fe12143ea8acf035a16f429a8afa8c6729445458187124a061431989588ccf19e41f08a8481bf088c1f380de8cbf060c0c388fb135e02dc048821b0446263c2c183a68bf3160459845a987ce1f6c51b44a587c2015c826875885db02dc24080911556176c2b381810306061406a89c70302060c4b982f509c6061c47a893b0a4e0ca40c285fd166212ec33887fd100a202c3b486930d2a18142c8863f0a6a28dc4d885490a8e0bb44c4448181222aac2ed80b70ace149c19481870302060c0c2812f026a23c449b80d50c96138417583df130a0b2433987fd100a202c3b486930d2a18142c8863f0a6a28dc4c085490a8e0bb44b443df830a060c4e342498302060c05b80d512fe0ba436085db02ee0a9c59982b30bea26741438ff31fa609221d3c1810306270c0948a16858306040c180b701aa149c194863f0d8202440c381850b7e15242a3803506fe0b0400d801f12590dfe0c08183131604a44e842f1855a0bc218ec01b051602f40a0875c85e3149c194863f030e24940c28959012216fc2a48547145a0bb601a801b05832d745ac868716a50ab6295832d0b9a18e449085c8854b156c0b041ad816e06b456b41f1816e06040c186b283970bac34941ad8302060c5684145816e06040c18a9313ce04ac4cf40b7812202dc0a28b650aba0e9a0b2c0490719051604880b70aba05141c6838700123eec29385190652061c0c0818306460cb418d81850bae174c5ea8f8117e205940888bab08de099c2228a9f1342015c48f416586360ca429385190302061413d811308d6058e1a8833c828b0e7c04840b78582058c5fa8145016e06040c38bd5056227f4492808303e22e241e78ac6816f02dc5344163864614840d6868102c60b040a28bf50b22072c5f680910ab62cb42938329063a059432085bf0b51059610b818102ee061417882ad054a19244b38a211652138c04182ed02c90bc610b818102ee0614502895d15ce2b94271808305e2059433382ed851e1fca0e5c18117da149c194864b09c2) (ReplayFast.packedGroup 6 0x50628c81870a5606142a385bf006a0f5c5a0846906ad04c60c3818311ea262400d821f05160ca429386410a6a1b8c35d8bb10faa16f44d88547134e048e2418122823f0ca4293800f05da190429a80b30c0a02dc04881870302060c0c2813511e224dc08f89690516087c00d81311302151c2df803512ea2d4c24183e502821c940d58147208202ea0a3c1910302060c196831b010207d4107896c8283060c0c3818111e20f940c289370906146429586bb0e9e02ec1af808106860ed41eb8978826306040c180b7001e04d40c388f10122159c51b87cb1016035432581ca80d702dc00780b90652149c17686410a6a02442b3806b066605040c38183127623d44d88131134d05061948527001e0bb43208535016e02442b381870302060c0c2813511e224dc4c0897502630f9c51b8483003a1f543a78360823f003c16680b6817306040c18b3d026a260a059c00f0a4e0ca4176863c80d7003c2938329030601ac4d982ed0f4901ae00780b70a4e0ca40c08183026a260c24087a4801f02dc04885270652061c0c1806b135e23ec05c821f0446262c1d3800f035a1e942a482ad0c7d003e048806b017202dc0c189af030e23ec11183a7001e087c4c5821713320c3c0c0897f030a24fc18d84850166048407880f30f32268a059c06b0172197c0f88183030e23ec10d898f012202dc4d78223074e16144dd84c3061a159c379903d02ba19da057c15102b22aa4090400f8306061c47d821f1316085c4cc821b131e061449f83290a560cb4007801d016602bc4dc854b038a17240f1820316c102e60c0818300d625fc0c2893f135e02dc05c814902a204c418582c3133a05040d68485023e02440c1806b01720524040818112fe061c47d8083133226bc09882c3133a05040d680b7058a263c2c183a701aa059c0ac814705d2159c37886f710161da40bd85bd0a720dfa098c181030602dc03580b9029225fc06a869b02ce05640a889af05d2061449f8527065205dc0988155035a05843a8876510162ec434981210c0a11fc31e85f313810556242828f177104c60c1806b030225fc0c388fb016e26bc098818502aa24fa0bdc183065a0c6c34986950c1216444d1819b041d059e0c1818700d623ec0c0897f029202dc0a880b9135e04c41748185127e212c0bb83230a42190c153868101aa1a6c12481ad090a0a3c3b28bb10f9a04820a4c0b9028e060c03589af016e06044bf813105d2061449f818711f6212c0bb83230a42052432182a70d02035434d8249035a0a3c35e86e50f9a02ea0a4c185030601ac49f818711f605244d780b7030225fc0988155909600447b3818300d6212c29741498172051c0c1806b135e06044bf82e9030e23ec0488527065205dc05d86bb029205540d6863d02c20f64555899d16720b0c18941558306061c03588fb028e06044bf8185127e0ca418d874d01e203cc13d89a28293060c0c3806b11f6051c05d86df10161aec4d7818112fe0ba40c2893f016e18140a481ad0e9a055434980d4829302e40c1806b135e06044bf82e902ee05840b38313058605220b3c183016e06043364161830a060c035893f050e05260a0899c8173051c0c1806b135e02dc0c0897f05d2061c47d81f1017213f426184bf13aa27040a480d502c205ec05d86df02ce202c837417b830a060c49f818711f6007419c89b882cf05240c1806b135e07c4164869d030225fc1748185127e02442b38527065205dc37086bb207a0c4c339828f0bb618f40d641618302060c035897f030e23ec196831b0102020c4cc820d00d6060c0c0897f030e23ec04289bf0106266405b80d50292051c4d780910ace16442d186b7208a0e9a0a4c18300d626bc15a80b68173060c03589af03e2060405b80b9029105760c08183016e07c403580b9135d05260c1806b135e0b2434e8147030225fc1748185127e02dc04885670a4e0ca40bb86770ffa201c404880b0eba0a3c14381ad133a035427686930ee6181423f8b7f0c79051e0c1806b135e06044bf82e9030a24fc0c388fb016e02442b3852702ee143428283e107ce27541d385850af216040f8900f028e19dc404875d05160a0c147898b134606b42a4861c828f02dc0c081830173191c06a406b816e01ac0a38149055602e20adc19b041105260c38181016e01ac094890b0122060c350869d074e286c2c08583141201fc02b8b2a828f061c0c080b700d604a44858223074e02440c1821b12d616145048583129207c41638567068a0cc440381a9029102e60c080b700d604a416386c102ee060c1918521017213fc281847f090a120c50781ad140e257c06a875d0f0e190c59985f30d0102e60c080b700d604a436080910ace060c05c8283051e0a1c4f581ad13ca03540a081f11292196c5998331100e1ff4405814709ca284430d82c107de0e9a0a3c187030202dc0358129121605dc3b983e70d260e9c30282c08283024429383230a420f642fa8ab70d0102e60c38181016e01ac094890b058e1b040bb81830d7a1d747f983130ed220247d08965140e050405c81470eb613142608b8d13a9051e05b806b0252060450382c70122159c27e815b0b720e9c0a38187030202dc0358129121602440c1858302ba25aa0adc081030202dc03581290a32060c2958591076e28341eb83511422139406a40b982ee)) (q (ReplayFast.packedGroup 6 0x1042091c5d30c4d04862488afa823f012c526411d892a0cca08bc3fb046d042626b832a81bf136c27540bd8816151205dc441154d02e617280b789a61a0a059c5bf0aa102be223834c813309d40d14091844a081a035c1e30315003e0c08183016e035403580b7001e02640978181030a060c09a8937051e12140c388f10d3e02442b381770c96138417580af130a12ec1648677100e20243b9875d07c20f9c10d8977130216144b540af81320bac007806b016e04bc0c08185030604d449b828f030e23c434f80910ace05dc05784b9096e25dc4bd85810b0e26044b582c501be14dc19c8974815f024405b800f013204bc09a80af05d61384325806b030206140c18937051e121441e818711e204dc34f832902ee0c6c3ab850f10161bec34986050c1225c43e6812101e209ea057c183030e060447883e107ce25dc2c089808133003c0c08183016e024404c812b01aa13840c38901097a01ac49d84850d3e159c0bb84a5001e02dc04c812b0302060c04880d509c2061c480812d097a01ac49d828f090a1a7c4fa80af017206040c3890102ee27fc1f38500815f060442c81870f9a240204cc00f016e06040c18973030e23d449d8099002204cc42287e4813306040c180b70122026406a800f12e6138c0c388f50bb601ac49d828f090a1a7c2b38177015e02cc4d880bb061a086c4c685850b0626a433385fc8177060c0bb893b030e23d40c0897309c602cc4d882f5023a0f8408485f9135102ce11183e7023902be05b809101322aac007849d0936049c627409980d602dc007893b051e121434f8091030e05dc0c180b309c604ac47a81171362088c1f38099131a02bc08e84bb097217f42c389a8815f060c00780b7016604ac0c388f5108a04cc3e6893a8133060c00780b7016604ac49d80af097212dc4d680bb016e003c059812b0306061c47a811713620f9c1118845026601ac49d828f090a02640a881210dee1b9405e80510fc902ee0c189a9030e23d400e8339134d02660c3818311ea0f9c1118098815f061c0c1800f016e02cc09588f5022e26c41f38223108a138c099806b12760a3c242869f02ee143c10e87cd015e02ea08bc183001e02dc059812b09c601ac49d84850d3e02442b3818102ee048c08f8989022e1e743b98771100e051c4c681451352160409881410bf9051e09181830ace160c2fe87b70d1505160c3818311ea01641ca41318246159c0c185850b02403c33b85fc822f003c05b80b30256060c0c388f500d624ec147869f012206041f089a90b0a263410d80d505ea045c084411f812202dc007812b0246061c0c188f509c601ac49d828f090a1a7c0c08177023e0f844d485810bfa04c40a0c64501a904c60958183030e23d40bb893b09c6048c08f83e1135216042fe8585201e006c10f8567021219dc0a9880317620482091c183097612e42fe85811351047e00d821f023b02bc287821d017504260c3818311ea159c0bb850507c226a42c28581201e17f43ae88090ced02ce03580b7001e24ec14784850122061c0c08183120225cc25e80b3139e006c08483e107ce27d44ff80b98b0a25ac1678055043102ce0c08187120202dc048818301662d1c10d896b0b0a27d41f081088167003c0c0818312e612f40c3890100d602dc49d828f090a1a7c048856702ee035427080b913e602cc08b810907c20f9c1ee89f513fe27dc2c285810a5225ac2fe89dd059e19dc1798fda821302dc00781810306035408b84e112e612f4035893b090a1a7c04885670a4e146419481770646148418d81850ee6201c19885fd0d02157455b86610bae0424078827b08de41fa08bc3230a42190c3408b30816706040c3890102ee14d42a580b2817300741f28500816716a44ff406b801e02dc04885670a4e0ca40c3818102ee060c0c2806b025612f409789011286280405c8117066619043d289f30a6a02cc4ff84830d4228dc3ea87210ee5045e05c800f016e01ac0958181025e280425e80910ace060c295832d0bb60f7c06a85fd09c22cc416986790ffa202c08b8309168e1a542a485910b91045e2ed806b016e003c097812b030228041ef85fd05a612f404885670cf220143b487fd1016060c06a8b3109c202e40c389010a4e0ca408b83070d26181431f85350a9202cc2de89fe822f176c03580b7001e04bc095818114020f7c2fe82d3097a02442b386791012201c0c180d50d3602e40bb875d022e0bbc0a241178d3606040c28943030e2404293832902ee0cb418d89650eba27cc179854d13ba18fc0cd85cd05a102e600780b700d604ac0c0812f140206144a18187120202440c189cf003602e455583df01aa2cc429f8b5c817302dc007806b025e06140c0812b1286061c480801b043e280404885670a4e0ca40c1863d0c8202cc05c80bd00aa015c4b589f50b0e15fc29985fd0c32185c2e9834520fe045c5e740b98302061c48083290a4e19040598535030a250c00d821f05161b8c35d8bb10faa16f44ff8547024627ca059c3e707ca27fc2a389f280d7003c05b80910ace149c1948187030602e417680b30c8201ac08f893b11ea047409883e707ca26c42a389a68263061c0c188f51312006c10f8131017504760c3818311ea262400d828b030225cc19485270c8214d42b3808102a202144d58141136228dc3ea8b510239) (ReplayFast.packedGroup 6 0x842386c443088e312a00bc95512a2181c4ab4013830e0614009890d00222532009c187030a005c00988ea80e30ca40c3832d030a06940e2870d00e11c5637e8f3316011c4e1318c248e2303dc07c8940810706040c18997010625e2387cbcb175e09945d947098226101c0744707879e082237dc4990546003a37bc32306361bce15b800e875f1bc41d7901100d91bc621a843900d91bae15086e7845a0712318c18d031e06bc31846e589ea11ba371c7050c7d08be37081a3060201920ddc1bb045e00d22dac18d0b6a063a370c1a1044e068a274c1890c010a9618c83170a8e0fdc31f86410b920a947fb416f85fe04540b7422389d21a6c11185931fb11b7e114820c8d6f157c2c542cd845a4082117c22f03150a5614a86b685230a4416646c9855e2d3c18946c3866e3d9a360c1f915311af61008780882310440e646bb824a264a26ac0e701d613540a6430f88820c3a35bc48d15e91ace54a8b4a8b472ba41eb43ed87da168c80f46958e461cd2347cff5096505c604f81710145136e26d814c8d1b0494089468b85fa08ac0324689892a18ea2dfc5bf0d0b162c2c4867985ca19de26986808ceb132424384ef00d9105e20b833e8ce702c41ce8095071d105e1a080b1082d19c61d0833c8cdf07b40f98e9e86bf0cdc1af41ad866a06b2282c3eb0a0919b619a8f668ccf0cdc80a4661866a1d520bdc3f702f504b62b2812c8cbf2a341a041498abe05220e5c497039504d60c781350315193e11682e503c918e61fb8f348c6f0ecc1c346338aca400230ecfa90a36053230cc3c906b107c602581f08c2f1d8c3b38f550c271abc58a42d188820b42188c4410621131661c84c71df50b4616884010eee1dfc7988743098a3d2a308c72d1eaa28ea283c1ef01ad1316121823909890b4622082d11ec1035e2838243047e1cec39e8f310e5a035c0ca4507831a063c0d281d30a0e0652307c18d031e06c40ed417d84e607fc0d140fb82f205f407d43f387e617ea304c69b0d3a19322fec5550bf708d42e345f9888210022fbc2550beb06d40c645f388821eca2dec5cd0b6d16e61338a6281a7011406945a98abe158c2e340c9846603222c3c0cd176504d612181a51ec903fe22282670d6a40543758f5501fe04d47d3458183a6162a1f2c2af07c9148628b816f078a0d621f2c26507c90f8e0668cb483a307cc0e842bb84c60ac41f141f78636148419182bb03ed15fe02290968937099c24d457b803632122bcc26304ce3a822b9c0cf1cdd143e0678e6c808301040a8850f0d6904f60208151027a1ad22a4c7bd0ae514a63148a828a1f1bac07f450d89aa057a284c565071d06ae39881aa8a0b147428a83f109660e22268c59b09a108562d9821489fb173427e45038a9a28e2280c04503de3d9c38e87311e8d13fe2b28fbe89fb18e42ff44ed923212963bc84a50efd13ae12a8f8d031a074c2bb86630c02180c2e6854d1f45139e0f78f4683571d040d544d18caa3ec40d98b710342063411282fd13960192263cbcd036a06343a2818a898b42940cb402593960092260c7170981127635f849c8987069431485408983098c5408a2f032d0d2630085fb053b0a741a4407d8aca01f225fc3490bfd09262b1824889733cec1a384a58e5a12763a181aa8937379c1318e448923159458c4485819a033c70344839bba034472b448187661672094c129047d10467c9857485d30f441ac407d80fa12bc25582e884830ac4120413d8dfe04f2205c44504ce1f8c3a3407d871e01f41c643fb85fa081a1f7c62b088a29121f3c243150107c608f81f087cb07b453341c79e720abc18981c71e890ee657f83b887c707bc53343df88a60d5a0f8c7cf07920d540f88358852f0a5c32043d9819e392a1dbc0cd1bb10e9e0678e3c874b0ac40e84313808a0c4a1b5c0cf06d50e6e0678e64872b3dcc1794393807e0114695437f83ae073a1b5c0cd1bbd05c627c817086c30bcc7a8876c86bf128415988fc869f08c47fb4345866a14ba199c1ed20250cc619a87e48657079c04c4325866a10da18ec1b314e50c1e513830686270abc0e743118012010400387670efe087a187c26500e10c360668de0861703346f1430984ce2a22183c443069d0c16180817085e7110c1a642ef8a22146c23642ed80ca3fe4293846c85d3012410b806d077a0e2a03ec3c5042d01de03b8aa100f90b7614e864083f70a6c2468fa8833b07ec0ce42cf85be0b74167832105be0b74064807685a7199432742d191461002167c07d07ea01da166c2f700c9085e1cd82168597068c551819e858f18ac52242c5868e3d5c35f8a6e85830e3c55784e6857b0abc156cb7b047d0aae0c2818301cd0a9e1578f44851f079c0ce428b85421902143c2b51e5d0a0e1b5845506ad09e626484d1071909861e3835884930f1c11bc38f0d4e0e2a10fc34f043b0ecc577838e825b12c40968261071d086e21e81a8824710f409142198c52188a10bc3a500d907de259800e83e302c41c741eb9f523eac0e5c48d06a506b62218ac50af506ae0228a4a83530cdc559417b84560c920bbc049163d059e2cd871482c30d8c309415d8d860e2a0acc03f17690556241861082a70a4c4c34149873e29d20a3c00d151d05162b08fbe8283157c56941378ac2169a099c37114fd04c60258a48825f0124307412d8aca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e0c3818506ea070c01a40118022004c02d80710a4e146419481870302060c18d818503ea0c4413d846f00a609dc07a8939009e23aa13bc18703062684027891e80a7016c0c381810306061407c893d009e23ba009c05b03ea2da400982670579004e18d832903ea01c43878b7300a62db40c28187016a004c18781a1031209da187c31b06520c8c19681f516de2da402d8183030a03bc38b873508362df42058b8084ef2da400183e7031d004e5b48b3b00b601c4194832d06362d9c13b81c504c6004a029c05b06520c8c196831b03ea2da45b7844300a6166c5b382630e41014e5b9834300b6149c2958b3b06ee0d7419f841b06c100460298011067e106c02d8a13169a07d421d8b49168a2d54205873516b100460c081850dee004400a894480a70c3c029805b06520c8c196831b03ea2dbc22282bd8e6a2e02029c5270a560034029833907fe10dc1bb81f50b36060c0c280ef0a7e062402d85870886300415e8c188b0f016c5fe82bd182910de21e805b0a4e0ca40c38183030a02d40fa80ef1692095422281f70c82188c5ac43ff80e20ca418d827b062307d439a4053830e06040c1831111e2014c4bb4311830e060402e804f12090c3e18883ff061d0c4618883ff80e2149c28c81f50e6a11ba188c05b00e20ca40c3818106360614484894700222cec2cd8b6904ee2d9c13189e8861f061c0c081831212013c4be42ed807e2d9215ec26302690ab60d2820f83da3d3437e40f393be03cc4a74139866e1f92094c05b0d6a1bfc0a881390df604a209dc04b0f5d04a60a8813b0d61048e1d9876e813f157c2c640838156208202dc07100b62f1c0c1818504aa10ec077405b80e2016c0568b6280b701c45d5803d00b62e14025871f0e26090c0c38181065a0c6c5d982af047e1d047b3800d0b42027c527405b8246020c02d8071030e06140068b410b4202d45d78bb7076a2f0c09481f5819e1ce2094c07117662edc5dd81f705a205145e5408380761c4c12185db00e2149c194818706460cb418d81850836020c5dd8bb3067e07dc1ad8129001a2d042d08b87016a00b45d78641176e0bb40d2830f1fd22f2a094c07117562eec19b82bc8107106c0c18185019e03a202dc05b0836020c0388187030a2ecc091800d1682168421780b5175e2eec5db82d117960ffc0388baf010214640c3852b065a0c6c5e1820f07ae07d448d412380e22ecc38980830076090c0c3832306362eac15b82af104a0ab202dc081009a1c4c0388183030a016c0e9818901d2033c4c98bbb16820cdc59286d480b7020c02d803b00e2061c0c1818501d2033c5dd8337016a0cfc5a0835b031600340d2858680b7020c04080710a3214ac5db812307ae016c0388bb70652061c0c18323065a0c6c0c280e9019e2eec0fb82ed028a296c47c405b8102146429583d700e22edc0418329030e060c191832d0636061402d80e9019e2eec0fb82ed028a296c489405b8a56020428c83d700e22edc02d8563066a01c40c1818501d2033c5d58bbb03ee05141888bca82470cd4041803b0e26090c03881870302060c48888f7120e016c5d98f6717561d04094408381021c4c0388519030e060c295832d063606140558b41010603a40678bb3005a07dc2cd8189175e02d409a8bb70d7205145e183d7041e0ed40fa8a4700aa265a041c0710d662edc04183b51786021c042871304862eac03883290156168418d8277007606040c18123009e25c421786b907ff05140fb412380e22ecc19485a1063609dc5d783351682061c0c28437154a3d9c1ff87670d721d040d2823f006a0acc1ad8bcf02460d32359c07101562d040c381850169020e21780710d662edc20d80ab01021464295832d06362eec2d08baf176607dc1688bcb028a0f5c10780828d6701c45db803b009e0cd420d807117561acc2178bba8d671c4c12180710d86001c3a0877f0d662eca38fc071066a047c5db471380e2060c191831b030a03bc20d842f17562eec19b80ad16c61c4c01e871f16961264379471380e206140c180ef085e02b45b1818f03a606340d28bb317760cdc0fb8187000200345a085a1016a00bc5d78bb706b60c3c5e581451e6e2f0a387c73504f51c264aa80f51559188e2e986228def061c0c081851206006447446cd8e26303a35cc0710e1d161e01086cd0d510ffe19a83258d720652038c0710ded0aae1a6835b067d01c60c3818303720aac5b48bd50e12306419b849901e2061c0c08183030a01c460a80b5168a0034562877f0b0e03a4089841b07fd01c61558b6901e20c940068b450b0e01c2192c2ab17aa30640c18185019a03a457b841b171e2d2c192877e80e3166c0388bf88e770c8c18d84b10de51c1e19a87e8813f1c1c04f42ab8dee0aac384c0d10302060c0c287088e73060c0c2842f01d11c961cf833c80e3061c0c081850222044c0168257087a070c03842ab85560d0c06687250e6b13fc0fb47258a4e14640c081851e811c5e31981f685571c5c0c18185019a03a4155841b048606040c281110226095c21e8a348e2f06040c28c2b0e2e095c3a947178e4a1c5c6258527065206040c18185019a0aac08980e9048610f421d823d188e18f439d87dd0e8e30fc1b385ac83ef14640fb4725819a2852390c187030a00b4017837500e11c5e0c08185019a11a4089421183e6) (ReplayFast.packedGroup 6 0x1b231dc68914fe18ea365c387045e0d62362c3bd16091a9e12a8f8d134a1bac2ff42d585aa3f3c37086a68d731164359c42900d917a683385e88d4f272c032468d8ba2003a345c5310bfd19d61f583f9014119ce29783b5162d19be1ab86e506a90f460258388875f01241d7432987a20ca2162c28105820d52000c2af000600041624667834a0f9a20fc201083d197e0de818a8ca70d6458283c28c7f13cc80d463186b22b0c27884c90ffe01b203ec04900f9085e16a82168c5f125431e462389ea0292096c0490259183e18a8321040d074602181d08bdf2bf432e8367058116e600481408b6b1ffc19f45a383de40e2119c18d0066038c19f41bb84de09cc0ae40c38466030a063c29f038903063c58810816b0cf419f83e904ed019e19c8125016a06ec1fa8067018e09dc23380c08b43136407440c1824a0c3c017816b018209da2cdc0491a59162681380e88b0f0cdc01e800d0d690c8e2b2832285871a6c161864b1789161618a8321041916067ff8225062a08322bac36906a914fe11480c685070d9c32e8afd050613d41de818100da0e7419d452b88520d02293cf8314da0a8428ccaf115f9131e2e88431157111c611a854b0cb111be1b8833e886f0fac19e44338abe1a1220cc3f100d900d61fa8034823b153408e863f0b9a180220bc2e105ca063a205c66f1b45100616a82f900c90ffe2d98b0d0aea1ec43dc43e7833e06840c6818b004b0bf40124141865e0504037872487873d8c117812e875f158c1c6c3a10159076619a81d9180d0c261848fa686a711941ac432d84ee0cfa194c3c300d905ce1d8834082df05bc0b9432389560e3218dc31b1dc20ad4727431b85620abc73c400f819e10bc007431186b22b0c278806c861f033434642ed86da0cf2160c4f5067a0fa405242bd8ba210b400742ab863e0a6426a4291890e11aa13fce6f0562392a13dc56503e1003e0078414826f0fac1fb8136801f003c20b4025801e009213bc00f0de109ae007863084b7003c3454249801e0eba11bc00f058108be0078674842f003c1484209801e19ca0fbc00f0b6907d600785a283b7003c11741b9801e183a0d6c00f098d061e007823680fb003c03e412d801e04b20c2c00f042d060e00782488303003c2194177801e1a9a0b0c00f02ed057600781da82ab003c3e840b1801e02c2094c00f0cbd048e0078418823f003c3e240ff801e17ba07bc00f0d9503ce00786c4817f003c0b040ad801e0572052c00f017d0256007809480df003c037406d801e01b2032c00f00c9016e00783c5078e01b4269805a80e30e7c1a0405b8b121634118865880a70f24197404f95d606a2020c04b04d500d60398af8803b062c19e85850aa5005e0ee82350315004e3f5872d076a07cc58981cd0b621602008c04b0291003e01a800f0622004c5ec805b066a060c0c381b9015a004439d8bdd00a61ad41ad889d15d61db2007c183030e06e405683110026004402d80170e76003c6258c390886013c39881230306061c0dc8b8100960604052832f03ce4284633400f8622005c39d804b00b6060c0c381b9015a00440c0800f0e1a27343b7400f8026005c39d804b0306061c0dc80ad00b630ac2228c2b0306061c0dc8b6d0022013c33387310932003c0a082a306fe30c200bc3110a4e01c428c801308e2060c0c381b9015a03cc00e80f70082016c00881f5002d010602d81510306061c0dc8011066a111c094876f0e0e01041d9825b065e06040c38909030a251c191832d02aa07944eb40f780b603cc0a88183030e06e4188852700e2146400984710022060461c8b81066a07d43868041121202ac5ac859b0d99007602d81830622149c0388519002611c40088185001218bc00e8c39189603a420d81ac803b0c4429380710a32004c23880090c5e016c0c18187037202b4008801d002f30ac00b8c14803b0c4429380710a32004c23880090c5e016c07981510306061c0dc80ad002206040c28335088e014c020894712120d6c133801d005e2d12079c05b0306061c0dc80ad0622149c0388519002611c40088b93174a0cd422386ad0d6a1dbc79f889d076603cc5cb84010836016c22382aa81e7159431784b100120e3a056c04505d9014e008805b0e1a1c1a009c3230636004c3794017866e03fa009c0350a3201c42938311096211bc13080f30ca6004c1b3833d06f20d4a009c51900e2149c18884b108de047c0c1818703720c6c194827b030a02d4191852b065a17240568f79041a07940d181c50026014c00b40f38a66159401a40178a4e0ca431f805b002e258c5308aad144a165429c8c54802f149c194863f0302005c4ed89f113de16543038c70802f149c194863f00b6061407a8709002e253429c8c5a815b016c0c08185015a254c4b0405380b606040c2805301e5004e18d851906220ca4038827f0a4e11bc02d801303e616545d28b97088a258a009cb7917d230240098b9e815b016c0c0818512c203e407b894a80a7016c0c081850e21013e0088f670d860cd4615403583ea07da009c32d0636082402d81870302060c0a881ed11fe25b402a89d2802302b4008831b065207d4191832d00262dbc5b4805b16ca07dc15b800f0aca0abc24c8fbf0b722e02009c01303ea0c440068b49168a016c03885270a320ca418d827b08de2d64222826704ed)) (q (ReplayFast.packedGroup 6 0x21e21eec3dd10e614dc43b43dd8a7a14e445a43bb90ce1774434408782a2217440d808710a90da644288870a7221b2148c63303d60f9414885d70962142a148c3e5052203ac2b2863303d61b14215846b0b86114c13d84ab0d8e01f403684dd09de13d427b848d010a119c33740858d3e0cdc19a83690cea0ce4201851b119e20bc46b88c710ca11f40bf84b707ba02143ce87750775100e19b8f151b86359467580ab0805146e245851b0b6618ac78e451b9e4618ac78944ab8c660a441f2842b03d60cdc07586c508d6170c46e86c700da13d427b84671192239443385931b8e38640a88e6888a71194229448b9e3e3c942d98f1688d70d9c2fe442b8d8a122c03684f508ca19743c64403905217842ee882316ea20ca1f2c291095614742b2839d023e0e1a148c3e508560a421f2c2910bae18cc0f5850b09620a462b282910a22146c28e839d095611ac2018387028a0f5a148c56507ca13bc14843e5866a0cdc0f58eed0c66142c2e98ef31d720f9427a893301e50f9619a83370aca41ec1c786cd1aae395c025839103ae06ac6da86d7028e0f9466e84d11d250a460948fbf0521169e1b7806c8b4337dc6d281511c910af645488b10bba22ba104c2bd1636082459740cb8146032c80183191f39133e1b1833c89931afc85044ad873a1a22206c40d070d12a624c8636881b1034299442b8bae12a421541eb894e07aa02ac4ad00aa015c43f44ad908e016441f44a78abe01c41cf86c5045e0e1c1a8872483d707ac1cf855f091a1b1c23584a7070e3efc34744a7873e157c386848d89de13d41c3440785c2063a0f5c55f0d8e0e7c0f58177070e13d4295806c83d70e7c28e85150682101c0f580950e4907ae20e855f071e0e1c00481eb090e12321e3c1a915da07621d1c35b164d0e662ea800e866715540c742e786d2108a085c3371edd03a6076810b01d10b660c586350d4104de84c87ad026d022633282b11596280c3be87c70112075c68142699d0239fc73a8d351ca6099c0eb903684c3075c18941fb940626d40958ad882ef12b43ab40eb82ee0e7c0bb81fb01d60f1c2b1838704c213bc37884c900e107ee1e3856306aa0984244845903d60e1c25385a683d70e8c1cc41cb85620cca0bbc3c70ac61b1434e86f481d705dc075418384d23f1465c861482ef00240c140eb878e158c0758387095e12ac1aa82610912169a075cfb701d504de0d3854282170a6c0f540eb821604dc07583c704c21db40fd85a10b11042e07583c70ac61a541ac8455083205dc3b684d909ae03a4085865b0b5e0b5415b414b8cbe019209bc3c70ae903ae1e384cf026e03ac07682d905ce052c0e581770cb510661aa835908ce10620e5c3c70396158c1c384af06aa169e03683f70b4d04de1e3856306aa1db409b86ca8edb0ce41aa44cf899e0f1c2b183550d8a0ce436544cf878e158c07580ed039601f40a684cf09b20e1a350cfff03ca08c42d5469d878e1972167c00900ca0b3c0dc4691835e06c403246538d421a7434f8b228997144434184b3895e1a42179c7610ef205ae1798aed0ed9029e025813b00820f3c26580a702d612ca29ac279091e01b2016c12500591236246858881270114698403385ce136a016c033005a024c1148478880311041a28a5f13790a6614c840080e701cc5de450d8b6614d41c883970d46170c3e088851ecd11b6244846c864b010c0f6832485830d541608356813700241d08f630ce2194c04d824b0ffe0d8c1e483c50a1a01b2329c1610706194a3bbc0091ec619c483d8279091e1dce1e6806c8ee30f7c004835506a602fc0368ff507111dbe0d3905a8ed30e8409d4765879601b21efc36507bd1cce14f87328ebf16cc3adc15110c91d660678e6a8aab1fd4077454f81c609347d5833e87e715541f9854e8bfb17f42a74757894e01b205ec35d034e1e9c05e410d85fe0432307c2750231088e0bf822287df0cdc1f7449b8936183a339c3350ce516d61b285b48b7f156c2df449b81e2126a2c6c58d031d0c7619a9048854b12541524167863a059a3aac0431605014e025805285ef0bdc7f640c9850a0ec40f1806b139211c47e3858c80530fe401480c88ea70d1c35f8b028a7f220442980850112207c29f887a8b1f1eec0cf458d83160d0419e844d0b1e16342ad84708ea32bdc005802f009240a21fac009014e028407e83f5200519d61fc80c481fb002433a90048033006407e474f83de373a3a6c4f50b4d1d260f78da088a7114c0364399873201b23a3cec308863b3a1fac3f506791d1670d82651bf1183e6ec82651bcd0ade17c860f056d1cee1ac83c500d91ce611885c88e6b132c277806c8e43075c0a34211866a0ed4108403786ea2e1c66081c3006d1c7e139826f00c91c5e1cf8ffb0e49188e31183568d2b012c0c141d183a207cc34a872a874b010c0f983a48e271ea42d98f8e8e2314c437a85af19823f8c21f470f84a20792386c341067a0fac13b42c586d20b12384c25501d91bfe36981588dd714542b186ea85fb0fe419e415b844e0bf40ad46fb83860dd400e46f7a0b63ccc2d146f3878a0ef413b80b5060b02fc1a04013876a00e42af8725073e0d6c0098a3c8147028418280a2857b002415e46f189660e1a375c3cb0de91b9651380ae8afb135c2be86828dc31454291846c8d9b15941c34689872e) (ReplayFast.packedGroup 6 0x282042c28b09120e440538291066e0cd404284ad010e3bd461780890f861afc2414089866a0cdc0f58eed1dd61a8c3758eee810f0a2c1ce8095091212b427b83a1010a0ddc19c80a7052207ac22d845d01d218ec33f800f081e2bdc0138005066a18d40c584d11ffe0f5404383bb057a16841578e631cb6126c0444087866a383c72f80871b7903a62e88209069215f418f82e1097d0216145833909122c2c1a8808508b21184074806c810b0a2c244808508ca12b2042c28b06a2029c14881eb066e0e8407585c3010a359478c8f111e2e3c4c0eb868711c223344458fe505dd021614e81eb01d6170c1458489095a13dc26e8351073a106405883a106722c2c053829104fe194c07b8c2f06d22be40c6854f0262021447188671192237446c88d11076239425d859307b611fc0bc83b884ff04240c540f786a20cdc07580b10672029c14881eb0c06090c0138c2f069e39bc13f80f6869f0cdc3648ed1056a03da14ec0a7053a0632145c33f085e0f9419f81eb0516029c1e18335066e3bac1ee834f03150f0e053812103190a2e1d080a703d618d40c581e50462154a053c28b09ea029c1ce80950169029e053828b09ea0f0c1e8833b0a5602521e8c4870d650f0e14583e9086d0a2e36380a7052207ac1e184ad08b60a2c21685d1165e082401383d109960c7c17085030d150f467e183488517029c17b828a85f3239c2c988ca8517029c1e183970e6a12b41e885b107fe07ac148839d0cfe117427b80f3066a0e3c025828b11ce232c43485931c1a36ec0a88e5c851707ac14880a701e60f0c1cb8735095a116c1ce867f07a216c41ff828b09ee0e8419a840905f223342ca841111223c146e085810ad614fa204c40d1e150be628d82ee85170cd414584090816103420888cd11b60bbc3248227041a0be445944118c8a164c462440d9dfe1994783440b866a239c46588e30b263c24783862b1df110267828f0b0b663bf21ffc5630e990f460f5829107860e7433f80a7095a0e5c39a83a1072203cc1e885630e9a08d47fb85330a96102419f43d1800a0cd42fd88c711ae237c47086451e0a358c78581d70b3210421e1c0a7081a0bde298800e85df164c25542838ad22212079c0f308b2114425683bd06a21ae419d40f3960a116422884ad0d720d02053c0f30a6e029a061c1ef0815029e053833701e603ac148828301863c9c15a8e6885070a440f583371e420ad473340c3814e0a4419b80c303ae35b408fc2b11a95030e07986c5023e07ac07585fb0306029c14880c3056a0a0c2d9865d066e3992141c88511ae193c32488de8187069419b8d6d0dee3a8c0d981b506aa3c641ad83ff0b660e441e885dc814f0cdc07980eb034a0a440f58005014e3c9c7908d6d03ae030c0e786f70e563a8c3d381b506aa2eb478c418389de060a053c0c3014e13bc07981838252121c11784ad099d030e07983bd023d029e19b80f301d6029c14881eb03060e242ba804b06aa12c432e852101860d6c1418e171ace33b46e28e6702a202ac40d4283834a001414181d7039e1cac36787a705de2c3429e854285df0cdc0018dc30cd233aa141c3371a3635a46848d2f0ebe35920c1c33701e603ac05381a5052207ac21e8391073a0e5c22985fb01ee043c14182ef03ae346c6b58d690d0e063c0c182f705aa34ea177cf1b1e3e385c29d83091d910a0e00281cf1f260cdc442888b1106220432285930aee3c6a07bc337115622b445388b30b26191478d8d691162075c084887c81e7029c0d2829103d6001419b833500060bbc77a8eed0dc203cc07b83c31aae075c141838914f63bbc2fd86f71d2606d40d78eeb0a1a16cc0f2864f11be235c16b864911590a0e19a833703d63bb405386e105de03cc1e18d5703ae381c1488ef5009636d428b8e5702a214fc15a8859021f08b452040a7866a0cdc08784551d260a4477a8283034a395c21581e703de029c77744558506012c148845508ce0f24256868f0711043e141804b021e115423383c9095a17f6582851d8712122e11783408907034c72b410f866a0cdc0f58eed05223bd414180f1036a2bdc7758f43021e120c0138651056a3bbc2d988ac85070cdc19a82831b6a041428e848b1d25147619a83371aae07ac77681a503ae083a245c283066a0cdc0828d571b6a07ac77682911dea06cc0d78cdd0186075c055881f03ca193c16b8833104a191c41a44698ce20e84024868f02ca0e241f5856307ad0a0e29b81eb052211542348467095a0cdc07584b1050614742fe8d6901d607ac148845508d2119c25684b1050614742fe848b0c66092c29ec3371e36030c29e88270ada15a440f883301720d022fec48b066e03ac258853b0d0e17f2319c3370496030c2ee882f0d0e14f66e380ab19dd122e19b80eb0962372424585371ad6092c29e8cf08bfb0cdc78c85b30a6e092c2eec3371ada372c679853d818602ac417453b9e3e1a1c790451d866e03ac25888c311c214746e2824b19da14dc0618d67015620d229bc09b1f6d0a0e2348f8305062bca28ec56d0ad2222c47382e514f21a0a28dc15b1fae082a26cc86b10a204ac46d442b88560652258c23508e22fda255c597113511f632288aa88571c64396857e87770eec42f43b9866a0ee2074c4d9019e03a2201c3ab06790f9608f835487bb0f7446e88b70a76))) (q (q (ReplayFast.packedGroup 6 0x20e40abc0590af500160298005066e423c76340b5816a03ac030856502ae0e2c13c83bd078a07d20abc29102ae0e141ac415780c21b341de83c504ed04fe02980610b3a167c2b48645117504c62b1838701870efc3b240b785b602da05cc061114a15b42b4887d017222c204ec3f70e4902260308089013a15ac2b788bc813b0184460856d11bd014e06f8052810b0f043b9405380c202140258053015902160618335066e04c4042408980c22224141887e80a7030c19b833502ae014c09f8f791dda02140308383013a022446385691171055e0618335066e021403081f31b6a012c0ab413f81860cdc19a808500c207cc6da804b027e055e1c483cd0e19051e19e834109a206b42478376827f04fc0a38565082e13320a3c0c3066a0cdc042806103e636d402580ac82871ddc7a4413f81860cdc19a808503e636d4083c04b0281030e0f38107033e021403083371ea604fc30c80c2827f01847a981e7020e067c042833702c6030c02585fc820f029c054405f80aa209c40c805f103d030e2c880c280a701840428591020e014a095c7250b89014e030833d025602142c8813f06ce147c042859100c20cdc0608053018504fe030808506820fdc0958335028e050c09f4147809607cc3a44143810a16440a48639031504fe2478085066e0cd4036842903de3a4a098c1f31b6904ae0f3819f010a1644030810788e20cf206ac0ab103d021604280d5066a018419b8f531ddd035608380d4824f018413b833a820f01842b181e7020e0e1c1e5870c820f01bc2d740f78a6216aa074c3650ffe0cea042c08501531bcc1ac408580c2092c0f380a7033e02a406f80e901ee03541a881eb00c203ac29b8085071103de06a806106c6122a074c33701d63c4a042c04b0109037e21780b481ab018419e40c181e60d04213842906ae0d8c39d40b580c20d02054c061164102762cc859711c1021e2d98f18810b0cdc78d8d691b8e33bc74f81d7034e083a030c085010e0d6403040958212101c341408b81160abc15a8ec4811739241588e6280c3021403080b1019e3dda031c531071d01861cf83a1066e0cd47768d5703ae018419a8337073e3bb41cb83911d72022c39487bd0aee018c77886651dea12bc2568e570d92178c2ef870504ee2342045c337066a0c4c72b406387420cd419b8d5708763ae41c886631cae001419b833500060c4c15786c90e621cbc12186d71eaa180403185cd027e3bcc0768fa70909018619a83371cae0e7c19a83371dda0e846ab81d70722018477a80d30e521ef42bb86651de210ec275842280c30e4404383a1073e0cd419b8eed0116355c0eb8085000a000c2848009009636d404a81cf0e621cbc36b8f550e42018466e80a91d721f1c11f8257048628ac0768e070672098c01881b31d25025619b83351715022e19a83371aae075c0028003027e018c36b87311cae0c4c75c4087810a0cdc19a837901d202c472b83a1013a144404387f5029a0b7c0c7408781d20cdc19a809d079a02141bc80b11b6a0df40a48eed074213e41e5851107d20ecc1c880951dea022c18780b51c0e10ec0a8867f010e3bc205ac337066a3bbc7768b871dd61d2c00585b30eb61212045c337066a36d46ab8cdd018a022c0558818816310bc050409586f2027427c84d9079a03a419b8335012a12446da40958c860e841be809d09f2144c26e80e906f60de40428095016220f4424815102ae02d2058c337066a02c44318861097a128c3ca878b089211dc23a885b0672217a058c15102ae04ac05a88d2812b030404a88610256234a04ac0c10c0a0cdc19a86070c1a02c42488f7d1c0e054404a886681170cd419b8d5719ba031404580ab025620b2058c643066e0cd4263843b1aae050c058848500150306302884901aa1834421900116b502d619b8335089e0304349409d81d20df41bc83e9010a0e441d0839f095a04c406f812708e61c1405a8337066a3bac776815900820274777874b01ee002c2d988d511c2181c779810d0c49037e074808507d20de41d0839f095a049c19b833502623bac77684730722051c382815901020104777874b0b66235c46a88e110ca237427082f50c0e11243cb878f0ed6237c083881514521a4c095864301be21320acc337066a33746ab83b307ae36d406285910156022c416882b106a20c427182f50c0e1a5c0608448828f02d42564131826212b2045c005000602ac04586ff0db102d61b980b482630dc405a4127884e028207bc8e5112e165446e40e9810a0f1405f835681ab21244288607109d02c619b815110c6218442f84df08ea128c21087830f2902860678412812b2d6c42b408985f2237a043c66510d102160538c2f072e0a2c24484ad010e117422d808506ce0e84148833501123c3c6b18ec51c26398c1578267209d02261cb828b010a0d9c002833501121f0c35f81cf01a60ac47244089872e0a2c24484ad010e117422d80b109ee02141b3829103d60e4419a8027012a02842bb80890cca1fd47608e5f055e21f2050c005066a382c7818e5b1d7a0ad413387c681130cd42bb86650112397a04ac3970516021c058812681130ad423e80d4810f0e5c1458489095a13dc1ce8095010a0d9c1ba83a1014e0a440f58391066e0cd40018eed19ba3bd46ab8c2f1cae034c39886d702b2051c0548db50096) (ReplayFast.packedGroup 6 0xb1a109c0030ea5083e00187128413000c47e41f58006412a0f5c0031e79071e0018726827b000c09e41c5800612e20ccc003038d05fe001850082f3000c381417580062c720b7c0030ae1059600189d882c7000c522415b8006402a0acc0030d59055e00186a88287000c358413f80061ad209bc0030f5104be0018f3a824f000c297412180061eaa08fc0031ecd001e00180068237000c36a411780063d5a08ac0031ed5044600187e481eb044434c8114819303242ad852c811302240c740e186ba076206fc2551f1a108c7d5808881bb09547c6843b0441013e1ad804e81ab11041e340c5872a0d1205cc1a5033e06840f382570aad02de12a8f8d084600ac04440b58b9a095421d84fd0d4d029e001834680cf092c58580671ef9025e0d3806e810f185c043409188820d742928acc811310ec2aa8340810f0b44041caed180d01be001845e80c3000c540405f800641da02cc0030981015e0018f3680ab0ecc09b405380063d7a019c3730b4d00be0f980032115008e0018b068043000c7ac401f82de044a00bc00320161fc44ec40058c3e0a5c31340038006037c19a8337000a008c7bc809d0abe07ac00b802f044a074c00f8d5700a6018481c872b1e621c8c0108db5067a02b400481471d2602441fd8301054a04643128e0703323bca010c0df066a0cdc002802300063de42d8805300c204ec0258eef09020cba001c017005e089406f8005066a0cdc00f8d5700a601840018eed1ffe1c3c850833d031a1cac1ad81a50d9e3cc43d381951d2606b432a8eeb19ba2c340108eef015604ec6da4023802e00bc112801f05ca079400280df066a0cdc019867b1de2157c01782e50cc6074c00f8d5700a601840019039067a0d04056872b0e520d6c20d80090d9e1e842f58243031a13540d2811b0056008c66e4033805e160c2af8061068217c4342402f81be001419a8337003e355c02b8055006600bc06f8005066a0cdc00b8061013e3bb404483ed04560e2c2b185a905da1712017c0df000a0cd419b801f1aae015c02a8061009636d4019809f1dda00bc0eb80d519b90156030805e805f037c19a8337000a01841548057002e007c6ab8eed03ae207c02a803301121ba41fb833b01c200ba02bc017003e01841148057009611e419e405781be0cdc19a800500c2005c00f80970452355c1c5832f0ac63bb477781d700ae0aa477585c52105015e06f801f00c2005c04b838b0aca0e247e69002802f037c0028335066e007c6ab805300c2223c00b82a900de015c43d80591042075c08b86b71dd901be0028337066a037c03080170552337400f8d5700a6012c19e8db50cea020a02bc061002e0aa4029801f00de20840a0806101be0cd419b8005003e005c0298d57111e015c42082e305da0aa466e80ab1b6a04ec7768f35112a15a426d889880df0bf457c401781be0cd419b800500de3bb4030855f002e162c7bc82e500a6223c00f8d57067a0d0405681dd09a6012c23c814d1042015c420401781be0cd419b800500de3bb42af806100a6223c00f8d57013a0cf41a080ad002e1c5c1bb804b0b9211e46da816710423a4c02b8059041e21040d280e5031901be02980610ace01bc44a8bbf067901be2b3800501be0cdc19a8eeb00c2014c447801f0ada15a443d88990c9e21bc0c683410a72048444b401f803e01840378565086e41ea037c0df003e01242828670803f037c19a8337000a014c0308e57003e04bc20e816507663bb42b185651ec63bbc77a857f056a1cac391859d027e16c405c80b70112226416b87f8803f007c2b1907b00de007c2b1907b09e2049a00fc0df000a0cdc19a84991cae0124029801f029212bc7768f631dea15fc15a872f0fee0b4c21d8ef0803f007c1eb907b0aca11a200fc68f003715940a14005800a1864148804b07920d5406f8505000a0f2402580610a3a1862002c6c50036001429b80c4800b007c00280a706b1001600281a102b1007e1e280610d8a09dc1a0401b8502029c07a80dc800b14dc030824b016a0cdc06f800519e6372c36280531ada031405588210036066c0ab401b80c2092c05a833701be00146798dcb1ada02ac36280c501d6006c40e81eb15fa3c640d383e71d45006e19b8cf31b9635b40558f211e4e014c0628821203e29b4043882e800b006c002819b07cd006e075820b000b02a4002833701d6037c02980a70a6e0a54437889b106e047c00d801f104219d4446411f99de1a1c6784005800a047c0ab815981ba0cdc07580df00a601841a0818b0d8a0634590820b0e720484071886f1042225444b88370a72006c6754157816a03ac0298061014e056c1498281111e20841f08b21038a084c1168341031e21ec22680590e6e226208fc06101ea00a419e40f58a6e1b142dd818a800b03ac139800501ea1b7c0cf40f5814e00a41ab400587be14dc137827504e6181405a833701d6037c0298061000a047c053815b06ae0a041ac8ac3111e224c4108fab078a05fc1f0883702ea01b444d847b10aa12d427280f50d36112a08fc061066e067c43a881d0b0a083415c822510e221b402c811e800b0f7c29b826f04ea09cc12b80eb01be06940cf80dd0b0a08347d4825b044a29b400281570c3602a20abc159034a018419b8369107622fc0ab883082b3069403083370c5214e41b4882f117a)) (q (ReplayFast.packedGroup 6 0x1da46af42599d82380466c82f30e5a09641de8d5284b30ebc77182871ca505ae0258f7d024e029c7b98a5f0d7e10840b5842b010e07a6037825d04b2014c3fb8f550cca0ac410486090c9a08fc28380d70932127c34b824703d2010440b8bc10eb910ae0258f7d0856345c0eb81790b460e4409d8dfe88570ebc214cdff050e376a210c04b1efa17bc210835f00b23772213c3c11a3110862f78219083b3afc1438e4884331da409d82191a91103e11c83ad80b20bd60e28de884733b140278e048273103c01b856703220b4c0398139193a36bc158850707ae37541d78d0e827301cc097872d05ea0d7c03781391b2e0ac4283413986be06442b382d3026e1e8401b83af0b6e176411c8499075a00e409c8c8f001a340a1d6c563015a29ec1e5840c85eb034c6d682871b21034e1d78d0503ae034c6c842d3816e0eb4063429f853e0bd2119c1c306ea08ca11cc257024e297c3328209080a08e421e82d28833095c02a8e36882b3ae402c8e0688270ac41bc44119c260164762440f9b4e069e0e28d9280e736cc0e28d9c80ab069c1ae8acd00aa01cc2a243f5838a0fb602c8dde87933b4402c8e1c865b01646c442a9825e1cb415881c506fe34ba10cc39106ad032e1e48af7058a14dc06583f509ee1862065c04b1efa032a063cf8d134a022411680c68067086419e8341087200ca10cc39d072e00cc1964073887a14c410c401f819a049400f843d08ae12b45584037855210fc0398036875b10ec21189a50ab209542a680950c05057e02483a10ce23d8c56e836d01ca057a132c1ed04c90ab60c7818d03a60ab2065c6c5019502ae00680aa82d305a41f6430f8d8a1dc2126c1c103ed022612a808883830704126411d892a0472155c4ef061d04f615a813c82570eb4548407181d601c425382ab15fa04ac04f83210ced0b4606682d0881b0e5c1ce838b84ee11bc036424b873e092a09ec1510e0204f2068c56307160e5c37a409f9ef2027404f409981a2026201dc03b07bd055e38b81568817102c6d343e5819e0f92205c04f1afd0a76003829c8573001c330877f0571101e0b78111030b01140c24157873e0d0420d8156851f069414744038e421b4c09b43c5892e0dda055c03b0155055e5a58439093204c202dc55d0d8a17bc1cf8071067a1ffc02d40ab8156055a182c0090719061e00485650d8a061c1e286230a6a0c1202dc05b0d950ffe30a87e100a50d5620d8354852700fc14943c7895e0f1a04fc09f0e723de2086c10d15ed0fde25087e6821b080c32883cf0ac62c44305810c860f0ad41eb421d8886014c183889d04390d161a2855287db09c40ff8302879b012c28a83cd20090fa625083e881970f2402582c50a6e032a1f4c2b514d508d62c782350f7d0f962ea842f0ef610520acc03b02b10b4e16985e687c3128415985f28133118c04c83e10c7e183a0e8c3b503a103ce15880f287c3118c7cd4159801a02ac36d8158802b005404643df863a049a1eec22906fd0f6e15883d7807e0dfc148c00d05210f461cf8f52817711041cf80ba878f012c04285088527003414943c39576017a1e0c2b106ff00fc1bf43bf83ae1d521c4c5b307110dee01f81d706f50ef601f82c6877704dc332854882672c9c099836d053201b40bb845d01610ee605382b1113d0e56798876e86a300fc1a8438f80860c721c4c3b5162502460d3809081771c941a0835b083602ec1a6405586ba01541a54387885e3d8a1c2c25b15990a4e1ae870684cb008c7dc829283df08a40e6419383de09940c942ef84aa0bba1c1c1ed01ad0dee158822a86f3098c09a43718e86184a1b4c5790e8a37b21abc1d702f10d5613380610a52058a1a8c1d700ad064e39f81a503261c6438d872d1eaa20347bf434f819e2bda08bc2b1007e045a1a4c1a505030d6c0b241178502045a1a3ccd3161a3352184c24300c103ce343830881831ccc7d440bf81e603041ab8359078a02fa1a2c62f0aa10cde05386bf07490cd61b18402826b1f1c0e98134865f07b415880d6864b0994037c06f145e0182191ccdb001a3552189ccd3001a3532180cccd001a351a08fc11f05f31c7439884e685eb0634373818e85df03b4166c18d059a063a126c24d03190bae20d8b3485cb1d0439882b114750b0e17582c285570e7c219429f853e0aaa05ac0b701690a861cb834082571964095409589ae025205bc0b71349027e1cf809e85330e742954227844e0a6202dc3eb00b50476150811c8587138416142138086084a110c447044103167be8caa809f110c02780c485af0b5c7084047808e3df2170cc9f028a326a16fcce7028a338a16dcdff1f8a3b9216bc26500c1055e3c4815682c315940b042d38c521892168c375024a0aa41cb8750830b00fc681401b830a148c00d40e980963df203ec0e900f9087e1a28a5f1ee6110410f42c7801a044215ec1d702b50a5e0d38296830b01242b282bd07160e3c2578184857b01241e68085030a0c8a041cf7314be020a15cc4a916950a763bf87670107020c2fc40e9874203a214bc1ef004504b6067812c852708a437e4291823e1cc2141c2b105050a2e13381168507017c140ca7703d505be0b780a684ff0ac40f5427984ae0182137c7a70241096e79f8120849716fc1a0422ba12a029a114c6bf014d000e00185e8844b000c19242218006) (ReplayFast.packedGroup 6 0x340a048cda71b5e32440488db081af3b1c76b8313053903260d280aa817b366c0438d928043004401b81c10322159409d8fbf0a22144c25780bd06b603241cf81410b721b341a0848d026200e41d984f904160d2c3b087630ece3dcc3968f550d5e035c32d867d0042038c089827d060605540a54021831e06340aa81a50041035e0e082a32046035c7da81190926090c11f810501ba3cbc0e98ac905b5041617c8e5081bb07247978fca81af0c54128824c8193004409d84af0a22159480080c9031e0634538810f0cb503260c88011017a0d6c2b2900103823efc09d85130c7a12bc288824304a2032418c81e50df2062c15182fb034a035c3b087630ece1cb47aa86af032a08fc0f68d0506fe36aa06bc34d069610f41d984fa817b159480081c11f7e04ec289863d095e1c9419e80bd095e14442b286f9056e057c1f940c980ca06f40c582310aa102f618a8251082e093432d4021832e065412b81e7060500460088f5307420082033cf53031e1fd47ae4021802210bc7a9833f07e2008421780cf05321624033802302663eaa010c011017e10bc19f837306b63d4c1f882f7019e0a640bb80210b1208dc21e802b0072062c0e9812f02421cb479f834d0116073a033c31f0b12053414d80ec804702fc1e28b26804310bc0108b2701620dcc0bb402186de0e5c19d401f9bfe110c75f40118322007c2b3812b00aa008403380110abe0e7c38b81070e4a0d042c68433004e077404e802306ee01b41e58131037e12342798155017a176413e817b060502f62d783fb040e0a94312409384de150a011c09f0cb20c84340401f8046007a037c4f706b100460338055019204ac0e086fb01260e2c2898fa9029200442af839f0b721c94125803906821634219848d06b6106c0e981e10a8e135429982430bb2189412b80d701ba0d840378715017a369a06ec7151afe1b246be40d78116073c3978f55047635246678ebf001a047a033c06700aa04ac1cf87170e4a0d042c6843303ba196404e813106ee01b427982aa81a73ae40e28e56818b09946d2409387520bb2037cd6d1e4e33cc18e82f880cf070406680550abe0e7c392824b02760d042c68433091a0554238816d1fba063202ac43b1f1a108c4d2855904aa0374084811c803f007c049802100ce031402a807300de016470b406f8562141c0bc80d3007e104c0378e2681a7013c68f40739d92013c6fe405580aa034c15883af070634346c3803f0825019e70580591d79007e0668af70126008406b8073019a2bdc02a808702720ac41c180671ba20ebc3758d0d003e049c01f831d1931035e1328db88127035c01080931e423b2470b82bb08263c6c01f83af1acd024e0858105046605ac158850702f2045401f809282f30ebc1d084211c4d05ae66a8dfd05e61cb41de8d4f075e3b6c1438e4e820b38b42218ab1074235d401f82330209042e7828e0b1d7a098c15d81cb04823bfc6dc8f550ed208cc6ad8ce10b0e396a06bc0cd15ee035c7908dc5065e3b2206bc0cd15ee04ec18d810b01ae019c0f3856302bf0f2c2d7410b819a2bdc1688dab19aa393c0f682ad0216057c0068d4e8277103419e834106da09da09cc2651ba50456082841305ca32bc18e8d1e820b33ec1ef8d74804300841cf855900e1008607580cb00420314069c0550562019e06b83830e9d00860c885ef019603347be806700920c6c069824300420152062ce2d00b23b8205ecd830576371a04bc12104ca3cc46488dad0ede36a2039c2651b8901561328daa8047099409c802300e50106712815b1c65008e0c8856705a6012c7be809700460fd402c82b1038a04540f48de48047025c02a81bf00963df406580a70d7e008c12c80a70d7e107402784288047010409d83cf0fb213cc58881e7040a07f40328635034a008a04bc04b1efa032c1d6810480df010409d86eb0fb101560c8856705a6012c7be80cb00de025c05e84150562048402c805f0a0e3cfc79887a71c2a031412b874500aa386205ec0bd056205ac043850700b207a4717416b824201647988e0919521dbc70640bd808212643b482b10412097452a842c812f048479f8f310f4e05ac20a8cd11d8e37e404b8acd0ede02f412b874700aa3b2a0b5c1211e6205ac0bc804f194e37ec3b78dfe82f33aec667876f1d7d05ae09d83910ed205ac0278e0106ae345a0b5c2191d8101be2088105079201bc090804f1e62389465b876f1c6501be0438121009e01bc79f8f310f4e389420c8cb6820b08e476840d3853e0632039c56703220b4c0b5807301a6069c1588179020a0ebc283832c82f30ac40bc83dd1a1d05e61af80a70d7e0f0468140d39b4e369409080a7009e3cc435f8d7f01a603347db8dad0726139a0b5c2c50322159c169813901d605ac0bc8297032614dc1544297865a01640908d85072a32320c9c6f301d63df415f85370072064c1af8c9d060e343a0c9cd9b0326365a0bccda919220a5c6d6416b9b9a328414b8dd6827306442b382d30272012c7be816b0792012c7be83f51d9a029c35f83791a96075c0bc85a3072204ec7654379875e096676582871c9505ae2b3804b1efa08cc2f7819105a6103c0b5825904ba0ac4283842b085a29541bc8499007e01046bb442d99660f5c691442b875e0e84717842188862ac212ece0f19ca0ac415d83d71e0e)))) (q (q (q (ReplayFast.packedGroup 6 0x15940568391060a001409781370f621e7c031821f1c45018e0ad821503a6075c1ae8b71190100c600381308043001c0d68130800b16e4002801780123e92002c4ff0042001c0028017010a024c0188deb00c6345a049c0071bea018c6934085800e37c468f8063830a0102018c007006213440c280411a42347464085b31a320d741e18092808300241d081950ce100c66f98d151bde19c41ad8190802f001c0d68ded1bd637d468a8f63083613b41db40058042001c0268017000a06b40188df51be20f6c6524005800e008400b80051bea0dec6f84005800e008400b803f009a13440c2819702fa069c1c880050a261c14052862504ae01040eb82831c59010682980411c5900161ce8009095a02141e684f309ee018c00241a7830a0024056833d0682051c298848f0dc200120bec6c102fa173412780650c6a094c0c7826b087613a20cbc0070042061400b84d1007e00240cb8391067a06562828146830b1bcc18740179bd637fc6fe81ad03ae37ec33380168043001c00481450ac603ac2de8305015a0e440108deb1bfa37e468b810d09a2075c6bf811b030900860048563015a0e441828195021a134401081970506349a0cbc2831c5a36342018cb6832b37d40948df11a2a064e33281d70d560f020c8c3b9145e05920c2cccf02ff013c653417b9c76071474141799a52071469b41778b823d3a0b9c3bd1a8105b66aa81f51a99057e006866882b30c5417f81da82af1c2c2a84155800e3a0a03cc3ab05fa01e2023c047025504ce1a7812a82533a340e28e42813b12441e883871d6a3abc6a1809d1c85044e20d833f06b6090c2f0813281af084c09540bb80723e9205ac1e703dd027e291863d0b59015e02b80b5013e02ea05ac0d70169015681d805481c30c44117812880af06b402b823501fd027e02b80d702d60d0c04f805481af06b407080570922035a070c1130686015c04f80e0822702ec02d805701c306b406bc5db021102ee26880ba80d70d742a1405781d6015c03540b39f6605540ac406b89a2015404340578922015c6d381991b25015e059849101ae13440d682f100ae36c46d480e11921015e04f80d709a23ecc521816b05e201ac0d685910c86055c02b811282af01ac0ab8c97077a342a0abc441070a0fbc0ab8c8c81af027c0d685911b6a36946db8a43022a05ac1f7815f1b01027e268809f017701ac68383bd1925027e17880bb1b9206b481d816b1b8618ac02987b5073e027c1758340817702ec0358127009e362c0b68c9f0366035a0b6c06b1a22003408786c2827f1b1407583670e4a04fa05ac68d02d501ae4e4806b050a0ec40f180b502e505ae6cc81c51b5d057601f800d00d904ae6cf81c51b1d02ce160836507ce06c409580b304020ca414641578d7a05740ab415f8d7a055c18f815d816618d20abca9b0d7a0194136815682b302cc0c541578d7a1a440d04153835e062a0a6c5230a2a12b405640c986ba03220a5c201179a107a0a4c0eb010d050e0a9827102a902ce3488155153900760da818d12420074059870b0bda18ba09fc52708d6171c1938518827729c45ba818e827307147224135838a38f2099d0870319031e05b80c6826337ac08fc1c51bb1000e0018aed03e9047672882b51dcd01ee02483a10ce200a403d41199b5236b40ad8daa822b36fc0a28dba82270b84650410f80860612085c1a5002d0296370846d014904261cf809f068219e42c641078c563c32062c70505b902f6022803f1a5d027615a83dc80631bec0e1843f06ea18d41ea8030812f090c1dc409186ba07d2043c39f0e2e092c392834106ee027421940739b4e0a746d8403784aa0b3401b404b80961352036c13f02860ac4308405984a2077c0c7404b8c3a124a01bc0cf08621c22010c043007e340200dc15d031500461218278800f00442488021006e001c06580eb058a025a003c011003605840108d490aca00fc062804b015a0e740538109000e00cc0068cce806f00440b085650042006c2f7813b1d7235242888109006e36946678043001a39240f6800702fe08940ac877f1d7e06941d9815705b1008602c802104f6004202cc021012200440b082c5064a099464f8057877a3442010c0210122004400d856500963df4056839d072e04240368277067e125c199824300b20b5a010c0910036029c13283711b7d006e0108011003600840838011010e01cc6a58ec9007e075c02b8ecb017a0b1c668407380e6004404380210aca012c056839d072e3df40848277067e0d6c10e81d91c05042628983c68107013c09380831c0501ce04380731a96004404381451d96029c35f86af007e139a039c01105e200440a28087004204242b2804b00e6087468b83511bfd04260748020820b15941c64087804202440258f7d010e0fb4010804b1efa06441b480450209021e04381c500b2379a082c2af0269035e35d818a816b0394014807e804300440b08020812313fc0084021816a004401080bd025e04843968f31072609942738dac804302d400880210322031c04b81450726035c1328090817b00cc25785130a2a144405b83cb02620e7c388850a816b02d413281c5017902d60088565004206442e980b5020a06fc0198513095e04243208ab70cae0e7c33e848d1f6a1892084c5d30a2212bc285410584ca071406ecc8f077a) (ReplayFast.packedGroup 6 0x6a403086290836090c05680c51e0d031e06380bd814602f403c81c51cc5031e01e80a3018e13fc78440c78146031c06680d305e2396a069c1c500f1033605185b91e05031e03c812f0e5a001c05180ad0486018412b80c71d36068c0f382a71cc1031e03c80ad0486018412b85b3000e028c2e980c70193071471d40c7826e1e7c1f384c30c4103162e785fe817b00f405e85b9018a00c41fe80a300f2025c02084d11aba0574671409780f2025c05640c580620ff405180c5014601e4158803f02ba2d5c0d98ce0817b001c05180bd025203242dc8e96817b02d406340ad831e06340e9810a807b001c0518079017a00f40668e9d0562033c74d80ad0b7a04a2056c0a3000e01e400483af0ac602b406b8d38819b028c0038031007a01e400281451486033201ec0310b22028c03c800509a2034c01e8ce905be290c1f78ce4807b00c41f380b5017a159c7a180d30b2201e400280db007a1114133812f02c60ffc06781a900c2049c3d8828908361bb452f834101f610141c881d50585036e06d800501a6028c078814500763c3206dc03107fa0f9c05a80bd0ace3d0c06980a300f200141f7803d028a036c0208d6281b7028c04583d6807b00141f381b109a22a6c2b38591014603c47878f4f007a0b2c167811503ce358402182912141034e05e80790562033c069866501b60574051803107fa0014020810d1a5a341c250813c81b700c41fe84d1014601e400480410ac602b464180d78722064a069c4d1014601e4069815d19ca16f467340d380620ff402080a31abe16f46b040cf80f20a2c00240cd82520fbc74d40c9800e028c018807906be38ea05ec03107fa001c05180790b723a5c2688ce1017a3c140ae80c58082356a05ec031014601e4002814514863c0c1f78f00816b00c4002804f035a001c2f7817a80f3001c05a807901463aec7438031000a39340c385b901d63b6405e83e91da902d60028031035a17bc027815481470014027803080f300c403c800701463a0c2dc809b01d63a2469b8e8b03ae032c06b40a3814600240a080b5017b13440c3809b030a336c72a8edf1dd20c1c6aa40b585820d6c1f381b1034a00240fa80b50282001407880df1db902d601883e705820d6c0d281f5000a111405281a9024e048420d8a5f0f4e0d042028545072212dc31684250206201c29b80b503ae0f740ba82c9143d02d60758d50814700c41fe80411a9200fc26882c7199d01e602780048063033c01840358d1a33f2018c0350062001c0e283a6806b00c40038e84806303340d680311d8e3bac1cd8045055e2d5c0d581b319d60c740208d64806303340698667020a00c401a80050242071479f80af1cd900d601a8031050613fc0e28572806b033402080bc806300140788fb301be002408283d9008a3b340fa8ecf09a200c419e833f208e063c0e98035016a1344668800501e200240d18273037605c40648d4a8063134400280f11f66037c06681ad1f5601e41a0803107e2009412880c506ee054c38f84890c4901e62688cd1000a03c400480cd0672036c0a3851507d601e41fc8d4b0146003420340df816e037a082c35b06ba0cfc08f810519a1047e52b80e320d9041619f8009208e295c0e28cbc819b061400280f100760f9c0d282c106b606b40668ec71d9e07d476640cd819a06b40e2839a819b03340e28758819b0f9c0d282c106b607d40cc850e804b06240d08025033d0016066800481c305b46a940d187ce0694160835b058a36546e88dab1b9e0abc24e87fb030e026c1fb8092819302ac6d340c19a6602ac65f40b9841a16040a940418012041402040939aea374c0558cfa812302ac6a7406f9cfa02947394063864e0c7c0f2866a807b1584101814b059500ee26880890846125c060403186660d02010c4f900dd005e160836306ca3fd40704005800a005c2b1830501d6002400381411be2382c68f81ad021a059c70f83e71b0e03246574005802e158c18280eb000a00242b38021006206b40a5810d02ce02b41f3839103621a4401e86e300c6348c0b5803b1965018e2b180ad029a290c129809501a2180c1e58180804300c42b380170ac60c140758005001206b40a5810d02ce02b416583e70722079c0d2803d0042029c2648d24807b32a468c84031b01008605386bf214234740488c80802f005c01085b9000a018c049803d1c56389c7168e170172382c1f0830c817306b470f80051c560b0416283e706b60d940d280c103ea0224714403d8126018c010803d023e02e40538e0d1c661afc04d83c11a41047e0d68e0905820b1404d83e706b632b468e81a50156032c6c240b9814e1afc0528e130082109a052c2c106920f9a01ec0050126018c01083430082029401e8e1d06d6346c15983dc807b0bd40028127014e1afc05c8de71a4a0d7c01e8e35063a02dc1f140b987c20f0468940a59c62386471984010615024e0318085800e047a031c005004216e47028dff1bfa380c03180071bd5018e3438df9035a37ec029812f0fc21fac06a8df7058202e41404021804200242dc8565015a0e44182818700c6382c7068e09057a3462031c5b9092200c4268800500421594182809300c638c470c8e211962021469040939c56385c68f8e1f195e0216220829280c700242b280ad07220c1424880631a360af470a40638012)) (q (ReplayFast.packedGroup 6 0x3452023c0890ab2108c05b849707560dda022c047008a32ec1de859b0015011e0238001038a3ae2023c047038a01141de8cce808f011c0e28d48808f014c44e81611ec6106c48c81c51d89011600384d102f5006e100801a808316dc06180f6807f000449085d902ee0e7c0a34005887601540024031816600a6166809a804b09dc2568340801301641f383350d220924018800908ce09c4450400980120f9c16080290b6a002c7d984d10056009401f80b5067201fa01fc0e51fa900ae0c780690135009e0638e88800300041e882f7085e3d4c19f838705323e9403180a307020df424b80b105b212b4015845d1f51008e15882b51c71006e348819d00c90006248802307a2010401180070002006c745801707323a3c10881328003008c0d680bf007e009c0968007002e029c35f80bd00020e940234027800e0f4405f8e971a72075c109813280470f4401180bf004e3af40e28e5a804f0f4405f80230d1a017475f8ef91e0e000401f8027008a3c247858409026e18ac1dc879f0f4200da02ec0bf0046017405e80070191017605f802300ba3aec0e28e5880bb16cc02e84910d1a02fc0008027026e1e7c005803900be074c0c5818f034a090c2a083b9020e3c3a02fc0bf011608aa02ec5b30d1a02fc76084911d8a04dc33283bb0f3e2ad4107404580460f4405f8eff025e1cb40968e5d04c2357201fc0071d31008e01184d1001610bc05f833f06820a841c080a106ed008e01e8007004604ac1da81271ee60e8c1a54023807e0f440118edb07ba124408e4023800203c40e28022807f0e1c6a881c51a6500de08985e4806b001c745402781d2026200ec1490211006e00082d1000e06b400d8043007e011409580091a51006e24881ad000e005c1728f730dba006c095866d003a0c7400a83871a8100561da81f3002a0d2a00ec2b1199207441da83e51995006e0748000801f01647d98691003500061c380270002021402e83d1003a0e6401b80bb001e175c06281a5035e00d4053812700a604dc3778f730fee1e7c0338d7b1ade322c6b98d791ea610bc332805f05620ee41ae806b0226091404a86a51262193412f824704460d2a033c44704ce019c00c86e4806b01741e8802700020e6405d800f0bae02140068f53085e0e4419f835b0dca00d467f819319f10316031818b031a18d43878fff06322c3a05dc1b31fce3ec200ec3d1003a009a033cc870442322200ec041036a0e642d2818d003a06dc387405d81760cc4000c03d017e017401d80271a0e010c03381b30016166c157800114b2071a050c489014101063468399008102760fc81ff00c9010602085a480bb124402e8117004d017601380bf09a20ef46744027800e0f4401d80c50c861a3414c809d0276009c063805d038a34a202ec2b1007e2d5c02e806c818f071471f405d8562075c332819314a601741169021136903162488016810b0214033c299085e019c1c3854f0145021626880848047001c7a98387053210bc1cb80a3004613440928dd8817b02fc0aa40b9842e048a055c11b0fe202aa04fc26d04e20192020c041036a0d1431c809f1e690106020870b0c7216b2002c00505dd012e002804a816b001408040ad800a03d2051c0050b11026e0028492812f00140734079800a03b203bcd09063a3252020c1b102ad005e00b8e46807b001457b403b800a3eda018c31702b100862e984b2802f0714748400b800a002a004cf49000b00ec0c280050012001c00b85b91d61005e0028007001200f401d80eb01463acc04b8eb6800b001c01d8009007a01e4018800507de04a41338445002e026c06783ff015a014c29885cf113a07c4202812b0c96010c1808110802f0b9c01d400980760f9c00280f1017a005c16583150012050404d8faf031e068c12b824300c201e200bc03100760f9c2dc802104a21a44100825503fe02f401e8079000a005c0b580d107de02940e28e7a802f00ec2dc803107ce0084128869103fe080400484d101b200940d78077208e0d040208359087a089c00b82551466196c160835b0336043c0d881db016a172c12181a500f2001405c84a5055e054436489bd03f627fc2b58092817300ec160835b017a00c41f381a509a200f403c800504d203041f780a51ced0106379803a804300ec1f380b500421a44100823501fe0f9c0c780211f5e026c01d402180760f9c0d8818f09a20014078831503be078417182c106c63eac077841b04ee0084020803b07a603f2020c03b006202e410d82e8807b02d401e804109a2031405e8cf4818b00f401d80b500f202f40c3809b1e5205746b740bd830a00ea020c007016a00ec01e8ea9058a331403c84ff01363aac0ae8d3c807b00f400380b50082028c7554041807a00ec05a83e7034a010405182c101360d6c6b880ab01963732051c1870075010601d84d1016a061c67b403d80f200c40028267088a282c01d80f301d602d4738403b814602d401d803d1dfa00c41fe80071d2a01e42688cdf02ba01046ac403d80620ff405a8007014600ec74a8079000a13fc2628e59055e3e9c39e80410b721cb46ac837f1ded00ee03c8031000a031c1f780a3007a00ec2dc8f00807700f405e8005000e028c078903b00763a5a056c0050062111403c8355035100f605e80790062001406383ef04ce111401e80a302c6) (ReplayFast.packedGroup 5 0x3c008804503460b0402f836506c6079c13f8199014e1afc00d82350de6009407f83590a2204ec0c1865b00de39e2008c03b000200540cc8011009e00f46c94011802a06640078a5d014e1afc005803903d6073415181d3031e062c5b882510d2200440b480dc802b029c3a186bf024e1b747b9800b0072003c00e81f3076a19cc3aa808d011e10f40e9814f031e2dc44508243047a05bc00a80f900a2320200ec199003a00a200dc00b00723ecc00781a303ce006c0e68251100100a604080a70d7e002c01c8fb3001e13440d081a3002206940f380ad039a074c0c7825101c6006c19f835b0181007602780011cd234bc0b383bd1979003e01e800e8023328c1de8d12801f003c004801100aa003c008805b035a134400e4011802200a41f3819b035e095c015800f01d6004427f800b00720a0c1f381a505820d6c0d684d1012607140374029801e0024007801107ce06bc04f8271005206c402f84d104ae066412880b3025e014c0c782cd04d61cb47aa81d3012e01e41208755052a18c4075865b1cf900a600783e7035e134402b8029013e002412882cd012e0a54054402b85960c540f28309031d00a6007805700220f9c0d884d104ae01841218009005100666698cd903ea336a008c00f07ce0694160835b035a002c26880eb009211c407f8019002200c40eb802b1aa100c60488cd48057075c0b28d4c80330f9c16080eb08e203fc0d68dab1b5202946d6401180221d5439586cf0f4e0d1c0af8d4f161a3532008cd510156335a007c4d10002006400880450816003c0314019801600e413a800f00220114000816f00e5003e0088045003209d4138800f0056035419140198022011400c8273001e00ac0bf800d009e345a015c00119a200346a54019800200440228257024e3dcc376808319a23b3c6fc8447003202ba008c0471f6609e41218a57001600440dc827100550046022801104f2090c0058039031e00c40e982570f8e0abc0258069009e04bc06a872d0eaa01040598143007e38c2020c18f006206340cd82cd1e8601e421a8439008239ea034ca5700ae0b34093807914be106c2fc8c9f063a3442025c001031e0634005803903a6066c52b804b04e2050c0dc82cd1e86049c03c8435087201dc000812f0e5a1d540208e688097063c0c681af14ae3ecc04d802b20420b8c025403194ae3ecc13a8273037600c2008c0110be9011e2fb804680c7049c0218062805b3ec40d9802d0015005602180150cd9012e4e4804a80cf001c0bc4065800e38e2031c66d0089011e023800480bf0f9c0d881af1f9e02e416a81f680bb0b041b183650de60d4c01240598076))) (q (q (ReplayFast.packedGroup 4 0x1c004804f1a760ef46614003802201140048007058a00f40028129027e005403e801b000633141de8d3c8007001c004812b0426074c0c7818b04860694001800a803703ac0b98cc8802b0024075813f000e04a401e801700e204bc09080530e5a1e9c3da80151d4e3acc756862b0cca00dc2f34015800e0024095875503a6063c0c5807b0486069400a8ea500063ac200ac007001219940eb8fc1041e34f2008c01101aa005200cc009000e005c1cf8023186a163200ac009000e04e4747401180020024003800f9d0a000400380090269002e66583bd1a89002600480058ab210ec7c68255000a01d403c40098012002c01c8fb3001e068c0f3809d014e09440c786bf1f590026114803b000200540048045002206b4007801b00320d6c19e8391003a007c7648ed3009e0d746fe802d19a9007e093812f0dae1fac00f8d4d0712354200fd0a10e42079c0f98fc919ad00766828dab03ae046200cc0191a0a36a46d68dab02ca0a3c850401984b60004022834b069a0ed47658d511db6076400f90a106563b9200ac0b30632029c35f801b014e1afc0058039035a003c0d181e7039a074c3928659073e1ada004c011035a003c26881a103460b04004805d034a079c1ad8127014e038400c86d10d7e42840af80571b5500460058039035a) (ReplayFast.packedGroup 3 0x10c001800b03ae08ac1518023002e0084019400b800e002401340058012019a000c045000e000c004800b025600ec0028001028a021c00b800f002900060008007001200ec005812b0086011400881410abe0e7c392834100260d6c20d8e9f1a82332400682b88023001c004803b001604ac0228011002e0054097872d003600d41df8d368037001c00483c1066e350200ac043000e00247448cc71a7e0e3c172401189fe000a007c12f0e5a049c003800900ce0e3c5d1837e80170004022800b00223d8c338841b06b6001c0048361001d00460038009009a03a402c400b801203a4003800b1a2a0ef4652400b8002)) (q (ReplayFast.packedGroup 2 0x40038009007a04ac0f9800309fe005c021827f005e0ad40324001800e0024000803d0256000c16280eb199213fc00b80431a82003403680348003011401d8001000e002401e812b0282004c0028e41038a00d2002c03b0002001c004803d0256010c001814504520062000c005000e0024000803d0256) (ReplayFast.packedGroup 0 0x76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29151 : (runProg 6 (evenMask 217) (s29151,get4 s29151 0) p29151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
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
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h74 h77 h82 h85 h89 h98 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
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
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29151 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1192,Z5265,Z1192,Z1192⟩,⟨(R (R Z2107 u9 9) u57 57),Z6422,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2997 u114 114),(R Z7350 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z300,Z4339,Z300,Z300⟩,⟨(R Z1412 u89 89),Z5582,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2259 48),Z6715,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3207,(R Z7487 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z539,Z4773,Z539,Z539⟩,⟨(R u96 Z1606 96),Z5830,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),Z6885,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3447,Z7788,Z3447,Z3447⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5069,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u101 Z1906 101),Z6094,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2774,Z7059,Z2774,Z2774⟩,Z3708⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3995,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1219 32),(R Z5312 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z6520 u89 89),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R (R Z3047 u115 115) u127 127),Z7384,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R Z348 u67 67),Z4503,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1457 96),(R Z5679 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,Z6747,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7616,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z590,(R Z4848 u127 127),Z590,Z590⟩,⟨(R u96 Z1649 96),(R Z5867 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),Z6928,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,Z7826,Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5132,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u101 (R u98 Z1957 98) 101),Z6156,(R u101 (R u98 Z1957 98) 101),(R u101 (R u98 Z1957 98) 101)⟩,⟨Z2817,Z7098,Z2817,Z2817⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4135,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5414 u127 127),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2203,Z6632,Z2203,Z2203⟩,⟨Z3104,(R Z7419 u77 77),Z3104,Z3104⟩⟩,⟨⟨Z386,Z4615,Z386,Z386⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5720,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R Z6807 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,(R Z7702 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z679,Z4923,Z679,Z679⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5966,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6967,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3560⟩,⟨⟨(R u82 Z1030 82),Z5173,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z2007 101),Z6277,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2869,Z7144,Z2869,Z2869⟩,Z3816⟩⟩,⟨⟨⟨Z270,Z4231,Z270,Z270⟩,⟨Z1373,Z5526,Z1373,Z1373⟩,⟨Z2230,Z6672,Z2230,Z2230⟩,⟨(R Z3157 u127 127),(R Z7459 u77 77),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4719 u127 127),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1558 96),(R Z5749 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),Z6851,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3393,(R Z7726 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z744,Z5043,Z744,Z744⟩,⟨(R Z1844 u34 34),Z6030,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2718 113),Z7007,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3645⟩,⟨⟨(R u82 Z1139 82),Z5230,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u48 Z2045 48),(R Z6326 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,(R Z7302 u77 77),Z2962,Z2962⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u85 85),Z5280,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2112,Z6434,Z2112,Z2112⟩,⟨Z3006,Z7364,Z3006,Z3006⟩⟩,⟨⟨Z320,Z4363,Z320,Z320⟩,⟨(R u32 Z1426 32),(R Z5597 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),Z6728,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3223,(R Z7583 u89 89),Z3223,Z3223⟩⟩,⟨⟨Z545,Z4778,Z545,Z545⟩,⟨(R u32 Z1629 32),(R Z5834 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),Z6894,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3455,Z7792,Z3455,Z3455⟩⟩,⟨⟨(R u82 Z920 82),Z5077,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 (R Z1919 u97 97) 101),(R Z6110 u77 77),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨(R Z2781 u114 114),Z7064,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3716⟩⟩,⟨⟨⟨Z186,Z4023,Z186,Z186⟩,⟨(R u96 Z1235 96),Z5360,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 Z2167 98),(R Z6532 u89 89),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3052,Z7389,Z3052,Z3052⟩⟩,⟨⟨Z353,Z4527,Z353,Z353⟩,⟨(R u21 Z1477 21),(R Z5692 u127 127),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2327,Z6770,Z2327,Z2327⟩,⟨Z3317,Z7621,Z3317,Z3317⟩⟩,⟨⟨Z621,Z4857,Z621,Z621⟩,⟨(R u96 Z1653 96),(R Z5872 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R Z6933 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3517,Z7842,Z3517,Z3517⟩⟩,⟨⟨(R Z1010 u18 18),Z5139,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u98 Z1962 98),Z6168,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2835 u115 115) u127 127),(R Z7122 u89 89),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4167,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1330 u10 10),Z5427,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2210,Z6644,Z2210,Z2210⟩,⟨Z3115,(R (R Z7435 u77 77) u89 89),Z3115,Z3115⟩⟩,⟨⟨Z404,Z4639,Z404,Z404⟩,⟨(R u32 Z1523 32),Z5728,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),Z6814,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,(R Z7713 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z697 u10 10),Z4932,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1787 u3 3),Z6002,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2672,(R Z6983 u89 89),Z2672,Z2672⟩,Z3575⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z5186 u127 127),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u101 Z2016 101),Z6284,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2891,Z7156,Z2891,Z2891⟩,Z3823⟩⟩,⟨⟨⟨Z281,Z4247,Z281,Z281⟩,⟨Z1380,Z5537,Z1380,Z1380⟩,⟨Z2235,Z6684,Z2235,Z2235⟩,⟨Z3166,(R Z7470 u77 77),Z3166,Z3166⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4734,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1575 32),(R Z5760 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),Z6855,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3399,(R Z7732 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z767,Z5057,Z767,Z767⟩,⟨(R u98 Z1848 98),(R Z6058 u89 89),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2748,Z7018,Z2748,Z2748⟩,Z3656⟩,⟨⟨(R u21 Z1149 21),Z5252,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2058 112),(R Z6334 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7306 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨Z152,Z3883,Z152,Z152⟩,⟨(R Z1200 u85 85),Z5298,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2128,Z6444,Z2128,Z2128⟩,⟨(R (R Z3021 u51 51) u57 57),Z7368,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z328,Z4391,Z328,Z328⟩,⟨(R u96 Z1440 96),(R Z5649 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),(R Z6737 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3233,(R Z7587 u89 89),Z3233,Z3233⟩⟩,⟨⟨(R Z559 u67 67),Z4805,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1638 32),(R Z5852 u127 127),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2472 112),Z6899,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3463,Z7818,Z3463,Z3463⟩⟩,⟨⟨Z936,Z5100,Z936,Z936⟩,⟨Z1924,(R Z6128 u89 89),Z1924,Z1924⟩,⟨Z2787,(R (R Z7071 u77 77) u89 89),Z2787,Z2787⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4039,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),(R Z5372 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2172 74),Z6582,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3066,Z7393,Z3066,Z3066⟩⟩,⟨⟨Z360,Z4547,Z360,Z360⟩,⟨(R u21 Z1484 21),Z5700,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u101 Z2338 101),Z6775,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3321,Z7625,Z3321,Z3321⟩⟩,⟨⟨Z632,Z4887,Z632,Z632⟩,⟨(R u96 Z1657 96),Z5934,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2515 113),(R Z6941 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3524⟩,⟨⟨(R u82 Z1017 82),Z5144,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u98 Z1969 98),Z6244,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2840,(R Z7126 u89 89),Z2840,Z2840⟩,Z3773⟩⟩,⟨⟨⟨Z259,(R Z4187 u127 127),Z259,Z259⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5459,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2217,Z6652,Z2217,Z2217⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7440 u77 77) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4663,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1534 32),Z5738,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R Z6832 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3357,(R Z7717 u89 89),Z3357,Z3357⟩⟩,⟨⟨Z735,Z4996,Z735,Z735⟩,⟨Z1796,Z6012,Z1796,Z1796⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6988 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3614⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5203,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2020,Z6292,Z2020,Z2020⟩,⟨(R u113 Z2927 113),Z7165,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3829⟩⟩,⟨⟨⟨Z288,Z4271,Z288,Z288⟩,⟨Z1403,(R Z5558 u127 127),Z1403,Z1403⟩,⟨Z2240,Z6694,Z2240,Z2240⟩,⟨Z3179,(R Z7475 u77 77),Z3179,Z3179⟩⟩,⟨⟨Z512,Z4751,Z512,Z512⟩,⟨(R u32 Z1580 32),(R Z5787 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),Z6867,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3432,Z7779,Z3432,Z3432⟩⟩,⟨⟨(R Z773 u77 77),Z5061,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u98 Z1858 98),Z6076,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7026,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3675⟩,⟨⟨(R u21 Z1163 21),(R Z5257 u127 127),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2067 112),(R Z6342 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2982,Z7327,Z2982,Z2982⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨Z156,Z3979,Z156,Z156⟩,⟨(R u32 Z1212 32),Z5304,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2135 u97 97),(R Z6506 u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3029,Z7379,Z3029,Z3029⟩⟩,⟨⟨Z340,Z4415,Z340,Z340⟩,⟨(R u96 Z1450 96),Z5668,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,Z6743,Z2295,Z2295⟩,⟨Z3264,Z7601,Z3264,Z3264⟩⟩,⟨⟨(R Z564 u67 67),(R Z4812 u127 127),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1645 96),(R Z5862 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),Z6923,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3501,Z7822,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5110,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1953 101),Z6144,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨Z2807,(R Z7079 u77 77),Z2807,Z2807⟩,Z3756⟩⟩,⟨⟨⟨Z194,Z4107,Z194,Z194⟩,⟨Z1255,Z5404,Z1255,Z1255⟩,⟨(R u98 (R u74 Z2180 74) 98),Z6594,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3080,(R (R Z7412 u77 77) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z377,Z4591,Z377,Z377⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5706 u127 127),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R Z6780 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3325,(R Z7698 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R Z639 u9 9),Z4909,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u98 Z1749 98),Z5951,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2646,Z6962,Z2646,Z2646⟩,Z3540⟩,⟨⟨Z1025,Z5152,Z1025,Z1025⟩,⟨(R Z1998 u37 37),Z6260,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2864,Z7140,Z2864,Z2864⟩,Z3795⟩⟩,⟨⟨⟨Z263,Z4211,Z263,Z263⟩,⟨Z1362,Z5501,Z1362,Z1362⟩,⟨Z2226,Z6664,Z2226,Z2226⟩,⟨(R Z3153 u127 127),(R Z7455 u77 77),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u74 Z491 74),Z4699,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1548 96),Z5745,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),(R Z6836 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3382,(R Z7722 u89 89),Z3382,Z3382⟩⟩,⟨⟨Z739,Z5007,Z739,Z739⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6022,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R Z2680 u114 114),Z7003,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3618⟩,⟨⟨(R Z1121 u18 18),Z5217,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u48 Z2032 48),(R Z6314 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2942 u89 89),(R Z7294 u77 77),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3842⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4303,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1408 u89 89),(R Z5576 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2248 48),Z6704,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,(R Z7482 u77 77),Z3184,Z3184⟩⟩,⟨⟨Z531,Z4762,Z531,Z531⟩,⟨(R u96 Z1600 96),(R Z5815 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),Z6876,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,Z7783,Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5065,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u101 Z1899 101),Z6086,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2763,Z7034,Z2763,Z2763⟩,Z3701⟩,⟨⟨Z1180,Z5261,Z1180,Z1180⟩,⟨(R u112 Z2074 112),(R Z6406 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,(R Z7346 u89 89),Z2991,Z2991⟩,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1193,Z5266,Z1193,Z1193⟩,⟨(R (R Z2108 u9 9) u57 57),Z6424,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2998 u114 114),(R Z7351 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z308,Z4351,Z308,Z308⟩,⟨(R u32 Z1419 32),(R Z5583 u127 127),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2260 48),Z6722,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3208,(R Z7579 u89 89),Z3208,Z3208⟩⟩,⟨⟨Z541,Z4774,Z541,Z541⟩,⟨(R Z1624 u127 127),(R Z5831 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2461 48),(R Z6886 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3451,Z7789,Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5070,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u101 Z1911 101),Z6100,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2775,Z7061,Z2775,Z2775⟩,Z3710⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3999,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1221 32),Z5353,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2159 u10 10),(R Z6524 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3049 u115 115),Z7386,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z349 u67 67),(R Z4511 u127 127),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1466,Z5681,Z1466,Z1466⟩,⟨(R Z2316 u37 37),(R Z6764 u77 77),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7617,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z591 u10 10),Z4850,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1650 96),Z5869,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),Z6929,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3512,Z7827,Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5133,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u101 Z1958 101),Z6160,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2823,Z7100,Z2823,Z2823⟩,Z3762⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4143,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1307,(R Z5416 u127 127),Z1307,Z1307⟩,⟨Z2204,Z6636,Z2204,Z2204⟩,⟨Z3105,(R Z7420 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z400,(R Z4619 u127 127),Z400,Z400⟩,⟨(R u32 Z1520 32),Z5721,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),Z6811,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,(R Z7703 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z680,Z4926,Z680,Z680⟩,⟨Z1765,(R Z5970 u77 77),Z1765,Z1765⟩,⟨(R (R Z2651 u50 50) u51 51),Z6968,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3561⟩,⟨⟨(R u82 Z1031 82),Z5183,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2009,Z6278,Z2009,Z2009⟩,⟨Z2887,Z7152,Z2887,Z2887⟩,Z3817⟩⟩,⟨⟨⟨Z272,Z4235,Z272,Z272⟩,⟨Z1374,Z5529,Z1374,Z1374⟩,⟨Z2231,Z6676,Z2231,Z2231⟩,⟨Z3158,(R Z7460 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z501 74),Z4723,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1559 96),Z5750,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),Z6852,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3394,(R Z7727 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z747,(R Z5046 u127 127),Z747,Z747⟩,⟨(R u98 Z1845 98),Z6038,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 (R u101 Z2719 101) 113),Z7008,(R u113 (R u101 Z2719 101) 113),(R u113 (R u101 Z2719 101) 113)⟩,Z3647⟩,⟨⟨(R u82 Z1140 82),Z5236,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u48 Z2047 48),(R Z6328 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2965,(R Z7303 u77 77),Z2965,Z2965⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3880,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R Z1197 u85 85),(R Z5284 u127 127),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2115,Z6436,Z2115,Z2115⟩,⟨Z3009,Z7365,Z3009,Z3009⟩⟩,⟨⟨(R Z322 u3 3),(R Z4367 u127 127),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1430 32),Z5603,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),Z6729,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3225,(R Z7584 u89 89),Z3225,Z3225⟩⟩,⟨⟨Z548,Z4779,Z548,Z548⟩,⟨(R u32 Z1632 32),(R Z5836 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2467 48),Z6895,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3456,Z7793,Z3456,Z3456⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5083,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 (R Z1920 u97 97) 101),(R Z6112 u77 77),(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨(R Z2783 u114 114),Z7066,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3719⟩⟩,⟨⟨⟨Z187,Z4027,Z187,Z187⟩,⟨(R u96 Z1236 96),(R Z5362 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2169 74),Z6574,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3054,Z7390,Z3054,Z3054⟩⟩,⟨⟨Z354,Z4535,Z354,Z354⟩,⟨(R u21 Z1480 21),Z5694,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u101 Z2329 101),Z6772,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3318,Z7622,Z3318,Z3318⟩⟩,⟨⟨Z622,(R Z4858 u127 127),Z622,Z622⟩,⟨(R u96 Z1654 96),Z5879,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R (R Z6935 u77 77) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3519⟩,⟨⟨Z1014,Z5140,Z1014,Z1014⟩,⟨(R u98 Z1963 98),(R Z6234 u77 77),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2836 u115 115),(R Z7123 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3767⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4171,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1333 u10 10) u18 18),Z5429,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2212,Z6646,Z2212,Z2212⟩,⟨Z3121,(R (R Z7437 u77 77) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z405,Z4643,Z405,Z405⟩,⟨(R u32 Z1531 32),Z5730,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),Z6816,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3341,(R Z7714 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u74 Z716 74),Z4933,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6004,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2673,(R Z6985 u89 89),Z2673,Z2673⟩,Z3578⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z5189 u127 127),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u101 Z2017 101),Z6286,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2892,Z7157,Z2892,Z2892⟩,Z3826⟩⟩,⟨⟨⟨Z282,(R Z4251 u127 127),Z282,Z282⟩,⟨Z1385,Z5540,Z1385,Z1385⟩,⟨Z2236,Z6686,Z2236,Z2236⟩,⟨Z3167,(R Z7471 u77 77),Z3167,Z3167⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4739,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1576 32),Z5775,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),Z6863,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3427,Z7776,Z3427,Z3427⟩⟩,⟨⟨Z768,Z5058,Z768,Z768⟩,⟨Z1852,(R Z6060 u89 89),Z1852,Z1852⟩,⟨Z2749,Z7020,Z2749,Z2749⟩,Z3658⟩,⟨⟨(R u21 Z1159 21),Z5253,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2061 112),(R Z6336 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7321 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨Z153,Z3884,Z153,Z153⟩,⟨Z1201,Z5299,Z1201,Z1201⟩,⟨(R Z2131 u97 97),Z6448,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7369,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z329,Z4399,Z329,Z329⟩,⟨(R u96 Z1444 96),Z5658,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),Z6739,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3234,Z7598,Z3234,Z3234⟩⟩,⟨⟨(R Z560 u67 67),Z4807,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1642 32),Z5857,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z6917 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3465,Z7819,Z3465,Z3465⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z5101 u127 127),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1948 u37 37),Z6134,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2795,(R Z7075 u77 77),Z2795,Z2795⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4043,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z5376,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2176 98),Z6584,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3075,Z7394,Z3075,Z3075⟩⟩,⟨⟨Z365,(R Z4551 u127 127),Z365,Z365⟩,⟨Z1485,Z5702,Z1485,Z1485⟩,⟨(R Z2344 u77 77),Z6776,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3322,Z7628,Z3322,Z3322⟩⟩,⟨⟨Z633,(R Z4900 u127 127),Z633,Z633⟩,⟨(R u96 Z1658 96),Z5938,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z6942 u77 77),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3525⟩,⟨⟨(R u82 Z1018 82),Z5145,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1977,(R Z6250 u89 89),Z1977,Z1977⟩,⟨Z2841,(R Z7127 u89 89),Z2841,Z2841⟩,Z3774⟩⟩,⟨⟨⟨Z260,Z4195,Z260,Z260⟩,⟨(R u82 Z1351 82),Z5462,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2223,Z6656,Z2223,Z2223⟩,⟨Z3137,(R (R Z7441 u77 77) u89 89),Z3137,Z3137⟩⟩,⟨⟨(R u74 Z486 74),Z4675,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1535 32),Z5741,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R Z6833 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3372,(R Z7718 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z736,Z4998,Z736,Z736⟩,⟨(R (R Z1812 u97 97) u115 115),Z6014,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6989 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3615⟩,⟨⟨Z1095,Z5208,Z1095,Z1095⟩,⟨Z2021,(R Z6298 u77 77),Z2021,Z2021⟩,⟨(R u113 Z2930 113),Z7166,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3830⟩⟩,⟨⟨⟨Z289,Z4275,Z289,Z289⟩,⟨Z1404,Z5563,Z1404,Z1404⟩,⟨Z2242,Z6696,Z2242,Z2242⟩,⟨Z3180,(R Z7478 u77 77),Z3180,Z3180⟩⟩,⟨⟨Z518,Z4753,Z518,Z518⟩,⟨(R u32 Z1581 32),(R Z5788 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),Z6868,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3433,Z7780,Z3433,Z3433⟩⟩,⟨⟨(R Z774 u77 77),Z5062,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u98 Z1859 98),Z6078,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7029,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3677⟩,⟨⟨(R u21 Z1164 21),Z5258,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2070 112),(R Z6344 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,Z7328,Z2984,Z2984⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨Z158,Z3983,Z158,Z158⟩,⟨(R u32 Z1215 32),Z5305,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2136,(R Z6508 u89 89),Z2136,Z2136⟩,⟨Z3035,Z7381,Z3035,Z3035⟩⟩,⟨⟨Z341,(R Z4419 u127 127),Z341,Z341⟩,⟨(R u96 Z1451 96),Z5669,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2302,Z6744,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7603,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z565,Z4818,Z565,Z565⟩,⟨(R u96 Z1646 96),Z5864,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),Z6925,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3503,Z7823,Z3503,Z3503⟩⟩,⟨⟨Z967,Z5116,Z967,Z967⟩,⟨(R u101 Z1954 101),Z6148,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7080 u77 77),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4111,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5405,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z6596,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3099,(R Z7414 u77 77),Z3099,Z3099⟩⟩,⟨⟨Z378,Z4603,Z378,Z378⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z5707 u127 127),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2351 48),(R Z6784 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,(R Z7699 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R Z640 u9 9),Z4910,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5954,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2647,Z6964,Z2647,Z2647⟩,Z3555⟩,⟨⟨(R u82 Z1027 82),Z5160,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1999 u37 37),Z6266,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2865,Z7141,Z2865,Z2865⟩,Z3799⟩⟩,⟨⟨⟨Z264,Z4215,Z264,Z264⟩,⟨Z1370,(R Z5505 u127 127),Z1370,Z1370⟩,⟨Z2227,Z6666,Z2227,Z2227⟩,⟨(R Z3154 u127 127),(R Z7456 u77 77),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4707 u127 127),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1549 96),(R Z5746 u127 127),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R Z6837 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3384,(R Z7723 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z740,Z5010,Z740,Z740⟩,⟨Z1818,Z6024,Z1818,Z1818⟩,⟨(R u113 Z2708 113),Z7004,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3619⟩,⟨⟨(R u82 Z1133 82),Z5223,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2038 48),(R Z6316 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2946,(R (R Z7296 u77 77) u89 89),Z2946,Z2946⟩,Z3847⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4315,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1409 u89 89),Z5579,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2249 48),Z6708,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3189,(R Z7484 u77 77),Z3189,Z3189⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4763,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),(R Z5816 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2453 u127 127),Z6877,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3439,Z7785,Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5066,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u101 Z1900 101),Z6088,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2764,Z7036,Z2764,Z2764⟩,Z3703⟩,⟨⟨Z1181,Z5262,Z1181,Z1181⟩,⟨(R u112 Z2076 112),(R Z6408 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u114 114),(R Z7347 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1194,(R Z5267 u127 127),Z1194,Z1194⟩,⟨(R (R Z2109 u9 9) u57 57),Z6428,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2999,(R Z7352 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z309,Z4355,Z309,Z309⟩,⟨(R u32 Z1420 32),(R Z5585 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2261 48),Z6724,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3210,(R Z7581 u89 89),Z3210,Z3210⟩⟩,⟨⟨Z542,Z4775,Z542,Z542⟩,⟨(R u32 Z1627 32),Z5832,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2462 48),(R Z6890 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3452,Z7790,Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5071,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u101 Z1912 101),Z6106,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2776,Z7062,Z2776,Z2776⟩,Z3713⟩⟩,⟨⟨⟨Z184,Z4007,Z184,Z184⟩,⟨(R u96 Z1229 96),Z5357,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z6526 u89 89),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z3050 u115 115) u127 127),Z7387,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R Z351 u67 67),Z4519,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u21 Z1475 21),Z5684,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R Z2319 u37 37),Z6766,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7618,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 Z593 74),Z4854,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1651 96),(R Z5870 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),Z6930,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3514,Z7828,Z3514,Z3514⟩⟩,⟨⟨Z989,(R Z5137 u127 127),Z989,Z989⟩,⟨(R u101 Z1959 101),Z6162,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2829,(R Z7119 u89 89),Z2829,Z2829⟩,Z3763⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4147,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1311,(R Z5417 u127 127),Z1311,Z1311⟩,⟨Z2205,Z6640,Z2205,Z2205⟩,⟨Z3108,(R Z7421 u77 77),Z3108,Z3108⟩⟩,⟨⟨Z401,Z4631,Z401,Z401⟩,⟨(R u32 Z1521 32),Z5723,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),Z6812,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,(R Z7704 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R Z694 u10 10),Z4927,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1770,(R Z5986 u89 89),Z1770,Z1770⟩,⟨(R (R Z2652 u50 50) u51 51),Z6969,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3564⟩,⟨⟨Z1040,Z5184,Z1040,Z1040⟩,⟨(R u101 Z2014 101),Z6280,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2888,Z7153,Z2888,Z2888⟩,Z3820⟩⟩,⟨⟨⟨Z276,Z4239,Z276,Z276⟩,⟨Z1375,Z5530,Z1375,Z1375⟩,⟨Z2232,Z6680,Z2232,Z2232⟩,⟨Z3163,(R Z7468 u77 77),Z3163,Z3163⟩⟩,⟨⟨(R u74 Z504 74),(R Z4727 u127 127),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1560 96),(R Z5751 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2407 48),Z6853,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3395,(R Z7728 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z748,(R Z5053 u127 127),Z748,Z748⟩,⟨(R u98 Z1846 98),(R Z6042 u77 77),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 (R u101 Z2724 101) 113),Z7016,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3649⟩,⟨⟨(R Z1145 u85 85),Z5242,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2048 48),(R Z6330 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7304 u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1198 u85 85),Z5287,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2121,Z6440,Z2121,Z2121⟩,⟨Z3018,Z7366,Z3018,Z3018⟩⟩,⟨⟨(R Z323 u3 3),Z4383,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1431 32),Z5606,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),Z6732,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3226,(R Z7585 u89 89),Z3226,Z3226⟩⟩,⟨⟨Z550,Z4787,Z550,Z550⟩,⟨(R u32 Z1633 32),(R Z5837 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2468 48),Z6896,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3460,Z7795,Z3460,Z3460⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5091,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 (R Z1922 u97 97) 101),Z6120,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨(R Z2785 u114 114),Z7067,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4031,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z5368,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z2170 98),Z6576,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3060,Z7391,Z3060,Z3060⟩⟩,⟨⟨Z357,Z4539,Z357,Z357⟩,⟨(R u21 Z1481 21),Z5695,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u101 Z2332 101),Z6773,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3319,Z7623,Z3319,Z3319⟩⟩,⟨⟨Z627,Z4863,Z627,Z627⟩,⟨(R u96 Z1655 96),(R Z5895 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R Z6937 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3521⟩,⟨⟨(R Z1015 u18 18),Z5141,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u98 Z1967 98),(R Z6236 u77 77),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2838 u115 115) u127 127),(R Z7124 u89 89),(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,Z3769⟩⟩,⟨⟨⟨Z247,Z4175,Z247,Z247⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z5453 u127 127),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2214,Z6648,Z2214,Z2214⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7438 u77 77) u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4647 u127 127),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1532 32),(R Z5731 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),Z6817,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3351,(R Z7715 u89 89),Z3351,Z3351⟩⟩,⟨⟨(R Z721 u77 77),Z4940,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6006,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2674,(R Z6986 u89 89),Z2674,Z2674⟩,Z3579⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z5192 u127 127),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u101 Z2018 101),Z6288,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u113 Z2921 113),Z7162,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3827⟩⟩,⟨⟨⟨Z283,Z4255,Z283,Z283⟩,⟨Z1394,(R Z5541 u127 127),Z1394,Z1394⟩,⟨Z2237,Z6688,Z2237,Z2237⟩,⟨Z3175,(R Z7472 u77 77),Z3175,Z3175⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4740,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1578 32),Z5776,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),Z6864,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3428,Z7777,Z3428,Z3428⟩⟩,⟨⟨Z769,Z5059,Z769,Z769⟩,⟨(R u98 Z1856 98),Z6066,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2750,Z7021,Z2750,Z2750⟩,Z3660⟩,⟨⟨(R u21 Z1160 21),Z5254,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2064 112),(R Z6338 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2976,Z7325,Z2976,Z2976⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨Z154,Z3885,Z154,Z154⟩,⟨(R u32 Z1203 32),(R Z5302 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2133 u97 97),(R Z6498 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7377,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z334,Z4407,Z334,Z334⟩,⟨(R u96 Z1445 96),Z5661,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),Z6741,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3235,Z7599,Z3235,Z3235⟩⟩,⟨⟨(R Z562 u67 67),Z4808,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1643 96),(R Z5859 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),Z6919,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3467,Z7820,Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5104,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1950 u34 34),Z6136,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2796,(R Z7077 u77 77),Z2796,Z2796⟩,Z3737⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z4047 u127 127),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1245 96),(R Z5381 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z6588,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3077,Z7395,Z3077,Z3077⟩⟩,⟨⟨Z374,Z4575,Z374,Z374⟩,⟨(R u21 Z1486 21),(R Z5704 u127 127),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2348,Z6777,Z2348,Z2348⟩,⟨Z3323,Z7631,Z3323,Z3323⟩⟩,⟨⟨Z634,(R Z4903 u127 127),Z634,Z634⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5942,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,(R Z6943 u77 77),Z2628,Z2628⟩,Z3528⟩,⟨⟨(R u82 Z1019 82),Z5146,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1996,(R Z6252 u89 89),Z1996,Z1996⟩,⟨Z2852,Z7138,Z2852,Z2852⟩,Z3793⟩⟩,⟨⟨⟨Z261,Z4199,Z261,Z261⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z5463 u127 127),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2224,Z6658,Z2224,Z2224⟩,⟨Z3150,(R (R Z7442 u77 77) u89 89),Z3150,Z3150⟩⟩,⟨⟨(R u74 Z488 74),Z4679,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1546 96),Z5743,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R Z6834 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3375,(R Z7719 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z737,Z4999,Z737,Z737⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6018,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6990 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3616⟩,⟨⟨(R u21 Z1099 21),Z5211,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2022,(R (R Z6306 u77 77) u89 89),Z2022,Z2022⟩,⟨(R u113 Z2933 113),Z7167,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3831⟩⟩,⟨⟨⟨Z293,Z4279,Z293,Z293⟩,⟨Z1406,Z5564,Z1406,Z1406⟩,⟨(R u48 Z2243 48),Z6698,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R Z7480 u77 77),Z3181,Z3181⟩⟩,⟨⟨Z519,Z4757,Z519,Z519⟩,⟨(R u32 Z1582 32),(R Z5801 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),Z6872,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3434,Z7781,Z3434,Z3434⟩⟩,⟨⟨Z775,Z5063,Z775,Z775⟩,⟨(R u98 Z1860 98),Z6080,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7030,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3684⟩,⟨⟨Z1167,Z5259,Z1167,Z1167⟩,⟨(R u112 Z2071 112),(R Z6346 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,Z7331,Z2985,Z2985⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨Z159,Z3987,Z159,Z159⟩,⟨(R u32 Z1216 32),(R Z5306 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2139,(R Z6512 u89 89),Z2139,Z2139⟩,⟨Z3041,Z7382,Z3041,Z3041⟩⟩,⟨⟨Z346,Z4491,Z346,Z346⟩,⟨(R u96 Z1452 96),(R Z5671 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,Z6745,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7604,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z586 u10 10),Z4827,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1647 96),(R Z5865 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),Z6926,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3505,Z7824,Z3505,Z3505⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5122,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u101 (R u98 Z1955 98) 101),Z6152,(R u101 (R u98 Z1955 98) 101),(R u101 (R u98 Z1955 98) 101)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7081 u77 77),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4123,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5410,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2189,Z6600,Z2189,Z2189⟩,⟨Z3101,(R Z7416 u77 77),Z3101,Z3101⟩⟩,⟨⟨Z379,Z4607,Z379,Z379⟩,⟨(R (R Z1516 u77 77) u85 85),Z5712,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2352 48),(R Z6786 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3327,(R Z7700 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R Z644 u9 9),Z4915,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5956,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2648,Z6965,Z2648,Z2648⟩,Z3557⟩,⟨⟨(R u82 Z1028 82),(R Z5164 u127 127),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z2004 101),Z6272,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2866,Z7142,Z2866,Z2866⟩,Z3810⟩⟩,⟨⟨⟨Z265,Z4223,Z265,Z265⟩,⟨Z1371,(R Z5508 u127 127),Z1371,Z1371⟩,⟨Z2228,Z6668,Z2228,Z2228⟩,⟨(R Z3155 u127 127),(R Z7457 u77 77),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R u74 Z495 74),Z4711,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1556 96),Z5747,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,Z6849,Z2401,Z2401⟩,⟨Z3388,(R Z7724 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z741,(R Z5011 u127 127),Z741,Z741⟩,⟨Z1828,Z6026,Z1828,Z1828⟩,⟨(R u113 Z2712 113),Z7005,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3620⟩,⟨⟨(R u82 Z1134 82),Z5224,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u48 Z2039 48),(R Z6322 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,(R Z7298 u77 77),Z2958,Z2958⟩,Z3852⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4327,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1410 u89 89),(R Z5580 u127 127),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2254 48),Z6710,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3193,(R Z7485 u77 77),Z3193,Z3193⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4767 u127 127),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),Z5825,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2456 48),Z6881,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3445,Z7786,Z3445,Z3445⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5067,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u101 Z1901 101),Z6090,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2768,(R Z7053 u77 77),Z2768,Z2768⟩,Z3704⟩,⟨⟨Z1184,Z5263,Z1184,Z1184⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨(R Z2994 u114 114),(R Z7348 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3878,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R Z1195 u85 85),Z5272,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2110,Z6432,Z2110,Z2110⟩,⟨Z3005,Z7363,Z3005,Z3005⟩⟩,⟨⟨Z310,Z4359,Z310,Z310⟩,⟨(R u32 Z1425 32),(R Z5586 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),Z6725,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3222,(R Z7582 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z544,Z4776,Z544,Z544⟩,⟨(R u32 Z1628 32),Z5833,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2465 48),Z6892,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3454,Z7791,Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5072 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 (R Z1918 u97 97) 101),Z6108,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2780,Z7063,Z2780,Z2780⟩,Z3715⟩⟩,⟨⟨⟨Z185,Z4015,Z185,Z185⟩,⟨(R u96 Z1232 96),Z5359,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 Z2164 98),(R Z6528 u89 89),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3051 u115 115) u127 127),Z7388,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨(R Z352 u67 67),Z4523,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1476,(R Z5686 u127 127),Z1476,Z1476⟩,⟨(R u101 Z2326 101),(R Z6768 u89 89),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7619,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z616,Z4855,Z616,Z616⟩,⟨(R u96 Z1652 96),(R Z5871 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),Z6931,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3515,Z7829,Z3515,Z3515⟩⟩,⟨⟨Z999,Z5138,Z999,Z999⟩,⟨(R u101 Z1960 101),Z6164,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨(R (R Z2834 u115 115) u127 127),(R Z7121 u89 89),(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4155,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1314,Z5423,Z1314,Z1314⟩,⟨Z2209,Z6642,Z2209,Z2209⟩,⟨Z3109,(R Z7422 u77 77),Z3109,Z3109⟩⟩,⟨⟨Z403,Z4635,Z403,Z403⟩,⟨(R u32 Z1522 32),Z5727,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),Z6813,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R Z7712 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z695,Z4931,Z695,Z695⟩,⟨(R Z1786 u51 51),(R Z5988 u89 89),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨Z2671,Z6970,Z2671,Z2671⟩,Z3566⟩,⟨⟨(R u21 Z1044 21),Z5185,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z2015 101),Z6282,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2890,Z7154,Z2890,Z2890⟩,Z3821⟩⟩,⟨⟨⟨Z277,Z4243,Z277,Z277⟩,⟨Z1376,(R Z5531 u127 127),Z1376,Z1376⟩,⟨Z2233,Z6682,Z2233,Z2233⟩,⟨Z3165,(R Z7469 u77 77),Z3165,Z3165⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4731 u127 127),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1561 96),(R Z5752 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2408 48),Z6854,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3397,(R Z7729 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z749,(R Z5056 u127 127),Z749,Z749⟩,⟨(R u98 Z1847 98),Z6050,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2734,Z7017,Z2734,Z2734⟩,Z3651⟩,⟨⟨Z1148,Z5247,Z1148,Z1148⟩,⟨(R u48 Z2050 48),(R Z6332 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7305 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z1199,Z5293,Z1199,Z1199⟩,⟨Z2125,Z6442,Z2125,Z2125⟩,⟨(R (R Z3020 u51 51) u57 57),Z7367,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z326 u3 3),Z4387,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1432 32),(R Z5624 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),(R Z6733 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3228,(R Z7586 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z554,Z4802,Z554,Z554⟩,⟨(R u32 Z1636 32),(R Z5849 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),Z6898,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3462,Z7796,Z3462,Z3462⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5097,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 (R Z1923 u97 97) 101),(R Z6126 u89 89),(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨(R Z2786 u114 114),(R Z7069 u77 77),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4035,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z5371,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z6580,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3061,Z7392,Z3061,Z3061⟩⟩,⟨⟨Z359,Z4543,Z359,Z359⟩,⟨(R u21 Z1483 21),(R Z5697 u127 127),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u101 Z2335 101),Z6774,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3320,Z7624,Z3320,Z3320⟩⟩,⟨⟨Z628,(R Z4875 u127 127),Z628,Z628⟩,⟨(R u96 Z1656 96),Z5930,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6939 u77 77),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3522⟩,⟨⟨(R u82 Z1016 82),Z5143,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u98 Z1968 98),Z6242,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2839 u115 115) u127 127),(R Z7125 u89 89),(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,Z3771⟩⟩,⟨⟨⟨Z258,Z4179,Z258,Z258⟩,⟨(R u82 Z1348 82),Z5455,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2215,Z6650,Z2215,Z2215⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7439 u77 77) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4659,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1533 32),Z5733,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R Z6830 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3352,(R Z7716 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z724,Z4973,Z724,Z724⟩,⟨(R (R Z1791 u3 3) u51 51),Z6008,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6987 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3613⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5197,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u101 Z2019 101),Z6290,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R u113 Z2924 113),Z7163,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3828⟩⟩,⟨⟨⟨Z287,Z4259,Z287,Z287⟩,⟨Z1395,Z5557,Z1395,Z1395⟩,⟨Z2238,Z6692,Z2238,Z2238⟩,⟨Z3176,(R Z7473 u77 77),Z3176,Z3176⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4745,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1579 32),(R Z5785 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),Z6865,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3430,Z7778,Z3430,Z3430⟩⟩,⟨⟨(R Z772 u77 77),Z5060,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u98 Z1857 98),Z6074,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2754,Z7025,Z2754,Z2754⟩,Z3672⟩,⟨⟨(R u21 Z1161 21),Z5255,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2065 112),(R Z6340 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2978,Z7326,Z2978,Z2978⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨Z155,Z3886,Z155,Z155⟩,⟨(R u32 Z1209 32),Z5303,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2134 u97 97),(R Z6500 u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3028,Z7378,Z3028,Z3028⟩⟩,⟨⟨Z336,Z4411,Z336,Z336⟩,⟨(R u96 Z1446 96),(R Z5662 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),Z6742,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3236,Z7600,Z3236,Z3236⟩⟩,⟨⟨(R Z563 u67 67),Z4811,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1644 96),Z5860,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R Z6921 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3500,Z7821,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5107,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u101 (R u98 Z1951 98) 101),Z6142,(R u101 (R u98 Z1951 98) 101),(R u101 (R u98 Z1951 98) 101)⟩,⟨Z2797,(R Z7078 u77 77),Z2797,Z2797⟩,Z3739⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4067,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1247 96),(R Z5389 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2179 98),Z6592,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3078,Z7397,Z3078,Z3078⟩⟩,⟨⟨Z375,Z4579,Z375,Z375⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5705,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2349 48),Z6778,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3324,Z7632,Z3324,Z3324⟩⟩,⟨⟨Z638,Z4904,Z638,Z638⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5943,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R Z6960 u89 89),Z2645,Z2645⟩,Z3533⟩,⟨⟨Z1022,(R Z5147 u127 127),Z1022,Z1022⟩,⟨Z1997,Z6258,Z1997,Z1997⟩,⟨Z2853,Z7139,Z2853,Z2853⟩,Z3794⟩⟩,⟨⟨⟨Z262,Z4207,Z262,Z262⟩,⟨Z1360,(R Z5480 u127 127),Z1360,Z1360⟩,⟨Z2225,Z6660,Z2225,Z2225⟩,⟨(R Z3152 u127 127),(R Z7454 u77 77),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R u74 Z489 74),Z4695,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1547 96),Z5744,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),(R Z6835 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3378,(R Z7721 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z738,(R Z5001 u127 127),Z738,Z738⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6020,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R Z2679 u115 115),Z7002,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3617⟩,⟨⟨(R u21 Z1105 21),Z5216,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2028,(R (R Z6308 u77 77) u89 89),Z2028,Z2028⟩,⟨(R u113 Z2936 113),Z7169,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3832⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4299,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1407 u89 89),Z5574,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2247 48),Z6700,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R Z7481 u77 77),Z3182,Z3182⟩⟩,⟨⟨Z522,Z4760,Z522,Z522⟩,⟨(R u96 Z1599 96),(R Z5813 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),Z6873,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,Z7782,Z3436,Z3436⟩⟩,⟨⟨Z777,Z5064,Z777,Z777⟩,⟨Z1869,Z6084,Z1869,Z1869⟩,⟨(R (R Z2759 u50 50) u53 53),Z7031,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3699⟩,⟨⟨Z1173,Z5260,Z1173,Z1173⟩,⟨(R u112 Z2073 112),(R Z6348 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,(R Z7344 u89 89),Z2988,Z2988⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨Z161,Z3991,Z161,Z161⟩,⟨(R u32 Z1218 32),(R Z5309 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2142,(R Z6516 u89 89),Z2142,Z2142⟩,⟨(R (R Z3046 u115 115) u127 127),Z7383,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨(R Z347 u67 67),Z4499,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1456 96),Z5674,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2307,Z6746,Z2307,Z2307⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7614,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z588 u10 10),Z4843,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1648 96),Z5866,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),Z6927,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3506,Z7825,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5127,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u101 (R u98 Z1956 98) 101),Z6154,(R u101 (R u98 Z1956 98) 101),(R u101 (R u98 Z1956 98) 101)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7096 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4131,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5411 u127 127),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2192,Z6630,Z2192,Z2192⟩,⟨Z3103,(R Z7418 u77 77),Z3103,Z3103⟩⟩,⟨⟨Z380,Z4611,Z380,Z380⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z5716 u127 127),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2360 48),(R Z6789 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,(R Z7701 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z671,Z4916,Z671,Z671⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5960,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6966,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3559⟩,⟨⟨(R u82 Z1029 82),Z5167,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z2006 101),Z6276,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2867,Z7143,Z2867,Z2867⟩,Z3813⟩⟩,⟨⟨⟨Z267,Z4227,Z267,Z267⟩,⟨Z1372,Z5521,Z1372,Z1372⟩,⟨Z2229,Z6670,Z2229,Z2229⟩,⟨Z3156,(R Z7458 u77 77),Z3156,Z3156⟩⟩,⟨⟨(R u74 Z497 74),Z4715,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1557 96),Z5748,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),Z6850,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3392,(R Z7725 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z743,(R Z5028 u127 127),Z743,Z743⟩,⟨Z1843,Z6028,Z1843,Z1843⟩,⟨(R u113 (R u101 Z2713 101) 113),Z7006,(R u113 (R u101 Z2713 101) 113),(R u113 (R u101 Z2713 101) 113)⟩,Z3644⟩,⟨⟨(R u82 Z1138 82),Z5229,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2044 48),(R Z6324 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2959,(R Z7300 u77 77),Z2959,Z2959⟩,Z3854⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4335,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1411,Z5581,Z1411,Z1411⟩,⟨(R u48 Z2255 48),Z6712,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3205,(R Z7486 u77 77),Z3205,Z3205⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4770,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),(R Z5827 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2457 48),Z6883,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3446,Z7787,Z3446,Z3446⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5068,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u101 Z1905 101),Z6092,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2770,(R Z7057 u89 89),Z2770,Z2770⟩,Z3706⟩,⟨⟨Z1191,Z5264,Z1191,Z1191⟩,⟨(R Z2105 u9 9),Z6416,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2996 u114 114),(R Z7349 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29151 ok29151)
