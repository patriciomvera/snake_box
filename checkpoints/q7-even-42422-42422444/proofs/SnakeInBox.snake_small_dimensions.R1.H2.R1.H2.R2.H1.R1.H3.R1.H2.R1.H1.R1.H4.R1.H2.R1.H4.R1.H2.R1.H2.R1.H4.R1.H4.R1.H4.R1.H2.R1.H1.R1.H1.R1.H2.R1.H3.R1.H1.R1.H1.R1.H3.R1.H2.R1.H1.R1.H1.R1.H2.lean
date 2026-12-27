import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28833 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7379517376979811090472) (lf 1106053) (lf 1106053)) (node (lf 7583703087) (lf 891801247240732698) (lf 7583703087) (lf 7583703087)) (node (lf 52232641372183) (lf 9002749776382260445198) (lf 52232641372183) (lf 52232641372183)) (lf 69827377979451)) (node (node (lf 113811198828687) (lf 7896026217641687826484) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622837) (lf 141303754604662) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 111063962533910) (lf 8389369933) (lf 8389369933)) (lf 3490077)) (node (node (lf 1286173) (lf 9298276018015710412876) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 945846087204503560) (lf 2105529) (lf 2105529)) (node (lf 15638257831) (lf 909818395200110628) (lf 15638257831) (lf 15638257831)) (lf 5829873768000938803216)) (node (node (lf 3624255527) (lf 1157515273583230988) (lf 3624255527) (lf 3624255527)) (node (lf 114912858300559) (lf 7748371178268217606156) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329169461) (lf 9076743949046417866822) (lf 68727329169461) (lf 68727329169461)) (lf 9371657643955939688476))) (node (node (node (lf 39585103085577) (lf 8855355982071061905448) (lf 39585103085577) (lf 39585103085577)) (node (lf 16174686353) (lf 1157533966891794468) (lf 16174686353) (lf 16174686353)) (node (lf 8120901719) (lf 9076689875064563744782) (lf 8120901719) (lf 8120901719)) (lf 68727732084845)) (node (node (lf 936845490254913678) (lf 9150485880549023481910) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094124085) (lf 141304022384748) (lf 4094124085) (lf 4094124085)) (node (lf 6376054863) (lf 1099005860212703254) (lf 6376054863) (lf 6376054863)) (lf 3457353)) (node (node (lf 34636696870935) (lf 9372026969911710318676) (lf 34636696870935) (lf 34636696870935)) (node (lf 5771952199) (lf 127556905664520) (lf 5771952199) (lf 5771952199)) (node (lf 128108474212521) (lf 1098989370759610404) (lf 128108474212521) (lf 128108474212521)) (lf 7527091316375616405520)) (node (node (lf 22542605918217) (lf 88520215674894) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965257) (lf 891789699281633292) (lf 7583965257) (lf 7583965257)) (node (lf 9150688575524852891828) (lf 134153975529580) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 8043618171436002656284))) (node (node (node (lf 95118293082253) (lf 8043618180232095678508) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443154597) (lf 945847192018108454) (lf 16443154597) (lf 16443154597)) (node (lf 1794139) (lf 9224416950041839468558) (lf 1794139) (lf 1794139)) (lf 115457138711704186634616894)) (node (node (lf 47830836387863) (lf 9372080996614564446262) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091037) (lf 738668406630367240) (lf 16980091037) (lf 16980091037)) (node (lf 761937) (lf 8560036932408750424090) (lf 761937) (lf 761937)) (lf 3457393)) (node (node (lf 999903581619609742) (lf 141296639508488) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5436416071) (lf 6051171644292049518604) (lf 5436416071) (lf 5436416071)) (node (lf 61579966644268) (lf 891803992932794406) (lf 61579966644268) (lf 61579966644268)) (lf 6715317487938654404632)) (node (node (lf 8560118009301034123428) (lf 78072573599758) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6040502355) (lf 9076842996352382992396) (lf 6040502355) (lf 6040502355)) (lf 136905775308983) (lf 7379481342685233922078))) (node (node (node (lf 25840603766799) (lf 8855337970971087274030) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252682399910) (lf 1044943976006484038) (lf 135252682399910) (lf 135252682399910)) (node (lf 138003407855819) (lf 891802890870751254) (lf 138003407855819) (lf 138003407855819)) (lf 3416479)) (node (node (lf 50029859676187) (lf 8855365006862502707272) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 127550328324104) (lf 17114325167) (lf 17114325167)) (node (lf 2105553) (lf 1107996569343279130) (lf 2105553) (lf 2105553)) (lf 981891931620196380)) (node (node (lf 95119098552453) (lf 141301337702408) (lf 95119098552453) (lf 95119098552453)) (node (lf 113263389532354) (lf 1044912086343401484) (lf 113263389532354) (lf 113263389532354)) (node (lf 111225898279994892218925104) (lf 9003056034351061729318) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 9371864807339775852568)) (node (node (lf 11611185293) (lf 13557309462) (lf 11611185293) (lf 11611185293)) (node (lf 12544308438262711230546) (lf 1125977980355657742) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 113643749955257345633878072) (lf 7896134291938117009438)))) (node (node (node (node (lf 1155205) (lf 9150404808059149271080) (lf 1155205) (lf 1155205)) (node (lf 3288670225) (lf 1157540563290570778) (lf 3288670225) (lf 3288670225)) (node (lf 135804250415303) (lf 909818393723715598) (lf 135804250415303) (lf 135804250415303)) (lf 69277555056698)) (node (node (lf 927837191354318991) (lf 9298059832039456702516) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1531963) (lf 1157559258746617938) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 1098987168514752534) (lf 16980353243) (lf 16980353243)) (lf 3506477)) (node (node (lf 10478164998020239958042) (lf 8855401038958056620110) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9445588753034933305504) (lf 1044926379994693640) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1108013067185733798) (lf 9002758795676143108132) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 6198817656675055681552)) (node (node (lf 100616656707719) (lf 111061480079372) (lf 100616656707719) (lf 100616656707719)) (node (lf 122609439694991) (lf 9224110704167666089996) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664576213) (lf 9224416980828165046342) (lf 139104664576213) (lf 139104664576213)) (lf 9371702679952213475356))) (node (node (node (lf 221197) (lf 8855364989270316662824) (lf 221197) (lf 221197)) (node (lf 475188) (lf 141300801503268) (lf 475188) (lf 475188)) (node (lf 8120901705) (lf 111060204748814) (lf 8120901705) (lf 8120901705)) (lf 68727329235005)) (node (node (lf 14295441541) (lf 7896134305132256542774) (lf 14295441541) (lf 14295441541)) (node (lf 4094009373) (lf 639588113840177160) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 1108019656671526934) (lf 8523603999) (lf 8523603999)) (lf 3424597)) (node (node (lf 52231030431771) (lf 9372026971011221946454) (lf 52231030431771) (lf 52231030431771)) (node (lf 113812943986823) (lf 137452510461960) (lf 113812943986823) (lf 113812943986823)) (node (lf 9150666052579048063176) (lf 945846088949710884) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 8043618164838932889616)) (node (node (lf 57727112241161) (lf 747686058359308302) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 945866981818122252) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511255) (lf 1044950569519480914) (lf 69827109511255) (lf 69827109511255)) (lf 9371783744745506291740))) (node (node (node (lf 112711552835717) (lf 9371909854331165917228) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691307031) (lf 91270270517286) (lf 3691307031) (lf 3691307031)) (node (lf 121510733439179) (lf 9076897040647423164430) (lf 121510733439179) (lf 121510733439179)) (lf 9445881521099733975230)) (node (node (lf 47282624069655) (lf 7896134307331279798330) (lf 47282624069655) (lf 47282624069655)) (node (lf 8523341879) (lf 945833992576417800) (lf 8523341879) (lf 8523341879)) (node (lf 1827037) (lf 9224119719063502241818) (lf 1827037) (lf 1827037)) (lf 3424633)) (node (node (lf 270361) (lf 10804707336) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 7748272099076415275020) (lf 57729259986953) (lf 57729259986953)) (node (lf 7583948847) (lf 945866983562952742) (lf 7583948847) (lf 7583948847)) (lf 6862900447727854010392)) (node (node (lf 1044936280432255140) (lf 1098966829294845966) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 981902380739748034) (lf 9076897039547911536652) (lf 981902380739748034) (lf 981902380739748034)) (lf 140204310323383) (lf 7600869293167915466782))) (node (node (node (lf 5301854223) (lf 9150512897748741242926) (lf 5301854223) (lf 5301854223)) (node (lf 3825639465) (lf 1157559257941311558) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675210) (lf 90167201529878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3547567)) (node (node (lf 3959676955) (lf 8855401035659521736776) (lf 3959676955) (lf 3959676955)) (node (lf 96718788214909369626001440) (lf 738675003700232200) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990885) (lf 9002956948562189631514) (lf 1990885) (lf 1990885)) (lf 1144021519950659638)) (node (node (lf 125905424130181) (lf 10805411848) (lf 125905424130181) (lf 125905424130181)) (node (lf 7315529805) (lf 6125012663782550487052) (lf 7315529805) (lf 7315529805)) (node (lf 1153054011328954544) (lf 1107976775717978150) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 9372062965723380514840)) (node (node (lf 1433647) (lf 141302814277654) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 909811796653850638) (lf 14832804051) (lf 14832804051)) (lf 136905775456473) (lf 8855401012569777553438)))) (node (node (node (node (lf 13355835527) (lf 8043618178033072422952) (lf 13355835527) (lf 13355835527)) (node (lf 11879702697) (lf 141297579819034) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068487) (lf 9002758783581515202574) (lf 135804653068487) (lf 135804653068487)) (lf 140204578660539)) (node (node (lf 44531361882121) (lf 8855392017465150701620) (lf 44531361882121) (lf 44531361882121)) (node (lf 8254873627) (lf 1157559260223012968) (lf 8254873627) (lf 8254873627)) (node (lf 14832803997) (lf 13556875286) (lf 14832803997) (lf 14832803997)) (lf 3506491)) (node (node (lf 12684861595) (lf 9150666037728258162766) (lf 12684861595) (lf 12684861595)) (node (lf 5704884297) (lf 1125991174495322120) (lf 5704884297) (lf 5704884297)) (node (lf 62129453998121) (lf 7748524313849688014884) (lf 62129453998121) (lf 62129453998121)) (lf 7600770206279531741200)) (node (node (lf 819750800968704134) (lf 1044923633632083980) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 999913480378728590) (lf 8560036924712169029644) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 136905641205941) (lf 9224471024023693590598) (lf 136905641205941) (lf 136905641205941)) (lf 6863008536317934354460))) (node (node (node (lf 1946296333) (lf 8855401018067335692328) (lf 1946296333) (lf 1946296333)) (node (lf 7852204085) (lf 141298250907684) (lf 7852204085) (lf 7852204085)) (node (lf 14564384969) (lf 8560235084195285319694) (lf 14564384969) (lf 14564384969)) (lf 114852675792886373586534460)) (node (node (lf 14295670941) (lf 8855401025763917086774) (lf 14295670941) (lf 14295670941)) (node (lf 12685107373) (lf 891789696731021320) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 909817295017377818) (lf 14967070879) (lf 14967070879)) (lf 3408225)) (node (node (lf 86441664369572614550798350) (lf 9372026973210245202010) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118211393151111) (lf 127550597431304) (lf 118211393151111) (lf 118211393151111)) (node (lf 9150666052579047833768) (lf 9076843009546522525732) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 9150512881256066826256)) (node (node (lf 97318121824421) (lf 111060204134414) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432081) (lf 1107996568403755020) (lf 14027432081) (lf 14027432081)) (node (lf 69277286588502) (lf 1099005860212736104) (lf 69277286588502) (lf 69277286588502)) (lf 9371864809538799108124))) (node (node (node (lf 918828891648401540) (lf 9372080991117006307372) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104730989123407757334) (lf 1107976778603741222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 747682203089190934) (lf 121510733373595) (lf 121510733373595)) (lf 1056895)) (node (node (lf 10330573028833030774806) (lf 8043744288718243676218) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325111) (lf 1107963581577674760) (lf 12819325111) (lf 12819325111)) (node (lf 1826977) (lf 891797395863027738) (lf 1826977) (lf 1826977)) (lf 3391869)) (node (node (lf 1319065) (lf 91270269943816) (lf 1319065) (lf 1319065)) (node (lf 128107668906183) (lf 9076437672385918910476) (lf 128107668906183) (lf 128107668906183)) (node (lf 7516831790) (lf 1107996570148585510) (lf 7516831790) (lf 7516831790)) (lf 6420223625954293252120)) (node (node (lf 1523884) (lf 1157560353694859278) (lf 1523884) (lf 1523884)) (node (lf 1744981) (lf 747675606019391502) (lf 1744981) (lf 1744981)) (lf 9150697582724241866934) (lf 9371765731446508404766))) (node (node (node (lf 96216999387271) (lf 8855401021365870575662) (lf 96216999387271) (lf 96216999387271)) (node (lf 8120639529) (lf 115462277578785) (lf 8120639529) (lf 8120639529)) (node (lf 9224362949183415074970) (lf 891803990382395414) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457297)) (node (node (lf 102815008792731) (lf 9298239987019668127816) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564833) (lf 945840589646282760) (lf 1564833) (lf 1564833)) (node (lf 1990851) (lf 9076843004048964386842) (lf 1990851) (lf 1990851)) (lf 1135020368882270286)) (node (node (lf 1026919682631073957) (lf 135250735710216) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 121509793849485) (lf 8559982881516640485388) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846348531) (lf 1044946177512767558) (lf 16846348531) (lf 16846348531)) (lf 6862900449926877265948)) (node (node (lf 11879702695) (lf 141303619682326) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269854716114) (lf 9002704740385986658318) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905641238713) (lf 9372026940224896368670)))) (node (node (node (node (lf 40133852274697) (lf 7896107275837910876200) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686289) (lf 1157560354500165658) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270019068102) (lf 7748524301755060109326) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1144052860663316666)) (node (node (lf 97316511015053) (lf 9372080995515052818484) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819325083) (lf 141303619682412) (lf 12819325083) (lf 12819325083)) (node (lf 6376087639) (lf 1044950569250865174) (lf 6376087639) (lf 6376087639)) (lf 3473729)) (node (node (lf 14832345229) (lf 9372062995410194464846) (lf 14832345229) (lf 14832345229)) (node (lf 688200) (lf 1098987168514752520) (lf 688200) (lf 688200)) (node (lf 61579698176040) (lf 9076689887159191650340) (lf 61579698176040) (lf 61579698176040)) (lf 6420223621556246741008)) (node (node (lf 1035927981531652230) (lf 1157559254048997388) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465169) (lf 9224119711366920847372) (lf 5436465169) (lf 5436465169)) (node (lf 134705544077493) (lf 127556905697384) (lf 134705544077493) (lf 134705544077493)) (lf 9371765730346996776988))) (node (node (node (lf 42333143965709) (lf 9372026945722454507560) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622757) (lf 891803996489564198) (lf 12416622757) (lf 12416622757)) (node (lf 16711885013) (lf 9224317870850037137422) (lf 16711885013) (lf 16711885013)) (lf 2089087)) (node (node (lf 116560313417880) (lf 9150666024534118629430) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685058205) (lf 76973061799944) (lf 12685058205) (lf 12685058205)) (node (lf 17114587343) (lf 9224110711864247484442) (lf 17114587343) (lf 17114587343)) (lf 3514795)) (node (node (lf 122608365592731) (lf 9372081032898448162936) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486430125394151096454) (lf 134148204101640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722466349) (lf 1125990074984267812) (lf 62129722466349) (lf 62129722466349)) (lf 9372026932528314974224)) (node (node (lf 128105521160359) (lf 945844441963970574) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 9076743917160580661260) (lf 1728595) (lf 1728595)) (lf 140204444672243) (lf 9371927859933582409756))) (node (node (node (lf 1171471) (lf 8043618181331607306286) (lf 1171471) (lf 1171471)) (node (lf 1107989974287311014) (lf 111063963279430) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245066907) (lf 1098962979258581014) (lf 122610245066907) (lf 122610245066907)) (lf 2105599)) (node (node (lf 118759605141657) (lf 9371927876426256826426) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819292335) (lf 91262015422472) (lf 12819292335) (lf 12819292335)) (node (lf 1810593) (lf 945866982757646362) (lf 1810593) (lf 1810593)) (lf 3359103)) (node (node (lf 2953117733) (lf 13557309448) (lf 2953117733) (lf 2953117733)) (node (lf 127557845983430) (lf 747674506507763724) (lf 127557845983430) (lf 127557845983430)) (node (lf 7584194641) (lf 9002956955159259398182) (lf 7584194641) (lf 7584194641)) (lf 9371765728147973521432)) (node (node (lf 11068532865974057410572) (lf 91270269943830) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 64327672045651) (lf 1044913185855029262) (lf 64327672045651) (lf 64327672045651)) (lf 66528440393833) (lf 9371783745845017919518))) (node (node (node (lf 113811198713999) (lf 9298239972726016966702) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639129) (lf 17248632940) (lf 12416639129) (lf 12416639129)) (node (lf 8389369947) (lf 91266713174038) (lf 8389369947) (lf 8389369947)) (lf 3473689)) (node (node (lf 119857371906203) (lf 9371900864724097204300) (lf 119857371906203) (lf 119857371906203)) (node (lf 1548449) (lf 1107970178647539720) (lf 1548449) (lf 1548449)) (node (lf 16443547813) (lf 1125984577426128922) (lf 16443547813) (lf 16443547813)) (lf 5829855753602429288464)) (node (node (lf 1368103) (lf 88520081457164) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 9224065668171392303116) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1126010970805583942) (lf 2007157) (lf 2007157)) (lf 8043492070646436053020)) (node (node (lf 12819226767) (lf 141304022384662) (lf 12819226767) (lf 12819226767)) (node (lf 52232641470487) (lf 909817294212071438) (lf 52232641470487) (lf 52232641470487)) (lf 9445854497302006923448) (lf 7600842277067709333544))))) (node (node (node (node (node (lf 1597573) (lf 7600878305864728363048) (lf 1597573) (lf 1597573)) (node (lf 3288703017) (lf 1157533966220705818) (lf 3288703017) (lf 3288703017)) (node (lf 65426780905495) (lf 9076536752677232869390) (lf 65426780905495) (lf 65426780905495)) (lf 68727731871803)) (node (node (lf 783713206245908614) (lf 9371765743541136310324) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416524441) (lf 141304023040122) (lf 12416524441) (lf 12416524441)) (node (lf 8389369885) (lf 945864778902454294) (lf 8389369885) (lf 8389369885)) (lf 3359007)) (node (node (lf 33537051025421) (lf 9372062994310682837068) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 891803990382395400) (lf 1450145) (lf 1450145)) (node (lf 16577781959) (lf 7748380198661611896868) (lf 16577781959) (lf 16577781959)) (lf 6862891436130552741904)) (node (node (lf 100617059377319) (lf 747686058225090572) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858267791) (lf 8560027917512914272268) (lf 114912858267791) (lf 114912858267791)) (node (lf 68177774944308) (lf 9224317901636362715206) (lf 68177774944308) (lf 68177774944308)) (lf 6862945485923151052828))) (node (node (node (lf 39585103151113) (lf 9298077839840896450600) (lf 39585103151113) (lf 39585103151113)) (node (lf 3959873589) (lf 111061680554017) (lf 3959873589) (lf 3959873589)) (node (lf 5973401625) (lf 9224263827654508593166) (lf 5973401625) (lf 5973401625)) (lf 68727732084797)) (node (node (lf 936845490254913676) (lf 9371846809433940754486) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8389107771) (lf 1157560360539963508) (lf 8389107771) (lf 8389107771)) (node (lf 6376054815) (lf 1108013059601661974) (lf 6376054815) (lf 6376054815)) (lf 3391821)) (node (node (lf 52228882915351) (lf 9372081013107238862932) (lf 52228882915351) (lf 52228882915351)) (node (lf 5772001351) (lf 13556875272) (lf 5772001351) (lf 5772001351)) (node (lf 136905372803273) (lf 1107996570014367780) (lf 136905372803273) (lf 136905372803273)) (lf 7600878292670588829712)) (node (node (lf 57727112241189) (lf 141296773808142) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965201) (lf 9002902897670079692812) (lf 7583965201) (lf 7583965201)) (node (lf 9298262528114529304756) (lf 137452510462060) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 8855274910680699322396))) (node (node (node (lf 112710479126669) (lf 9371864818334892130348) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098981675520925860) (lf 1157540564095877158) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626341195859) (lf 1098956382189486094) (lf 67626341195859) (lf 67626341195859)) (lf 140204578889919)) (node (node (lf 47832447000599) (lf 8043681238323460374586) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 747675606019325960) (lf 4228341791) (lf 4228341791)) (node (lf 1056857) (lf 747682207786909722) (lf 1056857) (lf 1056857)) (lf 3482023)) (node (node (lf 1318945) (lf 78067540279304) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 6124958620587021942796) (lf 5973286983) (lf 5973286983)) (node (lf 68177036410924) (lf 9002902911963730853926) (lf 68177036410924) (lf 68177036410924)) (lf 6862891440528599253016)) (node (node (lf 1044931881915957412) (lf 88520216379406) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 120410953392339) (lf 9224416948942327840780) (lf 120410953392339) (lf 120410953392339)) (lf 140204310421719) (lf 7600842271570151194654))) (node (node (node (lf 43432789811215) (lf 9150485876150976970798) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655849) (lf 1157552660871446598) (lf 3825655849) (lf 3825655849)) (node (lf 120410684874907) (lf 111061680554006) (lf 120410684874907) (lf 120410684874907)) (lf 3449251)) (node (node (lf 3959660571) (lf 9150512912042392404040) (lf 3959660571) (lf 3959660571)) (node (lf 17114325151) (lf 7247937544) (lf 17114325151) (lf 17114325151)) (node (lf 1712289) (lf 1126010967852793882) (lf 1712289) (lf 1712289)) (lf 1135014320159031342)) (node (node (lf 125905692598437) (lf 127554154201096) (lf 125905692598437) (lf 125905692598437)) (node (lf 119860459299010) (lf 76973061881868) (lf 119860459299010) (lf 119860459299010)) (node (lf 140753663492304) (lf 9076843010646034153510) (lf 140753663492304) (lf 140753663492304)) (lf 8855401009271242670104)) (node (node (lf 12684992653) (lf 17248632854) (lf 12684992653) (lf 12684992653)) (node (lf 134704738771155) (lf 6051225688587089690638) (lf 134704738771155) (lf 134704738771155)) (lf 136905775554793) (lf 8855364983772758523934)))) (node (node (node (node (lf 11074117765) (lf 9371765736944066543656) (lf 11074117765) (lf 11074117765)) (node (lf 7583703081) (lf 1044923634571608090) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631495) (lf 7748380186566983991310) (lf 122609976631495) (lf 122609976631495)) (lf 68177976049722)) (node (node (lf 927837191354310790) (lf 8855355988668131672116) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4094124059) (lf 1157560358258262098) (lf 4094124059) (lf 4094124059)) (node (lf 14832853149) (lf 1107994367903711254) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 85837127663781805736280076) (lf 9150548944137946316878) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 91266713174024) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 9076545771971115532324) (lf 1908841) (lf 1908841)) (lf 6715326490739862650896)) (node (node (lf 127004935774343) (lf 141300801306636) (lf 127004935774343) (lf 127004935774343)) (node (lf 122609439662223) (lf 7305658327697637818380) (lf 122609439662223) (lf 122609439662223)) (node (lf 134706483601589) (lf 1098987168515063878) (lf 134706483601589) (lf 134706483601589)) (lf 8043555121041219354652))) (node (node (node (lf 221199) (lf 9150512894450206359592) (lf 221199) (lf 221199)) (node (lf 475190) (lf 945846092506480676) (lf 475190) (lf 475190)) (node (lf 5973286937) (lf 1098989369283215374) (lf 5973286937) (lf 5973286937)) (lf 114852675792889672658419772)) (node (node (lf 14295670937) (lf 8855364996966898057270) (lf 14295670937) (lf 14295670937)) (node (lf 8389107757) (lf 76967290437640) (lf 8389107757) (lf 8389107757)) (node (lf 14967070935) (lf 1126034055449444374) (lf 14967070935) (lf 14967070935)) (lf 3391835)) (node (node (lf 34636696838159) (lf 9298276023513268551766) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023060679) (lf 1044950569250865160) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063144) (lf 9076743930354720194596) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 7527172381168909221904)) (node (node (lf 57727112224777) (lf 1157516373229092878) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448465) (lf 1044946173620453388) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 9076843034835289964626) (lf 69827109511223) (lf 69827109511223)) (lf 7527172387765978988572))) (node (node (node (lf 112711552966797) (lf 9150666019036560490540) (lf 112711552966797) (lf 112711552966797)) (node (lf 7986405415) (lf 141298385125414) (lf 7986405415) (lf 7986405415)) (node (lf 138003542139091) (lf 9224470993237368012814) (lf 138003542139091) (lf 138003542139091)) (lf 1153061709118423230)) (node (node (lf 47282624118807) (lf 8043708259921224646714) (lf 47282624118807) (lf 47282624118807)) (node (lf 4228243487) (lf 1044913185854963720) (lf 4228243487) (lf 4228243487)) (node (lf 1827033) (lf 909835986715328538) (lf 1827033) (lf 1827033)) (lf 3449251)) (node (node (lf 270353) (lf 17247158280) (lf 270353) (lf 270353)) (node (lf 7047028745) (lf 8559928838321111941132) (lf 7047028745) (lf 7047028745)) (node (lf 8523472943) (lf 1044946175365283878) (lf 8523472943) (lf 8523472943)) (lf 7379409281792660979736)) (node (node (lf 12550791341) (lf 1157559254183215118) (lf 12550791341) (lf 12550791341)) (node (lf 1089988771796639938) (lf 9224470992137856385036) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 9372063017957968363734) (lf 7379517371482252951582))) (node (node (node (lf 5301985295) (lf 9298086850338686091310) (lf 5301985295) (lf 5301985295)) (node (lf 3825639449) (lf 1107994370789785670) (lf 3825639449) (lf 3825639449)) (node (lf 8191345281055680184474) (lf 1098968476816801814) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3358987)) (node (node (lf 6107160603) (lf 9150548940839411433544) (lf 6107160603) (lf 6107160603)) (node (lf 1564861) (lf 747682203089190920) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 9076743924857162055706) (lf 1876163) (lf 1876163)) (lf 963877535123947578)) (node (node (lf 125906229502117) (lf 17247862792) (lf 125906229502117) (lf 125906229502117)) (node (lf 7315496973) (lf 7305604284502109274124) (lf 7315496973) (lf 7315496973)) (node (lf 16577896691) (lf 9076897053841562697766) (lf 16577896691) (lf 16577896691)) (lf 9372080980121890029592)) (node (node (lf 4228243495) (lf 10805411862) (lf 4228243495) (lf 4228243495)) (node (lf 16443416787) (lf 7748326143371455447054) (lf 16443416787) (lf 16443416787)) (lf 136905775456441) (lf 9371909846634584522782)))) (node (node (node (node (lf 13356032135) (lf 8855274917277769089064) (lf 13356032135) (lf 13356032135)) (node (lf 11879702673) (lf 1098966830100152346) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 9076545759876487626766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 138005018534075)) (node (node (lf 82209907429036952849072140) (lf 9298239976024551850036) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11585104751533025091610) (lf 1157560359734657128) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16980353229) (lf 134153975529494) (lf 16980353229) (lf 16980353229)) (lf 3375425)) (node (node (lf 14832345243) (lf 9298239990318203011150) (lf 14832345243) (lf 14832345243)) (node (lf 5637767240) (lf 111063962533896) (lf 5637767240) (lf 5637767240)) (node (lf 66527500509225) (lf 8560181053094384680996) (lf 66527500509225) (lf 66527500509225)) (lf 7895918111459421437968)) (node (node (lf 1035927981531660455) (lf 76974471872524) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 999913480378695822) (lf 747674511205515276) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905641074869) (lf 1044950575827714130) (lf 136905641074869) (lf 136905641074869)) (lf 7379517370382741323804))) (node (node (node (lf 5167521805) (lf 9150548923247225389096) (lf 5167521805) (lf 5167521805)) (node (lf 4094074917) (lf 1157559255659610148) (lf 4094074917) (lf 4094074917)) (node (lf 16711885015) (lf 945833994321805326) (lf 16711885015) (lf 16711885015)) (lf 1153060609606975676)) (node (node (lf 14295670917) (lf 9150548930943806783542) (lf 14295670917) (lf 14295670917)) (node (lf 12685107357) (lf 111060069744648) (lf 12685107357) (lf 12685107357)) (node (lf 14967038159) (lf 7748371185964799000602) (lf 14967038159) (lf 14967038159)) (lf 3440993)) (node (node (lf 86441664369572614550765582) (lf 9298276037806919712880) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 127007486173319) (lf 1099005860212703240) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150666052578913616040) (lf 9224416962136467374116) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 9371873810140984098832)) (node (node (lf 101716168335525) (lf 111061480095758) (lf 101716168335525) (lf 101716168335525)) (node (lf 16174948553) (lf 1126010966913269772) (lf 16174948553) (lf 16174948553)) (lf 69277286588470) (lf 8855419025868775440412))) (node (node (node (lf 918828892453732493) (lf 7600878309163263246382) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802102669479) (lf 1157560355305472038) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 891797393312530454) (lf 138003542139035) (lf 138003542139035)) (lf 1056893)) (node (node (lf 84628054252200188107210760) (lf 8855419042361449857082) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 1125977980355592200) (lf 12819325103) (lf 12819325103)) (node (lf 1810649) (lf 9002902905366661087258) (lf 1810649) (lf 1810649)) (lf 3416479)) (node (node (lf 1319057) (lf 108862456250376) (lf 1319057) (lf 1319057)) (node (lf 1044953874766045382) (lf 9224011624975863758860) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8456355886) (lf 1126010968658100262) (lf 8456355886) (lf 8456355886)) (lf 7379454317788934766616)) (node (node (lf 1523886) (lf 1125988427059118094) (lf 1523886) (lf 1523886)) (node (lf 5973385299) (lf 891790796242731022) (lf 5973385299) (lf 5973385299)) (lf 9372063017957162926262) (lf 8043618172535514284062))) (node (node (node (lf 113809185431687) (lf 9150548926545760272430) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639513) (lf 115462277963858) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956382669815962) (lf 111061814788118) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490065)) (node (node (lf 120409073885339) (lf 9372026963314640552008) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105535) (lf 1044919782924828680) (lf 2105535) (lf 2105535)) (node (lf 133056343867586) (lf 9224416956638909235226) (lf 133056343867586) (lf 133056343867586)) (lf 1135039060579942512)) (node (node (lf 1026915284316102788) (lf 141303753916424) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 120960239378634) (lf 693631315676971020) (lf 120960239378634) (lf 120960239378634)) (node (lf 16577880275) (lf 111063962845254) (lf 16577880275) (lf 16577880275)) (lf 7379409283991684235292)) (node (node (lf 11879702671) (lf 135250735710230) (lf 11879702671) (lf 11879702671)) (node (lf 1761367) (lf 9076491716680959082510) (lf 1761367) (lf 1761367)) (lf 136905641107641) (lf 9298275992726942973982)))) (node (node (node (node (lf 40134926016521) (lf 8855337967672552390696) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686381) (lf 1125988427864424474) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568621101254) (lf 8560181040999756775438) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1135045111048782010)) (node (node (lf 114908697059469) (lf 8043618185729653817398) (lf 114908697059469) (lf 114908697059469)) (node (lf 16845889723) (lf 135250735710316) (lf 16845889723) (lf 16845889723)) (node (lf 6376087631) (lf 115455969345558) (lf 6376087631) (lf 6376087631)) (lf 3506497)) (node (node (lf 14832607389) (lf 9372081009808703979598) (lf 14832607389) (lf 14832607389)) (node (lf 688204) (lf 1107994367903711240) (lf 688204) (lf 688204)) (node (lf 65977744687144) (lf 9224263839749136498724) (lf 65977744687144) (lf 65977744687144)) (lf 7379454313390888255504)) (node (node (lf 1384489) (lf 1107974028415385612) (lf 1384489) (lf 1384489)) (node (lf 5436448841) (lf 909835985775804428) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618513108) (lf 1099005865984163944) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 7379535384781250838556))) (node (node (node (lf 42334217707533) (lf 9372062974519473537064) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443187381) (lf 1157533967026012198) (lf 16443187381) (lf 16443187381)) (node (lf 14564368537) (lf 1044913186124136462) (lf 14564368537) (lf 14564368537)) (lf 8523833463)) (node (node (lf 116560313385092) (lf 9298239977124063477814) (lf 116560313385092) (lf 116560313385092)) (node (lf 16980091061) (lf 1098955282677071880) (lf 16980091061) (lf 16980091061)) (node (lf 14966972575) (lf 7305658335394219212826) (lf 14966972575) (lf 14966972575)) (lf 3539297)) (node (node (lf 999887088878043278) (lf 141302814277665) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8486466154191170060422) (lf 137447141638152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792233005) (lf 909835987520634918) (lf 68726792233005) (lf 68726792233005)) (lf 9298275985030361579536)) (node (node (lf 128104984289445) (lf 1157540562485264398) (lf 128104984289445) (lf 128104984289445)) (node (lf 49483795300435) (lf 9224317869750525509644) (lf 49483795300435) (lf 49483795300435)) (lf 136905775538391) (lf 9372026939125384740892))) (node (node (node (lf 2080514063) (lf 9297996778346138517550) (lf 2080514063) (lf 2080514063)) (node (lf 135252682408119) (lf 141300801781830) (lf 135252682408119) (lf 135252682408119)) (node (lf 138003676356811) (lf 1107970178647539734) (lf 138003676356811) (lf 138003676356811)) (lf 2105597)) (node (node (lf 1269787) (lf 9150666026733141884986) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 108856348950536) (lf 12819292319) (lf 12819292319)) (node (lf 1777873) (lf 1044946174559977498) (lf 1777873) (lf 1777873)) (lf 3383707)) (node (node (lf 3489988645) (lf 13557047304) (lf 3489988645) (lf 3489988645)) (node (lf 1044953874766045382) (lf 891789696731103244) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7584194609) (lf 9076743931454231822374) (lf 7584194609) (lf 7584194609)) (lf 8043618169236979400728)) (node (node (lf 11879686309) (lf 141298384551958) (lf 11879686309) (lf 11879686309)) (node (lf 7852433491) (lf 78072573509646) (lf 7852433491) (lf 7852433491)) (lf 66528440393785) (lf 7600959365160463040542))) (node (node (node (lf 96217938911367) (lf 9298276001523035996206) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622839) (lf 134153975898228) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 1098969576328445974) (lf 6241820749) (lf 6241820749)) (lf 3490073)) (node (node (lf 981886983952629915) (lf 9150666036628746534988) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 1125984577425457160) (lf 2105533) (lf 2105533)) (node (lf 134155989721252) (lf 9076897047244492931098) (lf 134155989721252) (lf 134155989721252)) (lf 7379382255796850196496)) (node (node (lf 29689901285415) (lf 725164211797442572) (lf 29689901285415) (lf 29689901285415)) (node (lf 6375989319) (lf 6125057699778824273932) (lf 6375989319) (lf 6375989319)) (node (lf 68727597867093) (lf 8560235114981610897478) (lf 68727597867093) (lf 68727597867093)) (lf 8855148809891132719132)) (node (node (lf 105015105872015) (lf 738678859909857306) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426781003847) (lf 7748371179367729233934) (lf 65426781003847) (lf 65426781003847)) (lf 9445854496202495295672) (lf 8855220874082240544808))))) (node (node (node (node (node (lf 1597575) (lf 7896026211044618059816) (lf 1597575) (lf 1597575)) (node (lf 3288702993) (lf 111061480194074) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748167) (lf 9224110705267177717774) (lf 119311441748167) (lf 119311441748167)) (lf 69827243499579)) (node (node (lf 927828394321764486) (lf 8043618184630142189620) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16711622825) (lf 1157552661676752978) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 1044943972181000214) (lf 14832853205) (lf 14832853205)) (lf 3490079)) (node (node (lf 51129237069837) (lf 9372081008709192351820) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105521) (lf 111061814788104) (lf 2105521) (lf 2105521)) (node (lf 16577781927) (lf 8560036937906308562980) (lf 16577781927) (lf 16577781927)) (lf 7379400270195359711248)) (node (node (lf 96218610196615) (lf 891801246301208588) (lf 96218610196615) (lf 96218610196615)) (node (lf 122609439695047) (lf 738667311950757900) (lf 122609439695047) (lf 122609439695047)) (node (lf 65978550091828) (lf 1044943972449714246) (lf 65978550091828) (lf 65978550091828)) (lf 7379454319987958022172))) (node (node (node (lf 324281165013975049) (lf 9371864816135868874792) (lf 324281165013975049) (lf 324281165013975049)) (node (lf 3892756532) (lf 111061681578020) (lf 3892756532) (lf 3892756532)) (node (lf 8120901717) (lf 945866981952339982) (lf 8120901717) (lf 8120901717)) (lf 68727329366109)) (node (node (lf 12147990681) (lf 7896125297933001785398) (lf 12147990681) (lf 12147990681)) (node (lf 4094074909) (lf 1157562559563251828) (lf 4094074909) (lf 4094074909)) (node (lf 8523604047) (lf 134148204101654) (lf 8523604047) (lf 8523604047)) (lf 3490125)) (node (node (lf 34636696870927) (lf 9150666042126304673878) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 134153975529480) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803241) (lf 1126010968523882532) (lf 136905372803241) (lf 136905372803241)) (lf 7822239221555506102288)) (node (node (lf 26940786663433) (lf 725164211931660302) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448525) (lf 9076689873965052117004) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040562678857908) (lf 1108019662308687988) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 9150422815860589019164))) (node (node (node (lf 112711552868493) (lf 7896134299634698403884) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 1044926383820439590) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 1107963581578444814) (lf 67626072694811) (lf 67626072694811)) (lf 1153061709118619870)) (node (node (lf 47832447049751) (lf 8855337977568157040698) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 891790796242665480) (lf 8523341883) (lf 8523341883)) (node (lf 729121) (lf 9002758790178584969242) (lf 729121) (lf 729121)) (lf 3375481)) (node (node (lf 270367) (lf 88520215609352) (lf 270367) (lf 270367)) (node (lf 7047028807) (lf 7305550241306580729868) (lf 7047028807) (lf 7047028807)) (node (lf 8523751503) (lf 9076689888258703278118) (lf 8523751503) (lf 8523751503)) (lf 7379400274593406222360)) (node (node (lf 1044936279962468516) (lf 78073983500302) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 133605361377491) (lf 1098955282677858316) (lf 133605361377491) (lf 133605361377491)) (lf 135805995245751) (lf 8855220868584682405918))) (node (node (node (lf 43433863553039) (lf 7896134300734210031662) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655833) (lf 141300532609094) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855771) (lf 945846087204503574) (lf 138003407855771) (lf 138003407855771)) (lf 3482023)) (node (node (lf 6107144219) (lf 9298086864632337252424) (lf 6107144219) (lf 6107144219)) (node (lf 516145) (lf 134148203397128) (lf 516145) (lf 516145)) (node (lf 9445732885817342951584) (lf 8560235090792355086362) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 963877534721294388)) (node (node (lf 99517145063557) (lf 141302814277640) (lf 99517145063557) (lf 99517145063557)) (node (lf 119860593516738) (lf 1107962482066112524) (lf 119860593516738) (lf 119860593516738)) (node (lf 140753663492272) (lf 9224416963235979001894) (lf 140753663492272) (lf 140753663492272)) (lf 9371909843336049639448)) (node (node (lf 103915460010125) (lf 141301337702422) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564368595) (lf 6125012664882062114830) (lf 14564368595) (lf 14564368595)) (lf 136905775554777) (lf 9150512888952648220702)))) (node (node (node (node (lf 1351813) (lf 7379535391378320605224) (lf 1351813) (lf 1351813)) (node (lf 7583703057) (lf 1157552657918656538) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068499) (lf 8560036925811680657422) (lf 135804653068499) (lf 135804653068499)) (lf 69277487677498)) (node (node (lf 9346855575561) (lf 9371864822732938641460) (lf 9346855575561) (lf 9346855575561)) (node (lf 8254890043) (lf 1157562557281550418) (lf 8254890043) (lf 8254890043)) (node (lf 14832804045) (lf 115462277578774) (lf 14832804045) (lf 14832804045)) (lf 3424565)) (node (node (lf 10478164998020239958028) (lf 9298122896727891165262) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1663171) (lf 1098969576328445960) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 9224119724561060380708) (lf 66528037642313) (lf 66528037642313)) (lf 7379409277394614468624)) (node (node (lf 100617059360903) (lf 945844441829752844) (lf 100617059360903) (lf 100617059360903)) (node (lf 999913480378728646) (lf 909818393589497868) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104933028053) (lf 1126008766681940038) (lf 139104933028053) (lf 139104933028053)) (lf 6862972507520915324956))) (node (node (node (lf 146236791439372) (lf 9298086847040151207976) (lf 146236791439372) (lf 146236791439372)) (node (lf 1482805) (lf 1157540563961659428) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 1107996568537972750) (lf 8120901657) (lf 8120901657)) (lf 114852675792889672658288700)) (node (node (lf 12147990661) (lf 9150512902146787754038) (lf 12147990661) (lf 12147990661)) (node (lf 8389107741) (lf 693631310173929480) (lf 8389107741) (lf 8389107741)) (node (lf 14967070927) (lf 6125057707475405668378) (lf 14967070927) (lf 14967070927)) (lf 3490139)) (node (node (lf 52228882882575) (lf 9372062999808240975958) (lf 52228882882575) (lf 52228882882575)) (node (lf 118210990497927) (lf 1098993765584617480) (lf 118210990497927) (lf 118210990497927)) (node (lf 8855486620552901755048) (lf 9224317882944665042980) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 9371864802941729341456)) (node (node (lf 89464347826477860678582280) (lf 891801246435426318) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027432137) (lf 111060070531084) (lf 14027432137) (lf 14027432137)) (node (lf 66528440148023) (lf 1098993765584830546) (lf 66528440148023) (lf 66528440148023)) (lf 8043681221830785957916))) (node (node (node (lf 774704907479523460) (lf 9372026947921477763116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7986405399) (lf 1098969579348983846) (lf 7986405399) (lf 7986405399)) (node (lf 121510733439131) (lf 9224480000436622770190) (lf 121510733439131) (lf 121510733439131)) (lf 1153061708849987774)) (node (node (lf 1253401) (lf 9150512904345811009594) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 78072573444104) (lf 8523341871) (lf 8523341871)) (node (lf 1827025) (lf 7748524308352129875994) (lf 1827025) (lf 1827025)) (lf 3506553)) (node (node (lf 1319071) (lf 88521021014024) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485877768) (lf 639588120148426764) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8456634446) (lf 111061815361574) (lf 8456634446) (lf 8456634446)) (lf 7600770210677578252312)) (node (node (lf 12483674284) (lf 1107963581577830414) (lf 12483674284) (lf 12483674284)) (node (lf 1089990970819895490) (lf 693632409685639182) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 9372063017957968363702) (lf 7600878300367170224158))) (node (node (node (lf 43433863667727) (lf 9371873826633658515502) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639541) (lf 1157560357452955718) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 1107975676205760534) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408145)) (node (node (lf 50031738740763) (lf 9371909869724328706120) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 891797393312530440) (lf 1564857) (lf 1564857)) (node (lf 1990887) (lf 1044919783193903130) (lf 1990887) (lf 1990887)) (lf 981891933633462330)) (node (node (lf 125905692565637) (lf 134151224066056) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285802504204) (lf 909811796519632908) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16846332147) (lf 9224480013630762303526) (lf 16846332147) (lf 16846332147)) (lf 6641539521041959993372)) (node (node (lf 3154436111) (lf 17247862806) (lf 3154436111) (lf 3154436111)) (node (lf 16443449557) (lf 8559982882616152113166) (lf 16443449557) (lf 16443449557)) (lf 136905775325369) (lf 9298140884738121613342)))) (node (node (node (node (lf 108862792384647) (lf 9150422822457658785832) (lf 108862792384647) (lf 108862792384647)) (node (lf 16174686383) (lf 1157559254988521498) (lf 16174686383) (lf 16174686383)) (node (lf 999917878962176198) (lf 9224119712466432475150) (lf 999917878962176198) (lf 999917878962176198)) (lf 1144052860663513306)) (node (node (lf 82209907429036952849072136) (lf 9372026952319524274228) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107355) (lf 1126027460996972648) (lf 12685107355) (lf 12685107355)) (node (lf 14832738461) (lf 135253487173654) (lf 14832738461) (lf 14832738461)) (lf 3408193)) (node (node (lf 103914386186381) (lf 9372026966613175435342) (lf 103914386186381) (lf 103914386186381)) (node (lf 5637767240) (lf 945864778902454280) (lf 5637767240) (lf 5637767240)) (node (lf 65978214719560) (lf 891802893421166628) (lf 65978214719560) (lf 65978214719560)) (lf 8855148803294062952464)) (node (node (lf 1035923583082487942) (lf 141296640294924) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436465229) (lf 9002758782482003574796) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461525) (lf 115462277791826) (lf 139104664461525) (lf 139104664461525)) (lf 7896026204447548293148))) (node (node (node (lf 5167620109) (lf 9371909852132142661672) (lf 5167620109) (lf 5167620109)) (node (lf 7852171301) (lf 1157560355171254308) (lf 7852171301) (lf 7852171301)) (node (lf 14564384921) (lf 9002956941965119864846) (lf 14564384921) (lf 14564384921)) (lf 1153060609606779068)) (node (node (lf 98966516727940) (lf 9298122883533751631926) (lf 98966516727940) (lf 98966516727940)) (node (lf 16980091067) (lf 945832893064773640) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 738675008532152346) (lf 17114587351) (lf 17114587351)) (lf 3473761)) (node (node (lf 105014032031887) (lf 9372063014101892137072) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466157489772093634) (lf 1108013059601661960) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930637) (lf 1098968476817391652) (lf 68727060930637) (lf 68727060930637)) (lf 9371909838938003128336)) (node (node (lf 128104447402149) (lf 111060204920846) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027399313) (lf 8560235083095773691916) (lf 14027399313) (lf 14027399313)) (lf 65978684325942) (lf 9150566931048665137180))) (node (node (node (lf 918828892453707908) (lf 7896026214343152943150) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802505322663) (lf 1125991177113255974) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 111061009383446) (lf 122610245066955) (lf 122610245066955)) (lf 1056889)) (node (node (lf 10330573028833030774792) (lf 9150566947541339553850) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325087) (lf 84664140349448) (lf 12819325087) (lf 12819325087)) (node (lf 1810641) (lf 9076689881661633511450) (lf 1810641) (lf 1810641)) (lf 3506557)) (node (node (lf 1351717) (lf 141300532297736) (lf 1351717) (lf 1351717)) (node (lf 118761216090310) (lf 693631310174011404) (lf 118761216090310) (lf 118761216090310)) (node (lf 1974385) (lf 8560235097389424853030) (lf 1974385) (lf 1974385)) (lf 9371702677753190219800)) (node (node (lf 1417261) (lf 1157562552718147598) (lf 1417261) (lf 1417261)) (node (lf 64327403610195) (lf 111060204044302) (lf 64327403610195) (lf 64327403610195)) (lf 9372058511608756486326) (lf 9150422816960100646942))) (node (node (node (lf 96217938927759) (lf 9371909855430677545006) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639157) (lf 141301338685522) (lf 12416639157) (lf 12416639157)) (node (lf 6241869909) (lf 945847186716147734) (lf 6241869909) (lf 6241869909)) (lf 3408153)) (node (node (lf 120409073901723) (lf 9372062992111659581512) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548473) (lf 84669643309064) (lf 1548473) (lf 1548473)) (node (lf 16443580645) (lf 1098962979259252762) (lf 16443580645) (lf 16443580645)) (lf 1144046259834699888)) (node (node (lf 1026919682362613892) (lf 137449758998536) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 990906280989769868) (lf 9002704739286475030540) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846315731) (lf 1098989373041311814) (lf 16846315731) (lf 16846315731)) (lf 7822131141761518780444)) (node (node (lf 12819226791) (lf 141303753916438) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 6125057700878335901710) (lf 48934106488855) (lf 48934106488855)) (lf 136904835801273) (lf 9372080983420424912926)))) (node (node (node (node (lf 40134926082057) (lf 9298059825442386935848) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653521) (lf 1157562553523453978) (lf 11879653521) (lf 11879653521)) (node (lf 1108007568553951430) (lf 891790798793261070) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1144052310303523002)) (node (node (lf 792721505079378060) (lf 7896107283534492270646) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16845856923) (lf 141303753916524) (lf 16845856923) (lf 16845856923)) (node (lf 8523604059) (lf 1108000964973576214) (lf 8523604059) (lf 8523604059)) (lf 3522881)) (node (node (lf 8117414157133615939724) (lf 9150666041026793046100) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1126008766681628680) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 945866983428735012) (lf 128108608430249) (lf 128108608430249)) (lf 8855220860888101011472)) (node (node (lf 26940786663461) (lf 1157560353560641548) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965261) (lf 7748524300655548481548) (lf 7583965261) (lf 7583965261)) (node (lf 9298276040563618513076) (lf 1108013065238921320) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 7822257242551085383708))) (node (node (node (lf 95117487743109) (lf 9372080988917983051816) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685058213) (lf 111061815795750) (lf 12685058213) (lf 12685058213)) (node (lf 16711885001) (lf 9003056021156922195982) (lf 16711885001) (lf 16711885001)) (lf 8523833439)) (node (node (lf 116560313417860) (lf 9372026953419035902006) (lf 116560313417860) (lf 116560313417860)) (node (lf 12684992669) (lf 78066802081800) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 909818394529021978) (lf 17114587295) (lf 17114587295)) (lf 3408241)) (node (node (lf 999903581619609754) (lf 17247862817) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8486466157489704943750) (lf 639588114377064460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68177238007884) (lf 7748524314949199642662) (lf 68177238007884) (lf 68177238007884)) (lf 9372080975723843518480)) (node (node (lf 128105521160357) (lf 1044923633766301710) (lf 128105521160357) (lf 128105521160357)) (node (lf 5772050515) (lf 1044912086612508684) (lf 5772050515) (lf 5772050515)) (lf 140204444672215) (lf 7379454321087469649950))) (node (node (node (lf 3154255887) (lf 9371783754641110941742) (lf 3154255887) (lf 3154255887)) (node (lf 135252279746726) (lf 945864784204152902) (lf 135252279746726) (lf 135252279746726)) (node (lf 122610245001371) (lf 1125984577425457174) (lf 122610245001371) (lf 122610245001371)) (lf 2105593)) (node (node (lf 2080612379) (lf 8855355999663247949896) (lf 2080612379) (lf 2080612379)) (node (lf 17114325175) (lf 13556170760) (lf 17114325175) (lf 17114325175)) (node (lf 2105561) (lf 111061010055194) (lf 2105561) (lf 2105561)) (lf 878288799225069596)) (node (node (lf 3490021413) (lf 17248632840) (lf 3490021413) (lf 3490021413)) (node (lf 127557846040777) (lf 111060069826572) (lf 127557846040777) (lf 127557846040777)) (node (lf 7584161873) (lf 9224317884044176670758) (lf 7584161873) (lf 7584161873)) (lf 7896107267041817853976)) (node (node (lf 11879686285) (lf 108862456250390) (lf 11879686285) (lf 11879686285)) (node (lf 7852466261) (lf 1098956382188781582) (lf 7852466261) (lf 7852466261)) (lf 113643749955258445950812216) (lf 7896107270340352737310))) (node (node (node (lf 113810124955783) (lf 9372062977818008420398) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416622761) (lf 141303620386932) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 1107976775717404694) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 119859250954395) (lf 9298239989218691383372) (lf 119859250954395) (lf 119859250954395)) (node (lf 1515697) (lf 747687700647411720) (lf 1515697) (lf 1515697)) (node (lf 16577798375) (lf 9224470999834437779482) (lf 16577798375) (lf 16577798375)) (lf 7895891089861657165840)) (node (node (lf 3087335463) (lf 1157509776025010188) (lf 3087335463) (lf 3087335463)) (node (lf 5302181903) (lf 7305649320498383061004) (lf 5302181903) (lf 5302181903)) (node (lf 68727597867061) (lf 945864780647383110) (lf 68727597867061) (lf 68727597867061)) (lf 9150296715071022415900)) (node (node (lf 855780697969049742) (lf 747686059164614682) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 47834326425623) (lf 8560027918612425900046) (lf 47834326425623) (lf 47834326425623)) (lf 2056315) (lf 9150368779262130241576))))) (node (node (node (node (node (lf 13020217476) (lf 8855256902879259574312) (lf 13020217476) (lf 13020217476)) (node (lf 7583703085) (lf 945844442769276954) (lf 7583703085) (lf 7583703085)) (node (lf 135804250415315) (lf 7305658328797149446158) (lf 135804250415315) (lf 135804250415315)) (lf 69277555056730)) (node (node (lf 927837190414786694) (lf 8855337974269622157364) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622809) (lf 141301337915474) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 108858899480598) (lf 14832853197) (lf 14832853197)) (lf 3424553)) (node (node (lf 10478020867438799962124) (lf 8043744299713359953998) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105505) (lf 945847186716147720) (lf 2105505) (lf 2105505)) (node (lf 15503777959) (lf 747687705345048612) (lf 15503777959) (lf 15503777959)) (lf 8043483056850111528976)) (node (node (lf 127005338443943) (lf 111060069916684) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813078204559) (lf 9076536751577721241612) (lf 113813078204559) (lf 113813078204559)) (node (lf 68177573347380) (lf 9003056051943247773766) (lf 68177573347380) (lf 68177573347380)) (lf 8043537106642709839900))) (node (node (node (lf 122893) (lf 7896134297435675148328) (lf 122893) (lf 122893)) (node (lf 442420) (lf 111061681315876) (lf 442420) (lf 442420)) (node (lf 5973385241) (lf 1044946173754671118) (lf 5973385241) (lf 5973385241)) (lf 68727329366077)) (node (node (lf 14295474329) (lf 9371864823832450269238) (lf 14295474329) (lf 14295474329)) (node (lf 8389107765) (lf 1157562559697469558) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 135247849947158) (lf 6375989279) (lf 6375989279)) (lf 3391829)) (node (node (lf 52228882915343) (lf 9298239994716249522262) (lf 52228882915343) (lf 52228882915343)) (node (lf 127007486189767) (lf 135253487173640) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835670185) (lf 8560235096289913225252) (lf 136904835670185) (lf 136904835670185)) (lf 9371765723749927010320)) (node (node (lf 31338833174537) (lf 738678859104550926) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448521) (lf 9224263826554996965388) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 1126034060818202740) (lf 2023543) (lf 2023543)) (lf 9297996768450533867548))) (node (node (node (lf 112710479093893) (lf 8855392013067104190508) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228309031) (lf 1157552658723962918) (lf 4228309031) (lf 4228309031)) (node (lf 12765696389844770185242) (lf 1125977980356362254) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 1153061709118619838)) (node (node (lf 47281013456919) (lf 9371864826031473524794) (lf 47281013456919) (lf 47281013456919)) (node (lf 4228309023) (lf 111060203978760) (lf 4228309023) (lf 4228309023)) (node (lf 106390194915959185433296928) (lf 9076545766473557393434) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408249)) (node (node (lf 270365) (lf 141296773742600) (lf 270365) (lf 270365)) (node (lf 4899528713) (lf 909805199449767948) (lf 4899528713) (lf 4899528713)) (node (lf 8523751471) (lf 9224263840848648126502) (lf 8523751471) (lf 8523751471)) (lf 8043483061248158040088)) (node (node (lf 1044936280432255142) (lf 141296774512654) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8929206034056162730178) (lf 1107962482066817036) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 140204310323415) (lf 9371729702649489375262))) (node (node (node (lf 3154370575) (lf 8855364992568851546158) (lf 3154370575) (lf 3154370575)) (node (lf 8120639543) (lf 1098987171535028294) (lf 8120639543) (lf 8120639543)) (node (lf 138003407790235) (lf 1044925280483049494) (lf 138003407790235) (lf 138003407790235)) (lf 3514795)) (node (node (lf 50031738724379) (lf 9371873840927309676616) (lf 50031738724379) (lf 50031738724379)) (node (lf 499761) (lf 135247849242632) (lf 499761) (lf 499761)) (node (lf 1892581) (lf 945840591391571994) (lf 1892581) (lf 1892581)) (lf 963877534855512118)) (node (node (lf 125906229469349) (lf 7248027656) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679437) (lf 6051225687487578062860) (lf 1679437) (lf 1679437)) (node (lf 140753663295664) (lf 1098969576329019430) (lf 140753663295664) (lf 140753663295664)) (lf 9372026936926361485336)) (node (node (lf 846773498580074636) (lf 127554154201110) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 134705007206611) (lf 7305604285601620901902) (lf 134705007206611) (lf 134705007206611)) (lf 136905775554745) (lf 9371873817837565493278)))) (node (node (node (node (lf 11208351879) (lf 7600896320263237877800) (lf 11208351879) (lf 11208351879)) (node (lf 11879702701) (lf 88521021685786) (lf 11879702701) (lf 11879702701)) (node (lf 135804116164807) (lf 747675610717143054) (lf 135804116164807) (lf 135804116164807)) (lf 139105067032763)) (node (node (lf 44531361898505) (lf 9298086853637220974644) (lf 44531361898505) (lf 44531361898505)) (node (lf 8254906427) (lf 141302814310504) (lf 8254906427) (lf 8254906427)) (node (lf 16980353237) (lf 127556905664534) (lf 16980353237) (lf 16980353237)) (lf 3359031)) (node (node (lf 10537361549) (lf 9371909873022863589454) (lf 10537361549) (lf 10537361549)) (node (lf 1728707) (lf 1107976775717404680) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 909835987386417188) (lf 66528037642281) (lf 66528037642281)) (lf 7526983229984559317008)) (node (node (lf 127005875364007) (lf 1157540562351046668) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 7748380185467472363532) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028021) (lf 9076897071433748742214) (lf 139104933028021) (lf 139104933028021)) (lf 7379481341585722294300))) (node (node (node (lf 1155085) (lf 9371873823335123632168) (lf 1155085) (lf 1155085)) (node (lf 3825639461) (lf 1157552658589745188) (lf 3825639461) (lf 3825639461)) (node (lf 14564384981) (lf 1126010967047487502) (lf 14564384981) (lf 14564384981)) (lf 114852675792889672121417788)) (node (node (lf 14295474309) (lf 9371900852629469298742) (lf 14295474309) (lf 14295474309)) (node (lf 12685107381) (lf 747674506507681800) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 7305649328194964455450) (lf 17114587355) (lf 17114587355)) (lf 3375457)) (node (node (lf 52231030431767) (lf 9372081014206750490710) (lf 52231030431767) (lf 52231030431767)) (node (lf 127008023109831) (lf 1108000964973576200) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150634525732254580904) (lf 1044925280752042020) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 7896134284241535614992)) (node (node (lf 89464347826477860678565896) (lf 1157533965415399438) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16174948557) (lf 1098989369148997644) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 1108000964973789266) (lf 69826975031351) (lf 69826975031351)) (lf 9371846795140289593372))) (node (node (node (lf 918820095555379332) (lf 9298276000423524368428) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 65424633159703) (lf 1157559255793827878) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139083) (lf 738675003700232214) (lf 138003542139083) (lf 138003542139083)) (lf 2105473)) (node (node (lf 31337759301641) (lf 8043735281518988918842) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341855) (lf 1098956382188716040) (lf 8523341855) (lf 8523341855)) (node (lf 2105567) (lf 8560181047596826542106) (lf 2105567) (lf 2105567)) (lf 3539321)) (node (node (lf 1319069) (lf 90170758299656) (lf 1319069) (lf 1319069)) (node (lf 128107132035271) (lf 9002650696090946486284) (lf 128107132035271) (lf 128107132035271)) (node (lf 8456634414) (lf 1098989370893828134) (lf 8456634414) (lf 8456634414)) (lf 8043492068447412797464)) (node (node (lf 1425580) (lf 1107974028549603342) (lf 1425580) (lf 1425580)) (node (lf 1089990970954113218) (lf 738668406630432782) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9372063017957968232630) (lf 7896026205547059920926))) (node (node (node (lf 87420906365063) (lf 9298113871936450363438) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825541145) (lf 1157562556476244038) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029609626) (lf 1125990074983677974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440913)) (node (node (lf 6107389979) (lf 9150666034429723279432) (lf 6107389979) (lf 6107389979)) (node (lf 1564849) (lf 111061009383432) (lf 1564849) (lf 1564849)) (node (lf 1892547) (lf 9003056027753991962650) (lf 1892547) (lf 1892547)) (lf 1144026468625399884)) (node (node (lf 810742502202318980) (lf 141303619682312) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912724082829) (lf 7748326142271943819276) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662547) (lf 945866985710436422) (lf 16443662547) (lf 16443662547)) (lf 6715326497336932417564)) (node (node (lf 4228243471) (lf 134151224066070) (lf 4228243471) (lf 4228243471)) (node (lf 16443482325) (lf 693632415188598798) (lf 16443482325) (lf 16443482325)) (lf 136905641238745) (lf 9371927861033094037534)))) (node (node (node (node (lf 22541666230281) (lf 7600959370658021179432) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686313) (lf 1107974029354909722) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568621101266) (lf 909835985910022158) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1144052860663513274)) (node (node (lf 82209907429036952849055752) (lf 9372062981116543303732) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16845873339) (lf 1157562558757945448) (lf 16845873339) (lf 16845873339)) (node (lf 16980353181) (lf 137452510461974) (lf 16980353181) (lf 16980353181)) (lf 3440961)) (node (node (lf 12684861581) (lf 9298276019115222040654) (lf 12684861581) (lf 12684861581)) (node (lf 622664) (lf 1044943972181000200) (lf 622664) (lf 622664)) (node (lf 65978214719528) (lf 9002902910864219226148) (lf 65978214719528) (lf 65978214719528)) (lf 9371657637358869921808)) (node (node (lf 1035927981128999046) (lf 1098966829160628236) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7583965263) (lf 9076545758776975998988) (lf 7583965263) (lf 7583965263)) (node (lf 139104664461493) (lf 1098993771356258386) (lf 139104664461493) (lf 139104664461493)) (lf 8043600157037493141532))) (node (node (node (lf 24740957921293) (lf 9298239969427482083368) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716799950966136868) (lf 1157562554194542628) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564368585) (lf 9076743918260092289038) (lf 14564368585) (lf 14564368585)) (lf 1153060609204125884)) (node (node (lf 116558702772356) (lf 9371909859828724056118) (lf 116558702772356) (lf 116558702772356)) (node (lf 12685058221) (lf 1044912086343319560) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 9076536759274302636058) (lf 14967038111) (lf 14967038111)) (lf 3490145)) (node (node (lf 122606218076303) (lf 9372081028500401651824) (lf 122606218076303) (lf 122606218076303)) (node (lf 7896134315035445444742) (lf 1126027458379579400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930605) (lf 1107975676206350372) (lf 68727060930605) (lf 68727060930605)) (lf 9298239956233342550032)) (node (node (lf 128104984289447) (lf 141300801323022) (lf 128104984289447) (lf 128104984289447)) (node (lf 16174948497) (lf 945832894810177548) (lf 16174948497) (lf 16174948497)) (lf 69277219209270) (lf 9298140883638609985564))) (node (node (node (lf 7527046286980976582788) (lf 9150404811357684154414) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 104465954168998) (lf 1157562554328760358) (lf 104465954168998) (lf 104465954168998)) (node (lf 138003676356819) (lf 945840589646282774) (lf 138003676356819) (lf 138003676356819)) (lf 1056881)) (node (node (lf 14564139161) (lf 9298140900131284402234) (lf 14564139161) (lf 14564139161)) (node (lf 17114325179) (lf 90162369576968) (lf 17114325179) (lf 17114325179)) (node (lf 2105565) (lf 9224263834251578359834) (lf 2105565) (lf 2105565)) (lf 3539325)) (node (node (lf 29140078370853) (lf 13556260872) (lf 29140078370853) (lf 29140078370853)) (node (lf 127557309112518) (lf 738667307118805004) (lf 127557309112518) (lf 127557309112518)) (node (lf 7584194665) (lf 945847188461338662) (lf 7584194665) (lf 7584194665)) (lf 7527091320773662916632)) (node (node (lf 59926403915789) (lf 141297579147286) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820755) (lf 945833992576483342) (lf 6241820755) (lf 6241820755)) (lf 2039929) (lf 9297996769550045495326))) (node (node (node (lf 113810124972175) (lf 9150666020136072118318) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639145) (lf 141302815080552) (lf 12416639145) (lf 12416639145)) (node (lf 6241869901) (lf 1044926379994693654) (lf 6241869901) (lf 6241869901)) (lf 3424537)) (node (node (lf 102265185861787) (lf 9372081006510169096264) (lf 102265185861787) (lf 102265185861787)) (node (lf 1548465) (lf 1098962979258581000) (lf 1548465) (lf 1548465)) (node (lf 15638241445) (lf 1107970178648211482) (lf 15638241445) (lf 15638241445)) (lf 1144052856904466556)) (node (node (lf 1026919682631049348) (lf 725157614727577612) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120960239378572) (lf 9076491715581447454732) (lf 120960239378572) (lf 120960239378572)) (node (lf 1126035163149394130) (lf 1107996572296069190) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 7895918118056491204636)) (node (node (lf 11745419407) (lf 137449758998550) (lf 11745419407) (lf 11745419407)) (node (lf 65427317907539) (lf 7305649321597894688782) (lf 65427317907539) (lf 65427317907539)) (lf 9445854497302812229816) (lf 7379481348182792060968)))) (node (node (node (node (lf 21991843299337) (lf 9371846801737359360040) (lf 21991843299337) (lf 21991843299337)) (node (lf 16174686377) (lf 891802896977936420) (lf 16174686377) (lf 16174686377)) (node (lf 5973401673) (lf 9002902898769591320590) (lf 5973401673) (lf 5973401673)) (lf 2072701)) (node (node (lf 7674638256168252850316) (lf 8855337975369133785142) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 137449758998636) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087583) (lf 127550597431318) (lf 6376087583) (lf 6376087583)) (lf 3547567)) (node (node (lf 17044242358287) (lf 9298239993616737894484) (lf 17044242358287) (lf 17044242358287)) (node (lf 5235081287) (lf 115462277578760) (lf 5235081287) (lf 5235081287)) (node (lf 136904835899593) (lf 1044946175231066148) (lf 136904835899593) (lf 136904835899593)) (lf 9371729694952907980816)) (node (node (lf 31338833174565) (lf 1157562552583929868) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436448785) (lf 8560181039900245147660) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040563618382004) (lf 1126027463748436072) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7896044218846057807900))) (node (node (node (lf 112709673787525) (lf 9371765739143089799212) (lf 112709673787525) (lf 112709673787525)) (node (lf 16443220149) (lf 141300801519654) (lf 16443220149) (lf 16443220149)) (node (lf 16711884953) (lf 9076842997451894620174) (lf 16711884953) (lf 16711884953)) (lf 8523833407)) (node (node (lf 30238650343447) (lf 9372062982216054931510) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091053) (lf 693632409685573640) (lf 16980091053) (lf 16980091053)) (node (lf 761945) (lf 7748380193164053757978) (lf 761945) (lf 761945)) (lf 3441009)) (node (node (lf 8191210140627843104910) (lf 88520081375240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 5682236762817187397644) (lf 1646665) (lf 1646665)) (node (lf 68177238007852) (lf 8560181054193896308774) (lf 68177238007852) (lf 68177238007852)) (lf 5829873772398985314328)) (node (node (lf 828759099802173604) (lf 1157552657113350158) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6040485971) (lf 9003056020057410568204) (lf 6040485971) (lf 6040485971)) (lf 140204444672183) (lf 9371720695450234617886))) (node (node (node (lf 5301739535) (lf 7600959373956556062766) (lf 5301739535) (lf 5301739535)) (node (lf 1107989974287311014) (lf 1157540566243360838) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003676356763) (lf 747687700647411734) (lf 138003676356763) (lf 138003676356763)) (lf 2105585)) (node (node (lf 32437673631771) (lf 9371864833728054919240) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 115454224023560) (lf 12819226783) (lf 12819226783)) (node (lf 1777825) (lf 1098989370088521754) (lf 1777825) (lf 1777825)) (lf 878304192388087836)) (node (node (lf 99517413531813) (lf 115459526115336) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 945832893064855564) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161841) (lf 1044926380263669798) (lf 7584161841) (lf 7584161841)) (lf 9371846792941266337816)) (node (node (lf 12684992677) (lf 141300532297750) (lf 12684992677) (lf 12684992677)) (node (lf 7852499029) (lf 1107963581577740302) (lf 7852499029) (lf 7852499029)) (lf 113643749955258445145505848) (lf 9371864810638310735902))) (node (node (node (lf 113811198697607) (lf 9372080992216517935150) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622745) (lf 135253487526006) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 1125991174495322134) (lf 6241820701) (lf 6241820701)) (lf 3440925)) (node (node (lf 119859250970779) (lf 9372026965513663807564) (lf 119859250970779) (lf 119859250970779)) (node (lf 1515681) (lf 111061680553992) (lf 1515681) (lf 1515681)) (node (lf 15638257863) (lf 7305658340891777351716) (lf 15638257863) (lf 15638257863)) (lf 9371630615761105649680)) (node (node (lf 3624206375) (lf 738678858970333196) (lf 3624206375) (lf 3624206375)) (node (lf 114912858300615) (lf 909817294077853708) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528305913909) (lf 9002956972751445442630) (lf 66528305913909) (lf 66528305913909)) (lf 9297870667660967264284)) (node (node (lf 3288719377) (lf 1157516374034399258) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003799) (lf 738668411462385678) (lf 65426781003799) (lf 65426781003799)) (lf 69827377979483) (lf 9371729708147047514152))))))
set_option maxRecDepth 524288 in
private def p28833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x229c1bb802f0cba22fc286830506022a3c29b883f008a012c3938799084a09c4136880b1c76220a73bc65f0cba196c27a859b09da14a2210c6590cba22fc32f88bd0cb6230427084dd0842229c29a8e77115e15ec54c835d09ea3a1273bc6590cbe22f432d88c10842229c29a84e109ba0c1c18283551cee39e405189950e4e00e473d80af0f3139e600484dd09c20d5473d8e778cb2197c45e865b118210844538535099e0c1c182830105f60bcc008832d028238744f688b70fa203043ac44219cf2196437484e109ba135c183830506020bec17984211016393c1bb8009000e00440508e1d0e4e005c3ac442189c2137473e84211cee2a6454785211d02197432d8e858b4a3a0e11682269d030d9c19f831587a20c5273fc009000d39de32c865d117e196c46086e909c2137426b8307060a0c042bd857d115e220c72780b106ee0024003801100260284729804c8843196432e88bf0cbe22f432d88c10dd2138426e84d7060214dc73b883f1cd21c9c1bb835d06aa00bc024804b0a161e64210810b0afa220c7068e528843196432e88bf0dd2108445b832d000d042e32d865911820ab4241865f117a0e8c106814b0cba22fc32783070215109632d865911820ab4241865f117a0e8c106814b0cba22fc32783070af61094085c5e10d8e1b2433086630cfa19bc359810b0126131c06d812700b2392c3e84e7d8a160d7273dc6590dd2001a6edc0970cde198c33b80d4825f196c32c88c10c9e133c18382f309060ab4263810b05d204bc06d8dda9cf3196432f88bd0cb6230427084d712d614dc29a883f114e0ddc017804500961c9c3cc814b041a120c1568e730cda198433e810c9cef196432e88bf09ba0c0473ac2731c061d62739c02f008a1c9c0a583a3012d39c610683a30ac139be15684830bc218c4736c6c71cd71b4c3684e6989c20c1c1828e689bb337642954e69808a028a353c3e10d4e1b1a733c56f1b853996120859c9cc7120c0864e619baa079a72fc2fb05e61cec14f4e578aea395a72ec4e109ba0d7272dc5cd1539396605780f89caf196c32c861508ca1cea72ac2490301394e10b815f037d3946185833c9c9f0eb41aa46818d020432726c4cf0725392e17984cf027d392626386410db21aba723c68b046d391627b81749c87072c02645698cbe15a2720c69505d138fe2ab85509c7b06140fe4e3b82be0722700c5cf1c0217342788573000e0cb420a4e398ad6173271bc30b0652001a71ac211039938ce70085ca8b9f173c27685d28cd319a435d4e318cc61b22340c4c70cfa1b4c35841078d02041a717c4b9072538b60a7849500960472353c6d30d4d1ade33386b7098d1a9619480148d131a2435c86a48db31b6c36c4e2b838e004c1ad4e29846e0ba434586d30d29381e0098e069c4f004c1aa4e2589a60d72711c15f03cd260629385fa92ff26044bf83089c430b440e94e1f891a0fc270ec1511c0613741844e1b821a08dc33f86cb0d1938662b884f29c2f15b42794e1582be384e15b82429c23140427946818d020ba4333869a9c1f124c31b4e0d8026001a705c239036605d2704c0b51c0a374a703c5070331381621d8e0382a20362700c4ef0a0a140c6ffc015000d37f61868364866b0c2c19a4dfb85d21b0436186989bf30784026481589f213ca409c24102ed027e2708307060a011404f480d8cbe197440a880d0a1a204a6e7c5731b9d37c632f865d1be137de1fe89f49beb0ffc4ef4df38cbe19742888513117137c62888513124937761fd83228e77196c32c873b0c3218542b882891bb937be0f081769bb704f43e84dcb87b60efa39dcdcb0882196c32c8ddb09da185c144873b1b922a246ef84e709da196c32e859d045a0892455c54b0a8e22aa6e4c4ed09ce197432d83c1077e0fcc1e8859b0456197432c82450496173c551487b8afa08a239dc2890e7637a2427c03b13291cee179828909ae133c235830d088205e432f865d0cb6196418282291b8a37b46f789331272151c2a2887b122e072c0fe807906be213c39d8901007614e44ca8dc9146137be2bf83be9bdb16041df4deb801a05da6f4c22b1bbf09244f24ddb9bbe15c43098dda9bcf197c32e8659117e22e42a288ac9bb7376c6f2c1d31bc707a40c04ddf8cb6196430b82891bbd37860f681809bbf05e46ef4dcb82f2196c32c85750c2e0a246e58ddf9b9e37761158ddb849637426e7c65d0cb20c0417982570b99372e6e582491bb9372e6e7822d0aea118432d86590c2e0a246e584e7001a05d40cd817e9ba7003405e4dcf8aea118432d86590c2e135c0bc82891b96373c17d8307023a374c6ed4ddd88c2278a6edc4dd060e0c0400680d9016d374e0bc82891b96373c1e184d7001a0bec183811d0512375c6e98ddd1bb2376a6eec5031502092c1124ddb82f2197432c830105e6142412b85ce9bb3139c32f865d09c2137427f83550a65375e26e83070602036405a4dd5801a001a6e9c19b02be073c0f4817c9ba309244fa4dcf861e138426b83731b91372e2738dc31b9629f26e6c24b0455372e6e28a289b930c14179800b03c201440e781fd1b8f01c40034dc5846a08a26e1c65d0cb60fac2cd4dc18b5e21f26dfc5ad123136f600880069b77197432c840f0b9536e620a85ca9b6f14142e64db5860a0c040c181c09b67138426e832506a5) (q (ReplayFast.packedGroup 6 0xba20abc03700ae197c32c88ff0cb6241417d830503ce210c29b81650e5a1bbc003899514620c044b5808d138e003c078c1bf1496068441240ad83ee065201bc0570cb2196c482865f11fe0c1417d80370012079c421853712d500de0048301060a015c32c80ad104a06fc000865b120a197c47f84e109ae0c1c17d81e70146210c3968537132a00dc04687b1138e04740fb81cd01e2020a056c0570cb2196c482865f11fe1384183830505f600240f380a310861cb429b8a31132a055c01b888d015a1ec2083c057046e196437782fb060a079c00480070cba240c32f88ff0d2a2094287893b041609c4017865b120a193c2708307115e036c08787b1009e0ab408385a506020bcc5238247117b095c08548af8cba1964481865f11fe1a54412850f141a22bc523873b1cbe2a5c14888c6915f197432c89030cbe23fc34a88250a1e2834267830705e6003c4f4813d137e047c3ef4813802e259234ac0570d1b0c1418081c88d171bbc003423780ae196432e89030cb6241432f88ff060a0c044218537151e143c0e4882480af196432e89030cb6241432f88ff00ae002c11b88250a1e1a2c42181730a6e13dc547468b83c2015a136c4ed0b3908de02b800b0cb21974481865b120a08dc2be857b111a23e40af80b100a908de02b800b005e055432e86591206196c48282370e5a1a2c3d8805509060ab40af888d04da051c70d468b80ae002c32c865b120a197c47f8041108614dc54c866d89f2204a11bc6590cb6241432f88ff046e057c421853704822a6211bc65f0cb223fc1d1820d0296015c01781550cba240c32d89050c9e2234153826d115e1d8411b868b0d1a1984331866d0d2a19fc04982e9117a398c3d848bd80b2197432d8659060e043c0538e4b08421f7c0928a14915f197432c8903085a09b432d8905054e197c47f83a3041a052c02b802f02aa193c267830705e608dc34586610cda19d434a809301a20ba402c812b02821f7a02bc0570cba1964481865f11fe143446f850b1cb9228e27084dd060a0c0471546d18026071a18ac4f9048237aa0b2c4e1060e0c1405140578cba1964481865b120a197c47f8315111a0594368815f00ae210c3d88537153202c42bd88f88da31b4432c865d1206196c482865f0a660cfc451857b0625229e14e873a91471b4432f84f70cba14ac45181658cb20c54120888c80af196418a888d0cb6241432f88ff09c20c1c182815f02ca210c05180570e59220e27b865f0cba14040da852a8f33220c52543158cba196c11686d109ee197c3cc859d09da14a419f822d0cb6197418a84208f331b4432e86591206196c482857d0f32228e18082f30a0213f45278aa31107096441fc24b02151e6632e86d109ee197c3acc5290e4f0cfc18b46d18cb2196c4828a8f0cba240c3688a910afa18842bd8a970e4e15d42b88a851526089c2d683bc8e4f196c32c86170dd30a2411446d18cb6197412084210d7b0f4418d45a5801e02822cfc42d1cdd015e08081d50a6e00dc02b89948a6714cc2738530884b25541a2896488431694274859e840f0c14097c301038d042e32f865d0cb6196432788c1117a22fc21088a3074210a4286810b0eb2052413986e9107e081c29b85610d7e198c33b80d5025e00bc32c810b0eb2108445184e1060e0c1400c80a30e4d04be32c865f117a108445183a10cba22fc286865b11821ba441f85370c9e081c2b086c10cca1ad434c86bf0cc619dc35e86610cfa1b4454c857d1106042c3ac82730292109421480b101a204bc3cc46e98cb2042c3ac84250cbe22f432e88bf0842228c286865b11821ba42708307060a0c0417d8e3b0afa220c45788a70a6a2a3c73981e7016602c47348007009e0074050880b001e394a739c65f0cba05ac0af85329cd3196432f88bd0cb6230429a896a915f196432e88bf02161d6413981490842228c214865f117a0e844578e47005e012c02287990e4e0834739866d0cde19c433086630cca19f433b86990d6a04bc0694e4789c2135c1bb4e3b8cb2042c3ac86d10cbe22f432d88c109c2135c54c8535114e22bc73a8376915f196408587590842228c00c8e690e4d042e21286590cbe22f432e88bf0842228c28684290cb62304327830505f638ec45780ab014e220c3cc82a704da178408586c703ce19840aa8e46915f109432c865d117e196c45788c09c771b4421286590cbe22f432e88bf0cb6230441f8537153222be2be88ae8da3109432c865f117a197445f8421114614341d0865b1182193c2bc8e3b09ea14a4276859d1cf220fc10385370556158435e86610da218c424180b10f3139e671d84f50cba196c32f84210a5213b42ce85010a660c047294e75805e196432f88bd0cba22fc21088a30a1a10a41d0864f04e61784364866302160524337879900821c9c1068096821700bc32c865f117a197445f842111461434214865b1182193c737810b0a6a1c9c02288a69c7715e421286590cbe22f432e88bf0842228c28684290cb6230427084d7151e14dc29a883f114e0ddc017804500961c9c3cc810b04e609b43ac88af8156220a212c65b0cb2230432e88bf115e15ec32f88bd0842228c28684e109ba135c1808311114e0ddc0178e3b1cee2a6429b883f008a012c39387991cea109271dc4d709c2196432d88c10cbe22f421088a30622) (ReplayFast.packedGroup 6 0x106c1dc85a7094615e41f585dd0d4e2482251c4cf0cb2197c2cf876705e60c1c0a087f1103e13842518e4d1bf9207e32f865909c20c1c1828331065a245405088f30e72006403189468037196432f84cf05e60c1c0a087f10b3e1d9c37a801b094e030449483610cb2197c37a833109460d8a253c6590cba197c49a859f0ece09cc2168149005e196c49b89f101a215ec2be86751242225433080b10cfa0e543dd44a38cb2197c26782f3060e05043f8865b126e197449a84dd082a0f0c23189210af628544e5811f13e1049e32c865f099e0bcc18381410fe2196c49b865d126a138426e849f094e128c498891512520cc420a838f0786118c1af8921003615ec50a81271395204e37a80068157196c32c865f126e197449a857b0afa248405588948d1f1b6c34747df89c2135c33e8395005e0dda3d8c3fd12511ebe35c867a873b003c0034395855a0432133c65f0cb20e741ca8914814f197c32c80a70a1a099a053c65f0cb2029c47947998a1e204a3c4c4c70126199435a47698586131c09886830d5d19c633b86cb0d65199633286708d071b6c3414765852208aa393c61715411a664f6830105e6096c54e868b849a042a052c4f90b39007601b80a50e4e109426e84e106aa1a64393865d0cb60c14180801d0392090427c84210b3a0fac2b5875e884b10941a5868a8ebf133c26e84130cb21a644768a65150e0fec54e472789ba13841aa865f0cba196c27a85330a5216942768e648d33197c32d865911ee14d447940a58cbe197418580a509ea13fc2958529067e1c9a02bc65f0cb6196402b8699126d1c9e0cd801b006e1c9c11682410ebe39fc3b0c30505f6079c02b86288ebf056c51847558012079a393c65d0cb6108437fc3d106311b0600580068d4b2a7418082f30f311a560518738814b006c01b830506020bec1798e1d0149007627084dd06ba197c32e8659003a2a3c49a88f304cf144c41c418989f205d2083cdd50391029627084dd06ba0c2c32e865b099e0c1418080a50392071c12084f90a0e10842ce833b07d615ac20b40a589c213741ae865d0cb61964105801d0a6a24e447b876b107a1434083401d89c213741ae865d0cb22a3c4b5834b014e23d200dc0370cb2138426e83050602099c35286c106ba029400d8013038e082c29a8a8f12d6292c0d4834b103d006e13380a50d821a9401b83050602006c00e82410391006e00286c104ce029400d86a5006e197432d84e109ba133c183830506020bcc21083eb003a07240e3818b031213e400784f31c9a042c20a81410ad60d843938a80803b138426e835d0cb2082c00e85350d2a2a3c053c50f103d006e27084dd06ba006c37f40a58cba196c05380a508411bfe27084dd06ba197c32e86590ece1da434a875e8037197432c84e109ba0c1c18283010022004c05081c71c061bfc10587550ed21d7c287801b12c91b0613386a5006e197432c84e109ba133c183830105e613d413686c106aa0cb42b580110026097c0a08e03021603c439387690b5a1d92393c65f0cb21d843f58929017e1c9a3b0c65f0cba19642d680c3126a1c9e29a89ec8d4b196c32c84e109ba133c183830506020bcc3938011002602840a08e030e7a1fd43b5872d04da1a94196891b125e018c06089a28e5b196c32c865d1272197c49b84e109ba0d7447b850d00322592393c65b0cb2197449c865f126e138426e835504da1a5447b46ef8cba196c32c89390b5a24ba360c65d0cb61674058859a8d3314e4428426784ce000418086990482382234cc001006e1a6402786288d33196c32c865f126e13841838305014201c4039887f0a92246a314c65b0cb2197c49b84e1060e0c1417d80a303ce1cf4428803b0a722652133c001060a0c0417d82f304ce387405b42678002099c6eb40578cbe196402b459f860a0c0417d82f31c39099e1f580010af200dc32e865909ba133c182830105e609042cc80ab0b1618a4009800f082a38cc12d810b04ce16940e4426789ba13841aa865f0cba19643278533041614d400e82670d2a207c3d7859f0ebd1a5628684250d170d1c531401d8cbe197426e84e106aa14cc32c88f50ed220ec00e84248c53197c32e84e109ba0c1418081bf0c5237641ae462986020c140df865f0cba1964299820b0a6a18a447a876910761444083462986020c140df820b0cbe197429986590c9e18a440f87af0ebe09c42cfc50f0b3d18a61808305037e196432784290a1a28bc523896503421e243aa82731cdd082e32f865d0a66196449a8767107223cc2898107803a2592078cdd114a5015e29a853b109900de32f865d0cb21bbc02b8107006e055c07884f5000e376427084dd060a0c04105804f04da389c0df426d89ea197c32e865b1cee14a4058826c8b4b197c32e84e109ba0c1418081bf06aa14042944237853e074a105c4e1060e0c1418085a5037d03c632e86591206196c482805706020bec121888d0afa082c0cd8a330cbe23fc078853702b1082e32e865f020e04b6393853281e303c401b86590d1503c6078800f025903c64b5805714621964182830101e104b6083850b0cbe196447f84e1060a0c1c050872d041a193c1d185610d82199435a86990d7e198c36489c7127a1974481865b120a133c18082fb05e627b470e81410ec21f7c2168273025a04ac2f084c70c52))) (q (q (ReplayFast.packedGroup 6 0x5043fa43e18cb6196432e893900360c1c26e83050602004c0e080d9107a1e643b5438f9cfe041a19ec65b0cb2197449c84dd099e0c04179841704b624bc08585ad018a27d2048c091006d042632d86590dde042449742e787822a2a138c56b09e5082e18584e109ba0cf419b815789fe0d72093c65f0cba13fc295410d8dde24bc3b58109818627d2083ce47003904062ab8a4a808301043dc87a901da1e02020c0410fb2038446c40dd8aae2832059c65b0cb215b430b405786160e1c1b240438a1e09c46fd85608083039c06f87ee8073291c1258a928037006c26b803909c20dda01cc6590cbe138418283070036028c39c803909ba0c0400e896f008220e400b8e030ecd00e632c865f00721eec32d89370cba24d42bd857d071d010632c865f09c20c14183801b01461ce4020865b126e197449a8043112a15f400d801d133200dc1b58a98808300dc00d865f0cb2213402b884e8073006c32d86590cbe24dc32e893509c20c1c182830105f60bcc0518e1d0e721d9c02080370072250400b8839003a26642be88950086024602b899480870c1417d8e228083138400d804109ae0dd2020c65f0cb202440218921060a0bcc17d830108fa387406e893108c61bd432e804109d213b4059820b024e14a408340b38cbe196404880db00862484020865d126a0c1417982fb060238743b38273085a0374498846308ce196c49b82ad0906051c32781090cfa19843638e5d0a1617842ef85790b4e15da021c6590cba197c49a830505e60bec1808e1d0ece09cc21684e1060e006c05187390cb624dc0a3864f09ba15ec08686610cea1b1c06a85e10032142c1ae88f28083196432f830505e60bec180847d1c3a1d9c27083070036028c39c809101ba24c423186f509ba133c0598007024e010400b88391146010c28e8415020224a406087f08083196432f84e1060a0c1c00d80a30e7213744a080410072393c0ab41278cb2197c18282f305f60c0470e876709c20c1c00d80a30e72137426788f3041600640218961082a1ec44aa40b387a2196432f830505e60bec1808e1d0ece1384183801b01461ce404880dd1262118c05988f300320efc4b040b38cba196c27084dd09ae0d741f880b309ea167206ec44101b9040626782f3060e050432f865d0cb213742cf8011001e1d9c20a85cb024d037604881010036197c32c86f5099e0c1c18282fb05e637f407c8141010201f473081ce81570c0417982570a0a096a048c01b0cbe1964267830705e604f43f880dd1262038424f897d01561d9c32c865d0cbe24d4139842d0cb624dc1568483028e006c32784e1060e0c14084867d0cc219d435880d5098e024434a40ab8cb2197c17984cf060e04f43f880e10036138426b80aa81bb196432f801b09c2135c06e83e10ece02ae05582e714290f8623e86590cbe0bcc2678307027a1fc4060865d126a10b406e84410cb624dc1568483028e128c490857b021219fc33183c10d520f82251c6590cbe0bcc267847d060e04f43f8865b126e197449a864f09ba135c2168273018224a41e1841708da169c2fe84a30af20fc2251c2ad090618b473685dc81bb196432f82f3099e0c1c09e80dd0fe1043632c865f09c20c14183801b0146043439c447d8cb2197c2708305060e006c051873908fa1984086c67d0cb624dc156848309ae043401c837702ad04360a3810c88fb196432f81470cba24d433a859f0ece10b413980d085cf0ddc00e42ab801207840b942a78cba196471c42678d9619da095c69705d1006e004801b0cb2197c40940b1860a0bcc71e40438002197c32c865d099e0c1c182830105e600440098141038e06fc3f884ff09ee207c29489291c6e030448a806313450106000865f0cb2133c18382f31c6e004448a89470282018c3f8401b8cb2197432f89350b3e1d9c139842d005e196c49b830105f6006c17382ad054e0aac3dd8895109a043c7168041006e1ce41cf83950032005c47988391146394c0af85210026169200dc6590cba197c49a859f0ece09cc216802f0cb624dc327830700361304241847d09021eec4908037021e02c40258043112a213439c857d040a099c72587f10256178428583950032005c47988a310710e560a48dda84db19dc365866e8257052436486cd0cc6199c33786970cf6024c174812b01a1099e32d86590cbe24dc32e8935016222542be876709ba00440078e4f04ce23cc136801912dd006e32c865d0cbe24d42cf876704e610b4327801b0022003c133850b072a177c2f085a70af2049c25343958cb2197432f89350b3e1d9c139842d029200bc32d8937099e0c1c18082f30d8e1b3433086670cfa19ec1ca80d10f76043c09e87f1017e22f21c7c92101622252133c4e109ba0c1418081c706b6082a093c65f0cb21374267830105e6106c12f89290186042a00dc6590cba197c49a859f0ece10b40a4802f0c9e138426b84cf060e0bcc0a087f1024e006c4f180c11252207c1c7891506e600dc1338a79136e1a0402b80630f76010439c401b8cb2197c26782f3060e05043f8865d126a167c3b38273085a052432d89370c9e006c25189290182268c06886750cee198433187df0d2e1eec087804b0086275c4268739024a081417444a38cb2197c26782f3060e05043f8865d126a167c3b38273085a193c26e881f082a) (ReplayFast.packedGroup 6 0x379c2d48a808087042c32f865d0cb6193c45a88a910aa22cc45887cf0f2a22944028397059a08040a282ad0a6a010a37bc67f0e5a29b233fc67f0ded1e6627084cf13560e4c3cc47b18d42173a3ccc0ab0f311ea648c88690a8e2442336c65f0cb219b443247998cbe268c124876b830222ac08547678d8e27523b0c0ab082a173a39ec8a90b56242a39cc65f0cba24942d588b08e5b37d452f467f87f6100c4f246778cbe19da078c67f13b60934078471d814e197c32e86610c02203446d85131189198632f865d0cb6198237bcdf715151a9e26784dd0836197c5378a97154e27e420186a70cef20c46f888e8814f197432c801b014e19dc28888f48deb143c28888628ddf21dc3fd851310c11b2627784ed08c60f3a363c2f3060209644d589d10d8718ec41f46718ce22a4a35fc65d0cb2006c496850f10691aa643d8dc88d4f155c55046a1848a08aa34ac13d01151a2e1fd83c08cfb197c32e867d1be6227c28788a08d03092c0c0467f849603c233ec65f0cba201c404850d100119ee5408a5b0cb2137426789e30836100c43a4679905220ac28688168cef197432c80a7107519d631d85528ce729bc26e84cf083627e4201824d1151158632e86590ac119c64f4866f8c761a2a336c90f0a8e24222b0c5610cda16ac2d488548cdb196432e8561021616b443a403986020bcc12c80390215199e28688328cc716bc3064661926620dc28988f08c5f138426e83528c071814301801c8c53151438e80630f89176e27084cf0a0e0e322cfc54b0a92006a2ccc65f0cb21f9c3f185470f85162e42f88e70a8e23820a3c14704de03522c4c5890b2a13ca2b0c8571b8221ca1acc3b7044202821abc35709b60d62260c3ad090e1392214c15102810f86156862e86eb13242668374874310c425983a709c90cf60068e44821b15bc18783eb07990246139842d098e19c4068401d8cb2196c2708305060e0434051873d0296197449c84dd060203643b58273085a02443658677003a23dc00c80d4803b196432d83070602137406c876b01221b2c33b84e1060a0434051873d0cba24e421682730296007441e801701a9007632c865b09c20c14183810d01461cf418084dd01b21dac396835509fe0074008865d1272193c21682730a16024436586c90bbe169c37b8dd500220c1418082f3037e07dc12d81988123196432d84e1060a0c1c08680a30e7a1cb4285801b074608340a5801d00b2193c26e84d70cde1afc04a8e710032005c47b883d06ee0d54482809100221d840b084c0821b196c32c86f70012001c00e865b0cb2197c32e830709c21374267830506020044007835501b223dc3b584250a6606fc27b852909fa106c08641278ae2185a048c6590cb62414428803b012104260fb81d2803b196c32c830709c20c1400e80a10e7902a62818598803b00742c583d10212196c32c80a9128e1dac00c8318803b007408489cb0ac2196c32c865d12720c0417d89230afe090c44c4109860e137418080d90ac2007426e84d706020bec08483f104860e82084c65b0cb21dac32c865b09c20c1418383e1067a049c050873d099e0c0417981410fea0184031887f12360c94497847d018204244a588c1002e097c0c1883c8743196432d889909c20c1418380a10e7a007432e8939124615fc4b7808d13320d3600480ba824f196c32c830709ba0c0431485610cb6196432e893900360c1c2708305060202840e48126867b198400d865b0cb2197449c88f70a1a259432e83e109fe0cf432d86590dee0cec00d88f7074224e4214831d0a1a0d3435086c30cf2007418384dd099e0c0417981410fea05142cf840f12de03644b9876b0bb60352330c65b0cb223dc18384e109ba0c1418080a10e7a0064314c0d90ed511f62b9847c8b3f00744b7865b0cb2137426b896107e20f6c49145618cb6196400685608b3315cc6dd43e18b32196432d84e109ba0d542cf88f7084a220c1f0459f89c2196c32c84d706ee18a44824599867a196c32c86f71cfd0f8627084cf060a0bcc1f044c18cb61964260458b8cb619642b0c33d09831bdc00343e1872607f4260433d8cb619641f088f7060e138426e84cf060a0c0417980a10e7a0cf400980d902821dac3fa8019128e01840fe887e867b0cf4270830507c2197c32e84cf05e614cc1c98e3d0983196c32c891b0036152443f433d8cb2196c19e83e18982196c32c83e11235147635c867287c3000432d86590036197426e84cf060a0bcc2a4887f03fa167c0c680130ed6230470083e08983138426783290725024e10683a3012511f632e865909fa172a086c65b0cb20c04179810c87c3106c084438f93d20ff454241278e7a1e6441e410d84b611f200ec65b0cb21bdc1c7801d0cb6196418384e1060a0c04000866d021a004c00881bf01421cf41f084f5024d043632d865909c2137408684f506a60cf621288f6821b196419e865d09ba133c6e1810d082a173c05585ca867b15bc2b5810d899e137419e84130cb6196418082f302190cf632d8659060e133c179833c821b096c460859f021911f608488c0867b004419e847c803b007408344a78ad613d4251c4fd09e5007600e801b0cb2196c022873d074608340258009005e197449c86f70b3e1dac05a80b704e610b42cc858b072a005c00c872d107a23dc28e84f288fb)) (q (ReplayFast.packedGroup 6 0x2ae080804300b213bc32f865d0cb20c1c0e7832b015613fc2818a53152607b42c583270e5e2a041b087f9013e392c314871e81570cac021805909c2133c055856114a613f41c9875f0e5e291a2b0c0ab0656074c080804300b213bc27084cf1cbe0e4c3fc86670e5e29dc235c4fd150102ae19580430fee28ec52984fd0ebe02ac19f831e8657040423587c709fe1ffc2b087fb0656395c2c58a468fff169c18082f304bd1fee27f85610656162c3fd8a968ff3118c1b247f190a6197432c886d0b5621a23e3c46b0b4e0c04179825f0b4e1374267841b0ac111ae021865f0cba11ac27f8533067e1fdc51d875f063d1bd617d82f3053e1f1c51f46a989c2135c2ccc1e106ed11ae2d381d30086016418387f10fee167c23586f5053a392c4ff8599023e276a235c3270d5211aa3fbc1ed00851fc62d385088f8f040427687678cb6196439ec4610c291cbe32f865d0ff221a428788668e3f006c43e850f0ffd040602180590202141c179830503fa074c28187668e3b03c40c046f58cba19642cf81ed148e294c52b863b00362464287882e8ddf09140c046a986020bcc5238a53014e16bc12c867c8ce3119c39d446b8086016428382f3060a07f428184ff06020c9c197820b148e2a4c0f682590ac1040626e84cf02021414209804300b213b432d8659060e135c33886170c2a0a742358e4b0dee1aa235fc71f00c61f1a354c4ef099e1384021805907260d8428285010d52063c0c381cb0dde1bd435f837d0a8a1ce453646f586fa298a354c04300b2073c37a809f0d521f84030872e8ce3040428286f70ce11a9e38e80a70a8a1fc2338c1010d4e074c0c3818f09ba133c28284130a0219c2361c73d121d1a9e08085050dee137426781010a0a104c28086c3031e061c338c62f0d4e082c33846ef8cba1964487890b11521ff42d58a9c8d870bec179829f09ba133c0808505082613840218059072613bc0e7866d0cce0d841b2809f01ea1bd4354c06500da1c4a080c1010d51162e32e86ee81570164179830503fa133c27083930cbe1974523875f0b16029c33c8547015519e632f865d0cf11aa6021805905e60c140fe84cf09c20e4c180825909ba104c32e865b0cb2074c14487f70d86203c1ad842506fa07b42b0886d10d221ac3548a8a8fef010c02c82f3060a07f40e9829d0fee397c3af480f80b20bcc18281fd099e13841c984dd08261b0c1be866c9003119c30a47f18e3a197432d87f10c02203c28788cc884b29bc2128aa686b70d6c52947fd8cbe196c484890d0a6e21123fbc29d1cbe1a5651d869514a51d7e1be8a3a8deb197c32c886510e2151443a46ef8dde1bd43fe850d0fed0d6e51d83fb1485082e32e835b04151a566ee8a428cef143c547466786fa296a2edc62114d110961fd8a8c86b7197433b8df10ccd010e276865b0cb2200430a835b008611844db404390021964276865b06b6010c28289d10a0e26bc30a84410d1626ea1adc043001e07dc400865909da196c30b829d0c2a0c1c26782f306b611842ed869486b7010c282830105e6096c02185070a0a1964276865b1002185422081f7039e003c28084e70cbe197427084dd032210945498a6d1516204c0af8a9d06b625cc2ce855706922a8c4788ded110d109602181f7001e064428385050cb213b432d88010c2e0a7430a81cf099e135c23584dd0826140432f865d060e13841828561102607841ad80a3010e0d7c21288170ebe151c39c85a911dd205e32f80370a8e2372409c0430a021a32400c2f300861414180825b008620040fb81cf09de003c0038501060a0c040c8880982c20722400c0430a0a14044ea89bf13a218ec404801a841719dc475850f1031010e276865b0cb2010c281820b0c2e1d9e14488008417010c28184ff0ece0044103881304160e5e179830104b20e5a105c3270415204e28182f30602096427f832b072f03c41cb867d0ce120364df88098aae271a3fdc63b0216029c1258a46808713b432d86590086185c30a829d0e761fec51f8461020120161f983c08ff71964276865b0c2e0a7439d8a3b0c2a110452987fb147d2006078822a8ff711843458a428feb11041e047f1905a144447247ef868a0c823f1c6210c151f7e2ab8a648fb3151c0c047c5810e00f601e81e68b17197c32c858a8f87196c32c890d121e17fc48347b98a6a00da3ccc33f033614ca055c5131221010e02180ab02011e560cd817c8ec30de46fe41018cba196426e84cf0ec102ae27e84ed09ce197432d82070c5e02ac1cb87950f32291c3dc8289020219845258621149e16743ddc22d04511bbe32f865d0ddd1ee6103862f148e040438e47998c5e081c273824913d227b42ab86610c42399c4f847958cfa291c396cde50cff0a24115439794ae2a5c33e824913f1010e3cc865f09ba133c18082f304b21b0c021841301e219fc08588b10e5a18ec2a383968e5b0bcc1808259154e294c54581810216197c32e865b03d2151c0e988bb11720a24354c5ff0d511b2631d8a828087010c166c1e905e60c0412c82cd01e21b2408542cd81e20b32361c2f3060209645378a6d0d8628ea364c63b072f060452b42cd8302294a021c2f30602096427784ed09c21374267830505f6073c0e9829f083603c436483cf071a03d4079808902ca078402281bf00861384267838d0216) (ReplayFast.packedGroup 6 0x18c39a442594b60b9e17384250156220c021865f0cba196426e84cf082a172c27485a50a5519be0f381ce8ac302ac44180430cba196426e84cf03ee003c0ca84150b9613a42d24425830e0b9e27084cf06020bcc1738393040e109412d8561154e27541be86728ba700241bb4561899e13841c984dd08260c04179825b0dee1f943fd837d13a219bc4d14425899e13841c984dd08260c0417987ff084a1ccc553442589ae133c23484dd082619ea173c7c3040f137426784130cbe0c041798259040e295c55384250496042c3ec88b0840f0bcc180825909ba133c209865b01e21bdc08588b50c7617fc17340ab8156174c10386590cb615d430a846114b5081e0558a6f0ba60c3c021865d0cb213842678207072615842b985cd048a296c3fc876514051a9e144850d83aa0742103c5d3040e02ac51d85610ae614322e9c0430cba196426e84cf0ba60e3c05586a7099e13841c98a5f14b60c34301c36508821bdc1e045d381561a9c26784e10726297c1038a3b0086197432c856114b60c341b2844107820fcc2e585cf0c0615ac122828914d2089c0e98235031a174a2b0c0ab0ac11a9e10380ab147618be021835b8e3e091433f8108815702ac1ad865d0cb2010c2b985cb07e6196c18384e1099e0bcc31781270c2a373c14e8461027a0e34336869583ee003c045462f80860d6c05585730cba19642e583f31b9e143431787c7137d18be26784e101560d6c2b980431b9e14341c9830f0cba19642e583f30b9a0bec179866d0ff20a7c31781d303061a9c3f3832a8cdb1ffc191450d80860c3c3ef40ab86b6010c32e865909ba133c055838f8ae236e2055c4dd099e105428684cf09c202ac1c9835b0cba19642e78695152e0e3c4df837d0cda1fea34ac50d01561a5454689f913aa1cf61fe87c68d2b0d6c32e8659099e13841c985cf048a1374115828903a6060c1a986a68c07197432c87b089e3010c32e86590b9a091430140ab86b6010c32e865909ba133c18283010a1a07dc0078195039e10542e584f1015514360c3835b8cb619643ed835b0a1a15d439e450d86b61f6c286820705f60bcc52b87f7143a0a7c0e981f7005627521adc7db061a1a541b2844106b61ff63fe837d13761a2c4e847fd8dee0c8a3f3c37d13a90d6e3e187db061a1a541b28441040e0d6c1e08a428d2b133c270839306f21f0c10386948fbf1f7c27947db840e1d7e27084dd099e0e3451f87c30ffe2a0420d830105e61cce12d806c8cef1384267838d09ba104c3e187ff0e6519b632f865d121619b448481830396209c3fe86768e670c04179825b0d872a04036c06d0cba1964361450d89c2133c17d82f30bfa1ccc406875f0fee0a7c0e981f70726133c26e841b0c5e19643ed850d06fa2744404863b068a23b23edca9313d218ec20187e68a1b133c1798307027e143431d89d1143227d408f83450fb5143632e86590036246428688e68fbf010c0fb800f0fbe0652406c4cf09ba106c10384e1099e0e3451f87c30ffe203418082f304b601b4540480d8cb2243c31d8a809013274420189a28fff199c4db47fb8cb6196448688c90c02243a3fbc30f09c2133c3fc87c307251f7e182830103ee073c0b181c88e671bdc3af873309ba133c20984e10fca074c0fb83930fbe1f9e32c801b121e0df440647e5861a133c27082890f860e4c1b284410c1a1f7e31d89d10f8f0df419147c380860c04179825b0e3d1d7e1038a530c7600e2399c4dd099e104c2fe820709ae11a451f867b8dee1384267838d0f86199c2cf89b7150207dc31d867a8e63079c397c049000d1c7e0fb800f03311c7618684f28e13062c39d46f5853a074a33ec73b1505180e1158603078119e631d860c840f05e402182071b9e061a2e9cdd51441049e32d8659024d162e18784f28a6318845484039803600e42ab86a4840f14c40bc8e57040e18bc1cb456194da298c53787df0c76006a298c17905e60c0412c84dd099e104c32f80f10dee1c7408585471161144632d865908ce15c430a41878086197432c84dd099e0c041798257030d029e26e84cf09d2029a235c29d0c31082e2c0892a8317196c32c829d0ce218620c3c4150ba504be021865f0cba138426e8305060206fc080c3550a61019620183228087010c180850700ca0c141054043808601940c3818b0a0213bc1828301039e02ae404800680870404021805909de1384267830505e60e4c0fe81d30156199c3af87f91cbd02ae021805905e6133c2708393020213bc183812f0a221fe4235814100860bcc18084fd04b2016418281fd0cbe197432c830709c21fc4050818f015616ac455451185e6010c02c830503fa074c72f86f4841713fc0e3412f860a04bc032418f8fce018439940ab8fca018439840a788360f3a036c65d0cb201b46df810a80db16a42d788ac80cb0404021805909de138426780ab0a02141c1c9806500da1fe453b406d808600ac50640658156141c26784e1008601641c9850500ca29b41be85610655019605585610a0e133c28284dd014e01940c7867d0b5e106c1054065860e010c02c84ef020202ac28384cf09c20e4c19586670ff2392c1b0865f039e162c04f806500da1c5438685110e11158628385010c5d02ae0218059060a0bcc0fe80aa8657197c33c832b0a26143c470432b8cbe1974488851111c5)))) (q (q (q (ReplayFast.packedGroup 6 0x21c611a822490d3176445c486786be11a2432c9f10492293a431c249045505961c38165010d2186545863b1519217e54b863b1525215e2cf865f0cba196443b854510f921561a2831681672a440598a9690a706e40cb4851842a159a427c0130331213621b842f066921262ab8540908b16ac28b48438aea11941e6483f8bb2145a41ec00d02e520ee10980a290730ffc1e0483793d2279c18448358c5a39ac7204833848a065a418c24b02fd20be127817e905b0fcc348c3d1079519363268690905711943d84829861e001a413c13d0115209615b820f06111f7e30e861709121f7a40fc98f131a0c2240cca09140e0c2240bc24b044d160e2ec8582902b086c2b34813845a05d23ffc5010ffd203e3138479020120361a38af28d770ffc35d480987520ce23ffc1b503291ff61e887fb88820efa3fbc3bd0fd70cfc1f9833a8fcf004c0088bf48fcb187430a82b50ac11f7e15d856084c309ec1b2425d84c20bb412e47db83d21e523ecc24d04551f260d4817e8f8b0fa41e644578896115c27247c38c36158417584248f6315d41e74099813201323afc23b0b411ce60dc81948d0f004c3434735875e159a399c3a90acd1bde11684208db7155c28c46d386ca14ca365c56d09ea13ca361c24d0cd51aee12780ca8d7306840ac464b8c960ba235ac64b0d211ace0d0817c8d6318e430b46af845a05da356c34906411aae122819b032d1a8e1a58aec8d3f0f441de469d84ee096a34dc3b101411a5e21f80ba8d2708f40bb4687861639fa342c22d02dd19f611685a08cf70d1c190467783560562100c201025519ce0cd81948cdb0afc2b0466b846a089a334c10f00a9199e2b688148c5316dc1e08639088218722a5c54b0c5102460a48090828f109c0a340d9850603621f0c65307c1198e32e89808bc319542f045df8caa177a320c6510c81177632a85dc8c57194c31540978296025a06ac14901a903460a480d081a70524069462d8ca618b2318c6530c61193635c86ac8c971ae434246498da61aaa323c6d30d4500b636d802c898f1aec26346458d6a131a31bc6b3098d18d635884c68c671abc26342e98d360ba2016c66b005904c60a28130812b052c04a4133828a04ca214c4b70851024e0a580928c0710dc72745fb84fa394a2fcc00b1bf117de32d8e0e8bb709f470a45a5801a382a051c153014502760a9809c8143054c050411d829e04721b0c30d06c105060a68140827b053409e45678cbe159a2b2c65f0ac9158e32f856287970c3c1e543c9861e0f221e3c30f078d0cee185833a866f0c2c19b433986160ce21e6c30f07990f3e18783ce86c70c341b145618cb618da23ec65d0bf5109632c864c871f19742fc43658cba17da09dc14d027504fe0a6813e86b3196432543078cb21922173c6590c8d0b3632c8644854f196c31a42598cb618ca103c15306b106b602182a683170af47164187835a0ba434b81278d961a1a080c2e9098e19a434e40b1821e03f2055c69305d1029e174869f0d39027e0088e5080db08ac33183c080c7010c32d8659060e1384267830105f60bcc0558063061e027c2b9806d024e185425384f31b9e0a7423084f7027a0e341218695014e277c5348a03144226bc08f82350cce1f22053c06300da196404f85730cb6185423080ab00861384267838d1b9e0bcc23e8307024e0a7409e869507e619b2036c063013e15cc18780ab0086197c32d84e1099e0c0417d806d14de129c2798a6909ee029c5108a65003a02c451d8243020208d41c982068163007402185730cba19642e68245030207a42a381cf03aa14fa036c65d013e010c32c80630ae61734055830f09c2135c26782fb05e602c427984f700da04041c987f906c20a7c1bb81d303a206343974101861e0c1417d81f7001e073c73f81e68163027c03680ab11061384267838d00c611f41f9830f0cda003c058406d80c6027c021857301560c3c03640b1860a0bec0fb80070f8a073a04fc063013e395c32c865b0aea1854230875e813f02ac04f818b00c60c3c26784e1030e0e4c1b0830511060bec17987f9053e07440f3804903a604040588006820302ac021865f0cba138426e810083170c04179825b099e13840c3839309ba106c3ff86c2830f1f0c04f40a789ea176c532409f85e6027c03182fb014e118c14f82cd03a5029e04f8063061e0d8c05580430cbe197426e80a71c9e14a2097c1e903a503c62b784f2813f0bcc1808259150203c4364810a80db13cc27b812e80c7010c32e865909ba133c031838f09c2133c0c38a5f013e0c3403683930c05061e27084cf013e0c34036839306ca11043fe406d8c5e01b204fc67700db1374267841300c6138418082f304b2027c5368a3b04961cec085818b071a01b46f385450b521ce204fc09f00c60bcc180825909ba133c209865f0dee03c408588b1030e19c45298a430a8a37720c3c65b0cb219fc30c409f80c617f405580430cbe197432d8659147e19f414e861709d214ac0cd80f102fd018e055865f0cb61384267830105f60b9c5378063013e220c5108187084a0e4c18684a714d2090c53282350c420074103c8930a8a223a0c3c09f0ac2018a04fc18700c70b9c5378659060e138426e84cf05e629b4209863b003a006c1038425061a1f0c1c989af06c2299429b86f70282212448787eb013e) (ReplayFast.packedGroup 6 0x42c0c7851103aa13c443086210a762114400486189e214440ea818f0bfa042c06e84e90086197432c801d10c21734122886b151221e42ab8539150a13dc0e8828910e121e60c7851103aa21e4085486b8cba010c32c84e9031e17f406e84f1003a21842e685cb0a220754085857909ea13e440085570a7a0d9c0e783611b6a36cc33044f18a2207540c7810b09e2155c43588798a7a21ce1b3886f83a20d8c14484410c1521ae08584f10a220754021853b108b018c18b81cf067e07a443d83390fe30de471f46bf8aae006c2ff87f089e3063c28881d5021613ac35f84f509ee13c43108a3303ae266403181cf10f639fa278c18f003a18ec26b86bf09ea137406e83f10a22042c32f865b09e22a8c1ed891f0a720c6a278c4f1031d20fe00e865f0cb621cc435479983d2073a35fc511031e042c35f801d0c762a4c278c4e90086196432e84f08d7f13a4021865d0cb214dc00d863b0bfe1e645494511831e037408586bf0036155c00e8621100213a402186590cba1444278c5cb07e613c2400ca8509ea2a2235fc0dd0216063c35f8801150a155c29f8621151213e4516867712c1200606e810b031e1afc2fe84dd09ae133c182830105f60bcc27a84f707e22a2451686210a860d9c1b58363103e0574236822d0feb002408780bc8d7f144435f818f02161fc42ff85428fe313a402186590cba1e6640285ca8d7f13a402186590cba14442e583f306ce1fd41b14511831e042c06e851106ce0d8c2fe85110a6a218431d80430cbe196c26e84d708821e64551862107e20f6c48f854700c61afc43d886e8f7f155c29f479989ea13e45498a350cee25ca29ac01b0a6a0072288c65f0cba144431d801d0c421efc27a84f7146605643cc83168f7f006c2ab865d0cb614c427c8a2f02ba0c6c398c22d07a21082393c6210a8514c600d801d0aae14c2288c8491526150c27a86211545063e32c865b09d2063c30a810b01ba0d8c39385110d521efc5534727831e0d8c6fe80630cb2196c274861509d6010c32e830505f628dc39385cb06621cc43dfc65909d2197402185cd0f53091433f81d08e4f063c1b183671bfa0de406e86590cb613a430a8a8d02161c9c0ea81cf03d238fc54b831b09ea0f6c552472790922a5c27a887f15491a660ea8671845a0572288ca8d0cbe197426e84d709f213dc1f88aa5152e0f6c2ab85d91239063e0c7844102160374274865b0cb2135c267851108da185c338828900c61a6439384f7008608ac12287a907820efc1f983db0e76004c0cb852106751ea65448dc514591c9e021822b045209143938a8b14862a145448013032e155c0cd883e8e4f197c32e865b07820efc3938557003616bc5518ded0afe24ca393ca91152637b42d7801c8d3313d4021865d0cb608ac1148245045a10841e883bf1516290c5428013032e155c0cd8845003514460c7844101ba14445468aa707820ffc4fc418f8882037427480430cba19642e583f3031e0f04546418f8cba010c32c84e90b9a172c1f9844101ba13742678511082a133c179813d060a0c0417d8257031e0f044dd802b1031063e1c38694821727b40c7810a8a2313a432d86591001042e54e84e90cb619640858699051218ec393418f8f52284427480dd150e063c28884f115411ea627480dd150e063c32d86590f522a843fa86148f532a1c2a5c4450781042e274810b0455063e021865d0cb20fcc1ff85cb1539042e021865d0cb209141268e5a81bb042c3b3806301520e1c3d4854b01ba00ac50e40dd8216018c1c3854b0ece02a43d480dd0056284206ec10b00c60e1c2a5876701521ea426782f3028219643f8863b0036007429a85370c42037401b89f1142a0d7c08f818f0f7d1fc60858063070e152c3b380a910f21ea22a5c54b0ba5037605484f50ece042c1c387a90c76006c29a80370a9600ac06e47a9938e27544e8863b003600742ab8621137e13d44e545d388c60d8a2d5c377021e03e22a5c4e109ae13a4085835f06ee0f3c27584cf05e6050407c8047000e0cc4031418f89d613a418282fb0d52079c1e780490662001a085c76709d61fe4462806301520d842e981cb0d521ea426782f3027a197c182830105f6079c02280490112001c009825f0216221c2d5863b115627542a587f082170c04179825f031e042a2e9c06309d6138426b81cf10f6174c00348c580c607440e983610d5221ec275830505f60744398836091830fac1e548bf86ee0d8a45ec013067522ee02188b98aea13ca368c04311510cae28586d1065522d612685b4916715c420b48af89c2133c0fb8390915b0c2c70648a9861613ca368c043060a0c043688338914b0d2c4ae48a18cbe196c267801b0cba24cc26e8a810b52105c493473780761cda2d8c63b0b6122660048e0c8e77293c39d8aa4912b068c0be48138336204a449c379111f39441f9888d8fea37f23b3c5750ecd21c618d83db10e228b2443c87913a121fe32e865b0cb20c6c0ae83db0afe16044308938878b39441e28dfc90fb096c0cb487b860a0bcc008801303f921e60158a1890ef18ec4ce487587b60ef2436c4dd09ae0f0c1f847eb83da05f235fc3db0d7e1fac18c46bf87b60eea0c7c18f1356274412789a2831f19640c786bf10d9063e32c859f031d215e73586348f53215c32f865d0cb21ea2439c54510f1)) (q (ReplayFast.packedGroup 6 0x2a632e865b04520ef42bf820a80730d9c01bc37906c1007608380a9031e007452580370ae62a1c01c8de102ca271a01cc24913d900de54e863b0d4900760838397003a00e4182801b0cbe010c32e83010a5606fc0cd80a905e605940fe86c7039e1fac3548a530c7600da0b2c0630216010c1c38011111d00e61cb83b9031e00742bb81070152042c32e865b0072217c2ab84d70c0217fc1148731077d00760c7856b020e02a400e862102ca14c43008865045505960838a4f00c6042c00d80430cbe197418283010a56066c0df817d03d207b40e789cb03c200440b2401d8036010c32f865d0a6a14ac0cd84dd003a041c054810b149e05f42a384d68a6b02a408584dd1522155c26b44dd820e02a4031810b060a0bcc26e81d50a860d9c1b1836108820e1c3f181fd09c30a240e944dd820e018c08580a9060a0bcc0e881cf051207f43f18387088237f226bc53f0a7a0754439439780c6010c0858397070e063c00883c5020e290c6ef865f06020bcc12b876a872f041c031810b031e0c3400d80430cbe1974182830105f60bcc0fe81cf03a60a7c26b85730ff2174c29a8e370a52071c1cb44d7860a0bcc08381fd03a60a246f48a42820f042c031830d0026001c08382fb00c6004c02181cf032a0c140b08754820f018c009810b061a001c004810700c6004c085830d000e006c021865f0cba196427084dd09ae0ddc1b085a90b9e0cec0c1852b06b916a60c78301001a004c00d80430cbe197418285c5064a065c29481c8820f018c00981070216063c18680070aee042c27084d7060a0bec179800d0012079c1bb81d10ba60a7a083c0630026042c186800703ee0024054810710ee02a431d802713a1167e06e87ec8afb075c0ae457b81c21e9a29ac4e109ae01241bb452190b621742ff88588153018c085830d0036010c32f865d01520d9c2908361152e0e1c29489d50652009c73f899e8a43018c08580a906ce0d841c389d506f22a840218e3f03d207b40e98a570512004c35081988153006c021865f0cba02a43ac8a9681532a8403180a90a4221ec42481d5039d02a64fc8aa10216018c2ab801b061a010c279865f0cba0c0417980a90ade2a9c12d8aa5049a21a2290caa10216018c0218a8d109207540e781e9112638fa289c4a9059e39221a9c01b008613742678353116613ca288c76f01821d021a9c01b11750cae23280f8835b0a740e8418f80c6006c36841698a361aac2da40378a6a00da096c1a902f9042e0968a2914f2042c53b801b114a0c5c36d836b03360aac4c5412d821629dc4528a790cba196c0968a7d02d20c5c18c853b07a21bdc0ae4169825a29f453c810b14ee155c45283190cb6197400d83d10b3615bc2b588a0825b29e40858a770aae22942bc83190db614542bd819b031d042e08588831452006c32f80430cba14a419f852b033629e432d815902b60c5c18c822d0a7214ec1e88421126615fc53e410b80c628fc32e865f0086006c085852b033614a419f812d150205fc12789e2825b02a453a817f063209141ed81ad14f9042e53b88a5147e29e418082f313c639742ab82570cbe092444f40dd91ae037c3db401b89d6006c06e85211146042c0b480068217006c06e85210d19037600d819b01ba042c0ea816302b228a2085c0dd09c2135c1b980dd14f2006c0cd812d1316042c514816783ae0562085c0dd14f213e427b816714fa29dc1b58557021504b6031801b01ba010c27084cf060a0c040e7887b06720e44457807900a2002c0df410b8cbe197432d88fd11f615f4445401b81ba197c32e83530656155c00d853314ed006e19f8353065604b429c801b0aae1444031810b01ba13a432e865b145229dc27a8a7d0dfe0c640ae83db0afe29d448b8325079504b619583530aae037432f865d025a29da195c01b0a22018c06e84e90086197c32e865b0cb2244c19585cb064a14cc3308a768657037432d865f00361444489801d00c6042c289832b1501144e32d865d0cbe24cc00e80dd09f62a0429985a9064a249a00dc06306a6037400d80a90b3e29d4541862114fa13d435f8a7680370d4c06e8a810a2613d453b855700360cae36484f50cb2196c274861706a6037453b851100c6010c27084cf1c7e07a472e832b072200440ca88a7147d144e06e810b14520d4c32f865d0a25167e32c865b09d2185422080dd008619742e580a907e60f0453a45819c6218da288c59f06f2018c1a980dd09d6197c32d84e109ae144400e883f0a8a21ec1b988fd06d639fc4c5451186a6037427084d706e614442a287b88a2303740858a2906a6197c32e85110a2729f427d8533067e0c5c29d815d0b020c62288c0dd09c2135c1b983530cbe197427a8a770a2214ec41088fb0a260c5a288c0dd021628a406e84f514ee19dc4ae450f87b60c62278c013032d042e085835381ba29e2085c0dd09ee13e453b85570216063e53b8a7d0cbe197432d84e109ba135c49986610bb20d4c54080a914ea0fc41ed891e8217037427084d706e613e453e84f714ee155c085836b131613a432f865d0cb6196429d8621150618540c780dd09ee29dc27c8a7d09d2010c32f865d0cb217642be857b1502172c436889102d6211a085c65f0cba042c47d88210af6144c189418f83c2212a085c65f0cba196c47e88230a1e240206ec0dd0086) (ReplayFast.packedGroup 6 0x53c026805300020d7c04247058e0a05340a789b3004e00ac4c48a0501ee0a24004814f02a208a411680b48f1f054c0a7874a8ea7138c26c83728e970024027470d868e0182382c153029a1c1404184cf03d228f472a89e08e0b0004007870d02a6053c5028029131201342fc81d50e091d162f1859c8e3715cc279470d801e053c0a680f7051228f443189e08e0b28f44ac86b914491bfe0a9814d029e020c044800106be013a030c00900c11bee06882670255089627a85e30a5d01860a9814d044a1c3403087450f961bec38d87bd03061f04000808300ba25da112c93f0e0a1d4c3a286ff04491c6e00b893e8df7054c0a681510df61d2c38d80608f0b0bfc178825a8ea705340a7828901be03dc4bd474580c2000426f84d102a605340a8824512f21d140cd8197127e1414283899b08362614201826d002e1d723a2c00d0e891c6e02d871b12ed1d16178830305fe0be44bf815b0dff05440a7822d0dfe02e238dc001099d05ee1e880b880c30bfc0a9814d05f20c0c178815113061d1449f800d12fe068438d87bd0ea60184451817a80c300040a9814d03d2018404189768e8b0bfc18188a48e0b0bfc0a9814f060605443828745002e1e143c787930306229600681be8f2705440a78745029a1dcc3c988a3817e25e23c7c14f029a1dcc0a987050002020c3c7806112ed1c4e0a9814f006600d438246fd86960d144a9469384f2065a20ec1df0d2509b638980bf0df9034e139842d01a609b404a4419883a132c20c48a180c20b2c099489f84ee08440c181c6912f09cc2ee4893897a0502448c445077d223e1868e7e911710dc217833a910f17542e6840908f9220e1c3836090ff141c00984bf1ca210c41ae487b8a0214b243cc5051c3121de1fe83bc90e712b41c94871821e03da436c19705b209d400d486b83c20742434c4250c3921961ae833a90c30f4405d485f89120a9a42ec2dd06b1216e1d68e2506ed215e005823902dd211e0ed8846909f07440e981df03b6212e0fa801c8d8f14040da84f7050209ec3638174908f077c28081b509ee072c3ff819300020b440ba827500391cc60f08730908b13dc41fc4fd1c3120d640c835884e313e41384731839e074411887308fdb124c3f64825897603e2411c5eb0a652086264837690330b8416b81d290030b6471047f38c321fc630e856d0ac11fb61a986ab054d1f3e1b08dfd0672394431bc4ab0c6d1ee611881fc8e63002c0f082ab0da21cc40bb476b90ae18b239dc00103a2073c0b981770e120abc39d4767887e380a398c2af0e611d6614e80fc8eab07440e7873b85a61cc6108801c8e1305dc13e81728def0d2c18b46d183c2002c155827d02ed12fe00984be811b023401046c9836a14040b986c78002065a35fc0131ca11aae15a81d08d53077c0e7469b8d360152352c5cd0baa10cc23e46a1868e0c5a346c4b90849198e21a8e028cc31404365465f88c21ec232ec1d30562073a32dc1f10436073a32cc4b906b10ede14a811101ed08861db82210acd193e31d85b68c6f10c4054462f852e07422edc5070026176a309c1cf05a209dc29a45db832a09dc0e982d10ab7156c0e945c5896e05022e0c4bb028116be25881408b5b0b540a045a983d207322adc1cf0a6b085c158801c8a6306d4280852e89cb38840c844dd83b6073a262c00f0989133e0a9814d098b07dc04144c389b2138c1bb44c187fa0c8a25fc507067112ce217846b8966010a22bc2d5096203d409e403d843200f21fbc5c104c10f66219838e87ab12fc26184c50c020b1441a43a18ae60f2a1cbc2850cc50d4e15f82a6861310fc21a85ce860b045c180c00901690bee21f847c85e711841b14231839e0b4c0e8420b89aa134c2648001001e004c20d84150ae6063c0b2848b09220f320c7c487091a0f320b2c055009e0864050414589a604641f4810b817a02dc13f8e02820f06e412981968037006c41240b38036115a054c01b0981018e00d83a08087006c272401d8612006e085801d0ece0c1418082fb05e61c24083801b1032290c317802b1375006e00e80430036042c18684f30ae2018c0838a190e12294c317802b13a1018e083801d0086006c085830d09e615b42fe865f0cba018c54c873b0152184c0e881d303aa07a40a280b30a56220c0cd815914650516085884906ce1fc41b040a9803a010c00d810b061a13cc2b68a991bfa0d8c1bc836701522a4442481d5039e04fe0f48e3e8153010c00d865f0cba1d62031c0a90512082c0c783d907aa196c00e86590c321104031810b03a621ec0f481d1020e010c00d830d09e6197432784cf060a0bcc1e0816507e60fdc09f81fd1ca20d4c1bc82a1046237b42bf85510aa61fcc2ac855b058a05140804353803a15b4021865d0cb2089c12285af0b5a065c2ed8896831f042c00e81070e12133c179818e8417196c00e865901520a243fd8618831f292c084813f138e041c508801d0086006c085830d09e615c418082f306a6096c4f683ff041502a6085801d061a0d4c05482f306020074021801b02160c34279857104b6063c30980631bfa0de438483ff13b6213c0f4822b0b5e154a105c11f049a1f3a0c7c01d00c6042c0e9887b00860c340c783531ca1063e32d801d0cb2186422081d303d20de411585530b5e0f02083c01d0216196c32c846708d5))) (q (q (ReplayFast.packedGroup 6 0x2ac34782508c63083400b826f014e061c36b85570c6118160a9872909c60c0c2b388d3041a053c3d082ad0dda05443ad814d0fa6050c02c81f70c0a192c2ab8181148a129c528460189b20be42fe82a70b3e17fc46581530e52138c181856711a608340a687d3029e1e8446b82ad09520b3c0a8875b0ca213440a18601072601640fb86050c9618840c08a4c8c9706045244605817e099432581328c030e1c30086211386047c4f546019392047c4f7459f829a053c30286010b3d17fe0a6814f0bfe15ee2bd87d68e2b222c021471385c207f428284248e23083c0f3470f996a047c5ff470b874e219237ec4ab08291be6245811c8d6b12dc09e46a78432028a288c43b07e10e9e19d83a71ca112ce1b183a51bf9104e25e830682af0c343fc413183f207cc00e40c1899613347288157066d01ae0ae86a7045101861d28575031e15d43d884b30799016e175829b10321fca029c2c305261ad409840318e0a014c02d835f006201841bc806a80c30de40a9814f06460ff4030804f12f1018618e84df09c60d544a4834700c101ae19183fd063a137c271835512920d1c389403583d219d2018c053006200d4035814f02a2110406080b907a20efa060c6f9029e053403680f680d7054c0a684c4806b016c1af878e8063016c1af8153029e1bf4441806b00b60d7c44182f100a60bfc0a9814d029e0544220878f04ae104c4bb89a104920f043858511018200d4018870e8e17053c0a88757006a1d0237ec05b06be1e3c51c805b06be014c17f8153029a053c17881510882261412b89dd04920f04288803500621c82209c02703da104c0c046f98df2009c015897a8df325dc01489a480d726a4013874b1305016e035871906c20d9c02d86fd062d016e035805b12c61c645308361078b0d9c350406b86c20d9c02d806b137a009c4c883c50635130e0f484e0882709244bc43c587a2053c0a8826d801202da036c22d0dd101ae1b0836700d60c5c1a5894480d70d841b3806b062e0d2c4b4406b80d6016c27183030ad2054c0a685571c7e01a402f871480c31c4c030405b80a611041e2805b00da13fc41c826c86bb05340a888b10fd202fc3b1426d8f7a2772036c30d078a130c3c284d100a60ee4220814f00b6053426c86cb08da01b441c89d906ba3732036c4d909a2014c1dc846d0882053c02d814d04da03dc144824d00da27da136c05308821c2c0a9814d098a20e44d0405b8772104c4e784df09a20bfc0a9814d05e2054420b825b13e61c2c02d871100be09b406186f880b7054c0a6815100b603141364711829a05443a680c30fc11c2e0a9814d0e161c8c02d87cc8e17054c0a6805f00d21c2a209c3b909be134417f8153029a138c17881510e320214209835514d625c400787ab068e097c4f9889d0fba02fc3ae44c38e22130a3dec3c10f570fec1fe89f28e23054c0a785f90e211c962b38532878b0c3425384fd078a13cc27b871180a60ee433fc4df09b20fc417f814f05f2054433f43c58882014c26c84d1077215c423683c50772137c26c8153029e0fc417c82ff02a217e433fc24301710f161e284fd029a053c38c8711132e25e4392867f01ed1c96124872513051c4601389c913421c4412489a90e4b12fc19f850e8e23009c4d089c90772137c17f8153029a053c26c82f102a20f041f98e510026095c1f8851107b600c439243c5829a0f1434a87ab0f7a009c38847bd8f561cac4bc47ab930a009c4d643c582a605341e289851472009c4d6808903d239544ee43c58ae20f12388c72b134101ae0a9814d00ce01ac02e87108f030cfc0cd852e878b05340a780f705120f14395c3fd07810f164fb89ef0fc627aa029c70500a60f14261c4c306c10f1638283c50e32014c1bc872b130a24fc3a8c347063d1cae382835f00521c141e2871909be138c1aa87bd0e250f16382872b0052009c1e2472b80a61c144bb802b0f811c4e0a9814f0e261cac01887aa8e33054c0a6870d80220e1c04243c59372118c4d2435d851203da029c05302a6053c2fc835d137228ac4af83c5148216c60d087ea878b1c142d8830d11310d762d880530e0a11042308463078a00ac4e9830d09be134427182f106b21c344d485070e32273c2b9840f09e622f42e5851f06b91c660a6814f0c7619e407480e30f011c3617882f9060605e411bc1fd046d0f16382846300a6054c0a783c50e1a0d7c3a5470d85fe054c0a785f9060606fc4a689fb06c20d9c4fe81a1134a054c18182f102a207f40f687510e32006418b43c58e0a118c5078461143616c418684e30882004c283878f06be1c341e2887f03a213cc27a82890fc6284a386c013061a1cba2d8c0530b62137c3828153029e138c1aa802f0f9600ac4a283470e191f2e26f8153029e138c1aa802f0f7a1c36030804f0dff0d9c18b45b18e0a26b452e802b08c62802029c70502a6053c2fc830d029a1bfc02981e903ee1c34230878f06ce0d7c04280110b6228e44a986b3143d16c626f84e306aa0bfc18181bf0ace0754350896912ea2524393896d062e1bf44b18533094e175c4b884030b611c360a9814f005e137c27187cb009e220c1aa8a5d0e1a257a3e5c153029a0d9c1af80850022257c3508a5c8f830bfc17c830305e2207c231897a8f7b1e4c2318a5d068e257a3c9ca01068e2532029c153029a) (ReplayFast.packedGroup 6 0x5c07680e7029e053436e81510b1202e200cc091002e03b40a7814d01ce1b740a884d105f213641788499093a1ddc020842506b2170c2e384f30c3615842ca85970171005e048814d029e005c0728770802f025c26c82f90b72054c0a7809101c21c0c2ff87a3074608340a6809700821944049849f04a202540a1838d0c3211e454f8557152a005c2908273085a040435b86270d9a178200bc153029e1c0c4ba8019002e1e6c2938782812f053c04880e109c60c0c04b85670f45025e04880e1029e034c3c6809302a61c0c24f825109a20be426c82f1084a0d6405f85a70ae2148421680cf08f21e9c2b08579012e225c2e385c90d8a1e7c3c88683018a2282069c0930122127c070825109a2053c17c84d906060bc421283590b4e15c405f8521085a033c23c87a70ac215e404b88970b8e1c4c2e486c50f3e01643c88683018a04ca067c09104a210b41398153029e038438183a30cae127c0a182f909b21adc36685dd0af2158430d40bf89a20bc42128153029e038438183a3041a195c24f825105fe050c17c84d90606070418387910f3e02fc13289eb0846155c41b85e30ac227bc407838c812f053c36f82f909b211e423a87a70f3a16242b0409382a6053c04880e10e061b7c128814d05ca0b3c092812105960b1c020878d0f2217fc0e087a30a420e8c069801703061e0a048c0df09c60c0c06a815101be1d6c04b88d5085a09cc09386ed029e1e840a98729029a1f4c17f814305f21364181820d0746024406e82a70ac215b40678093054a0aa4081888510820e542cb80171022057c2fd8e110391033e37681510eb6054c394814d0fa6053c167812502420b2c163804101a6216444d84c7002e227c4084093819e0e8c106810105d2041428e87af0126047c06840cf841a033a048c20d085a09cc1568091019f04a409186fa81230ab424183a3041a10b413981010242024204bc12701be05443ad814f0f42054c394814d0fa6025426f82ff02860be426c828b012e09bc132826b1022226c44280cf0382234c02083a3095204ac2b08365072e03742d388c3090610ac289412b82a21d6c0a787a1029a1f4c0a185790b26163c46780dd08fe109c3b5412781be138c181865701ab159c469409781be167c145820902a21d6c0a787a102a61ca40a687d3012a137c17f814305f2136418182e91c8204ac28e87af01aa39ac09388c30b1a204400b8147119e14942b0847d01ba142c291848307c206bc4698155074614dc04b8841005e079a2c6c0df0b3e0a2c10481530e520254067858d0746234a2cfc14d0fa6053c16782c70082070444d428b829e037c3d0814d0fa60be426c82a5055a221414580dc8b1b05443ad814f0f42054c394814d0fa6137c0a182e91c821ebc73580d511860e5c29288cf08fe109c302810081ab1ebc21580d48a4b15e42c680dd090618b2104c1530e5208241068811019e234a183c4d105e216f4212428b8b1e15820e0c4d105e216fc21241838306038e26882f101c5060e0c184d105fe0be426c830305e20a9c2b084c7038210942e4866681c71094300835881bf038c06f40d5803203520bdc14f02a205ea06fc14f05f213640a883070f6e158406f858f0b1a02e206fc4d905f2053c18387b70ac205343bc82c301be138c18187b50a4a15a43d986250516053c0a98707041a10b413986550af213440a182f1014e1b3c2cf4625829e0c1c3db84d905f216e63f882a68af715b430e4525829e136417c82a70ac215b4370861d098f134417884a708490c1e0a6814f0ef20b0c0a9870701be138c15185250f6a09cc2168307098e142c2dc861f0c3210b4139865309a2050c17880a70d9e15ea263c61f04e610b418386190ca6053c0a9870709a2050c271830305e215a43d9820d014e0ba436787af098e15ee2bd85de898f1b5c30f8619012a131c31585d9153618062b8861a898f053c18184e30ad21ecc36781530e0e0e8c21682730ca605343bc81430c02131c302c12301a1180621684d105e218942cfc8970af7169c2124307829e053404a84d109c60c0c1788a9f0af60c1c02086010a1615a42cf4601829a053c3bc84a90ca6054c38381430bfe1ecc10683a3014e040436786250bc117fe27183030acd15ee329814f02a61c1c0a184e30b4e15ec28585df0d9e029c2dcc205041a1e2c40a87b28af7025454f814f09c60c0c2dc45258c3e053c06f809509c60c0c2928619153e15ec2dcc569152a167e2ab87b28af702540a781530e0e25d400c80170f5a149c3c345258c3e137c26882ff05e2149418383650ada186a292c61f029a053c3bc80df012a16e42df8797017e186c4fb409589a20bc42fe8359012914860a6814f0faa03843d2438d829a053c2bd4251829a053c0a8874301c21d2206fc14d029e05443a780df0e8d033e27183030a4a15a204ac4d905f217f4153814d029e01042cf85ff0f42235c24182ad0fa612a416781510eb6054c394865109a2050c27183030ace234c2a3820d0746151429088cb04a20e341c880590c02191431981010cca1a0c04a80cf02651806211842b11a20c94461425189b20be42fe82a70b3e17fc27183030ace234c2a281530e5208342a3863b029a1f4c0a787a111ae120c15684a9059e05443ad865102860bc430085790c0a07f40bc86311022060c44d80bf04ca)) (q (ReplayFast.packedGroup 6 0x101444583ca87c30f842c7858d09d20f2c1f283cf0012054429b845500860dbc1b083ab00a20754272831902ba164c1a38235159d139660084e517fd164e11a8c1e8b1f00240a885370b1e0f941e1858d08d737f4259846a8b1f13ec00481510a6e13a41a683cd086a12ac20d804300c616365fc8c2b046a1632031c43506de0d8406c80630752208c701413b896204ea2c6cc2905ca30aa2c4c2df028114de00483e9023202f20a8c151029e02d2298c2130141149e39985328a4b10141a8811e8a470b841ac451f868e2b2a1f0c209093a0f82261c3f306320cfc08f449d802613ac73f43e184120f8424e81c509862f521fbc3f702b511c627484e70ba2173421a84b508290fde0cd8833044d0f865fc817905e61f9c44743d5885a0fc2179cbfb08e62fda104c2f304120f546158c0905d22f521eac20917f10e3661583db18490c1e60083db17f508260bd83d107ee147c10484eb09d200241e580bd000e102c202811906620f54021420988e208241e884e9060e312c1e58c1f077205ec1f9832306f237f41b0844908aa0dbc0218bdd080e0e34127864e860f0f4427483cb07a205ec27483cd089211541f0804306de0c1c1b043e1880e0f82183c3f306f20c8c183451f87ee11c428f8521872e2b3a28fc3db0a3b08d40ad81a1159111c60bd83d109d230441ed8c0b00120f2c1a680bd079a0fcc21a811908aa010c1b7836106f20dfc1918c0687ef05ec1e884e918020f6c5fd869100121fd41a680bd07e60f340668435023211540218bcf06de031c272870e85e70bcc5fc8c091856144c1cb8acc85e711c423f851d09d20c6c1b3836306c2112422a837f05e627241fb42f38a3a0c6c1b384fb0a26270c1798c450d862f6a104c4e9041211846fe84b31c5d147618c851d183e0d1c567451d8632144c60e834715990fde021840507ed0bce20784e909ce0d8c1b082f3089211541bf80430bd2172c42e85d08a2708d4172447f88fe2fd2272c3630ba60bcc2208be3180a137614887e288ff0b1c5e7447188e211fc5fc8bd505d230aa263c3fb0779130e1de83fd182d12a6227836288ff11fc0e2849d986a08d41728c3289070fc421d80b488ff07145fd447986ce0c6a239c877179d11c660481c5181510b6242848d06c5104e1a8804287ef0f941e543e1883610d41a643d586de0d821c6c3d109d20e3461b43a386460de4446438d80120e341e5439783421ae40be839583aa1e621c6c0bb079a10d4255841a80c3118417980611bf90d4e2428042860f0ba45e942fb846a0ab2174c2490cd50b9618d85870a760572167cc23183a0b2e3108586858f092439642c589860602156c15d03aa0aa60e882891b890a9637481d08317062c151c1d1051708c414f4273868e0c62137c1e30c5d09ae1b8804284cb08d4128c2910451083631b8dfc8413118417983710fc9081642683f083b302d470280bc838b0efc18d844103870d9c1b141c1863600e419141af8a06221a01dc205007505160048144830707d427241698bb6381a0a3c1f109b9024627e8090808313f402040ad801e02b20a1c1c505fa070a099c0090cd1041e27e8106825713dc364412989ee14c206cc15101b1049e16d86b4824b141c35f412385c6104a090c2e31125047e28388bc820b0a1c17d410388660fda073c49306a503961b3836081c70d2c18c40e1832e06640d981b11095037e26d837681bb0afc06ac48f054d034e185850709e5033e17782fd04ad031623984c908e1030e2018320817f12bc1ac403b80760762053c5d902d1025e28284f2812b186c30c85710d19024e2b9840f079d024627a85e30a51010627a85e30a5500662868726802f05340a780fb002e28140a6814f01f6005c50782f909b237f40e981d106f20d8c0f481d506ce00642b08a130122024c2b88040812705340a780fb002e134417c84d905e2285c21286750fe6286a048c14d029e03ec00b8a0f0c3601063938a1a8033283c0e981e906f20c3426884e3003227f40fb83930a0e010427984f51c7e282a020c56d0ad6286c33a8a1680330c0c1b381d305e205e40fe87190f260c5a00bc14d029e024400b80ed01ce17fc3bd86dd02a21cfc26882f10126006402084250b8e129c2e487770ede030c4f5855713cd010600c85790126053c048801701da054c0a680e70e0217fc3bd820d0cae054439f809502860be426c80410fe60b141538a9f0efe155c23c82a30c5a2a5436b8501014e2954137826502fd006604984ed0032053c048801701da054c0a680e70e0217fc3bd83a3041a195c0a8873f012a137c17f82f909b2158404b877f0c36010423c82a3153e0b142ab80bf152a10b427e83650ef9024e00c814f0122005c0768153029a039c38085ff0ef60e8c10686570dba054439f809509be0bfc17c84d9012615843bf84790546025c0208619058a2a7c2ab8a95017e108c215842d0eee1dcc3be83650a3e16ec27940bf829a05440a7873f09be050c31981010db2099413986410ede1df42d38260812f136417c856101c5024e00c814f0122005c0768153029a039c38085ff0ef60e8c106865702a21cfc04a81430af2024c3bf8479054618b436a86b7084e108c21687750eee1df42c983070eda010413583d48127053c048801701da053407386dd05f21364153856d0126165c27940938122) (ReplayFast.packedGroup 6 0x1f3a366c7f706311b261ff83bc8d8b09246f046bf9bfa18dc1b0431187a2155c36d851702b60c442eb822d0a7a187c21046b786f204fa35ac0eb07811a6e1968b028d1f35d427a8d708d1b344c27a8d168d0b13d469f46838ba219ce16e86588c6f0d7c25f8637024919a6126864e8ccb0d44204833a841b220c1c384bf041a0492331c4090b71196e13d847c8cab352c27a8d4e8ca70a6c0e945658cb61592076c0cb01da08aa328cc9309f2318a325c64b09ee13e4650464b98ce13d4635462b8c5613dc27c8d9a8c830d140a246338c8218ca322cd5f09ea359a320c4f709f236c2319cd3509ea34ba306c60d1b5118c664f84f5194918b66cc84f51b4118ae69084f51a3d189e66f84f519b518965e2802919e9188e0158b6e8c2712ec09e461199da13d467a460d89ea36b2302cce509ea33a2300c4e9035a0a7437a84670e2217fe15f861a8bf70f6c43b45f7868a143a167c4f909d2119c0d6829d06c6077c16744dd888a13722b4c4f91709086e10d85688bcb0dac42a45e186d6075c4244597868a165a2efc24d019517760e3816e8bb7155c28cc1a90a3117262338dfc8b7313a427385e50b9500de1b38037063d165e18f803910a9164e1f183c6872b05641ca88948b0305f40cd8685045114ee0d185368a73066413b81948a6f09240bf452784a6066228fc4cf0a3b139c0fb871f015a184c084451387b6144a252c3db04d912760ca819904ee0722240c1f7039d0cb61a581ab0db503a607480ca860f0d1c28742cf8bee186a15bc2df027909b63fd8dfc842b0d140ac88550a7214620a2c3fd064101460ee81d08033006424e805080c70fcc09240518032018c183821509d20f4413683cb17f2101420584fb045a13ac00481451cfe0b3c15b8043065a090c17e827d050214cc24083af00a211be0ea815c85e7043c05b426d89d20f2c202840b079a112410482cb029e09b2165c26b00860dfc1b04215845a149c183822d05960bcc11684fb0a3a05740ad83190bae07540cd833f0a66073c10a846e860f08b4252830707c2056c0d0851e894b1294116852798562fe460482e5159a135e0d0815a894b135c28f83e1072e129228fcac907b62b3a28ec15b0b0a068456744d789f6135c17e827d050211ba26bc009056e090a252cbfb060e0712240c20701420d3c299447389aa12340b2446f86360c641b3833f0a4e0d82167c4d9059d0f8660883db18150ae61c2826a832f1a6c026401980c6065c00c420b84860ae405b420984fe198a0cbc4fb032e13a410483d107960f34255822d09d6139c0048e7f04160adc1f08bf904860bf40dc827f050209d405b810f08de05740ea81d10c22173420d84db08621c921f0c009056e13a41e583cd0956139c231846104860bb413f828104ea0d6414f80b70b9a074420d804b09b60e4c1b043df829e054c02642ad868a147a104c2ad18560ab4116820917f10b3e271814f0b3d0ade15c82b70b2e0f7a156c197045a0ab460f89ad059d0ab61568273159d0ab6156822d07c10f7e17b82b9056e028402642ad832e08b41654197832e0c1c11683df055a30d2200c361095a11b21efc1970b8e0f6c1eecbdd07fa19ec56742c9836e00720e0c4d50725065e0cb8c35183e21dc5ee4197845a065c5fb82e51839065e116819705ca30cc43b8bda833f0adc15781d0832f11cc5fd401980c6065c0e08019182e0064615840100322fe40cf822d02ba07540e7823104de090c17e81fc833f0f7c1ee84e907a20f3422083cb07e608b40ae815b064207540ce819f06820b22209c3b106e50b2619181d1039e0a240f48181059230ba200cc09003313a41e883cb07e60f34220846100320f4411684e9079a118c23083f582ba07540e88231055e0a7a164c60d0c16188432884a50592188c4e08100803330045fb8c0517fe1884305832105120c4400c41c180c6065c0e08c1f182e26b411682cf80c20b3a0e0c06303822fe41168c2b07c309cc1728acc8383065c031822d05960bcc0e089c918860184625831b02ba14e429d84d68383018c11684fb0a160b944e289c117b60c6c0e0815b063216142c3840307ea10040cf83410bbe12042c042f398220b9460742cb97fe269c6008061059630120cbc063032e0c1c1798c0b069b147461a42f3845a0f6c608822704922f720cbc063032e2fe4615822d04130b94614419780c608b417981c518660b9461a40638412018c1f0417b82320152031c17b07a213ac27487f5032e0f2c1e6834d113214dc21a84ab09f613a4273806308de106c70185eb04a6173430881d103aa2fe461582a9846a0572031c4350086018c20d419789f60c1c2dc817b032e004c61582350b260aa20cbc3d102f6004c27381690f9e07c40fa837f070a028439985c3003a06e40cb827904f602e429981190825170e004811703c601322dcc30709f60e341e8834d0b8e170c1ed82350b722f5c2e48419186e093420188808b9311c42f485eb1c05171e60f83db1831170e61a8bdd0b7f0ff41d145bd85de0bf40db887c8b3f0dcc0b2459389ce167c2c982268b73091411345a785c217322cfc4e703c60774113801d048a07d40cc459780aa0ec4026459585a20072135c36f04d5164e122885287c30824275889907c1163e17582f705ea096c0e4819689cb13a427384e48b1b07a4339815a89cb))))) (q (q (q (ReplayFast.packedGroup 6 0x21d460f8ba3001e39fa392c7b718451a363178501013e1a346c784f51aee036c1868e170f6e1ef2346c09f0a3a35da317c62f013e1a3427f830b09ea385c39283ff0a9600ac35a8c150d9e354a392c4ff0e4a00ac60986cf1aa11c9639287d28fbb0c2c014802b1762348c616800b1b791f4e185802900562ec43f58c2c8e4b092427a830b09fe385c36787248f8300a401589cf18061cc45a8472584560a4439247b18a961c960158c4c8d1b18bc34683ff0a961ad427a87d31a8d1a3631784f5013e3514535868d0e4a34623bdc02917491a3604f87a1163518be346862f07b6027c36487c10f62348c27b80290ef51ec627f802b0d9e300c4e784f70e621ec23e0c3db038a0ba46a8468d813e18bc34683db0d92027c5358d1909ee1c9601487248d1b0f6c36181c51aed18be04f862f0d1a142c3e080291a422ebc53d862b0e611f0627f86cf005630044e484f70e62203a346c4ff0d1a36941268b250f3e353a346c6cf0d1a00ac35a8c108d1b00ac624462f813e363c35a8d428a3b0f6c0e240cf9c06134c08e409f813e033c28e868d0c5e13dc27a802916fe0c2c73f80110f4700ac00c474f80261a3e11a83f68d1b18bc27a82fb0d1a00440158c2a8d1b0c2c40f462f861620fa28ec09f019e142c28e84f70d1e35cc2898d0e8a3b027c067851d1a1e13f470c800300521f7228ec09f019e296427e8e19000a1474083855b0bff00ac60b455b815a07dc0fd855a8a3b027c0678d3b049215c428e8d750fe20f4474187768a3b0ba469d40cf8a3a1f0427e84f509ee15c41dc80cf0026041c332867f0d7e05a41c2837f03e207d4021801d089e18bc14b85fe819f15c427e868d09b610241a885e90ba2033c40082570ace09dc299468d89fa1b3c27a84f7077207141ed867f0dba00a43d1451d861a13f4365850b0f821a340e283db14ce14743a7468d838a0f6c3468d430f422c623e0c30d107d19561ed8890813f195404f84f509ee1f046d38d250a26368a3e0c4f509ee13f43f384fd0a161f0232ac291013e13d427b850b10c61fcc32a87ff002613d4275889107b6207a3ffcd0f04ca35d232ac65504ca34023f9c4f509ee13ac27e87f30ffe004c106881111211ffe06d87b70e9e09940158bf68fe70a4443187f30d9e0a4443183b90ffe22423f9ccff04ca350a04fc7f307b6027c4098d791b4e208e18584a6902713f440984fd0e3a1b3c2b5802b1895204e3e68d90813f1fcc1ed83d10522218c04f88131a9e35d41858013103f39fc0148bae902715ac3dd8776813f204c04f481b861a0e72409c30d07b613f406d871d0f6e15ac3a78013102300ac1ed8e7f101f00a45a7474f8056307a04fc29110c60f4427e854b07e6027c2b585e30eee17442e582750e9d027e1ed83b91a86027c3ffc02b07c1027e1c3809e8fef30541c38d468fe71fcc3fb88911af20c2c00980290ff339fc5d947f789fa142c448871d0ad61f0606d87b7061a00ac61180131baa1fa43e047f3838a22446a982490fe30efc077822a8fd7004473f47e78fce1b3c3f48d0d0d8a30123f4c06b005608d462546cf80221b3a3f3cd471a360ba46c847e1802637523a2c56b0e891f763a48b9a8fb7133c0fb8109015a073c14d81b90a691cae39580ef0fb11f5e1e885a28fab33fc51c873117151f4e2b6864c83f709540fd8198843f14bc10f85668f8334cc3e08c048f9b15ac38e475b8a021d6a3e5c56b0bc6166a392c7311749182e1e882290e4a182a3e0c5010f6d1ef60158c20812f15ac04b47b783ee19743db469d8e3e02b4400869c8f6f042438f82d1053d1ed62228d788f67009c5aa47b1805200ac5a846078c76181a3d7c29503a11eb610e80a08ce715ac2f186728d6b0ffc35a42e385c61092162c24b058a37323d5c02916a504062ae855f0c7e18f4080464d87fe093432647a7849637823d2c02b18491e8e0158b4e8f4309243cfc1a102fd1e761ed86cc8d3f0fcc34f46738a0619ca3cdc34b10350e560d183948f3312d41ac4729849a1ca23c8c249049a356a35dc1a30f211ad635a86ba8f2f0ffc1268793845603bc1e047919b9a0a24286c50d02b119363648227116a0f4433e4293888e1934149403586f200d23c7c3510bde14a23c6c1a306211e2e0c0822302b91a0e34185ca8f0f178c048852f043e1cca3bdca7f0ef51e165288731172d1e0e1eb83d3020119f62eb867c8eff09343b2477d833e046c21680b88ef71cc45d847798ad61dde2f185a08eeb1f6c0e9477383c20c523b8c5e30b951dbe2f181770edb168406ec0dd0b391dae1a785668ec70074098875d853207323adc7ff036a05d443681728eaf28f43988b8c8e9f0b7412b46738ba2172c3398e508e9b0b5c212474b89260dda3a4c73103c20f7a3a3c4cf03ee05a23a1c2490e83089c409817e8503168c2cd828107b10f1e21683c68e7f0a44431472998b6092466347258c3e08b42d147239a2213dc6bd468d8d1a13e427b8d868e430b8432c471383c21b62387cc3b09ea310a059c04301660f9c1e3438b9b0a13d46c5438387160e0c021470788220e2c728470380322d3a380c13d01051bee23383628ddb00a45a346e18aae306a358c61f0d611b7e0eb85408dbb0ae422d844f05951b666f181ce857337f415c83628daf17641ff88b48dab0d2c36d420d8e320832367c3870e32) (q (ReplayFast.packedGroup 6 0x3c00380c789de0d6a04fc16d0c820e34063816d013e0ecc39582c91b39031e0b6864107c200040b683fd077a0f441e080eb01de031a1f0c30d07c2001c0b6872b013e171c015830d0052133a2e3c2c90052130e0048bc087c305b4320838d82da027c163870316110c461858dbc841b0b1c57e41fb84921b620b6c1fb041a00ac0b683110e4a1e5c6164311805605b42e3830b10f2147c1dc831117f213e41c684c307790c46188816d0b8e0c2c43c851f07c1171e015816d0b8e004c18580290c15171e28380db0f6d0c460b6830b013e0c4443c851f076700ac6134311813e05b428380db00561edc613416d80560c4404f83b31812352c6a883ff0dae152c6a78d530ada1f64144816d0c990ece188809f0d6a367429d87dc862300ac281830b013e0ecc2b884f306220a242e3816d1812074c0f4889500522fe44358b468c1739fc5a3416d8616004400381d303a205b40f481d50c16340433b8b048c170c2c44a80291cfe2dfa2e3c30b1a96309c008800703a205b40ea8d1f0ab705640d08b2086230ecc188855b10c630222adc30b0ae2140c27980db00221c1c003855b0cce171c0f48e551a9a34042f080091719171e0e9865d039e0a6c01e87008ab70c2c008809f1baa13ea1d9c30b06220ecc1488d53185e092400880070ab6369c6d187f100521e345d9800b1a49156e1748dd51a490ece18583b3185e00a400887f887670ecc39f8c0887670044431830b1cfe00a45c643118616027c6138011000e00a40048baa841b083418881fb013e35c41d98d770dae00ac6ba8c170ada147c3264311805608340fd82c9182d083604f81fb1ae234ec12487c9162507ee0fd820d062200ac3cb85070d9e004c04f89cf187e05a43e781e906f238fc622431180560c42293c02916890c4610683110f2e3082188c1fb02120a243ec81fb001e08341868e7f0ef508360fd83110056004c293820d061a001c014800d1cfe2d02293c09f041a004c186802b0052133c1f0c0290056004c73f83e1065a2d32267ce7f16950f860098e7f159a1784554431183f6027c1dc82c9062200ac0148c1b135a2fdc5a2873109f2171c0718ac4862307ec164809f0056307428e8c1f1836071418881ab15890b26282800f03ee133c293855a83f70b241f081fb0c1600ac3cb8c128c170c3400883871bfa110401488391cfe2e5a0fdc3e105920c3404f8d3f1a8a1b5c1ff8d430a96351c28486670c1607ea1f0c2c9013e1ad41f086b504921bfc27386cf0d1a1d6c36c46ff8d6a027c34686ff0f811d6e0158029180607845a846ff84920c340088883000e0d9c36c802903aa01245e08849178d1a3635a8249013e1a3436c802b03aa111461f468d849200a418680111106001c36c804903aa2f04222c1a302b10f8612486d900522e9434681e11a310b2637f850305921b3c1638445013e1d6c27c802b077230341f080e315851d6e0158bf485930b1c37f8503061a1b3c38e8e190ad60b241ed826d005622443fb46ff888a1bfc1638cff09f2350c1ed809f1a7e1d260718b028dff111416380290fa9111622286ff058e139c367809f0a3a1d6c0158c11181e07143a483108eb700ac606460b8a3a350c6a0860b03891d260d58ac28c170c440d58b02888b11142b8860b0dff0b1c04f8d3f0d363502346c24904560a240e881d303aa07a40ac889503422c5a222c68d0ad61114305c5030e391116346856b013e1bfc6a384450522182c44846ff84921d946c481a3163a1b546c6468d8d1a140c28e86cf05921cfc3f4468d813e14746a1853b1b0d10c6005874887671ed441c8d76859300ac60841fb99fe1ad468c40e98766205204fc1fb013e1cac074850101b60b240158c2d0fb61eda164c1fb013e1cac074850107fa036c16486610f6e1ec2164c1fb013e1cac07486ff00561f6c5688307189107ee346809f01d21d6c27a856b0f0a0d1c18c83d10eee0904074875b09ea027c3468785068e0c641e887cb0ad61ddc15d80ad03f600ac5fc41fb8eb613d4074809f0d1a1e141a3831907a215ac3bb822d07fa0c7421840ad8a0202b400784cf03f606e4164478589ea14041fe854b1652386400287d300562b1a3adc09f0bf61a343ad809e8e070d1c0a2468d861a03a4280809f07fa129c38181b5108a02b434683070056152c5694703861a03a425386ff10f2147c28e802b00521c0a28fc00f0a3d1bfe0748501013e0ff406d87b70a3a1a36015854b189503a6346809f058e1cac0748d0b09ee00a43c240e98d1a027c163872b07fa00a403580e9172e088c587834700120c641e083d10dfd10c62f1856b09ea13f40ad80e903360914020852f0ba20ecc21883548d1b027c163868d0ad613d427e83fd0e3a28f4015802918122e343b98d01077a0f443e58777057608b411d813102ba08a40ea828903991a3604f868d0bf61d6e1fe867b16491bfe07580c68d1b147404f868d07fa2c341a383c108821bfc1b140c78452031c3a3c22d019a02ea01cc039062d1a361fe824901d303a4115462f89ee1d6a04fc797013e18bc346872500260c2c003802b005200245a8472580261d1a330c30d0cc11a3631780db0d1a0ffc015854b0f7a1c946bc8c170fb7003c3e9c5010fb51c96280830d0d961c923dec02b0a021ef46ba8c170d8602b40da8d0e8f7b0ffc015830d0052) (ReplayFast.packedGroup 6 0x94c00e420984120f2a1e3c5030ae6103c32f8683108e11241e34847870a0dfc0218439080d21062b983ce8f6309046e9466d85ea078c3a344938026141c0ca404d821e013215bc1d10c32124c3364085810a0adc0434799861e1ec414e86f5000e03fc03d85c585be171229ac4cb09a6219a258c1ab0a690dd6054845b06e9105626684db0829022e00084ad0962022a34bc241062a062434b85a082a713a40a942d78ba2173416b87988603043c18043c3878603cc05c483789ce13b42d0483389d2207e1a287b50fdd20661c08360902712ec04085888b5b0f441e444b7896e16b2408c4630791203e0398360901b12340214809836a062203cc3ab00f11ffe24883f08ff3041423842db85a20b6c07b47f7868a0c7a3f9cac9157a027c55f47f1849a089a3f0c30b0fc11fae00087e98a06103c3f3c3cf079639441d384ad090a222c02144238292108a212c2af08491f7625683a500851dc60ed881900391dae21e83648ccb13fc297876b0a550c962f184f50ad613f434183250cc916762f1856b0ef2123c2ce475b86161d6a12fc2d102ee05d413b825e8ebf13f43b845f38ada17cc1f6875e880f15cc1e683cb0892101c02147d58976055a350c36b0d4101e603c85308fa7176428d47cf8a0e13c20c4c00d0311084627581d1039e05dc38482110c5d1f2e2d2841d0b21044608881d88d471a8c1a2880c8d471a8c667420b841602ea235c4e90f8a11aa3e0c0f90b5a03f23dec009021e02c418885ad01f11ede1a783348f6b0fcc34883188f63210c232829d015e03f23a3c1d1039e0a6414a87468f2f0bdc17e82428f1f06ac0ad476786d60c5a01cc039063d1d6623387588ea70d143a947639a2208d46bf475590aa0c5c3a9c34b162901ce00080728e3313a42318719079d1d1e0f8801c8e7711343e2415382a60f3a395cc95081e3202104c209016d1c662748463002e0f3238ac435016d1c160d5821480e7043c039441788c20f32050c3b5014106fe14181be84b3105c12c4483861e000c24180bc8dbb12bc23446d3850a007235fc7110de90ac615886ab8536007233fc56f1181105e15f86aa823b1be408e810d0992134c20b4637850e1d9a31ac3b10e8d10fe21f828706c9080632b8200881b15cc20683ce8c5f0abc169801c85e3076c178816e8b2b1724233829d012916460a3801d05320bfa2b3c3ab0439153e586823515f9151e6368235195114d60d18345160513ee6388c7d07f631d2211c4230c69138e2838125074e12b402144df83ba07c40e644d98aae153a268c2f504fa1dda1d4c3450625005e00b83a888d7005c23544c5802e1caa212c0170b290e8600b87148573005c15c4383802e18ba1aec0170ec50d4e00b86368667005c35f40b3802e02ca194c01707050c0e00b86dc80c3005c030426b802e09aa070c01701c10bfe00b884e8263005c09842f9802e211a178c0170ea9097e00b8534849f005c39d417b802e1f3a0b4c01702d1006e00b801a8153005c0544043802e010a00ec0170039054e00b84e71ca212b41d383cb09ca0d4a018c3d10741005e3828031002e137c26884e309b20ddc004817a80631c14018836282a318ec45b414f86ee0d820a6c5710ba102461858dd48093066c19f887a802f1d4c018814d029e03e427184d90b3207541b387b10092024400b89450056253200bc367029a053c07c80911bfa005c17c84e306060bc40a98567053e0c0c17f830d000e004c0df833106660ca41b382f10cbe095c127878f0ae2174412f84fb0b22054212fc30d094e19fa127c2ff09be093c36586d2849f0c5c1a589bd0056282a0a9c4d109c60e4a048c01702a6053438c84c50122093c3508a38849f1ae43508a1e8123138c181856709be0d54144894f0f2e093c0488dc512d9093e4a989511292137c26882ff05e2097c20d842512e2093c201818106ba151c45b47b189c613642cc82f90606079a3cbc96310aa254a3c7c2f905e21e3c326829e8f1f1344271833307251a5e14281c7842e071a1ecc4390d2d0e3e1c783d908720f2a1efc25910be0f7c1534649836a0cf210ec21d0145058e0af81630b45111e31a8649088d125e24b85608f1b095c164825a8f0f0d642e5478583c207321f3c29903a50f7e1f3873082f70f7c021826b02f5165613a859482db008c0b683188ef713d41f587310ade0f2c3bc84ab0e06106a3bbc0b50176124408e475b89fe13ca3a3c0450d4d1c5638a83928e0f35341b58b8c875310b438342a187522142062c2a10189184e2cc8360854311b424383608107020c309808681570a840554191801e06423a2c2bd039909a624a811c815709a4055473f83c205ba398c56f079901ce02783ab00e60592395c4ed06c60f341e7848d0e0f10bc23547038d2e1682380c48507d611b237fc34f101214a2165c20f05951b5e2818270831309040c446b5870e1722346c4b30d1312541bb449f821e065a161c00d0e8500ee01d868906d90a4e06583c10586127c149466589fa1e1a059c5750165180616786008b7b14042de464d861a3862305c4ff0f1d171e27a8744883b003420e44cf861e22e21f0c4ff0cc9069e1868dbc834b069c0d28e28859703fc16f81fc85730b2c22e82b8876709fc121438d888203fa165c2b908a20b2a064c0c90e8e089a0b6c0cd10c103be186800681d7))) (q (q (ReplayFast.packedGroup 6 0xc2c36b48518b1a214427c856b0eb516361e8858c908332c465e8aef034220ec0bf42c3823a33841618cdf0c670f6c42042c3997a2bbc1618cb10c6620c2420c11d077a20be1ff8c548fd70dac18d42c3834220bc62a411d8fd6336c1618aef19b215cc420811d07951fae66c830f0fd60b0c251c57309ee128a161caef19c20b0c66583470186315242cc7ef19b5214e66d80e315dd1fae3f58aef19b215cc42083cb07a20b0c428c27319951fae6708cb110a21fac66f485199b219fc420c2c319960fcc33d8aee9077092462a478186421e040bf482d849619aa2c6c2410ef1162e27a856f0b150b0e16187e10b190b0e1618cbd19b6315412487c915dd209e1b5884881e30c3c078458d858633745778cb1065a336a194c32906710b0e2c68cb1058632f41c1c013001a0e0a161c58d1962315427b82c2901b13dc3ad458d99b216342078ce118aa09341f9880d197a209c06985750c9e338a413c40f19c2142c31387eb846a1faa406c8270eb615bc4068cde904f142c313880d846a135c577458d99b22bbc40682350b1a338426b85691979163666c880d15de08d426b8cbd0026054c092837909fe1d6c2ba8ce30b1a19d2406ccd90cfe337a3f5c7f118a915a62b985688fcb13d43ad47c58696176a3e1c19510a201023a5c36309661d2a32dc3a5101917561258249192912e60d08ae68653101419442cd89720b321e6c573079a005c420458587b616122e5c5cb0cb617523c7c2bf10be0d8a03cc07906c1101e17b81fc856b15cc20384550799035615a80d486f70e041bd459b880a18ba153c4ed106e0a9c2cd4755890e12341e4473580220cda298c3b10a610aee619855718610a9e15d82a68e67002c077470d8e661cd41b0442b80ae10ac386470f992632443108c968da7367c6cc86211b3512d63f284b50f85104620888588d5b002418846478e22074a322c085014620ec17788268c67066c0c4463189fe1b2a317c36106c60dfc16e444b8aea112c3e2462d881e12d2308c883090e015a18fc37d063d0e7e28383cb073e0f3a2b4c5050126103c1cf83ca898b118c26244e588a237f2271c11705150b7622a82dc892f2b64583809f15d506c60d881b30039040e081827b0ed60cea235cc8907b6320a21bc2170da5108e6588d1d013e318a1fcc42d086e010a00dc1f303f2006c31781d0878700ac5a1439f8026138a1b6c3f30c9d04861e583f30fdd033655c8121172603341b684e4819b2ae40908b93019a08d426b412196c605e41cf8289019a13a4273846b0a3e074c0e883c3005605545b9866b0e220edc122824d024217142ea8bc6873f03346e284e5073e0f0c23540cd819a2f121e1cb6309ca0e7c5c98b8507862edc32087e117410f0e0158bad0e322dca1cfcab906db18cc3e440cd819a2e4c2bc8313072a15a2066cb630af20c4c55c80cd023b0f4407140cd819a2e842bc8ab9062613a4356864107e61842066c579157218c41168313069615a40d5899309d6004c00380210046038c37b839f019a11ec08e87b9176e18b41e083f90846191c1b6411d81722f1c00984f909ea139c24b858f0e2218b441c8bb702a6043408e83c303a118ce1248b628c6315e4189878f0ad118b61b3844106c62eb2308c3cb176d180618784a682832d840a082c71721050627386cf169613a40b4833303d207d40f88379070a00ac0a08b71076e180400e8bc30cb219d45e082531b6e0a143e7460d88ce03fa272cbbd09ee2e12235cb930a3e2d32189c3130c590e2e272846a862718cc1898645072e1832189c38b0e1e206c306831300121d52306c82d16710e2e1c58645058e18c21c5c38b005618421c5c6330fd607540ae822d0e32009c3aa80090fea22b430683d10c6221dc1c5482d89ea2cc23f5c059039e07c4013802b0c22127c3aacbc509ea2ef224fc009093d0c4e31980270e1e147c1cb8644806f00dc1894435886a214a215c3b110a5034621580d08e470afc388463584fe006a044c1cf0c6a022228ac515051234443918d7d0eaa0dac4358b9c8a2b1c8c688875309f235fc6be8b150aae038c28a857f045103c627c80f080e701cc73f408d869602323eec0cb00ce06022ecc5d90b651b761be80648247048c07b80ff09161b721bdc3890085014e1bd80528f3314a41bc80648d2709241268d0a893b0a0c3494497833214e424e82ef04b50b0616084968bbf0ffc2ef475f83e2065a294cdfd0d2a115c084421f843e14a2104c209017911ae0a9840b09ce05ec235837f05bb112402140bf8bc61d7c2e882dd017d15860e9826f0261138e242888b09c513c60da84f087530d141d4882d0641122624485608e070fb4381477188ca1e622f8c1df0ee10bc617e82f089c7004c271453589ea17c225ec53509790136004804c8ebf15ac3af459d89ea167220bc575082d1ce628087388c1713d4305477989ea1de23dcc5730fd512f624387dc85c712f417141a5834206923d6c5e30ad613d42cd82bb0ef117c628081b90be214aa1dac3b50f59084e10987b88e2b10bc38a48598812010a3cbc79703b113ee27d88591a8a0ff46ad485987fe100c69e46f3849632a2378c24b193912d625a874c8dc7116c6fe45498de61bc42a486e290a7121c2558042909f2f9404f8bd090972b9c37b8ca2908f140c20783348d071164021425384aa) (ReplayFast.packedGroup 6 0x18c202dc02b0dd901461858bab0c622eba01fc06100b600fc0288d1104162c02028c03f00b60144040cd290426349c3e28b0080a300fc02d817901020144659802b17f5020601f805b065e32cc0148b8080b7016c040806100b6016406f803f02063334109888301f633941b3834c8207082c57840fb80b6016406f803f0872084c441812719c9020623386fb0b920204197405b80c2016c06f803f02f203ec0288bea81f700fc06f805b02f20144673830d01f633342cb8ce518ae09243ee840319d620fc335860481f70c3457887c509ae339411a863119d1016e19780df007e01845b7802717d500fe081803f0df61724233805b01030a7437a81ad0102012c07d405b82f2014637d837108ce0a7437a805b00a207f21d1c3850f79085637d8759009606b201fc215007e0b1c1cb8ad482070cbc0818215807e12bc3964103865e0e8c01f8103042a2dac1058aac842b084c4418b7106ce1bdc5564103820600fc10a820b0b2e2bca10ac30d058a082c28e8af9094e2bda081c3a3007e040c10a8439072a333a10ac03f0746040c22d84a9088a00fc10a8cf089530e8c4418367007e075c67686f715e9116e66786bb19a9040e18682130a3a334c2538aed020633521d1c32f007e0e8c1638b5487470cbc01f8027058e2f32197c467053a1bd40d687230b2a0b8430c403f8746116c19784cb01be00fc21f82c7094b082c56b403f81b60e1c0088883010a00fc18844618692146222dc2c701be00a45ab443f813e318221cc5030d9d10ae0e981d1041e07f417586468777027c5e743a381be027c0158bce8713140c326408d835202321bac3fb0745084e27f86ce81bf018410980df04160d461638ade865f0cbc1b08dfd08b609aa197c38906f609ac2544327808a04b2181cb2d094e2cba109c0df058e084c2cb828184162b82109c2c7061a082c28e821315ca129c573421387f6092c3c9420b868e00e20a1cb4906d630ca06fc14301be1ab4105802b072a0e5c565420b8286037c18184ff06a20c3436584db0056006441f821f001210fc21c85f5041504b610981ce81bf050c19380570882220c36784ff0a0613b42738611070e0044227812d094a037c021837507620cdc04383f307760f44197828101b600a45df8abb0f8a1892197c7230c1e0742193c12d005600a404f8b3c85d30ec404242bb813e2f4a0a1c12d013e0e5c56d412d825a018417484ff0a060aec0a18883065d050e06d83270056049e0bc8143024d0cbe01582e380522d22093c1a3065e216c1c386110e6a0ddc26d83af08560b8c093846104962cbc3e28dae88c3201c40185451015113e1c286e2865f2d240b38c32864f00a45da42bb89fe140c2278361064e0c0c26d844f110605e42b18143065e068c01582bb0f362b22227c367065e00ac1a6c6f7159200240d3432f9b56040c59542e980c20cbc1748d7e865f018425a812d00c20d34197844f09ce164c6bd81a306c211840ac459389fa0b146c0434d869a12d60148b9c869b0cbc1b3845b04d60d346bd81a309ce116c135815903aa09bc01581cf183217cc098434d89fa17bc6c0824b0636089c1e8822d106d0cbe1b1832f173a0d346bd8d7d03ae1112197c4e706e237f41978d7b088a11860ea826f0056073c60c81310be60dea197c4ed09fa3604125802b0456306402d8289071221a2059c4ed08c212d46fe84b3065e0e1405944b5880a164a1a6c4b309da13f43a583770c361854264874c825b0c3409686cb00c212d4326834d1afe20b46c0434d8d9e0c34365802b069912d6030812d096a0e5c58a44b5861a1b2c36787a3061a1b2c36784b5186a30cc5a4862d846a15f225ac1ed004e1acc55a448f882e197c2ba84610126102c247412d80c204b41ca8d7a825b1b3c0158c31159204b40f481cf03aa19da247c4b5091e186c316861485d30ba4641462989da18a229cc5391c42096a313c4c115a91636004816c8653010c1a78328817f15cc05f44af8492313a249c4af0b9502fe20780bf01250856125821486530044194833a842b05fc0d08af2823b068c0bf4103834220c2048c091023a040c66f8627199617ec62a4103842a02442498ccb0206336c430811c82072bbc1a3858d0631024608e8ce10c66337c1ed8091098e332a048c11d0c66337c1ed82150122214c009850709e2040c287833f025118ce08e8ce1042a124c66583fb10b220240484493842a1f8404842159962124c10a8cdf18aa189c66585fb0239085666e879d105e332c319821519b518ce3ce8632905f1e744118cdb19ba1b6c1a58aee8b4f1414129801d0b4e381a3cec11d033631543ce8ccb105e190466d482f8122141462a811d0bc613d4297833f02891e764118cdb03562bba319caef068e0c641e8815b045a1de2313c11d01221414009879c892732c46708cdd0926337c319811c89273384249811d02ce2db43138ccb10762bba313c6870121124e577819b0af202440d58cdb0c4e140408e882f19c615b441d88a91995018e24987cf03d2091433a864f06f2018a41dc3fb0cf520be08e882f0122193c33d82450f9e332a270c4e104510b0e2eb8780812332f457788410586337c0488cdb10761f22048c11d15de02441838cca812313dc2188b6d012200440138be88587210408e82c315de214466d885d199621863208c5490bb)) (q (ReplayFast.packedGroup 6 0x63c02387b918fa0b84198c33103d219d41bc81571bfa314422082910cf10cc60e982890cf23714220810d18f50b860308c7e808f00b40c780690f720004283804703da05ec1bf8385025a15bc2a3850700020fda0f6c507006b05a401a817a808f00b40c7850700d200040b4817b10260dfc02380610a31063e0348c73005a1ee464a802d0156018c0cd800916ba059c64840ab815e325a034c02d0f720004055825d031e01a4013802b172e331c15c8463098a101444583c880d309340f6863b04560a240e881d303d2083c33a81fd00d20b7c17087d083db01840f684c5005633220f6c061000205ec1bf83850056332423185d303431f0424a83a1008610141e4418f9aa209342688d53015f116c25740ab805a000428380ab015e063c081816902f6204c1bf81a1008f118c2e9804701f10686000850702f60dfc1c2812d0ade00ac3dc868f19f5063e2838001005605ec1bf8385025a15bc0c784630ba61f04023c495008e0dda0c7c0010d1e33f2096c39f080a18bc0c78042815f00b405587b9015e040c01380091761040e3ec80630512066c28640af804e00245d940ab8aea01841cf840b005602444218465015e1f02016c0ab005a040c23f812d03da1b140d043298f4e31b20d0c181049602a4636412d81de00ac1948cac820702ac0168103025a068419880a9072e0b14568433197a202a4609824d0fb2089c148823517ca142c60841a1982a2f843d08ad2825b02ac016812d03420cc407743c783da37840be824b09710cc62e9836708c637f419886bd079106861e381a1005631420d0c1ed02fa06840158ad4878f1b1429280a98a06103c2b98093078e0f2c22a8361066a2134054452580561ca466382270c9e08d41f9867f19890ca62318328825b02ac0168103025914660158c5c825b04b423180ef065337f42598331070a0f241f28328825b009c0158cc916f22bec0d0815903aa074409685c30515142e231810c89e31dac29540ab805a004c077402d805a02ac26bcb7f004e2fe2055c4d717aa135c45680aa89af00b4456848f18120924254c79f158d123e01386c5171900b6456802d17f234040cec6c518c500b6456802d17aa02ae63985b115b900b601788ad0206123c60489b5136230bc1248227045605fc148828f005a0674055448f820622b4247802b012212a4050448f891e135c3628d5089af0934268c64f1bc2089c1f98235096f19fc6a7448f9aa61e8459444178ae6348a081c103082e0fac24741038206116c24ec05b01210cae24e8e02820701844568103065612da081cc0902062fe225bc061095f00ac04844a9881e140c1d240a1821e0c2c0398133009e211c0ee80a0838f05d40e38176867b08e419e44a18c3e0f3c220860689332f7c125879f15790eb632e866e874b1d541b983ad074a0cd2244c24d0c76176223dc68f18951166005882885b3006427942118026084427f81b5032a0b6427b85bd04b609ec332439b8ad60e6a05fc4fd017d039e073878e854f139c153444d85061342222c4ff0dfd0bc617b82f0884f15cc3f442118a0213c2001c0030421008e0aa8022873713dc3b7439189f21a5a028c40500a1098609283a70722132c38540c18ad2149400984ff09d215bc13086ff061e001c1cd840b08b2030425d8e5907910e6e021844d073109861b2826103721f3a1ccc1130f810ca6021844d079212443e042c3899a167a112c3790fed008e08182c3004600fc1128d930aea0ca41cac14d16410ca62ba8d7100221fa46ce824b0db207542ad42c3807e14ec16183290aea053456e4329858614ec081803f19021ab422d81ff16b90b0e29d8225007e3232112c395004600fc647803f013e024437a81e91ca907fe0148090804707fc01181ad03aa1bd40f4845b044a1acc1548b2c844b07fc01186f503d21acc0c0824915ca144c57141ff80460a7437a81ad09ea07a422d803f044a1acc58f895b12ae07fc16142258ada1f9424441ff81b617f41cd844707a21eb435f4041844a03a4020405189fe102c19440238046014401f80910aea053418e80291566002456e824909323a0c3bd414d888a19ea011c03f0122040c0a6805100b229cc5388b1f03420d1c33d80290ea2008c0108273062e0e64250842708f61e240ff86b289331b640ea866b02b2068459242c385860e5c593414d80a200fc0488029029a126414481d303d21acc59285131645126601484990452371411684af164912665598307175d053624c84a904523734115822d048a002425b8b2709fa178c3bc869f029912de0d084b5868e05b2257c1a1068e1632254c3971565126614481d103a607540f4878a810f00f40434051807e0244081802900a212261cb8b1280a31ab42858051173511de13786ab0ac1117e0138b9a85870fec1258dcd0b6a0a2431482c28657043c232882b065612dc0584447801202c4438841f08820b7c1df863507a20bca1cdc31b06320ef41cd83be883f1fd43fe80b08737126423b841f0736111a028c051046a135c559442b853a1bd4058887108be1622081c03f020602440bc829d0dea06b4215820f03fa0b7c43842cb853a1bd416581ac88b71dc4415444587e61a4413944398cfe0fcc33d43718ca600721a6c4890c2d089627e8224824f077400e4103807e00ac1cb8ac681f70cfc01040df8616) (ReplayFast.packedGroup 6 0x3ac05682e10f5a022c242846882470ff41458d23001e07dc26083790d2a349468f813502461ce412d41a198c6054625283fd061a0b1c0a882c90fde21d415b4151894a027c18e841902a209840d08799196d05460a882d30a510ade68284a71a1109762bd82b682a3097434983fd04560a240e981e903f206041738d0b02a23432194c0a703cf1c440f381d305de0a7a174c2c9058e340a170c1f7015a0a543a280fc85a70de426042cd89a6132c23442bf85d60bdc0fe865c838312b40e0846c856b0df45fc428b84ba348c1fe8d250247093418e84190c761f6445b82890245098610a832e843f2fd40138b7a84231ed419041ed802a03ba00bc017079d068662782c71959054e1a3831e827701340378870823b17bc10f40f188fa1a94265852281cb0b74069c3e5056902ce3fb837901ca0ea2057c349063d02a62f5801c814302ec3ff80b4810b027c63940518a0e1d3a022c7910de231d2016c02d0022109c022404785d21912022c02d00220c2c6ea8051008e01140508c950492348c3cf8b26808b0144023802d002202a41c3888300ae184422a8157010a0d9c1d88377008a07ec42540a9808e325402380510492367408e8d2280a300b4008830b1baa011c01680af1a1635441c3806102ae35b40288cc704ca35aa023c2c5008e00b405480a109fe00440598c72808f0b1406980468127002c6f740478152011c078824d0142024c68085b70d860fcc25b40f189fe00b400880b383ee14e438f40a9858a00b405780a9016600b463f8011061603c46ea8c5e824b0dac37b40f1866231ca05fc24d044e19f445a40b3805a00441858dd5005a02bc126822704560a240e881d303aa02fc0ea822d005a00441858e7f0e220bd415f80b30a9e03c468282351ac103c637b867706d62dea069c30b005a00446ea40bf9abe341c33b8b0a816715bc1f5838f084102be283869c81530b14016872500c231cc016872500c215d41268d4b1a9a08ac14481d103a607540f4855709b21ac429f404789fe00b40088575008d0286109802c812718ec6a94047808e1f9a028c051005a00441c380570c220d840598455010a0ec416e840507c60cdc21e82a680a31b3c016404788960142016c093015200b402380bf179a04941638be4805b011c092802d052202845ef8dcd17a1028614887d9058e304a016c047024a00b40508c15189a092c38987aa808f024c01580bf008e02a40578c5b0d8a331a057c02b017e011c05787a718a102be01580bf0142011c01686c5015d02fe049802d08c6174c38c8157096610c41c286890f8102be05381e10157009c5b440478056024c05480a1005a05a41998211008e07a41bc80ab06660de40b481e90026141c01a8cf11c7e33da055ccf31c7e33e2053c1cf03a20b4c203828a8143018404940478026011c049c093014230b42b98bd50f72103c016839f1812092456387c9184e13dc3a140a181262f5404980a1058a3022050c093014230bc126802d07060db409640a181260934016845b01220284604871300b502862ba8093005a0c2c28380130706034c3338c27158e054c615834b07e6029a049c0ab0276028405780f1063a06843958c950ae602fc04983cb0e1e324c648844107a237843f182230b0d06863d380a0815702ac09dc6c5014300b4078838318e603c4016838309ee13fc09d840f0f720e940138b8d014212ba09dcd51049a123c113800b03c21aba078c31d027603c439581a10ae6323c1e583d101c62b720d0c13b192a03c616380f082771e9c078c0f10276352c6a8840f0ae60f2c1e8818f81c62c1209dc02d0ad2004c0138459176103c605780f1024a31cc6a58d4f0912354a096c0130a0e0982092c7e1005903c6057802d0ade03c46398d530c760934327822707e608b42d985d709420292078c02d0a0e03c2081c2651a9d03061bf834f097d011e262804680d3017c02e8674808f118c2e9833309660e140d0402d805a011c0348bcf058e2fd428387b918062fe40308c0500021f64144829117c605a40bd8463102603fa034c047005a01a45ea80c10f721262060c0c10f722f7a060c0c117a2000428380630336056c11a8bdd0ade0e2c38e40c180c22f82034c2c700d2011c01687b90182304c28387b900021a3c624810d0cfe0d4c2cd40c1849a0304327822704560fcc11a82910206141c2628be48207000419d8e510fce0e9c1c2856f07f220445f840c180c2000460a850702f60dfc1c2812d0ade11ea034c047005a1ee4616824d00d212a460440698f7230b40348103185d01a628387b9099e141c616824d000208ac3478289185600240e884f50b1e191a023c02d008e01a406081250f720ca2092c1250f7231b2092c12518be00040f6412580c231ba060cc6300d30b1c03487b90002063c0928d0b0a0e05a40bd81e906f20dfc1c2802b025a32dc0608d311c7e34da092c30b049a00ac32787d907e60a240138125195a2dec0e8872f0ba5049631d80610a0e018c08f8125074e0ed41bc8385059a19d41fc806700ba0f2438b84630275063e0308d0d0a0e05a40bd81e906f20dfc1c2802b025a32e40608d331c7e34e2034c0690d8a3402034c7b91a4609340578d250056193c031809107e6066c1cf811f0ade030419f8d210fa6347a023c02d008e01a43dc83c680d31b14023c02d00d2)))) (q (q (q (ReplayFast.packedGroup 6 0x7c28e8ba2804b007c08480248043008400f8027173a08941944021803e04240128035061a009c5cf834b0a3a06ac5d186d5019a025c0108069174900d60138ab0804b009c5d3401f8212007c0128035185e004c283821d09ea00ec08381408077004c1858c2d00c639fc0cd8b4702ce30a201acac7184e0cb46144025804a004c283802d007630e401a8101186d00ee0098507007600d40808013111e2d440288c490a0e05ec1c2816903e207d406082a1188a14d4305801d0086067c08d842d01721d9c19f811f07e610a42a583b717e500ee02880130a0e05ec0b48c4b111e13d45a982a1188e0dac0eb831700920562012c0130a0e00b40b4817b03d20de40128c311c7e30ca012c507002605ec1c2837f06f205a439081e900a200ec01a806701f6009461e8bd9056a027c021834f17d90096047834b0356052c0a4802481f7250c0478aca80cf30fc4e6808e8077004c283817b06f205a40f4803a80670d2c01080330ded00ee6208e3f188d007e084803b00ce007c0168013061639fc02fc0271751007e02f80fb00a2004c185801f004e39fc00981070a0e2ebc27a81418ce615ac2f184450f8610440db859d047e169a00fc0130616009c73f8987003e2ec207dc013061639fc0138bb281a30ffc33440678076017c0138013061639fc5d5832d1759017e009830b1cfe01760138ab28077042401d805d0026141c02f8035004e223c01681011771017e009802d004e223c5dd405d807604240a0401f8026141c31d806307ee066c1178233003e0de402f80fb097d007e2a9854d00ce01740f782010bbe007c010826701a1050602880c10026141c0b4817b03ea07c41c28313006a009c080888f179205045bb809f16c90c4e283801302f60e140b481f103ea01440608027111e2f2c0158b7902830a8429a860b0e8e007402181cb057a114407e41018a0e004c0bd838502d207c40fa80c107c2041c19580430efa007201dc1090075023e009850707ee1b34117823307ae0f4c2a885530cae040201dc03b011e009c009888f005a2eda047c027005a141c009817b06f205a40f4888f066d00ee0a08013111e0c4c0138bbd0026141c013834b03560c641fb83d70466008437b8677011e00ea1a7c451073105060b481e90a0e004c0bd8379004e38fc28e88ad069e00d4261888f06162efc0a08096869f223c5e14313869e2cec283801302f60de40b481e906260fdc11782330aa2154c32b855f0aba18f431f83528627004c283830b166e147401a83131666025c59a435392ce1e0c366434f8a0e004c0bd837902d207a40138e3f111e2ada19bce3f17690cc623386fb0d1a03f2197c02706510426084832f1a1e01841308d11087e32ba197c32f17f200b45fd826107762f8a197c30b00260cbc73f802716fd0cbe00980ef00120984013802b16cd0c160138622843b141c3a78c2a825b14042c541098212087409642d3847e0c12096c2d3065e0c2c0098e7f0a0e0144198809f025a05a40bd826103d20de45ba80df1c2e2dcc71f8140825b02445d781ad0dea037c35f812d0b8a0eda198c30b002639fc5ae8261167a00ac5aa432f8616004c73f8ba91692098431142d385a60cbc04f833104c214746698aed0cc2333c1968cd0866302442158b9a865f32041308bd30056314a194c02b16d50b4e60c8b9d085600ac666421d82120874169832904c2009c028832f013e2fc43308bef0bc22fb2197c02917d50ca60138c2500a2027c615809101be06b46148c2703aa209a169c2d3004e01445ee866117b617845ec42d3804e2b1c0288c2b01be30a40928c26843b009c60c8c170a3a307c3308199958a306c0928c1c8213042401680610bfd042622d80610121022e0e48d0e807b003c0fb808b039e1974063839d007a1bd4084829b010506563ec8d8083230fec1fe8b648117064400781f7018e39fc0458199032a20040fb800f0106159c10e82d30d29021e0438d10832303ac004819085df02f42428482827b04f434a408b83ee003c28081090cba022a174c4f10a59047627a811c829f13940a742e7868a0d1c59042e18fee1d4459542d3899a04f215bc19b0da90ad628186630f99085e18e82248393072404380610aea085a106c2bf065107260e482b5056e08345fc42b7810e0c741128751158200ac57442b586f20df415a8361078a2b02106c15315fd06460fb81910759072604381c9041a318c57f8347029a030c20b420d807212941a3820c83930724276835a85170dbc40c41c98392085e0a68afe8323042414c81f7039e0bf410b878d0321096e23183cc844b118c0ab85d309660e4c26487d50b550726007810903ee0d6c32e84c50a02022e14f82ed05de07240c14087810e022c5fd837d0ea22c02045c08701160ad42608c6282a3091416b408b810e129404581510981022e04584c083430f6c3f54151861a0de41be83611bfa0d9c22088551b962ff42538c00826b0d8c6fe84b310420e4a091cc050cea300a045c37906fa37f460184410d15021e04581231a3a00fc681881b0fb6349c11281f70cba073c00780868247022c6968c6502460ba4695412398ca02b62018668811705440d0809f0122022c37a81e9053a042472a8d00811705440d0809f01220ff4320887502460ff468f8d210c5613f42f1808b1a0209243c0408b83ee) (ReplayFast.packedGroup 6 0x190c09c4141858e3212052c53f0a2e187c2eb80a4827f35d46b981a1173504e61a6861c825b0394096831503b60ac43ba8188825f04bc0be412d81ca13dc20e8123003a04fc14d812d0282074c0f481390d0213dc21882c716ca00a462d414181ca13dc20e8123003a04fc006811e827f0a6c0068571108a190c30e87df0c2e0b04177413988ce1bec2e484b3072612ec26485aa825b1074072812302620dc2093c2c7190d048e0ed81bb1079047609c811c804b0c14012401b8036073a02ec05d158d047e2ea8740823b117414c80fe8237074c0ed82990039042626d811c820f00b4102410180120bca07dc03d1a0500160aa800481cb06f419e403d807a007a033c01f08fe039403381c9003e340c36280cc816f132416140678392007c0808cff01f6340410f801f057e00244478c5f013e32b415c8067021e203c1f68299016e0c9c06b8127009903ee080801f039233fc6848d0107b609b41c280fb0056223c65687bd06be203a080c10703920402083c11b020e0c2c25386c50211046e16382c518d9041e083803f01ca007c69083db08461fec165407386160c6c18c83bd06ce0cfc1f980730669041e0ce8107058e31ba083c1c9020e1cb41248c6b18d2372c26e80270882313c5ab83a31bf904266338c690f8a2b5a083c2c718c104063628c6081f7007c10f40e5805a0ee400f81c919fe039401f8d1b01f6346412d8caf052208ac12480cc81f700b41628cfe81cb07240168d0e819b31940168c60815313341bb40498152306201dc20b15bd00d601587b2803f007c0e48005806a01242b780050076007c28580c1829a2b1a024c03b003e03ec5638c25068e05145ea403b806a00ec060801e8077007c01d804902a62c7a024c153019900ee01a801f04160c342bc803b06fa0b84181806515bd00ee186803b094e16fc1ba8ae6807716fc2cb8ae0806b039400f8005006a00ec0808049046a05e44ad895708b62ca41be8dc5044e0a24147828d02ba056c0ea820304c62c8c0e6813f030d040601a8049164900ee01d80e5806a0bec61540cd8e7a2b7201dc2fb003e00d46cb873d192500d6002801f042e007c08082fb003e001401a803b0093054c00f403b965a19b401083d110ee2b9201ac20b004e2aea018c0e50799001600f8031000a01240484005806200ec00f8035019a00140968ac718521c146134005800a30ac02d8bd50d8630b42b9850505b1033601a8031003e04042b7812d0199040617d820b159d00d60188035003e00c407dc0a90b7e082c55e40a984162b22018c01f005602440548031018319fc1f987c68063030411a8039068e2b5457a87f10f8e0b9457c83f3006102a6054837d063e0d1c31340a981520c7a066c14d04220d1456540c184162bda054c34715e100ee00f803b01220124013820b111e2ab2024c20b157d00ee01d805b0092018e1878e7e809300ec0158035806a1e9201dc30d005200ac00f8e7f04162aa201ac09f17a900961718bea803f007c0128d0f004a007c01a8d11044a007c0128bf7005632ba01ac01f004a2fdc21f8caf00760004630802716fa043c336880f00ce345401a836705120a640ea81cb03ba007442487d91a26346428081b904a6064a01dc30d1cfe009c5be40258d0e009400f810909ae00ec283801302f60de40b481e917fe048c71f810117f900ee0138b850a0e004c0bd837902d207a471f8675170604045c34025803e042460280271711008600482f307661fd200fc01f0042305c012801f044a007c0108109004a2b146118be7052200ec5e98c1d0fb2308428285730e3a0064096832d183500ee2938be6804b007c0108c170212007c0108c19184601240128063007500965a2830d17a60344610802505f6307a024c2bb18310096253819880430094010801f08be00240158091021e02a402480b98ade0fac1044049821e0024024846f093d02a611682350fea0fac6ba409788d21354243816480d3138c0cb4025803e00846b7845f00122c4c0158091021e009411682350fea107c6ba83d1052a0a64071831b1ae20d9c0278133040e086429a801c804b007c6b78025039e07c424f402584520a2422381d280430094010801f00d1005e2b780170e61023e31b842080d304b4112808f012e00ac034409780562bb2047c02b19a10086084801f00420094015830d0012018c666866d021e00d464181dd00ce0a2414c8229003a08b41808195012e094c2f3847080cf074c058887108ba1622031c06700120c34031830d19a22bb46298069094e034466a4069865a333a033c30d1b06335c0048063821e00d4237822d06021fd421d83d104da01cc32d84bd1049014607c87d50f81012617e8796804b042400f8021004a0124015830d044a334c73f8c53046a14043f88cd50ae60f3422a88351b8a0a240e981d109be06340fa81e301521732024c021005600ee00f803b199a1d8c004810f08de00d201dc01f0a3a334c004810f006a11bc11683010fea10ec1ea40358ebe073a012c109003e0094015801f021200ec0248035046a0d5c12c8225199e334457686a30c4206ac444881d033e09f412140498ec601aa01dc51d006b361c6c5832d163100966c8851d1b0600ac1128cd68043007c0138021061a00d42538ba5025a2e7401280d116b500d600f802b16d600d41128b9c806b)) (q (ReplayFast.packedGroup 6 0x5ec04680a189ee0632046c431006b017401c8179006a02340068311014e0afc0ed816b008e0bb411b408d806a028402e800d09ee0c44163808c81430174006803509ee13e427484e7062200e40bc80cf05da0bf411c81fd03a60284396815101e1028614383d90141033e0a284f90072046c0f48181048a033c28e80a481e30b1c1258140819f13dc27c84e909ce06bc2f880f0806b033c097841d00ba00341888039008e08b4163803504522f841488bcc819f0174006831101e6033c072811c81e70174185800d000e0c440bc824f03b6033c176823903fa05d40e98283017602d424880f306c612cc2cc40cf883a046c0f480cf0f2a0622067c05d06160034003824f03b6107400e811b05be072c07f844103d2033c01c85770eb60442067c05d001a107401c81790a06033c08282ed0e1208e40ba8277086e0a0c05d80b50142124408384090cb2173a08ec00d0e860232082c179001a04140e3822d0dd205e40068039019e10740b2801d023607a416f838d022104160068039083a041402e8179019e048c00e8299023a05d40cd817d03d2046a08ec22d024604742c285d70cca066c0af85a902f90476006874319250416006841d02f200e402e80cf0a060c2c003871d0236093c0f481db039617c400e811d10020b7c07b80ff022611040828111801a05f43a18dcb194206a45724105801a041433285cf02be102406c80a0820b140c2dd85e900860dfc3db405d80ba00e40bc8105022213dc0ca817e822310c40884047808e1dda088c41d022201740a7412f801a08e422681748223041402e80390546052c0068189089a0034120811103b209a41b14105820a003409781e1009a02642758dc7039d02660f0800d021e026420e86d106b904be02e812f02ff13e40a5414f858e0b1464a412f820a0034097841d00ba05b411c8175033617540bf413f883a039409f412f883a0034082805d007205e4186816d047203940ba850903360a0c27980bb016a15dc1f6849106f637f4079812e820b00e40bc810509ee061c0a7819583c2063606e82a2830f053c0bdc1e1009a04cc29881ce829f041427c805d02970b1c1628ca9194e06845b2414583be1eba08fc22d02d60a92088c6f91ba610b438084cd095a184a082c00d00ba05e400a80ef023d017601c800d02f20174067817b028a13dc088814f03f204140f9814b0261053e00684f70d52073c0e981e1053e0b443fc8776822301740068179007205ec0a284eb000e13dc27484e7019e0444176818d00fe01ec0c3887101fe03dc245819506b211a40a784db082a172a0cac4cb0956124a0c6c05d02f605e401c8145001a044427b80cf03a6061e17684e909ce061c13d827901760284265842f0f0d061e27484e70ff20b5c2f680a082230034088816c828b0034067809302ea05dc20e81450eee113409885f103a6097c1848e02828b10740068175028a05b20bdc23900ba08f40988173845a13820b6c1310237046c0e7413f8262048c1f3801c80bb0174275813e820b0bd414f886b0eee041413c84708297077c2ee413f801a05e46ff405d82f200e409f80cf0126052c02e414585da0a14141827701760284265842f06b2173a09fc039048208e409f84e709d213dc0b580f1839e07440f486ef01e104fe0a582410862017609f814502a601720b2c1db1c6a05ca0adccd3013e3222078c0f105ad052e0bc800d03d9052664584b515cd033e1208189062a13e4006856b0736033a06ec00d05ee0bd411e81e50bb9033e0e38391050a0372023c0cf03b100e601c8061008d029612486f2808f0034052803908b6011c01681ff173504b627b82c715c1011e0068047014b078443581cf051207a42c04047807215d422d809100520534559404587d61ec201cc0470072011202fc05f184901160bc80450e59016e5eb802716bd00e601c830b108a011c02d81e103f6326c64c87c515bd016e02380390a060c2c2b884f3001a0c4401282c7059e3232023c039001a05e4052805b008e04b40f0886b0462073c14481fd0f760bc2096c2c7025a0b140a0cca315ce1f14653412d87120b3c01a8bdb0fe61f145ec4047889e0c2c44180110d6a0e1c360804680b700e4052800d02aa0c4402d842b0862024404f8c8f15ba0524328405b801a0c4409685d500b602446f186f4827306a41a5816c811b0234647412d861605e4281827100b6024437a81ad041e077c09c81fc811b2d7456e808d17a9029627b843109fe039427b80a50d9e1074091801d0536074c16f860d058e00d459e80291799029627b830b001a211408f4039807202946b78039014a320c1248713173a00a40ad8ccc814b00e40968141014a07843b981fb08d6038c56d40a5801a00e40968141029615b427c83150312090420e81d503361c0c0b280a51ae5052e1638c8916b606846434039829605ec1a2803903c207ec64d85db15bd00e60bd83450296061c01c8d94830f052c0bd855708c2179455a417b825a052c6c98c9904921c4c5da802902b633920a5c12d001a052c2b684f90ee60c540c48241083a07540cd85370e0605942b68c91014a323a0b2c0d90eee056e14e8330814b155c052414b825a052c163815b0bee32920adc5f70f8a2b920a5c14b058e0a020a5cc8f0bf6366a0a4c3db01c505165a38c29034230aa09cc5710536) (ReplayFast.packedGroup 6 0xea061c0c31822006c29080668187030c60f812b8fc2007a061c0c307ba30d2061cbdd159e0d1c0618c490ae60532032c1d1025610940b84039981200b46038039182604e42318bd10ec2019209cc0391826030460a8be50efe2f4201ccc0f000a019c01c8c0d0ae6030409c803b182104e60608c15005a301c31083a906ce0dac5a18c0903c221ba097cac501c6306a060c02d00c2305c0308575018104b600f81b5184e066c36d8349158d049e218803c824b34f46e58d42824709fc141817481bb0ddc06e411d8b4a0412088c51f0f95041e0f08856820b051c082403f803600fa082c2ff052e1aaa079c30f09fa1c6a078c01b039103be2e4829d0dea204c30640e581ca31c4639802d18ea03bc28e8c7a81df00343b9831116b2009c5e840e58156317a06ec36310e60d82069c36f01a609ac16e840c80a710041b1400580a602ac1648004817f00ac66040ab80d6014c05580e501ba037c07880bf181203bc21584ae81e31ab405f80ef9a9e1c1c1ed831a81bb03bc6048027171a037425740ef80221ab46a68503171a18b46a7832506720cfc3b340e58156032206ec02d0012043c05b80970f7902fe0168d488157014c035830b0156129c029806b0a061b3c15f80dd0d9e055428e8c11004e2e54447802b017e331206ec6cf005a05546ab8c0b1ab208d42be8b8f111e00ac65f80bf80420ae440784cb109a0d7c3de40ab80a601ac28186cf005a0554055826101ba00b407280bf092e0cb466140e5805a02fc66040dd9816036e0158cbe815701ac05580db0a3a35846b3832d1619036e03580ab00a6140c36780dd01b600bc07285e1004e303206dc0db17262e441968aae81b700b415c80bf01b50376281856b0e3a132c20488350b71036e6618cc1065a125a05fc0db013e125c63b832d18f102ae0168d571aaa0cb4583406b80a602ac05f8d3b0ae2037417d8d4f0bc613d4035822d0b420f441398b0481bb353469d8d4b0e0a2c1205fc0ab017e05540308d3d04c2033a05fc30d00a602ac06e84a700c202fc03540ab80a602ac69d8d411a8e0c3434d8d3f094e350c28e8d3d04b6099465d40ed9aae16fc63c40bf846a02fa055c0ab019203761058597161103266a68d4b015b0cb458240ab80a602ac056806b046a353c05fcd590b7e31ea056c56b0bc613d4035822d0eda171c3bc80d503a102ae2b984fd0b16053417d8b0c80a702ac0298155007a35440168d4918e61fc411980dc80a7014c0aa803d01563542029c0ab01da055401e80531a7a31c43ec86c30512350c0e8867f0ade0fac0ea83f3160619dc34280be80a7055401e8053001201ac11a8c731a92353c12680c880a731cc3f887d9049a100c05680650dba08cc0658b8d0052014a076c155007a02ac69d8c730d16131c23a83fb01a21fc43ec824d046603b2072cc0f004e2e4a055c0ab01ca055401e8d69161e31f4077822d00d503be0168d5b013e331c0168d5b065a07146b183d104261fd46098027172d03960aa803d005a03946ab82fb00d635641168b07065a35541098c0b005632fc0138b8f05720fb43fa40e580d608d40aa803d01ca359c0778b0c81cb055401e822d01e208cc07980e481ff201439a40f381de2b62078c6c907fe20e43ec824d116a0f4422082890b6e175c1b18639084209743f640ef846608b407780dd01e103b6076829281e32f440e2802b004e0f4462887f516b103be1098057088220e41968c7681cb31e406ec0d1013e1b241ff87d9049a0f5c14940c987d6100c06440ab82aa00f40558d4504162c3a055c155007a02ac0aa803d05f601ac06e8d3d1a86018433f810d1a8e0fcc220864f044619e206ec155007a082c5838061162202b456c40ab86ea35042898d4300d608b405581c507a21fd4067ccbb016b027c63840ab97161fac2f0836b03ae059c3b383d11a7e150c2a0819b067e13d430f85550a5a13b42d140a183561b546074099813202ac5f2409980520f0a028c10f08c6014204ac10f001202e2046c06f01361a0c07c406d86c20d8c224837a80bf10c427b80dc80b70a742e484670dea1d2c09a81f90129011e2748430806b06445d14033835200ca00dc05b008e0034163801b09ee00d4016805f190a04e456d405f89d200d4419814d0259011e218800d0e86017c02d8035005a011c0938c8515b604945ad4047806a00343a1802d008e08e4097817503360a0c41880bb02920f4412d82e70631017e20e805b01ca04c402f809300da1e1202fc0e500b6011e006841d0262017c0b9804680bf10740b6405d805a089202dc03502f20034022c02d061e37fa01dc3eb062a062408680450ade058c15e885e80730c3c2514035806a078402d803902f202842188035811a01740068311006a00ec02f408d801a0174188800d006a1d0c64d8c8316be1a8456f405d80b600d4012405b801a016c0f0877302f6043c09980990036374c05a843b1c3d016e006803500ba0c44163805a80bb017401a805f858e323200dc16b0472006a02ec05d006a00ee0aa82c70076145202ec035001a017c09f805d02f202340ba81c7050602ec1e883190ea6364a046c41d047205b202fc05d006a017a02ec41d006a00340bc80ef002a05b409f823902ea017414180bb07a20c643f587531b51017655a820b173900d602e800d062200e40bc803503c2))) (q (q (ReplayFast.packedGroup 6 0xb460d802b199d0146028803709f213dc0aa805b00de33bc04f864a80df00dc028851d00b7147c27b8c3100563392028c597006e13e4037805b00a21f846c54051806e13e4028815a80b713e402d8dac80df00dc037851d0fc235f2037c51d00b700dc0aa851500a30ccc35b8168806f006c02d806f00e600dc69e801b09f201ac1ed8748806f01cc037801b09f201ac1a2803707b603b4028804d0bca2e3a039c06f003613e403584f71aaa330432a80511ac901be02d801b09ee13a40378d3f029a2c22037c06100b6006c027805f89d202ca02dc05f09ce1b3c028805a80bf006c27386cf0131016e0f080a680a3006c27c806b09ee139c03080510d9e00e424b80db07b6038c05f4051803613dc27c806b00c201442cb851d1aa9014665d80b51a79013e65d804d00522e2a026c05f03c20a8a023c7bb02e1007e01083b900b6003400f80e7008e0d8c2208125077e09041e8808f0175011e00f81df009a12cc02385990396044c216811b0472374a026c021001a0ee42208451024a0efc1bb824103120f4426d80d90175011e25980fd0226166200fc30d039e011c27c806b07b60efc2208dfd003e37545c5807f0205011e186824f1ba90116363852a8043007c010810f001201140808301008e10ac37a826f053a04c405888710476114c03a83f1009e136c1b94047808a0c041168101003e011c3568051091a01340994051803e021400f8045008e1ab4180822d009b07540f0815d0115011e0228101003e0084087800908e602dc04a4045803e00840878009008a10ac05b80970f8101163568051008a011c0ee863700e6008402686f5053a11dc058887104fe035c220845300f61fd437e80c91cfe0f442b684ef0ba201bc27d8023077e021a037c6eb0dca088c373404d808e078c0ee801f0042043c004804d07a21fd4085827f059a007414c80b0809b1ab40288045008e07740df81d5003e00840878009009a1104166810b090a11a42668373009e01f4045831902b212c41df8d550d722caa026c6ad00a2011402381dd037e078c0ea8637003e043c00480b101f20a640e58137003a09fc06b87f501aa013423c804f013601bc03b8043043639fc1f7854901160c640ac84b10da5013635680090112013c026860300860ebc29940898d5a026c03783551cfe13bc275852e80fb18dc01082cd06aa08842994047803e043c004804680a3007c087800903c2011e099804706e60136269848d021501160878009007a03ac0a381e1032d007e0878045003e02c407c8dfd05aa170200fc04508ba007c07a858903a5007e4388299076e0114447804d039e07540f081dd00ce007c00e80150572035c06f404d90e201140e5804d0a6204ca022c215111e00840878009101e011425e805110e202240388e4280a301ec22b81d28043043c00488290042118c028804581f201f46fe40218012043c414802107d20f94022808d009e0d9c35e40df8ce20c02042c133008e0dca022c009008a002400f802107ca0fa408780b700860784023c04d076204ca010c009008e0084042810f0171011e08781e10bf2011c099873b082503263fa85110601025623487c080431fd4080827f061e39fc04a80211c260abc09d40ad8a3a01aa042c021021e1fd417582af01bd01ce08782db04ae09e413a830080d700bc0028d09010a350c586806b172a002c023880d00e502161058b0c80e735846b380ab1a1210c40f0811f056e05ba035cb0d1ace1a846a180ab1a1200340d38102805f00bc0358d48805f01cc017812a80e703dc1ed8d4f1a962c1407180c91a0213e41e8800d048202ec09181c6805f00bc0568d4e805f01cc6a4802d005e34ea039c15500e6048469d407387b6003427f808501220c4401c802700e62e32095c0ab1a0101ae0168d3b160a0d1c18e812b1a920c641ed806b1a9d04ae582802f0872353a090cd01160a02b41838d4e805f00bc2ba814d160900be6a9802f1a99040e0138038815b01ac0068773171a009c188803880d734ec056806b1a0102b658287731a9a1a845c6402f805e352c09080ad1a0100be081802f0631040e01681031a7500be0168d3b07a200bc081c347160900be0178707062d00be2bc802f1a020c5c1b3810301221fd434c8132805f13dc0178756824318840168d3b1a960d142f28b8d01ee0f4409585831aa215cc090412b801a08b42bf851b03361cfa07bc18f1a95037e07e85af01ed034e0e48cfe80930124095801f09f2030c27b83db0a1e0ab40974049803e13dc5648c310dee050c612873300260122050c4db06ca04a201ccc0901be301c06985030072302c1868ac30a3a030c2538271181a028403340df84162b0a069cc130072302c56180df063a039442783ff10ea030c0698c0d0dee03441b386fb1829037e01c8c0b1076301a069cac30072302c1ff867b180e037c0688c14818304b401480c1018619fc1f9803b003e00e42b7814d06460de455482c7058a0d840698bde8183030417d8066818304e4060820b15a504e63108579001a006c01c82910eca09443f18609048a08b422086390c76192409c81d502ee05bc27384e903660f3c35283f30fde30fa09cc1c30e4d04b60608c2f052204e40618dc50c42019c00d800d04a200e4116812d02de19240ea87bf184d04e601d801f0072218c5ea403b8182) (ReplayFast.packedGroup 6 0x15c55e4017800200a41f983bd07ae0f4c1e0802700462ca42218019164615641b486de802b004c00080150052009c00b832106460ef41e083430682126c1eb801995ba255c4ad824910c61da4065401787fa2b7400ac001061a0b1c28e8597058a2b9c57084a715c9004e00082c715550036563802b0019000e009800f0002006c0018067002a220c10983670dee006200ac015002e004c00780010036000c033831100120f6c1858d2116fe00cc012862b1a3e007c27f8e171a4a0a346e6801c804b07ac1238180803f000400d8013001e019c188800916fe34845138a230066347c00f81a5102e007200fc01b106200764118d22802f000c009800f0002006c03380e3002e084c00cc2c718cd005e000801b002a038c009800f00ce00440398d1e802b000c0028001003634740028013001e000400d808100cd004e000801b00060722007c00100360b1c0078c608017001458f400785660a8a002c0010036004c0e480150026082c00c8005000e002c17d8af68017082c01482fb1575001e0ab85d308c60de41b3832306360fcc2d64005802a005c2318019002600042cb820b058e001c005819f000a13d45704019802a006400b846308aa000401f80130cfe00241f9832306f20d841b7826b086a1c54169818a80330bec010801d002a0004163803f0036007c01880f3051600640158c58803f000465580a50eca316200ec013002a0004163859705f6328200ac001002a007417d82c7192500762b78013002a0004108833f003a008c016867f07d6180408684ab0836134c08485ef054d0076009856f103e0e5200ac01301e20002009c00100360ee400982c70199004e016800f800600041638ada801b0084048400b800200fc00d81e70545001e000803f003605e41064005800200fc2b7803500da0d9c3f687d70635000e1cb8001801a00f40068005028e000400a80030a3e004c03d849d03c2002c0344003801a003c0f0800b0556024c001822d000e06143748784801f00340008005093a003c0638dd4802b00040068005020a0bb40d9801305561274007848103ee020c35384cd075604f2009c00d03660004002851f020e1272000c00d028e000428081b50026077c00a801d03ea064c12a8189002a13dc0da850105d203a40508814802b13dc02286c701d204a2009c00d000213dc0124001801a051c00a8481003e00040098197022a00bc0d8816f045a0a92017c1f50eb9004e00f800d002600542408005005e009c5d58ab3015e2e6a017cc27168e30a42f28c16803f003400a801f09ce00963a381d103660a24023401f801a005400f82f50f52038200fc00d0e8e00560068111001a07840ea8005002a009c55981530fc2117a00acc27168e209c614400d805e0016002800d003e118c2e9803909660ddc2698014803f0014016801f004a00dc65d820b15d500de006800500c200b400f80250156034c014804f04162aba00ac02d0062010c20d8754801b0014031802d003e009400a8005006e0d84030801f004a00340f183df03aa0134031802d00da01fc06981d305120f94004815d045a0f642108dc500d500de00f8025000a00340ea8061001201d40168367009602e403587271a82082c585400d8042018c03081cf001a170c151400d80e214c403c4005803e00940068b8f004200dc2188004806f007c01b8005800a03ea006c01f004a003405580fa801b007c0128d5702aa003401d81a7160e1a84032403b803e009408140398992133422e88be806b15bc1f185a108660f2a012c035007a051c386802500be01140374025807200f401a8127028e0094028803b06b61314024403b80c21c3404e805d007609640618059183a2d143708c230c4214fc39b853c80b301645f78029169901660608b3f0d422afa028c03d00b201740284025807a00d43e58035024e0094024c03d028e0c3403e4035807a1f8401e80370e3213dc0aa85150b2e082c595401f806a007a022c1b30a02011201ac05b004200f402d808700ee021401c813508821174228883501ba136c1dc803d09f213dc27484e7082a172c0248dcb0782009c01a4087807a1f2c02d4085807a0c340078dd480b700f40a3830d006e049c02d807d801e0e7424081f702c2060c29480830702028a02dc3b9007a00dc0938039023a016a01cc7e10079007e03e808502aa00e400f80ce80fb021c042807d0861021e2df8b5915b21a8463c4085800a00e4069407d80ee013203ac02f00fa01d46a3802d1aba001401c407d9aba00b46a3820b16210136010804c80f70bfc01e4077859e00da03ac5bf18fd01ce27f86cc80af0e1c02b888308820d9c18b833f01fd00e601c8311001a00bc01c8afd1106084c1b386f71a0900e6033807303c200e4017830b063a0394013809f16d203bc5cc80d1172e1b5c056407380ce00bc18a80ac80df164414a82fe80cb344400d8d3c80a3014401b8065006e10c402c87e100b50196218805f005a00ac19786a3063d017e0a38037036a1c340328501036a14ac17c86c705fd016e09a81c106c2031424380a880a3047401bc0370a3e13dc274805100b6017c0378bed018230ea037c14d00562bca02dc4f7006e0144030856509f2096401683570a3e016c037802b01862b1460e8c2306961b8431088f080df334c3518cd119ae18842ab88f080b7)) (q (ReplayFast.packedGroup 3 0x400d82c715ad001600880090002004401180050042004c1e88007062e002c1ed800d165202445928311003a09440078b27045a1de41734007802200840008023000a0d9c00381d505520564005819b03462c94590801d00822c9a009c0050025001e02a800703a1004e00080230122002c4488b28800b00140008023004200240098015017a0f44216831b06ce014a00ac001004608b41fa4013800a008408b81190546012c0294011802200141a880008023004c00a800f002e000401380190002009c0118ac700220074593850306760cfc3b38b22803b2ca40688adc802f005400780130002009c00b8019858e) (ReplayFast.packedGroup 0 0x3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28833 : (runProg 6 (evenMask 217) (s28833,get4 s28833 0) p28833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h37 h50 h51 h53 h55 h57 h68 h69 h73 h74 h75 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u5 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s28833 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5353,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1210 32),Z6314,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2207,Z7092,Z2207,Z2207⟩,Z3109⟩,⟨⟨Z346,Z5592,Z346,Z346⟩,⟨(R u96 Z1452 96),(R Z6624 u37 37),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2362 48),(R (R Z7362 u37 37) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3456⟩,⟨⟨Z671,Z5814,Z671,Z671⟩,⟨(R u96 Z1654 96),(R Z6799 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2605 113),(R Z7493 u37 37),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4751⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6048,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2007,Z6952,Z2007,Z2007⟩,⟨Z2965,Z7780,Z2965,Z2965⟩,Z5072⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5386,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1247 96),Z6368,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2248 48),Z7143,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3163⟩,⟨⟨(R Z404 u68 68),Z5669,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1520 32),(R Z6688 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2406 48),(R Z7385 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3656⟩,⟨⟨Z736,Z5849,Z736,Z736⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z6857 u37 37) u68 68),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2670,(R Z7543 u37 37),Z2670,Z2670⟩,Z4840⟩,⟨⟨Z992,(R Z6106 u75 75),Z992,Z992⟩,⟨(R u48 Z2047 48),(R Z7004 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2996,(R (R Z7809 u37 37) u118 118),Z2996,Z2996⟩,Z5143⟩⟩,⟨⟨⟨Z287,Z5459,Z287,Z287⟩,⟨(R u74 Z1353 74),Z6422,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2295,Z7162,Z2295,Z2295⟩,Z3234⟩,⟨⟨Z519,Z5707,Z519,Z519⟩,⟨(R u96 Z1561 96),(R Z6734 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2462 48),Z7417,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3829⟩,⟨⟨(R Z775 u75 75),(R Z5956 u68 68),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u34 Z1819 34),Z6887,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7600 u118 118),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4909⟩,⟨⟨Z1037,(R Z6149 u118 118),Z1037,Z1037⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7025,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3035,Z5225⟩⟩,⟨⟨⟨Z308,Z5547,Z308,Z308⟩,⟨(R (R Z1412 u75 75) u89 89),Z6578,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2338,(R Z7311 u75 75),Z2338,Z2338⟩,Z3331⟩,⟨⟨Z622,Z5764,Z622,Z622⟩,⟨(R u96 Z1607 96),(R (R Z6773 u68 68) u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2484 112),(R Z7466 u37 37),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4172⟩,⟨⟨Z921,(R Z6004 u68 68),Z921,Z921⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6926 u75 75),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2866,Z7620,Z2866,Z2866⟩,Z5028⟩,⟨⟨(R u85 Z1127 85),(R (R Z6262 u37 37) u75 75),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2159 u10 10),(R Z7067 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3078,Z5286⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5360,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u32 Z1218 32),Z6324,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2223,(R Z7099 u37 37),Z2223,Z2223⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨(R Z350 u69 69),Z5615,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1466,Z6644,Z1466,Z1466⟩,⟨(R u112 Z2377 112),(R Z7367 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3533⟩,⟨⟨(R Z694 u10 10),Z5824,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1658 96),(R Z6812 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2626 u119 119),Z7498,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z4768⟩,⟨⟨Z970,(R Z6070 u37 37),Z970,Z970⟩,⟨Z2018,Z6958,Z2018,Z2018⟩,⟨Z2978,Z7786,Z2978,Z2978⟩,Z5087⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5393,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R Z6372 u37 37),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨(R u48 Z2259 48),(R (R Z7147 u37 37) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3177⟩,⟨⟨(R u74 Z500 74),Z5681,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1533 32),(R Z6713 u68 68),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),(R Z7395 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3710⟩,⟨⟨Z740,Z5859,Z740,Z740⟩,⟨Z1798,(R (R Z6862 u37 37) u68 68),Z1798,Z1798⟩,⟨Z2675,(R Z7547 u118 118),Z2675,Z2675⟩,Z4854⟩,⟨⟨Z999,Z6118,Z999,Z999⟩,⟨(R u112 Z2064 112),(R Z7009 u37 37),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3005,(R Z7818 u118 118),Z3005,Z3005⟩,Z5147⟩⟩,⟨⟨⟨Z292,Z5498,Z292,Z292⟩,⟨(R u25 Z1374 25),(R Z6430 u118 118),(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2326,Z7170,Z2326,Z2326⟩,Z3260⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5726,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1579 32),(R Z6741 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2472 112),Z7422,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3860⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z5966 u68 68) u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,Z6894,Z1828,Z1828⟩,⟨(R u55 Z2797 55),(R Z7605 u37 37),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z4926⟩,⟨⟨(R Z1041 u68 68),Z6158,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z2131 u73 73),Z7034,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3043,Z5239⟩⟩,⟨⟨⟨(R u5 Z315 5),Z5563,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u32 Z1424 32),Z6592,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2342,(R (R Z7315 u75 75) u118 118),Z2342,Z2342⟩,Z3339⟩,⟨⟨(R u5 Z632 5),Z5775,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1642 32),(R Z6779 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2508 113),Z7471,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4512⟩,⟨⟨Z925,(R (R Z6010 u68 68) u118 118),Z925,Z925⟩,⟨(R u34 Z1936 34),Z6933,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R Z2892 u118 118),(R Z7625 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5055⟩,⟨⟨Z1148,(R Z6272 u75 75),Z1148,Z1148⟩,⟨(R u74 Z2169 74),(R Z7074 u37 37),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3086,Z5299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5368,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1232 96),(R Z6332 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2232,Z7104,Z2232,Z2232⟩,Z3147⟩,⟨⟨Z366,Z5634,Z366,Z366⟩,⟨(R u25 Z1485 25),Z6664,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2387 112),(R (R (R Z7372 u37 37) u75 75) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3595⟩,⟨⟨(R u74 Z703 74),Z5832,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u34 Z1723 34),(R Z6817 u68 68),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2647,Z7532,Z2647,Z2647⟩,Z4776⟩,⟨⟨(R Z983 u81 81),Z6078,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z2027 u119 119),Z6965,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2987,Z7795,Z2987,Z2987⟩,Z5127⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5404,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u25 Z1311 25),(R Z6384 u118 118),(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨(R u112 Z2273 112),Z7152,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3184⟩,⟨⟨(R u74 Z504 74),Z5694,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1547 96),(R Z6722 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2431 112),(R Z7403 u37 37),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3759⟩,⟨⟨Z748,Z5865,Z748,Z748⟩,⟨Z1809,(R (R Z6869 u68 68) u118 118),Z1809,Z1809⟩,⟨Z2679,Z7555,Z2679,Z2679⟩,Z4880⟩,⟨⟨Z1016,(R Z6137 u37 37),Z1016,Z1016⟩,⟨(R u112 Z2071 112),(R Z7014 u37 37),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7834 u118 118),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5164⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5508,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1385,Z6442,Z1385,Z1385⟩,⟨Z2330,(R Z7294 u75 75),Z2330,Z2330⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z588 u10 10),Z5738,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1599 96),(R Z6746 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2476 112),(R Z7456 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3874⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5978 u68 68),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1852,Z6899,Z1852,Z1852⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R Z7610 u37 37),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,Z4938⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6164,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2136,(R Z7055 u75 75),Z2136,Z2136⟩,Z3049,Z5257⟩⟩,⟨⟨⟨Z332,Z5573,Z332,Z332⟩,⟨(R u32 Z1431 32),(R Z6601 u37 37),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2346,(R Z7323 u75 75),Z2346,Z2346⟩,Z3395⟩,⟨⟨Z647,Z5784,Z647,Z647⟩,⟨(R u96 Z1646 96),(R Z6786 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2518 113),Z7477,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4644⟩,⟨⟨(R Z931 u81 81),(R Z6022 u68 68),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1959,Z6940,Z1959,Z1959⟩,⟨(R u113 Z2930 113),(R Z7770 u37 37),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5062⟩,⟨⟨(R u85 Z1175 85),(R Z6284 u75 75),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2183 u98 98),Z7079,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3093,Z5309⟩⟩⟩,⟨⟨⟨⟨Z159,Z5376,Z159,Z159⟩,⟨(R u96 Z1241 96),Z6344,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2239 u75 75),Z7138,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R Z3155 u117 117)⟩,⟨⟨Z382,Z5652,Z382,Z382⟩,⟨(R u85 Z1506 85),(R Z6680 u118 118),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2402 48),(R Z7377 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3617⟩,⟨⟨(R u74 Z715 74),Z5836,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),(R Z6853 u68 68),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7537,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4785⟩,⟨⟨(R Z988 u81 81),Z6092,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u48 Z2039 48),Z6970,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2992,(R (R Z7803 u37 37) u118 118),Z2992,Z2992⟩,Z5137⟩⟩,⟨⟨⟨Z262,Z5414,Z262,Z262⟩,⟨(R u74 Z1347 74),Z6414,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2280 112),Z7157,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3211⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5702,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1557 96),(R (R Z6726 u68 68) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2435 112),Z7410,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3763⟩,⟨⟨Z766,Z5872,Z766,Z766⟩,⟨Z1814,(R (R Z6875 u68 68) u118 118),Z1814,Z1814⟩,⟨Z2750,(R Z7560 u118 118),Z2750,Z2750⟩,Z4900⟩,⟨⟨Z1024,Z6142,Z1024,Z1024⟩,⟨Z2083,Z7020,Z2083,Z2083⟩,Z3026,Z5186⟩⟩,⟨⟨⟨Z300,Z5537,Z300,Z300⟩,⟨(R Z1408 u89 89),(R Z6570 u37 37),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2334,(R Z7304 u75 75),Z2334,Z2334⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5746,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1603 96),(R (R Z6766 u68 68) u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2480 112),(R Z7461 u37 37),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3880⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R Z5998 u37 37) u68 68),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z6919 u75 75),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u55 Z2843 55),Z7615,(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z5001⟩,⟨⟨(R Z1119 u21 21),(R Z6242 u75 75),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2142,(R Z7062 u75 75),Z2142,Z2142⟩,Z3054,Z5267⟩⟩,⟨⟨⟨Z336,Z5582,Z336,Z336⟩,⟨(R u96 Z1445 96),(R (R Z6612 u37 37) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2351 48),(R (R Z7327 u75 75) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3436⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5801,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1650 96),(R Z6791 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2557 113),(R Z7482 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4734⟩,⟨⟨Z936,(R Z6038 u75 75),Z936,Z936⟩,⟨Z1977,Z6945,Z1977,Z1977⟩,⟨Z2946,(R Z7775 u37 37),Z2946,Z2946⟩,Z5068⟩,⟨⟨(R u85 Z1188 85),(R Z6292 u75 75),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2202,(R Z7087 u37 37),Z2202,Z2202⟩,Z3103,Z5332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5355,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1212 32),Z6316,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2209,Z7093,Z2209,Z2209⟩,Z3115⟩,⟨⟨(R Z347 u69 69),Z5597,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1456 96),(R Z6628 u37 37),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2364 48),(R Z7363 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3460⟩,⟨⟨Z679,Z5815,Z679,Z679⟩,⟨(R u96 Z1655 96),(R Z6809 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2615 113),Z7494,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4757⟩,⟨⟨Z967,Z6050,Z967,Z967⟩,⟨Z2010,Z6953,Z2010,Z2010⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7781,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5077⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5388,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u25 Z1255 25),(R Z6369 u37 37),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2249 48),Z7144,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3165⟩,⟨⟨(R Z405 u68 68),Z5671,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1523 32),Z6704,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2408 48),(R Z7386 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3672⟩,⟨⟨Z737,Z5852,Z737,Z737⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R Z6858 u37 37) u68 68) u118 118),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2671,(R Z7544 u37 37),Z2671,Z2671⟩,Z4841⟩,⟨⟨Z993,(R Z6108 u75 75),Z993,Z993⟩,⟨(R u48 Z2050 48),Z7006,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2997,(R (R Z7811 u37 37) u118 118),Z2997,Z2997⟩,Z5144⟩⟩,⟨⟨⟨Z288,Z5480,Z288,Z288⟩,⟨(R Z1355 u89 89),Z6424,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2307,(R Z7164 u118 118),Z2307,Z2307⟩,Z3250⟩,⟨⟨Z522,Z5712,Z522,Z522⟩,⟨(R u32 Z1575 32),(R Z6735 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2466 48),(R Z7418 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3830⟩,⟨⟨Z777,(R Z5957 u68 68),Z777,Z777⟩,⟨(R u34 Z1820 34),Z6888,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7602,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4910⟩,⟨⟨(R Z1038 u68 68),(R Z6150 u118 118),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z2110,Z7026,Z2110,Z2110⟩,Z3037,Z5227⟩⟩,⟨⟨⟨Z309,Z5548,Z309,Z309⟩,⟨(R u32 Z1418 32),Z6580,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2339,(R (R Z7312 u37 37) u75 75),Z2339,Z2339⟩,Z3333⟩,⟨⟨(R u5 Z626 5),Z5765,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1608 96),(R (R (R Z6774 u68 68) u75 75) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2485 112),(R Z7467 u37 37),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4416⟩,⟨⟨Z922,(R Z6006 u68 68),Z922,Z922⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6927 u75 75) u118 118),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2887 u118 118) u119 119),Z7621,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z5043⟩,⟨⟨(R u85 Z1129 85),(R (R Z6264 u37 37) u75 75),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2165,Z7068,Z2165,Z2165⟩,Z3080,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5362,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1219 32),Z6326,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2226,Z7100,Z2226,Z2226⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R Z352 u69 69),Z5621,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u25 Z1472 25),Z6648,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u112 Z2378 112),(R Z7368 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3564⟩,⟨⟨Z695,Z5825,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6813 u68 68) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,Z7499,Z2628,Z2628⟩,Z4772⟩,⟨⟨Z972,(R Z6072 u37 37),Z972,Z972⟩,⟨Z2021,Z6962,Z2021,Z2021⟩,⟨Z2982,(R Z7788 u118 118),Z2982,Z2982⟩,Z5097⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5394,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),Z6374,(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨(R u48 Z2260 48),(R Z7149 u37 37),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3180⟩,⟨⟨(R u74 Z501 74),Z5683,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1534 32),(R (R Z6715 u68 68) u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2428 112),(R Z7396 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3735⟩,⟨⟨Z741,Z5860,Z741,Z741⟩,⟨Z1799,(R Z6863 u68 68),Z1799,Z1799⟩,⟨Z2676,Z7550,Z2676,Z2676⟩,Z4859⟩,⟨⟨Z1005,Z6120,Z1005,Z1005⟩,⟨(R u112 Z2065 112),(R Z7010 u37 37),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,Z7821,Z3006,Z3006⟩,Z5148⟩⟩,⟨⟨⟨Z293,Z5503,Z293,Z293⟩,⟨(R u25 Z1375 25),(R Z6432 u118 118),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2327,Z7171,Z2327,Z2327⟩,(R Z3261 u119 119)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5727,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1580 32),(R Z6742 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2473 112),(R Z7453 u37 37),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3861⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z5968 u68 68) u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u34 Z1834 34),Z6895,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u55 Z2807 55),(R Z7606 u37 37),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4927⟩,⟨⟨(R u85 Z1070 85),Z6160,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2133 u73 73),Z7035,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3046,Z5248⟩⟩,⟨⟨⟨(R u5 Z316 5),Z5564,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u32 Z1425 32),Z6594,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2343,(R Z7317 u75 75),Z2343,Z2343⟩,Z3361⟩,⟨⟨(R u5 Z633 5),Z5776,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1643 96),(R Z6780 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2509 113),Z7472,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4532⟩,⟨⟨Z927,(R (R Z6012 u68 68) u118 118),Z927,Z927⟩,⟨(R u34 Z1943 34),Z6937,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2921 113),Z7630,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5056⟩,⟨⟨(R u55 Z1166 55),(R (R Z6274 u75 75) u118 118),(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u74 Z2172 74),Z7075,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3087,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5369,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1235 96),Z6338,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2236,Z7105,Z2236,Z2236⟩,Z3150⟩,⟨⟨Z377,Z5648,Z377,Z377⟩,⟨(R Z1490 u21 21),Z6668,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2388 112),(R (R Z7374 u37 37) u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3614⟩,⟨⟨(R u74 Z704 74),Z5833,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R Z6848 u37 37) u68 68),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨Z2648,Z7533,Z2648,Z2648⟩,Z4778⟩,⟨⟨(R Z984 u81 81),(R Z6083 u118 118),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z2028 u119 119),(R Z6966 u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2988,(R Z7797 u37 37),Z2988,Z2988⟩,Z5128⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5405,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u25 Z1312 25),Z6392,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u112 Z2274 112),(R Z7153 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3206 u118 118)⟩,⟨⟨(R u74 Z505 74),Z5695,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1548 96),(R (R Z6723 u37 37) u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2432 112),Z7404,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3760⟩,⟨⟨Z749,Z5869,Z749,Z749⟩,⟨Z1810,(R Z6871 u68 68),Z1810,Z1810⟩,⟨Z2680,Z7556,Z2680,Z2680⟩,Z4882⟩,⟨⟨Z1017,(R Z6138 u37 37),Z1017,Z1017⟩,⟨(R u112 Z2073 112),(R Z7015 u37 37),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5183⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5524,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1395,Z6444,Z1395,Z1395⟩,⟨Z2331,(R Z7298 u75 75),Z2331,Z2331⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z590,Z5743,Z590,Z590⟩,⟨(R u96 Z1600 96),(R Z6747 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2477 112),Z7458,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3875⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5994 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1865 u98 98),Z6900,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R Z7611 u37 37),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,Z4942⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6166,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u34 Z2138 34),(R Z7059 u75 75),(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z3050,Z5263⟩⟩,⟨⟨⟨Z333,Z5574,Z333,Z333⟩,⟨(R u32 Z1432 32),(R Z6603 u37 37),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2347,(R (R Z7324 u37 37) u75 75),Z2347,Z2347⟩,Z3397⟩,⟨⟨Z654,Z5785,Z654,Z654⟩,⟨(R u96 Z1647 96),(R Z6787 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7478,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z4716⟩,⟨⟨(R Z932 u81 81),(R Z6024 u68 68),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6941 u118 118),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u113 Z2933 113),(R (R Z7771 u37 37) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5063⟩,⟨⟨(R u85 Z1177 85),(R Z6286 u75 75),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2189,Z7080,Z2189,Z2189⟩,Z3094,Z5310⟩⟩⟩,⟨⟨⟨⟨Z160,Z5378,Z160,Z160⟩,⟨(R u96 Z1242 96),Z6346,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2240 u75 75),Z7139,(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R Z3156 u117 117)⟩,⟨⟨Z383,Z5658,Z383,Z383⟩,⟨(R u85 Z1507 85),(R Z6682 u118 118),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2403 48),(R (R Z7378 u75 75) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3618⟩,⟨⟨(R u74 Z716 74),Z5837,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),(R Z6854 u68 68),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7538,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4789⟩,⟨⟨Z989,Z6094,Z989,Z989⟩,⟨(R u48 Z2041 48),(R Z7001 u37 37),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2993,(R Z7805 u37 37),Z2993,Z2993⟩,Z5138⟩⟩,⟨⟨⟨Z263,Z5416,Z263,Z263⟩,⟨(R u74 Z1349 74),Z6416,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2281 112),(R Z7158 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u55 Z3222 55)⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5703,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1558 96),(R Z6728 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2436 112),Z7414,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3764⟩,⟨⟨(R Z772 u75 75),Z5930,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1815,(R (R Z6877 u68 68) u118 118),Z1815,Z1815⟩,⟨Z2754,(R Z7597 u37 37),Z2754,Z2754⟩,Z4901⟩,⟨⟨Z1028,Z6144,Z1028,Z1028⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7021,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3028,Z5189⟩⟩,⟨⟨⟨(R u5 Z302 5),Z5540,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6572 u37 37),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2335,(R Z7305 u75 75),Z2335,Z2335⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z618,Z5747,Z618,Z618⟩,⟨(R u96 Z1604 96),(R (R Z6770 u68 68) u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2481 112),(R Z7462 u37 37),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3881⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R Z5999 u37 37) u68 68),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1869 u68 68),(R Z6923 u75 75),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u55 Z2844 55),Z7616,(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z5007⟩,⟨⟨(R u85 Z1122 85),(R Z6244 u75 75),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u34 Z2144 34),(R (R Z7063 u75 75) u118 118),(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3056,Z5269⟩⟩,⟨⟨⟨Z343,Z5584,Z343,Z343⟩,⟨(R u96 Z1446 96),(R Z6618 u37 37),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2359 48),(R Z7329 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3437⟩,⟨⟨(R Z668 u69 69),Z5811,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1651 96),(R Z6792 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2574 u98 98) u118 118),Z7486,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z4741⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6042,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u55 Z1994 55),Z6946,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2958,Z7776,Z2958,Z2958⟩,Z5069⟩,⟨⟨Z1191,Z6294,Z1191,Z1191⟩,⟨Z2203,Z7088,Z2203,Z2203⟩,Z3104,Z5336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5357,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1215 32),(R Z6318 u37 37),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2217,Z7094,Z2217,Z2217⟩,Z3121⟩,⟨⟨(R Z348 u69 69),Z5603,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1457 96),Z6632,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2375 112),(R Z7364 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3465⟩,⟨⟨Z680,Z5816,Z680,Z680⟩,⟨(R u96 Z1656 96),(R (R Z6810 u37 37) u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2616 113),Z7495,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4758⟩,⟨⟨Z968,Z6066,Z968,Z968⟩,⟨Z2014,(R Z6954 u118 118),Z2014,Z2014⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7782 u118 118),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5078⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u132 132),Z5389,(R (R Z166 u3 3) u132 132),(R (R Z166 u3 3) u132 132)⟩,⟨(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),(R Z6370 u37 37),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153)⟩,⟨(R u48 Z2254 48),(R Z7145 u37 37),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3175⟩,⟨⟨(R u74 Z497 74),Z5674,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1531 32),Z6708,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2409 48),(R (R Z7389 u75 75) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3677⟩,⟨⟨Z738,Z5857,Z738,Z738⟩,⟨Z1796,(R (R Z6860 u37 37) u68 68),Z1796,Z1796⟩,⟨Z2672,(R Z7545 u37 37),Z2672,Z2672⟩,Z4842⟩,⟨⟨Z995,Z6110,Z995,Z995⟩,⟨(R u112 Z2058 112),Z7007,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2998,(R Z7815 u37 37),Z2998,Z2998⟩,Z5145⟩⟩,⟨⟨⟨Z289,Z5482,Z289,Z289⟩,⟨Z1360,Z6426,Z1360,Z1360⟩,⟨Z2314,(R Z7165 u118 118),Z2314,Z2314⟩,(R Z3258 u119 119)⟩,⟨⟨Z531,Z5713,Z531,Z531⟩,⟨(R u32 Z1576 32),(R Z6739 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2467 48),Z7420,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3858⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5958 u68 68),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 Z1821 34),Z6892,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u55 Z2795 55),Z7603,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4911⟩,⟨⟨(R Z1039 u68 68),(R Z6151 u118 118),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2121,(R Z7028 u118 118),Z2121,Z2121⟩,Z3041,Z5231⟩⟩,⟨⟨⟨Z310,Z5560,Z310,Z310⟩,⟨(R u32 Z1419 32),(R Z6584 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2340,(R Z7313 u75 75),Z2340,Z2340⟩,Z3335⟩,⟨⟨(R u5 Z627 5),Z5766,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1629 32),(R (R Z6776 u68 68) u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2487 112),Z7468,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4448⟩,⟨⟨Z923,(R Z6008 u68 68),Z923,Z923⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6930 u75 75),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7622,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z5046⟩,⟨⟨Z1138,(R Z6268 u75 75),Z1138,Z1138⟩,⟨(R u74 Z2166 74),Z7069,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3081,Z5289⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5363,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1221 32),Z6328,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2227,Z7101,Z2227,Z2227⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z354,Z5624,Z354,Z354⟩,⟨(R u25 Z1473 25),Z6652,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2385 112),(R (R Z7370 u37 37) u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3566⟩,⟨⟨(R Z697 u10 10),Z5826,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6815 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z7500,Z2645,Z2645⟩,Z4774⟩,⟨⟨Z979,Z6074,Z979,Z979⟩,⟨(R Z2024 u119 119),(R Z6963 u37 37),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2984,(R Z7790 u118 118),Z2984,Z2984⟩,Z5104⟩⟩,⟨⟨⟨(R (R (R u5 Z218 5) u21 21) u37 37),Z5395,(R (R (R u5 Z218 5) u21 21) u37 37),(R (R (R u5 Z218 5) u21 21) u37 37)⟩,⟨Z1307,Z6376,Z1307,Z1307⟩,⟨(R u48 Z2261 48),(R Z7150 u37 37),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3181⟩,⟨⟨(R u74 Z502 74),Z5684,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1535 32),(R Z6716 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2429 112),Z7398,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3739⟩,⟨⟨Z742,Z5861,Z742,Z742⟩,⟨Z1800,(R Z6866 u68 68),Z1800,Z1800⟩,⟨Z2677,Z7551,Z2677,Z2677⟩,Z4875⟩,⟨⟨Z1014,Z6134,Z1014,Z1014⟩,⟨(R u112 Z2067 112),(R (R Z7011 u37 37) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3009,(R Z7824 u118 118),Z3009,Z3009⟩,Z5152⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5505,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u25 Z1376 25),Z6438,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2328,Z7172,Z2328,Z2328⟩,(R Z3262 u119 119)⟩,⟨⟨Z565,Z5729,Z565,Z565⟩,⟨(R u32 Z1581 32),(R (R Z6743 u68 68) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2474 112),Z7454,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3863⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5970 u68 68),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1843,(R Z6896 u118 118),Z1843,Z1843⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R Z7607 u37 37) u118 118),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,Z4929⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6161,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z2134 u73 73),(R Z7053 u75 75),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3047,Z5250⟩⟩,⟨⟨⟨Z320,Z5565,Z320,Z320⟩,⟨(R u32 Z1426 32),Z6596,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2344,(R Z7318 u75 75),Z2344,Z2344⟩,Z3393⟩,⟨⟨Z634,Z5778,Z634,Z634⟩,⟨(R u96 Z1644 96),(R Z6784 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2512 113),(R Z7474 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4536⟩,⟨⟨Z928,(R Z6018 u68 68),Z928,Z928⟩,⟨(R Z1948 u37 37),(R Z6938 u37 37),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R u113 Z2924 113),Z7632,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5060⟩,⟨⟨(R u55 Z1167 55),(R (R Z6276 u75 75) u118 118),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u74 Z2178 74),Z7076,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3088,Z5305⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u75 75),Z5370,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u96 Z1236 96),Z6340,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2237 u75 75),Z7106,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R Z3152 u117 117)⟩,⟨⟨Z378,Z5649,Z378,Z378⟩,⟨(R u85 Z1500 85),Z6670,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2389 112),(R (R Z7375 u37 37) u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3615⟩,⟨⟨Z705,Z5834,Z705,Z705⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),(R Z6849 u68 68),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7534 u118 118),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4780⟩,⟨⟨(R Z985 u81 81),(R Z6084 u118 118),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u48 Z2032 48),Z6968,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2989,(R (R Z7798 u37 37) u118 118),Z2989,Z2989⟩,Z5132⟩⟩,⟨⟨⟨(R u5 Z256 5),Z5407,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u25 Z1316 25),Z6396,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2275 112),Z7155,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3208 u118 118)⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5696,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1549 96),(R Z6724 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2433 112),(R Z7406 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3761⟩,⟨⟨Z764,Z5870,Z764,Z764⟩,⟨Z1812,(R Z6872 u68 68),Z1812,Z1812⟩,⟨Z2748,(R Z7558 u118 118),Z2748,Z2748⟩,Z4893⟩,⟨⟨Z1019,(R Z6139 u37 37),Z1019,Z1019⟩,⟨(R u112 Z2074 112),Z7016,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5184⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5526,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1404,Z6446,Z1404,Z1404⟩,⟨Z2332,(R (R Z7299 u37 37) u75 75),Z2332,Z2332⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z591 u10 10),Z5744,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1601 96),(R (R Z6764 u68 68) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2478 112),Z7459,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3878⟩,⟨⟨Z883,(R Z5996 u68 68),Z883,Z883⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6917 u75 75),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2840,Z7612,Z2840,Z2840⟩,Z4951⟩,⟨⟨Z1095,Z6168,Z1095,Z1095⟩,⟨Z2139,(R (R Z7060 u37 37) u75 75),Z2139,Z2139⟩,Z3051,Z5265⟩⟩,⟨⟨⟨Z334,Z5576,Z334,Z334⟩,⟨(R u96 Z1440 96),(R Z6604 u37 37),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2349 48),(R Z7325 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3433⟩,⟨⟨Z660,Z5787,Z660,Z660⟩,⟨(R u96 Z1648 96),(R (R Z6788 u68 68) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2550 113),(R Z7480 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4720⟩,⟨⟨(R Z933 u81 81),(R Z6026 u68 68),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1974 u118 118),Z6943,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2936 113),(R Z7773 u37 37),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z5066⟩,⟨⟨(R u85 Z1185 85),(R Z6288 u75 75),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2198,Z7082,Z2198,Z2198⟩,Z3098,Z5312⟩⟩⟩,⟨⟨⟨⟨Z161,Z5380,Z161,Z161⟩,⟨(R u96 Z1244 96),Z6348,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2241 u75 75),(R Z7140 u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R Z3157 u117 117)⟩,⟨⟨(R Z400 u68 68),Z5666,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u85 Z1512 85),(R Z6684 u118 118),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2404 48),(R Z7381 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3619⟩,⟨⟨Z721,Z5847,Z721,Z721⟩,⟨Z1765,(R Z6855 u68 68),Z1765,Z1765⟩,⟨Z2664,(R Z7539 u37 37),Z2664,Z2664⟩,Z4822⟩,⟨⟨Z990,Z6096,Z990,Z990⟩,⟨(R u48 Z2044 48),Z7002,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2994,(R Z7806 u37 37),Z2994,Z2994⟩,Z5141⟩⟩,⟨⟨⟨Z285,Z5417,Z285,Z285⟩,⟨(R u74 Z1350 74),(R Z6418 u37 37),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2285 112),Z7160,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u55 Z3225 55)⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5704,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1559 96),(R (R Z6732 u68 68) u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2437 112),(R Z7415 u37 37),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3827⟩,⟨⟨(R Z773 u75 75),(R Z5934 u118 118),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1817,(R Z6885 u75 75),Z1817,Z1817⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7598,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4903⟩,⟨⟨Z1030,Z6146,Z1030,Z1030⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7022 u118 118),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3031,Z5198⟩⟩,⟨⟨⟨(R u5 Z303 5),Z5541,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R (R Z1410 u75 75) u89 89),Z6574,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2336,(R Z7306 u75 75),Z2336,Z2336⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u5 Z620 5),Z5757,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1605 96),(R (R (R Z6771 u37 37) u68 68) u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2482 112),(R (R Z7463 u37 37) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4124⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R Z6000 u37 37) u68 68),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z6924 u37 37) u75 75),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u55 Z2846 55),Z7617,(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z5015⟩,⟨⟨(R u85 Z1124 85),(R Z6258 u75 75),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u34 Z2150 34),(R Z7065 u75 75),(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z3075,Z5271⟩⟩,⟨⟨⟨Z344,Z5585,Z344,Z344⟩,⟨(R u96 Z1450 96),(R Z6620 u37 37),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2360 48),(R Z7330 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3452⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5812,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),(R Z6793 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2603 113),Z7487,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4745⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6044,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u55 Z1996 55),Z6950,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2959,(R Z7777 u118 118),Z2959,Z2959⟩,Z5070⟩,⟨⟨(R Z1199 u119 119),Z6298,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2204,Z7089,Z2204,Z2204⟩,Z3105,Z5337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z5359,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u32 Z1216 32),Z6322,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2218,Z7098,Z2218,Z2218⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨(R Z349 u69 69),Z5613,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1458 96),(R Z6636 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2376 112),(R (R Z7365 u75 75) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3510⟩,⟨⟨(R Z692 u10 10),Z5823,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1657 96),(R Z6811 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2617 113),(R Z7496 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4763⟩,⟨⟨Z969,(R Z6069 u37 37),Z969,Z969⟩,⟨Z2016,Z6957,Z2016,Z2016⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7784,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5083⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5391,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R Z6371 u37 37),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨(R u48 Z2255 48),(R Z7146 u37 37),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3176⟩,⟨⟨(R u74 Z498 74),Z5679,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1532 32),Z6712,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2410 48),(R (R Z7390 u75 75) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3708⟩,⟨⟨Z739,Z5858,Z739,Z739⟩,⟨Z1797,(R (R Z6861 u37 37) u68 68),Z1797,Z1797⟩,⟨Z2674,Z7546,Z2674,Z2674⟩,Z4848⟩,⟨⟨Z997,Z6114,Z997,Z997⟩,⟨(R u112 Z2061 112),Z7008,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,(R Z7816 u37 37),Z2999,Z2999⟩,Z5146⟩⟩,⟨⟨⟨Z291,Z5490,Z291,Z291⟩,⟨(R u25 Z1371 25),Z6428,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R Z2319 u37 37),(R Z7166 u118 118),(R Z2319 u37 37),(R Z2319 u37 37)⟩,(R Z3259 u119 119)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5724,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1578 32),(R (R Z6740 u37 37) u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2471 48),Z7421,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3859⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5960 u68 68),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u34 Z1822 34),(R Z6893 u37 37),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u55 Z2796 55),Z7604,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4916⟩,⟨⟨(R Z1040 u68 68),(R Z6152 u118 118),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2130,(R Z7029 u118 118),Z2130,Z2130⟩,Z3042,Z5234⟩⟩,⟨⟨⟨(R u5 Z314 5),Z5562,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u32 Z1420 32),Z6590,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2341,(R Z7314 u75 75),Z2341,Z2341⟩,Z3337⟩,⟨⟨Z628,Z5767,Z628,Z628⟩,⟨(R u32 Z1633 32),(R (R Z6777 u68 68) u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2506 113),(R Z7469 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4492⟩,⟨⟨Z924,(R (R Z6009 u68 68) u118 118),Z924,Z924⟩,⟨Z1924,Z6932,Z1924,Z1924⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7624 u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z5053⟩,⟨⟨(R Z1147 u118 118),(R Z6270 u75 75),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2168,Z7073,Z2168,Z2168⟩,Z3082,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5365,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1229 96),(R Z6330 u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2229,(R Z7102 u118 118),Z2229,Z2229⟩,Z3141⟩,⟨⟨Z360,Z5630,Z360,Z360⟩,⟨(R u25 Z1479 25),(R Z6656 u118 118),(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u112 Z2386 112),(R (R Z7371 u37 37) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3572⟩,⟨⟨(R u74 Z702 74),Z5827,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6816 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2646,(R Z7531 u37 37),Z2646,Z2646⟩,Z4775⟩,⟨⟨Z980,Z6076,Z980,Z980⟩,⟨Z2025,Z6964,Z2025,Z2025⟩,⟨Z2985,Z7794,Z2985,Z2985⟩,Z5105⟩⟩,⟨⟨⟨Z247,Z5396,Z247,Z247⟩,⟨(R u25 Z1309 25),Z6380,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u112 Z2269 112),(R Z7151 u37 37),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3182⟩,⟨⟨(R u74 Z503 74),Z5692,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1546 96),(R Z6718 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2430 112),Z7402,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3758⟩,⟨⟨Z743,Z5862,Z743,Z743⟩,⟨Z1808,(R Z6867 u68 68),Z1808,Z1808⟩,⟨Z2678,(R Z7552 u118 118),Z2678,Z2678⟩,Z4877⟩,⟨⟨Z1015,Z6136,Z1015,Z1015⟩,⟨(R u112 Z2070 112),(R Z7013 u37 37),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,(R Z7825 u118 118),Z3018,Z3018⟩,Z5156⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5506,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1380,Z6440,Z1380,Z1380⟩,⟨Z2329,(R Z7293 u75 75),Z2329,Z2329⟩,Z3264⟩,⟨⟨Z573,Z5733,Z573,Z573⟩,⟨(R u32 Z1582 32),(R Z6745 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2475 112),Z7455,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3864⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5974 u68 68),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1850,Z6898,Z1850,Z1850⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R Z7609 u37 37),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩,Z4932⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6162,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2135 u73 73),(R Z7054 u75 75),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3048,Z5252⟩⟩,⟨⟨⟨Z331,Z5570,Z331,Z331⟩,⟨(R u32 Z1430 32),Z6600,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2345,(R Z7319 u75 75),Z2345,Z2345⟩,Z3394⟩,⟨⟨(R u5 Z638 5),Z5783,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1645 96),(R (R Z6785 u37 37) u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2513 113),Z7476,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4620⟩,⟨⟨(R Z930 u81 81),(R Z6020 u68 68),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1954,Z6939,Z1954,Z1954⟩,⟨(R u113 Z2927 113),(R Z7769 u37 37),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z5061⟩,⟨⟨(R u55 Z1168 55),(R Z6282 u75 75),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u74 Z2181 74),(R Z7077 u118 118),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3092,Z5306⟩⟩⟩,⟨⟨⟨⟨Z158,Z5374,Z158,Z158⟩,⟨(R u96 Z1238 96),Z6342,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2238 u75 75),(R Z7137 u37 37),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R Z3153 u117 117)⟩,⟨⟨Z379,Z5651,Z379,Z379⟩,⟨(R u85 Z1501 85),Z6672,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2390 112),(R (R Z7376 u37 37) u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3616⟩,⟨⟨(R u74 Z714 74),Z5835,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),(R Z6850 u68 68),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7536,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4783⟩,⟨⟨(R Z986 u81 81),Z6090,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u48 Z2038 48),Z6969,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2990,(R Z7800 u37 37),Z2990,Z2990⟩,Z5133⟩⟩,⟨⟨⟨Z261,Z5413,Z261,Z261⟩,⟨(R Z1333 u10 10),Z6400,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2279 112),Z7156,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5697,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1556 96),(R Z6725 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2434 112),Z7409,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3762⟩,⟨⟨Z765,Z5871,Z765,Z765⟩,⟨Z1813,(R Z6873 u68 68),Z1813,Z1813⟩,⟨Z2749,(R Z7559 u118 118),Z2749,Z2749⟩,Z4899⟩,⟨⟨Z1022,(R Z6140 u37 37),Z1022,Z1022⟩,⟨(R u112 Z2076 112),(R Z7017 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5185⟩⟩,⟨⟨⟨Z299,Z5529,Z299,Z299⟩,⟨(R (R Z1407 u75 75) u89 89),Z6448,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2333,(R Z7300 u75 75),Z2333,Z2333⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z607 74),Z5745,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1602 96),(R (R Z6765 u68 68) u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2479 112),Z7460,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3879⟩,⟨⟨Z894,(R (R Z5997 u37 37) u68 68),Z894,Z894⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z6918 u75 75),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u55 Z2841 55),(R Z7613 u118 118),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z4993⟩,⟨⟨Z1114,(R Z6236 u75 75),Z1114,Z1114⟩,⟨(R u34 Z2141 34),(R Z7061 u75 75),(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3052,Z5266⟩⟩,⟨⟨⟨Z335,Z5581,Z335,Z335⟩,⟨(R u96 Z1444 96),(R Z6608 u37 37),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2350 48),(R Z7326 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3434⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5788,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),(R Z6790 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2552 113),(R Z7481 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4732⟩,⟨⟨(R Z934 u81 81),Z6030,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6944,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R Z2942 u89 89),(R Z7774 u37 37),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z5067⟩,⟨⟨(R u85 Z1186 85),(R Z6290 u75 75),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2201,Z7086,Z2201,Z2201⟩,Z3101,Z5330⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5381,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1245 96),Z6366,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2247 48),Z7142,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3158⟩,⟨⟨Z403,Z5668,Z403,Z403⟩,⟨(R Z1515 u89 89),(R Z6686 u118 118),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2405 48),(R (R Z7383 u75 75) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3620⟩,⟨⟨Z735,Z5848,Z735,Z735⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z6856 u37 37) u68 68),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2668,(R Z7540 u37 37),Z2668,Z2668⟩,Z4825⟩,⟨⟨Z991,Z6100,Z991,Z991⟩,⟨(R u48 Z2045 48),Z7003,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2995,(R Z7807 u37 37),Z2995,Z2995⟩,Z5142⟩⟩,⟨⟨⟨Z286,Z5453,Z286,Z286⟩,⟨(R u74 Z1352 74),(R Z6420 u37 37),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2287 112),Z7161,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u55 Z3226 55)⟩,⟨⟨Z518,Z5706,Z518,Z518⟩,⟨(R u96 Z1560 96),(R Z6733 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2461 48),Z7416,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3828⟩,⟨⟨Z774,(R Z5954 u68 68),Z774,Z774⟩,⟨Z1818,Z6886,Z1818,Z1818⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7599,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4904⟩,⟨⟨(R Z1036 u68 68),Z6148,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7024,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3032,Z5221⟩⟩,⟨⟨⟨(R u5 Z304 5),Z5543,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R Z1411 u75 75),Z6576,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2337,(R Z7307 u75 75),Z2337,Z2337⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z621,Z5760,Z621,Z621⟩,⟨(R u96 Z1606 96),(R (R Z6772 u68 68) u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2483 112),(R Z7465 u37 37),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4148⟩,⟨⟨Z920,(R Z6002 u68 68),Z920,Z920⟩,⟨Z1899,(R Z6925 u75 75),Z1899,Z1899⟩,⟨(R u55 Z2847 55),(R Z7618 u118 118),(R u55 Z2847 55),(R u55 Z2847 55)⟩,Z5020⟩,⟨⟨(R u85 Z1126 85),(R Z6260 u75 75),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u34 Z2153 34),(R Z7066 u75 75),(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z3077,Z5284⟩⟩,⟨⟨⟨Z345,Z5586,Z345,Z345⟩,⟨(R u96 Z1451 96),(R Z6622 u37 37),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2361 48),(R Z7331 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3454⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5813,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),(R (R Z6798 u37 37) u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2604 113),Z7492,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4750⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6046,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2004,(R Z6951 u37 37),Z2004,Z2004⟩,⟨Z2962,Z7779,Z2962,Z2962⟩,Z5071⟩,⟨⟨(R u32 Z1209 32),Z6300,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2205,(R Z7090 u118 118),Z2205,Z2205⟩,Z3108,Z5339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28833 ok28833)
