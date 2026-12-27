import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35925 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 92369916026920) (lf 115454224252948) (lf 548875)) (node (lf 12752117902) (lf 8043492064049366286352) (lf 1044950569250865202) (lf 12752117902)) (node (lf 12470404365078758056002) (lf 88519813054472) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136905775554777) (lf 9127100424) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 113811198828687) (lf 963859940924637212) (lf 1107967979624382486) (lf 113811198828687)) (node (lf 3825655861) (lf 7526983236581629083676) (lf 1108000964973789266) (lf 3825655861)) (node (lf 5973401673) (lf 17247387668) (lf 5973401673) (lf 5973401673)) (node (lf 2105599) (lf 76969169551372) (lf 2105599) (lf 2105599))) (node (node (lf 84628054252200188107210760) (lf 981879282807103532) (lf 7248166938) (lf 84628054252200188107210760)) (node (lf 8523341883) (lf 6862972508620426952734) (lf 8523341883) (lf 8523341883)) (node (lf 729121) (lf 137449758998564) (lf 729121) (lf 729121)) (node (lf 3326245) (lf 9076743917160580661260) (lf 3326245) (lf 3326245))) (node (node (lf 160532187676709) (lf 1135009369000796218) (lf 1098987168514752548) (lf 160532187676709)) (node (lf 14362984647) (lf 9372080991117006307372) (lf 14362984647) (lf 14362984647)) (node (lf 13577380161132188794928) (lf 17248993398) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3424599) (lf 9224254820455253835790) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188989885655154697) (lf 837759150552727568) (lf 13288128532) (lf 1188989885655154697)) (node (lf 11879686313) (lf 1134986279256653840) (lf 1108019656671526962) (lf 11879686313)) (node (lf 64327135158341) (lf 725157614727577612) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727731871803) (lf 1044909887320375304) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114908697059465) (lf 837756396606275614) (lf 9076680872263355498518) (lf 114908697059465)) (node (lf 16711622837) (lf 8043555121041219354652) (lf 1126035154961088620) (lf 16711622837)) (node (lf 1794139) (lf 88520752578582) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 76968230076428) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707979) (lf 918829992434565166) (lf 13288128538) (lf 50031738707979)) (node (lf 17114325151) (lf 9297996769550045495326) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 10805411890) (lf 1925349) (lf 1925349)) (node (lf 3326251) (lf 945833992576466958) (lf 3326251) (lf 3326251))) (node (node (lf 89464347826477860678565896) (lf 1135019267223158860) (lf 107756703334438) (lf 89464347826477860678565896)) (node (lf 15772278989) (lf 8043735278220454035508) (lf 15772278989) (lf 15772278989)) (node (lf 68727597867061) (lf 5534662808028219293704) (lf 68727597867061) (lf 68727597867061)) (node (lf 3260771) (lf 1125977980356362254) (lf 3260771) (lf 3260771)))) (node (node (node (lf 221195) (lf 783715955561054232) (lf 16509747220) (lf 221195)) (node (lf 64324987412501) (lf 7895918115857467949080) (lf 9003056050843736145988) (lf 64324987412501)) (node (lf 1761367) (lf 141296640294924) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 9002902895471056437256) (lf 2072701) (lf 2072701))) (node (node (lf 1243039678521868309) (lf 819747502097350696) (lf 10067214358) (lf 1243039678521868309)) (node (lf 12752224443) (lf 8855274910680699322396) (lf 12752224443) (lf 12752224443)) (node (lf 6241820749) (lf 10804936730) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 945832893064970252) (lf 3457297) (lf 3457297))) (node (node (lf 1302559) (lf 98966985834548) (lf 137447141638170) (lf 1302559)) (node (lf 2105533) (lf 9297978760649094119464) (lf 2105533) (lf 2105533)) (node (lf 16577781959) (lf 17248583748) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 882783596853805070) (lf 3506497) (lf 3506497))) (node (node (lf 7181131823) (lf 1135024764781297750) (lf 108858899480614) (lf 7181131823)) (node (lf 114912724033677) (lf 8043735281518988918842) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298276040563618382004) (lf 882780298318872584) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3277173) (lf 1107967979624251412) (lf 3277173) (lf 3277173)))) (node (node (node (lf 112711552966797) (lf 734173611149213724) (lf 882787994900398102) (lf 112711552966797)) (node (lf 34638307680279) (lf 819738699897421848) (lf 9224317901636362715206) (lf 34638307680279)) (node (lf 122609976631495) (lf 9529729038) (lf 122609976631495) (lf 122609976631495)) (node (lf 14093889002893577273406) (lf 137448081276936) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 100615985504407) (lf 783720897659125804) (lf 134148203511834) (lf 100615985504407)) (node (lf 8389107741) (lf 9372080982320913285148) (lf 8389107741) (lf 8389107741)) (node (lf 14967070935) (lf 137449758998554) (lf 14967070935) (lf 14967070935)) (node (lf 3293467) (lf 1098955282677383180) (lf 3293467) (lf 3293467))) (node (node (lf 999903581619609750) (lf 954863182198366262) (lf 7248166948) (lf 999903581619609750)) (node (lf 1459212463857246274) (lf 9297996777246626889772) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 8255283307) (lf 17248698450) (lf 8255283307) (lf 8255283307)) (node (lf 3490121) (lf 78072573640718) (lf 3490121) (lf 3490121))) (node (node (lf 90673421238059478307602444) (lf 6420151563962208682000) (lf 1108019656671526950) (lf 90673421238059478307602444)) (node (lf 5436465169) (lf 9372081013107238862932) (lf 5436465169) (lf 5436465169)) (node (lf 140204310323415) (lf 9076473698983914684424) (lf 140204310323415) (lf 140204310323415)) (node (lf 3219847) (lf 108856349065236) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335443) (lf 117658683621443) (lf 134148203626516) (lf 1335443)) (node (lf 3288719377) (lf 6715398548333900709904) (lf 1108000964973576242) (lf 3288719377)) (node (lf 120410953392339) (lf 88519813152776) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775325369) (lf 74770146443272) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 927837191354318991) (lf 1116982328255512604) (lf 945838390623223830) (lf 927837191354318991)) (node (lf 3825639465) (lf 8043492070646436053020) (lf 9076897078030818508882) (lf 3825639465)) (node (lf 8120901717) (lf 108862456250388) (lf 8120901717) (lf 8120901717)) (node (lf 3162371) (lf 1044912086343385100) (lf 3162371) (lf 3162371))) (node (node (lf 972865490711134344) (lf 1116987273641484332) (lf 137447141163034) (lf 972865490711134344)) (node (lf 4228243487) (lf 7822230222052832739358) (lf 4228243487) (lf 4228243487)) (node (lf 1827025) (lf 127550328455201) (lf 1827025) (lf 1827025)) (node (lf 3260711) (lf 9003056020057410568204) (lf 3260711) (lf 3260711))) (node (node (lf 161631296618535) (lf 116559171977288) (lf 1098993765584617508) (lf 161631296618535)) (node (lf 44535120453701) (lf 9372026949020989390894) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753663492304) (lf 1126034058066739316) (lf 140753663492304) (lf 140753663492304)) (node (lf 3539291) (lf 9002902898769591320590) (lf 3539291) (lf 3539291)))) (node (node (node (lf 92919001325701) (lf 954852740864573456) (lf 115455969345556) (lf 92919001325701)) (node (lf 16174686377) (lf 6346382606463792283672) (lf 108864805060676) (lf 16174686377)) (node (lf 102762089264516544363790356) (lf 76968230133772) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204713140467) (lf 1107960283043086344) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 114910844559497) (lf 954852741804097566) (lf 891795196839772182) (lf 114910844559497)) (node (lf 9150418326558640242840) (lf 6862999529118679597084) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12765696389844770185298) (lf 882794047717539862) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3547567) (lf 891789696731136012) (lf 3547567) (lf 3547567))) (node (node (lf 10404369013426501148682) (lf 954858784151855150) (lf 115455969345562) (lf 10404369013426501148682)) (node (lf 466977) (lf 981871586225750046) (lf 466977) (lf 466977)) (node (lf 1990887) (lf 135247849472033) (lf 1990887) (lf 1990887)) (node (lf 3277107) (lf 1098956382188765198) (lf 3277107) (lf 3277107))) (node (node (lf 127555698294953) (lf 1080977171206242382) (lf 7248166950) (lf 127555698294953)) (node (lf 15705161932) (lf 8043618185729653817398) (lf 15705161932) (lf 15705161932)) (node (lf 1675405039931916340) (lf 639585917232857096) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3309929) (lf 9076897040647423164430) (lf 3309929) (lf 3309929)))) (node (node (node (lf 42334217674763) (lf 837759151089598488) (lf 82465922433046) (lf 42334217674763)) (node (lf 12617973941) (lf 756688305114120216) (lf 1107993268392394820) (lf 12617973941)) (node (lf 47834326425623) (lf 1107974028415385612) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658419772) (lf 9076743914961557405704) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 30238650343447) (lf 918826693899681832) (lf 135249997512726) (lf 30238650343447)) (node (lf 16778756283) (lf 981870486714122268) (lf 16778756283) (lf 16778756283)) (node (lf 6241755165) (lf 108862456250394) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 1098955282677268492) (lf 3277077) (lf 3277077))) (node (node (lf 34636696870927) (lf 954862087988478004) (lf 3355754532) (lf 34636696870927)) (node (lf 1450145) (lf 9372026945722454507560) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 945864778902454305) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195205) (lf 1125977980355690510) (lf 3195205) (lf 3195205))) (node (node (lf 1342130966965370924) (lf 1144034163059310682) (lf 115455969345574) (lf 1342130966965370924)) (node (lf 12322848423588720590862) (lf 9298140900131284402234) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 2023543) (lf 74774038609928) (lf 2023543) (lf 2023543)) (node (lf 3211639) (lf 3355656212) (lf 3211639) (lf 3211639)))) (node (node (node (lf 918828892453732493) (lf 774704902311346204) (lf 82470620135446) (lf 918828892453732493)) (node (lf 65424633159703) (lf 8043618169236979400728) (lf 9224416980828165046342) (lf 65424633159703)) (node (lf 135804653068487) (lf 1098966829294845966) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578693311) (lf 639588114645499916) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 118208171532435) (lf 837764099630121004) (lf 107756703236122) (lf 118208171532435)) (node (lf 16980091067) (lf 6862945487022662680606) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 17247289380) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 882782500026875916) (lf 3473693) (lf 3473693))) (node (node (lf 270367) (lf 1116992774085738550) (lf 137447141163044) (lf 270367)) (node (lf 125358554316997) (lf 9150503889449974857772) (lf 125358554316997) (lf 125358554316997)) (node (lf 68727060930667) (lf 141302814310504) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457359) (lf 1044913185855258638) (lf 3457359) (lf 3457359))) (node (node (lf 103365905588364) (lf 5829873768000938803216) (lf 107759387836466) (lf 103365905588364)) (node (lf 7583965257) (lf 9372063014101892137072) (lf 7583965257) (lf 7583965257)) (node (lf 9372063017957968363734) (lf 882780298318921736) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 3416479) (lf 294932) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 13221601413) (lf 756694357259911184) (lf 945863679390810132) (lf 13221601413)) (node (lf 7583703085) (lf 819734301850910736) (lf 1108013059601662002) (lf 7583703085)) (node (lf 120410953375891) (lf 945844441561317384) (lf 120410953375891) (lf 120410953375891)) (node (lf 136904835801273) (lf 1044909887320277000) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 44531361898509) (lf 756694358199435294) (lf 1098960780235522070) (lf 44531361898509)) (node (lf 8120639529) (lf 9371657643955939688476) (lf 1126027458379612264) (lf 8120639529)) (node (lf 8120901657) (lf 10805411860) (lf 8120901657) (lf 8120901657)) (node (lf 3227907) (lf 1107962482066096140) (lf 3227907) (lf 3227907))) (node (node (lf 17044376608779) (lf 1144008871808360492) (lf 107759387836442) (lf 17044376608779)) (node (lf 12819325103) (lf 8043600158137004769310) (lf 12819325103) (lf 12819325103)) (node (lf 2105561) (lf 1318950) (lf 2105561) (lf 2105561)) (node (lf 3424553) (lf 135249326424076) (lf 3424553) (lf 3424553))) (node (node (lf 26940786663461) (lf 136350381572168) (lf 1108013059601661988) (lf 26940786663461)) (node (lf 57730333745223) (lf 7896026217641687826484) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577896691) (lf 630578715964833800) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 9002956941965119864846) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92368641532036) (lf 1134996725959720976) (lf 127550597431316) (lf 92368641532036)) (node (lf 168228903354419) (lf 8043483061248158040088) (lf 8560235113882099269700) (lf 168228903354419)) (node (lf 134704738771155) (lf 88520081686540) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067032763) (lf 882780301003620360) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7674638256168252833928) (lf 1116982328389730334) (lf 9224263832052555104278) (lf 7674638256168252833928)) (node (lf 8254890043) (lf 9371756723147742019612) (lf 8254890043) (lf 8254890043)) (node (lf 138003676356819) (lf 1107967979624341526) (lf 138003676356819) (lf 138003676356819)) (node (lf 3178765) (lf 9395453964) (lf 3178765) (lf 3178765))) (node (node (lf 51129237069837) (lf 1080959579020197934) (lf 1126015363751493658) (lf 51129237069837)) (node (lf 1564861) (lf 9298140884738121613342) (lf 1564861) (lf 1564861)) (node (lf 1990819) (lf 141304022384690) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 7231799294908138962958) (lf 3359031) (lf 3359031))) (node (node (lf 1044936280432255112) (lf 963886879429279828) (lf 137447141163046) (lf 1044936280432255112)) (node (lf 44535388872717) (lf 9371864823832450269238) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028021) (lf 78074452492296) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375473) (lf 82466727706644) (lf 3375473) (lf 3375473)))) (node (node (node (lf 42334217805837) (lf 927831143637172248) (lf 1044917583901573142) (lf 42334217805837)) (node (lf 16376103093) (lf 6862963498122637312024) (lf 9076897070334237114436) (lf 16376103093)) (node (lf 103367511432038939215151126) (lf 88520215707662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067245757) (lf 9003056017858387312648) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1252030385236410391) (lf 981877088682983464) (lf 2550431770) (lf 1252030385236410391)) (node (lf 4094124077) (lf 9298113862040845713436) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 141302814277658) (lf 8523604059) (lf 8523604059)) (node (lf 3277079) (lf 9395552268) (lf 3277079) (lf 3277079))) (node (node (lf 86441664234464075638292494) (lf 1116991674574110772) (lf 7248068644) (lf 86441664234464075638292494)) (node (lf 565315) (lf 6862999537914772619308) (lf 565315) (lf 565315)) (node (lf 136905372803241) (lf 108862456561734) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342661) (lf 891790796242845710) (lf 3342661) (lf 3342661))) (node (node (lf 1417261) (lf 1144046257687216240) (lf 15570108454) (lf 1417261)) (node (lf 14966972615) (lf 1135019264605519944) (lf 14966972615) (lf 14966972615)) (node (lf 69826975031351) (lf 1125974681820758024) (lf 69826975031351) (lf 69826975031351)) (node (lf 3375481) (lf 127550328356884) (lf 3375481) (lf 3375481)))) (node (node (node (lf 43432789811215) (lf 819744752848519196) (lf 82466727837718) (lf 43432789811215)) (node (lf 135802505322647) (lf 9372080980121890029592) (lf 135253218738246) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 88520752545812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099733975230) (lf 8559928838321111941132) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963870386017198226) (lf 918828892922937388) (lf 311322) (lf 963870386017198226)) (node (lf 12684992669) (lf 8043537107742221467678) (lf 12684992669) (lf 12684992669)) (node (lf 14966972575) (lf 115459526115364) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 7748524300655548481548) (lf 3440927) (lf 3440927))) (node (node (lf 1319071) (lf 918836589504331834) (lf 107759387836452) (lf 1319071)) (node (lf 1026937276964839556) (lf 8855401020266358947884) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 68727060930637) (lf 1157560359734657128) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277139) (lf 1107963581577969678) (lf 3277139) (lf 3277139))) (node (node (lf 3288719399) (lf 702640711539064848) (lf 1126007667169984562) (lf 3288719399)) (node (lf 16174948559) (lf 137449759055994) (lf 16174948559) (lf 16174948559)) (node (lf 9372063017957162926262) (lf 1098953083653931016) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 3539325) (lf 115454224154644) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 40133852274697) (lf 783715955024183312) (lf 1098986069003108372) (lf 40133852274697)) (node (lf 11879702701) (lf 954842291477479440) (lf 137447141638194) (lf 11879702701)) (node (lf 1089990970819895442) (lf 10805641224) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9445854496202495295672) (lf 1125974681820905480) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 79724190736521) (lf 783713201077731358) (lf 7748515298953851863062) (lf 79724190736521)) (node (lf 12416639129) (lf 6641602571436743295004) (lf 16375513196) (lf 12416639129)) (node (lf 16711885013) (lf 134151224066068) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 7231799293808627335180) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 837765199141748782) (lf 1126007667169984538) (lf 50031738724379)) (node (lf 12819292319) (lf 7896044219945569435678) (lf 12819292319) (lf 12819292319)) (node (lf 1153043564894748832) (lf 107762944606258) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3195179) (lf 78067875872782) (lf 3195179) (lf 3195179))) (node (node (lf 57727649128485) (lf 954875282128011340) (lf 16375513124) (lf 57727649128485)) (node (lf 99135754527523827993837576) (lf 8043618184630142189620) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577880275) (lf 630578717978099720) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 9076842997451894620174) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1812045835) (lf 734173610880778264) (lf 884756) (lf 1812045835)) (node (lf 31339638579237) (lf 6641539518842936737816) (lf 9076743947946906239044) (lf 31339638579237)) (node (lf 118761551708356) (lf 1157540562351046668) (lf 118761551708356) (lf 118761551708356)) (node (lf 9372081034555501002938) (lf 7748524298456525225992) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 46731190542357) (lf 774711505823563816) (lf 9076743922658138800150) (lf 46731190542357)) (node (lf 8254873651) (lf 9371765730346996776988) (lf 8254873651) (lf 8254873651)) (node (lf 6241869909) (lf 17247272986) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 76968364376076) (lf 3244303) (lf 3244303))) (node (node (lf 10738704524) (lf 1135002774548742190) (lf 1126027458379579418) (lf 10738704524)) (node (lf 2105535) (lf 7600842277067709333544) (lf 2105535) (lf 2105535)) (node (lf 16443547845) (lf 107759387836449) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 9076473702282449567758) (lf 3375425) (lf 3375425))) (node (node (lf 3959791627) (lf 1144030864524427348) (lf 13153894438) (lf 3959791627)) (node (lf 12249124504285802504204) (lf 9298276005921082507318) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104664330421) (lf 74768535683080) (lf 139104664330421) (lf 139104664330421)) (node (lf 3482023) (lf 1044917583901540372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112709673787525) (lf 1116982327987077144) (lf 1107967979624284182) (lf 112709673787525)) (node (lf 31339772698647) (lf 6715425574329711493144) (lf 945864780647383110) (lf 31339772698647)) (node (lf 119311441748119) (lf 1157532865903755278) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754468896956) (lf 1098953083654602760) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1252047979033116695) (lf 1116985074618228776) (lf 115454224138266) (lf 1252047979033116695)) (node (lf 4094074909) (lf 9150566931048665137180) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 134151224066074) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 945832893065084940) (lf 3490073) (lf 3490073))) (node (node (lf 105014031999119) (lf 100066497462326) (lf 107756703334436) (lf 105014031999119)) (node (lf 46734412161093) (lf 9371765739143089799212) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425576) (lf 1098987171535028294) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293511) (lf 9529753614) (lf 3293511) (lf 3293511))) (node (node (lf 7315234853) (lf 1144052852273938499) (lf 137447141638182) (lf 7315234853)) (node (lf 999913480378695822) (lf 9372026965513663807564) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204444672215) (lf 7231799291609604079624) (lf 140204444672215) (lf 140204444672215)) (node (lf 3473785) (lf 137447140966420) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9961593105864873598986) (lf 918823944650850332) (lf 1044917583901671446) (lf 9961593105864873598986)) (node (lf 135252279746710) (lf 6641539521041959993372) (lf 127557442535506) (lf 135252279746710)) (node (lf 9076798002144061472918) (lf 17247272980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056895) (lf 675616911396077580) (lf 1056895) (lf 1056895))) (node (node (lf 13745439023113) (lf 954857689941966892) (lf 107756703334426) (lf 13745439023113)) (node (lf 1564735) (lf 7527046288075924013086) (lf 1564735) (lf 1564735)) (node (lf 778273) (lf 17247862820) (lf 778273) (lf 778273)) (node (lf 3195173) (lf 8560235083095773691916) (lf 3195173) (lf 3195173))) (node (node (lf 29140078370853) (lf 981886984287633466) (lf 945864778902454308) (lf 29140078370853)) (node (lf 1468220762355195970) (lf 9371927868729675431980) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13429788193594314407980) (lf 135250735710316) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3391829) (lf 882783599538503694) (lf 3391829) (lf 3391829))) (node (node (lf 12752126127) (lf 6862900443329807499280) (lf 13288128562) (lf 12752126127)) (node (lf 16174948497) (lf 88519813005320) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950812216) (lf 882780298319003656) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3441023) (lf 134148203528212) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 17314627594) (lf 95668450910254) (lf 127550328553492) (lf 17314627594)) (node (lf 1450033) (lf 6420223621556246741008) (lf 115455969345586) (lf 1450033)) (node (lf 1522263958689046594) (lf 74769206878216) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905775554745) (lf 1098953083654012936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 95668115996815) (lf 963856087936163868) (lf 1125982378402299926) (lf 95668115996815)) (node (lf 3825655849) (lf 7600770212876601507868) (lf 134154512400466) (lf 3825655849)) (node (lf 8120901719) (lf 107756703195156) (lf 8120901719) (lf 8120901719)) (node (lf 2105597) (lf 882782497342128140) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107194376) (lf 1080958479508570156) (lf 409626) (lf 84628054252200188107194376)) (node (lf 4228309039) (lf 783713201413275678) (lf 4228309039) (lf 4228309039)) (node (lf 663585) (lf 141304022384676) (lf 663585) (lf 663585)) (node (lf 3162407) (lf 9224317869750525509644) (lf 3162407) (lf 3162407))) (node (node (lf 1315079681447624741) (lf 1144016570873266234) (lf 1044950569250865188) (lf 1315079681447624741)) (node (lf 15436726471) (lf 7822230230848925761582) (lf 15436726471) (lf 15436726471)) (node (lf 13577380161131920359472) (lf 16778535034) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539287) (lf 7748524301755060109326) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1188989886728896521) (lf 89619861930000) (lf 1098987168514752532) (lf 1188989886728896521)) (node (lf 11879686289) (lf 9372026932528314974224) (lf 7748524331441874059332) (lf 11879686289)) (node (lf 46734814781461) (lf 88520081440780) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243630651) (lf 74774038855688) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 114910844559503) (lf 89620801454110) (lf 9224254824853300346902) (lf 114910844559503)) (node (lf 12416524441) (lf 9297933718055750565916) (lf 135256305746036) (lf 12416524441)) (node (lf 67626206978131) (lf 82465788272662) (lf 67626206978131) (lf 67626206978131)) (node (lf 3449251) (lf 76968364294156) (lf 3449251) (lf 3449251))) (node (node (lf 10404224882845128286218) (lf 927837191689322542) (lf 1107994367903711258) (lf 10404224882845128286218)) (node (lf 9371806279240076607646) (lf 9371783745845017919518) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990885) (lf 17247862834) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 1044913185855012878) (lf 3391789) (lf 3391789))) (node (node (lf 128104984289417) (lf 1144026466477916236) (lf 108856349179942) (lf 128104984289417)) (node (lf 15772377293) (lf 9298113875234985246772) (lf 15772377293) (lf 15772377293)) (node (lf 66528305913909) (lf 639585915622244360) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309923) (lf 134149948997646) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1155085) (lf 810737553325326360) (lf 16778215444) (lf 1155085)) (node (lf 64325255864357) (lf 8043492068447412797464) (lf 9076843027138708570180) (lf 64325255864357)) (node (lf 48934106488855) (lf 10805673996) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727732084845) (lf 8560235080896750436360) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1243039680132481045) (lf 837761900606865448) (lf 1098960780235997206) (lf 1243039680132481045)) (node (lf 137451705696443) (lf 9150422815860589019164) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369941) (lf 8657453082) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 1044912086343516172) (lf 3490065) (lf 3490065))) (node (node (lf 17044242358287) (lf 98960878886964) (lf 16375513114) (lf 17044242358287)) (node (lf 1515697) (lf 8043618178033072422952) (lf 1515697) (lf 1515697)) (node (lf 135255501365446) (lf 1098986072023400516) (lf 135255501365446) (lf 135255501365446)) (node (lf 3522881) (lf 945833992576516110) (lf 3522881) (lf 3522881))) (node (node (lf 7181033483) (lf 1144031964036055126) (lf 13288128550) (lf 7181033483)) (node (lf 114362968211596) (lf 8043744288718243676218) (lf 114362968211596) (lf 114362968211596)) (node (lf 9150688575524852891828) (lf 891787497707831304) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3309941) (lf 1125982378402168852) (lf 3309941) (lf 3309941)))) (node (node (node (lf 774704907479523460) (lf 711654507528044572) (lf 891795194289356822) (lf 774704907479523460)) (node (lf 30239992635415) (lf 7896026202248525037592) (lf 1044943972449714246) (lf 30239992635415)) (node (lf 135804116164807) (lf 10805690382) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093889002893308837950) (lf 9224470989938833129480) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 118208171548823) (lf 810742501865848876) (lf 135247849357338) (lf 118208171548823)) (node (lf 12685107381) (lf 6420223629252828135454) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 141304022384666) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 1107962482066341900) (lf 3375389) (lf 3375389))) (node (node (lf 999903581619609742) (lf 963870386754863158) (lf 409636) (lf 999903581619609742)) (node (lf 125908377247941) (lf 918828887084433452) (lf 125908377247941) (lf 125908377247941)) (node (lf 893035) (lf 1098993768604794962) (lf 893035) (lf 893035)) (node (lf 3539273) (lf 9529769998) (lf 3539273) (lf 3539273))) (node (node (lf 103365905588364) (lf 6862873421732043227152) (lf 891820483057057842) (lf 103365905588364)) (node (lf 5436448841) (lf 9372026971011221946454) (lf 5436448841) (lf 5436448841)) (node (lf 140204310323383) (lf 9224047651573859532808) (lf 140204310323383) (lf 140204310323383)) (node (lf 3244411) (lf 115454224138260) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 10872832132) (lf 734170311808974864) (lf 135247849472020) (lf 10872832132)) (node (lf 7583703087) (lf 783705504831881232) (lf 127550597431346) (lf 7583703087)) (node (lf 118211795902611) (lf 88519813251080) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641238745) (lf 882780298319020040) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 113261375897743) (lf 1134996726765027356) (lf 1044917583901769750) (lf 113261375897743)) (node (lf 3825639449) (lf 8855148809891132719132) (lf 9224471030620763357266) (lf 3825639449)) (node (lf 5973385241) (lf 115459526115348) (lf 5973385241) (lf 5973385241)) (node (lf 3187075) (lf 76973061865484) (lf 3187075) (lf 3187075))) (node (node (lf 972878685320454294) (lf 1135001675037114412) (lf 891820483057057818) (lf 972878685320454294)) (node (lf 8523341871) (lf 7896017198347805163550) (lf 8523341871) (lf 8523341871)) (node (lf 2105567) (lf 127554154201126) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 9396125708) (lf 3309863) (lf 3309863))) (node (node (lf 161631833489447) (lf 117658683621448) (lf 127550597431332) (lf 161631833489447)) (node (lf 48933166964805) (lf 6863008549512073887796) (lf 48933166964805) (lf 48933166964805)) (node (lf 140753663492272) (lf 1126035157578367094) (lf 140753663492272) (lf 140753663492272)) (node (lf 3318163) (lf 9076689875064563744782) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001391241) (lf 963859940119330832) (lf 14093533204) (lf 92919001391241)) (node (lf 16174686353) (lf 6641530511643681980440) (lf 9002902928456405270596) (lf 16174686353)) (node (lf 102762974726248130400632852) (lf 88520081571852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204713140459) (lf 1125974681821003784) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 7674566190327676371080) (lf 963859941058854942) (lf 108861718052886) (lf 7674566190327676371080)) (node (lf 1531963) (lf 810733699665920028) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625000986) (lf 882787998994300950) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178761) (lf 945832893064888332) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 963865988708352046) (lf 14093533210) (lf 1286173)) (node (lf 1056825) (lf 8043744273325080887326) (lf 1056825) (lf 1056825)) (node (lf 1892515) (lf 135250735710258) (lf 1892515) (lf 1892515)) (node (lf 3309875) (lf 675618011176157198) (lf 3309875) (lf 3309875))) (node (node (lf 127555161366664) (lf 1117005968225271886) (lf 409638) (lf 127555161366664)) (node (lf 15705260236) (lf 9371783759039157452854) (lf 15705260236) (lf 15705260236)) (node (lf 1675407238955171892) (lf 7231763262812585050120) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3178861) (lf 82465117093908) (lf 3178861) (lf 3178861)))) (node (node (node (lf 24740957921293) (lf 89620398800920) (lf 82466727739414) (lf 24740957921293)) (node (lf 134153036562613) (lf 7822176175558769311768) (lf 134153572876356) (lf 134153036562613)) (node (lf 65426781003799) (lf 1125988426924900364) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658288700) (lf 9224317867551502254088) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 47830836387863) (lf 927833893154439208) (lf 137449020801046) (lf 47830836387863)) (node (lf 16778772667) (lf 7822338307344378200092) (lf 16778772667) (lf 16778772667)) (node (lf 8389369885) (lf 115459526115354) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 1107962482066227212) (lf 3293461) (lf 3293461))) (node (node (lf 52228882915343) (lf 963869287243235380) (lf 107756703236132) (lf 52228882915343)) (node (lf 2105521) (lf 9372080988917983051816) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 945864784204152902) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227973) (lf 78067876003854) (lf 3227973) (lf 3227973))) (node (node (lf 1342130966160048138) (lf 1117024659922944112) (lf 14093533222) (lf 1342130966160048138)) (node (lf 14027448519) (lf 9371927876426256826426) (lf 14027448519) (lf 14027448519)) (node (lf 69827109511255) (lf 9126969352) (lf 69827109511255) (lf 69827109511255)) (node (lf 3228023) (lf 107756703137812) (lf 3228023) (lf 3228023)))) (node (node (node (lf 918828892453707908) (lf 783715955829489692) (lf 10066624534) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 981868287690866712) (lf 13288439878) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 1107974028549603342) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310257855) (lf 639588115316588556) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 118209782210711) (lf 837764093187670060) (lf 108856349081626) (lf 118209782210711)) (node (lf 12685058221) (lf 756691603649003550) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 17247387684) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 107761535320076) (lf 3490077) (lf 3490077))) (node (node (lf 270365) (lf 1135007172595253302) (lf 891820483057057828) (lf 270365)) (node (lf 116561924366468) (lf 9371864818334892130348) (lf 116561924366468) (lf 116561924366468)) (node (lf 68726792478797) (lf 15570575464) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162451) (lf 78072573739022) (lf 3162451) (lf 3162451))) (node (node (lf 12617883788) (lf 6346382602065745772560) (lf 13153894450) (lf 12617883788)) (node (lf 5436416017) (lf 9372081028500401651824) (lf 5436416017) (lf 5436416017)) (node (lf 9372063017957968363702) (lf 891787497707880456) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 3441021) (lf 134148203511828) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 107761535877253) (lf 756683906732064784) (lf 1044942872669356052) (lf 107761535877253)) (node (lf 3288670225) (lf 9371765723749927010320) (lf 884786) (lf 3288670225)) (node (lf 1089990970954121427) (lf 1044909887320236040) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9445854497302812360920) (lf 9127116808) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 82209907429036952849072140) (lf 774708756708950046) (lf 1107967979624480790) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 6641584557038233780252) (lf 134155988795496) (lf 8120639513)) (node (lf 14564384981) (lf 17247862804) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 1125976880844013580) (lf 3252619) (lf 3252619))) (node (node (lf 32437673631771) (lf 810743601377476654) (lf 13153894426) (lf 32437673631771)) (node (lf 12819325087) (lf 9371765731446508404766) (lf 12819325087) (lf 12819325087)) (node (lf 1777825) (lf 2105382) (lf 1777825) (lf 1777825)) (node (lf 3506473) (lf 9224479999337111142412) (lf 3506473) (lf 3506473))) (node (node (lf 22542605918217) (lf 136347495497795) (lf 884772) (lf 22542605918217)) (node (lf 57729259986953) (lf 8043600170231632674868) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846332147) (lf 630578716367486984) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 9076743918260092289038) (lf 3473761) (lf 3473761)))) (node (node (node (lf 92369178402948) (lf 1144003925214478352) (lf 15570108436) (lf 92369178402948)) (node (lf 168229171789875) (lf 6198817661073102192664) (lf 945863681135755332) (lf 168229171789875)) (node (lf 134704470319301) (lf 882794047046451212) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204578660539) (lf 107761266884616) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14161207443) (lf 1116979577060089886) (lf 8560235088593331830806) (lf 14161207443)) (node (lf 4228341811) (lf 6863008536317934354460) (lf 4228341811) (lf 4228341811)) (node (lf 16846151899) (lf 1107967980363235350) (lf 16846151899) (lf 16846151899)) (node (lf 3244301) (lf 1098955282677186572) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280084) (lf 1080959575597277230) (lf 127550597431322) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 9371927861033094037534) (lf 1564857) (lf 1564857)) (node (lf 1089999768121016482) (lf 891820489163980868) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3522871) (lf 7305586271203111387150) (lf 3522871) (lf 3522871))) (node (node (lf 3959808045) (lf 1080980469741125716) (lf 945863679390810150) (lf 3959808045)) (node (lf 59929625468997) (lf 9371900852629469298742) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905641074869) (lf 9002650693891923230728) (lf 136905641074869) (lf 136905641074869)) (node (lf 3408241) (lf 882787994900283412) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9887652997286160605194) (lf 954852741401444376) (lf 82470620053526) (lf 9887652997286160605194)) (node (lf 134153036562613) (lf 7822194189957278826520) (lf 9224471022924181962820) (lf 134153036562613)) (node (lf 103367511432038939215052822) (lf 141296773840910) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754468946164) (lf 9076842994153359736840) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1252047977422454807) (lf 1080956280485314600) (lf 3355738138) (lf 1252047977422454807)) (node (lf 4094124061) (lf 9298122869240100470812) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 10805411866) (lf 6376087583) (lf 6376087583)) (node (lf 3375385) (lf 1107962482066243596) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614550798358) (lf 1135006073083625524) (lf 311332) (lf 86441664369572614550798358)) (node (lf 581699) (lf 7822230229749414133804) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 13288128545) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162439) (lf 945833992576598030) (lf 3162439) (lf 3162439))) (node (node (lf 3288703013) (lf 1135043456478969976) (lf 1108013059601661990) (lf 3288703013)) (node (lf 13893165199) (lf 1144046255204073544) (lf 13893165199) (lf 13893165199)) (node (lf 1684415537923154006) (lf 675614713312362504) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3408249) (lf 7247970324) (lf 3408249) (lf 3408249)))) (node (node (node (lf 43433863553039) (lf 819740898585133084) (lf 882787994900414486) (lf 43433863553039)) (node (lf 104465954168982) (lf 6198817663272125448220) (lf 137452242026566) (lf 104465954168982)) (node (lf 8191327264458147414166) (lf 10804740116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153061709118423230) (lf 639588120148426764) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 963870386419859607) (lf 918828887084392492) (lf 134148203528218) (lf 963870386419859607)) (node (lf 16980091053) (lf 6420241643651337650206) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 127554154201124) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 891789699281633292) (lf 3490079) (lf 3490079))) (node (node (lf 1319069) (lf 927843788759089210) (lf 13153894436) (lf 1319069)) (node (lf 1630279) (lf 9150548925446248644652) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 1126027460996972648) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293523) (lf 7305793436785970806798) (lf 3293523) (lf 3293523))) (node (node (lf 3288719375) (lf 8043483056850111528976) (lf 945864778902454322) (lf 3288719375)) (node (lf 14027448465) (lf 725156514947497992) (lf 14027448465) (lf 14027448465)) (node (lf 9372058511608756486326) (lf 1125974681820807176) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 3359103) (lf 127550328455188) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 40134926016521) (lf 783705504496336912) (lf 945864778902454292) (lf 40134926016521)) (node (lf 11879702697) (lf 963849490866438160) (lf 16375513138) (lf 11879702697)) (node (lf 1089990970954113170) (lf 1098966828892192776) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2056315) (lf 882780298319118344) (lf 2056315) (lf 2056315))) (node (node (lf 97316511015053) (lf 810737553727979550) (lf 8560172038198548529174) (lf 97316511015053)) (node (lf 16711622839) (lf 6862963500321660567580) (lf 16509747308) (lf 16711622839)) (node (lf 14564368537) (lf 141303619682324) (lf 14564368537) (lf 14564368537)) (node (lf 3318163) (lf 675616917167456268) (lf 3318163) (lf 3318163))) (node (node (lf 32437673615371) (lf 837765192699297838) (lf 945864778902454298) (lf 32437673615371)) (node (lf 17114325175) (lf 8043618172535514284062) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 108862456250418) (lf 876611) (lf 876611)) (node (lf 3244331) (lf 78068681179150) (lf 3244331) (lf 3244331))) (node (node (lf 57727112224777) (lf 963882481382768716) (lf 16509747236) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 954862082686779444) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846315731) (lf 8559919828922833928200) (lf 16846315731) (lf 16846315731)) (node (lf 3162467) (lf 9224416950041839468558) (lf 3162467) (lf 3162467)))) (node (node (node (lf 106507) (lf 756694357796782104) (lf 134148204101652) (lf 106507)) (node (lf 33538661834789) (lf 6862900447727854010392) (lf 9224317900536851087428) (lf 33538661834789)) (node (lf 134154915848402) (lf 1157552656979132428) (lf 134154915848402) (lf 134154915848402)) (node (lf 9372081034554964132026) (lf 8560181037701221892104) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 46732801155093) (lf 774711499381112872) (lf 9224317875248083648534) (lf 46732801155093)) (node (lf 67623924949019) (lf 7822257242551085383708) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869901) (lf 10804838426) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 76969169682444) (lf 3375377) (lf 3375377))) (node (node (lf 12617777309) (lf 1144009973803499566) (lf 884762) (lf 12617777309)) (node (lf 1548473) (lf 810740296735686696) (lf 1548473) (lf 1548473)) (node (lf 134155989721284) (lf 107762944933956) (lf 134155989721284) (lf 134155989721284)) (node (lf 3408193) (lf 78067741704206) (lf 3408193) (lf 3408193))) (node (node (lf 7181131821) (lf 981902377450422358) (lf 1098986069003108390) (lf 7181131821)) (node (lf 14027432133) (lf 9372062982216054931510) (lf 14027432133) (lf 14027432133)) (node (lf 134705544077493) (lf 74769206771720) (lf 134705544077493) (lf 134705544077493)) (node (lf 3506545) (lf 82470620020756) (lf 3506545) (lf 3506545)))) (node (node (node (lf 95118293082253) (lf 1116976278525206552) (lf 1125982378402201622) (lf 95118293082253)) (node (lf 65424767508519) (lf 6862999526919656341528) (lf 115462009143366) (lf 65424767508519)) (node (lf 135804250415303) (lf 891801246435426318) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 1125974681821478920) (lf 2089087) (lf 2089087))) (node (node (lf 87421443301523) (lf 1134999476013858856) (lf 127550328438810) (lf 87421443301523)) (node (lf 8389107765) (lf 9298140883638609985564) (lf 8389107765) (lf 8389107765)) (node (lf 8523604047) (lf 141303619682330) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 1044912086343630860) (lf 3522841) (lf 3522841))) (node (node (lf 122606218043535) (lf 918834390481076278) (lf 108856349179940) (lf 122606218043535)) (node (lf 11953868503918762827842) (lf 837764093523214380) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1117024664621465768) (lf 1107994370789785670) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3342663) (lf 1098956382188896270) (lf 3342663) (lf 3342663))) (node (node (lf 7315234829) (lf 5756068777307456864272) (lf 16375513126) (lf 7315234829)) (node (lf 1712209) (lf 9372081008709192351820) (lf 1712209) (lf 1712209)) (node (lf 140204444672183) (lf 7305586267904576503816) (lf 140204444672183) (lf 140204444672183)) (node (lf 3506553) (lf 2550431764) (lf 3506553) (lf 3506553)))) (node (node (node (lf 96217938927759) (lf 918820090991370268) (lf 82470620151830) (lf 96217938927759)) (node (lf 1107989974287310998) (lf 6715326497336932417564) (lf 9003056058540317540434) (lf 1107989974287310998)) (node (lf 9076798001593970114710) (lf 10804838420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056893) (lf 76967558938636) (lf 1056893) (lf 1056893))) (node (node (lf 31337759301641) (lf 954857684640227372) (lf 108856349179930) (lf 31337759301641)) (node (lf 4228341815) (lf 7895981169550786134046) (lf 4228341815) (lf 4228341815)) (node (lf 761945) (lf 2105380) (lf 761945) (lf 761945)) (node (lf 3227941) (lf 945832894810177548) (lf 3227941) (lf 3227941))) (node (node (lf 1315079681447624741) (lf 1080966176089964602) (lf 1044943972181000228) (lf 1315079681447624741)) (node (lf 1468220762757849154) (lf 9150666019036560490540) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13429734148749316948012) (lf 137449758998636) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3424597) (lf 107761669537806) (lf 3424597) (lf 3424597))) (node (node (lf 11812593806) (lf 711647910793822224) (lf 1098987168514752562) (lf 11812593806)) (node (lf 1080978823360118928) (lf 74775447896072) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 113643749955258445145505848) (lf 891787497707962376) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3473791) (lf 135247849373716) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 1204357) (lf 100066497421366) (lf 7248166932) (lf 1204357)) (node (lf 3288719405) (lf 756683907067609104) (lf 14093533234) (lf 3288719405)) (node (lf 1522266157712302146) (lf 88519813136392) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905775456473) (lf 1107960283042971656) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 113260302041231) (lf 981870486714081308) (lf 882787994900512790) (lf 113260302041231)) (node (lf 3825655833) (lf 7822131141761518780444) (lf 135254024044626) (lf 3825655833)) (node (lf 5973401625) (lf 107762944606228) (lf 5973401625) (lf 5973401625)) (node (lf 2105593) (lf 891789696731086860) (lf 2105593) (lf 2105593))) (node (node (lf 119307280507017) (lf 1080958476085649452) (lf 134148203626522) (lf 119307280507017)) (node (lf 4228309023) (lf 6715425577628246376478) (lf 4228309023) (lf 4228309023)) (node (lf 106390194915959185433296928) (lf 107762944606246) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211559) (lf 1044912086612508684) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 112161125400648) (lf 115455969345572) (lf 30239724216359)) (node (lf 15436792007) (lf 8043618181331607306286) (lf 15436792007) (lf 15436792007)) (node (lf 111225898279994892218925104) (lf 16778272890) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3359067) (lf 891790798793261070) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1188989886728962057) (lf 918823943845543952) (lf 1126008766681628692) (lf 1188989886728962057)) (node (lf 16174686381) (lf 9372080975723843518480) (lf 8560181070686570725444) (lf 16174686381)) (node (lf 64327135158293) (lf 725162012774154252) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243499579) (lf 9127215112) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 97316510998665) (lf 918823944785068062) (lf 7748524306153106620438) (lf 97316510998665)) (node (lf 16711622825) (lf 6862972507520915324956) (lf 137455329034356) (lf 16711622825)) (node (lf 52232909905947) (lf 88520752660502) (lf 52232909905947) (lf 52232909905947)) (node (lf 3482023) (lf 76969169600524) (lf 3482023) (lf 3482023))) (node (node (lf 10404368998033204142090) (lf 927837185984978990) (lf 1126008766681628698) (lf 10404368998033204142090)) (node (lf 516153) (lf 927828389891997726) (lf 516153) (lf 516153)) (node (lf 1876131) (lf 1318962) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 78072573493262) (lf 3162419) (lf 3162419))) (node (node (lf 128105521160329) (lf 954876381639639118) (lf 115454224252966) (lf 128105521160329)) (node (lf 128657491869900) (lf 9372026952319524274228) (lf 128657491869900) (lf 128657491869900)) (node (lf 68727329169461) (lf 639585916293333000) (lf 68727329169461) (lf 68727329169461)) (node (lf 3342691) (lf 135249460641806) (lf 3342691) (lf 3342691)))) (node (node (node (lf 15944059559947) (lf 819744752580083736) (lf 1126034055449444372) (lf 15944059559947)) (node (lf 64324987297813) (lf 6420223625954293252120) (lf 13154222148) (lf 64324987297813)) (node (lf 52232641470535) (lf 1098966829160628236) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727329366109) (lf 115457848393736) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1243039680132513813) (lf 92369916067880) (lf 1107967979624955926) (lf 1243039680132513813)) (node (lf 137451705696443) (lf 9297996768450533867548) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241820701) (lf 17247387674) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 76973061996556) (lf 3522833) (lf 3522833))) (node (node (lf 34636696870935) (lf 918833290969448500) (lf 16509747226) (lf 34636696870935)) (node (lf 1515681) (lf 954855485617012776) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 1107993271278157892) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 1044913185855062030) (lf 3547567) (lf 3547567))) (node (node (lf 7181131787) (lf 1135026963804553306) (lf 1107994367903711270) (lf 7181131787)) (node (lf 1695823) (lf 8855419042361449857082) (lf 1695823) (lf 1695823)) (node (lf 9298262528114529304756) (lf 945830694041583624) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3342709) (lf 2416132116) (lf 3342709) (lf 3342709)))) (node (node (node (lf 918820095555379332) (lf 756694358065217564) (lf 945838390623109142) (lf 918820095555379332)) (node (lf 65424633258023) (lf 9371765728147973521432) (lf 127556637229126) (lf 65424633258023)) (node (lf 118211661586583) (lf 9530515470) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578889951) (lf 9224479997138087886856) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 118209782161559) (lf 810742495423397932) (lf 137447141048346) (lf 118209782161559)) (node (lf 12685107373) (lf 6641584558137745408030) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 2550431777) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 1125976880844259340) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627843072142) (lf 981884785264377910) (lf 134148203626532) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 963864884029227052) (lf 117111747289221) (lf 117111747289221)) (node (lf 1007723) (lf 1108000967859552338) (lf 1007723) (lf 1007723)) (node (lf 3490125) (lf 882783596854001678) (lf 3490125) (lf 3490125))) (node (node (lf 12617908397) (lf 684626313029550096) (lf 945863679390810162) (lf 12617908397)) (node (lf 7583965261) (lf 9372081014206750490710) (lf 7583965261) (lf 7583965261)) (node (lf 140204310192311) (lf 74769206820872) (lf 140204310192311) (lf 140204310192311)) (node (lf 3375485) (lf 127550328438804) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 9463472261) (lf 734172510832263184) (lf 137447141163028) (lf 9463472261)) (node (lf 3288703017) (lf 7600842263873569800208) (lf 15570108466) (lf 3288703017)) (node (lf 120410819158163) (lf 882794046778015752) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641238713) (lf 891787497707978760) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187857) (lf 1134992876326379548) (lf 82470620250134) (lf 1187857)) (node (lf 8120639541) (lf 9150296715071022415900) (lf 15570141288) (lf 8120639541)) (node (lf 8120901705) (lf 127554154201108) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 9395404812) (lf 3195139) (lf 3195139))) (node (node (lf 7969822190145161576584) (lf 1135001672419401772) (lf 945863679390810138) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 8043591150937750011934) (lf 8523341855) (lf 8523341855)) (node (lf 1826977) (lf 141302814277670) (lf 1826977) (lf 1826977)) (node (lf 3326247) (lf 1098955282677858316) (lf 3326247) (lf 3326247))) (node (node (lf 161631833538599) (lf 131952334995528) (lf 15570108452) (lf 161631833538599)) (node (lf 57729259987013) (lf 819754093060210740) (lf 57729259987013) (lf 57729259987013)) (node (lf 140753663295664) (lf 1157562559697469558) (lf 140753663295664) (lf 140753663295664)) (node (lf 3375457) (lf 8560235084195285319694) (lf 3375457) (lf 3375457)))) (node (node (node (lf 756688309946753156) (lf 1080953530431176720) (lf 1098993765584617492) (lf 756688309946753156)) (node (lf 32439284441139) (lf 6862891440528599253016) (lf 9076689904751377694788) (lf 32439284441139)) (node (lf 102762974726248130400518164) (lf 141296639705100) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204713140443) (lf 7748515291257270468616) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 7674638256168252850316) (lf 981874339568369694) (lf 9002902903167637831702) (lf 7674638256168252850316)) (node (lf 4094124083) (lf 7822230220953321111580) (lf 4094124083) (lf 4094124083)) (node (lf 12765696389844770185242) (lf 10805755926) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3211529) (lf 1044912086343434252) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 963865983540813870) (lf 1098993765584617498) (lf 15944730714125)) (node (lf 401441) (lf 8855419026968287068190) (lf 401441) (lf 401441)) (node (lf 1990891) (lf 141303753916466) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 675618011847245838) (lf 3326259) (lf 3326259))) (node (node (lf 127555698237576) (lf 1135020366734786638) (lf 134148203626534) (lf 127555698237576)) (node (lf 15705260238) (lf 963870381587365942) (lf 15705260238) (lf 15705260238)) (node (lf 139104664576213) (lf 7305550239107557474312) (lf 139104664576213) (lf 139104664576213)) (node (lf 3244397) (lf 82465788182548) (lf 3244397) (lf 3244397)))) (node (node (node (lf 42333143965709) (lf 83567716098072) (lf 882787994900316182) (lf 42333143965709)) (node (lf 134153036562613) (lf 7895963151853741735960) (lf 135253084520516) (lf 134153036562613)) (node (lf 52232641372183) (lf 88520215658510) (lf 52232641372183) (lf 52232641372183)) (node (lf 114852675792889672121417788) (lf 1044909887589253128) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 47832447000599) (lf 954855490918711336) (lf 9076897045045469675542) (lf 47832447000599)) (node (lf 1548349) (lf 9298077833243826683932) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 141301337702426) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 76969169698828) (lf 3326229) (lf 3326229))) (node (node (lf 52231030431771) (lf 981883685752750132) (lf 108856349081636) (lf 52231030431771)) (node (lf 2105505) (lf 783720897994670124) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 945864782056669254) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260741) (lf 78068681310222) (lf 3260741) (lf 3260741))) (node (node (lf 1342130966965354506) (lf 1117024657037197379) (lf 1098993765584617510) (lf 1342130966965354506)) (node (lf 14027448463) (lf 9372026955618059157562) (lf 14027448463) (lf 14027448463)) (node (lf 69827109511223) (lf 1098953083653881864) (lf 69827109511223) (lf 69827109511223)) (node (lf 3252619) (lf 108856348983316) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1171471) (lf 783712101566103580) (lf 1098960780235407382) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 1134990677303164952) (lf 1098987168515063878) (lf 93696104730989123407757334)) (node (lf 135804653068439) (lf 1157560353694859278) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153061709118619870) (lf 639588116256112652) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 819742003801809042) (lf 94568939323436) (lf 115454224154650) (lf 819742003801809042)) (node (lf 12685058205) (lf 7600815249972386922526) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 107762944606244) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 9002893890470824935436) (lf 3359007) (lf 3359007))) (node (node (lf 270361) (lf 1144014371850010678) (lf 945863679390810148) (lf 270361)) (node (lf 125358017388676) (lf 9150539918246993887276) (lf 125358017388676) (lf 125358017388676)) (node (lf 68726792478765) (lf 17248878696) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195219) (lf 9529868302) (lf 3195219) (lf 3195219))) (node (node (lf 103365905588364) (lf 6641530507245635469328) (lf 1098986069003108402) (lf 103365905588364)) (node (lf 7583965201) (lf 9372081032898448162936) (lf 7583965201) (lf 7583965201)) (node (lf 9372063017957968232630) (lf 1044909887320178696) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 3473789) (lf 3355754516) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1122313) (lf 774708755769425936) (lf 107759387836436) (lf 1122313)) (node (lf 7583703081) (lf 8043618164838932889616) (lf 134148204101682) (lf 7583703081)) (node (lf 981902380739747986) (lf 1044923633363648520) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9445854497302812229816) (lf 1098953083654029320) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849072136) (lf 774706001822973982) (lf 1125982378402398230) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 756690504137375772) (lf 135255500439656) (lf 12416639157)) (node (lf 16711885015) (lf 1318932) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 675616911664529420) (lf 3260675) (lf 3260675))) (node (node (lf 50029859676187) (lf 819750800632234030) (lf 1098986069003108378) (lf 50029859676187)) (node (lf 17114325179) (lf 837756396941819934) (lf 17114325179) (lf 17114325179)) (node (lf 2105553) (lf 141303753916454) (lf 2105553) (lf 2105553)) (node (lf 3522857) (lf 78067070566414) (lf 3522857) (lf 3522857))) (node (node (lf 57727112241189) (lf 138549404860488) (lf 134148204101668) (lf 57727112241189)) (node (lf 57729259970569) (lf 9371765743541136310324) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662547) (lf 630578717038575624) (lf 16443662547) (lf 16443662547)) (node (lf 3490145) (lf 1044913186124136462) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92369178460297) (lf 734172511369134104) (lf 1099005860212703252) (lf 92369178460297)) (node (lf 168229171806259) (lf 6346391613663047041048) (lf 115461874925636) (lf 168229171806259)) (node (lf 134704738771141) (lf 891801246301208588) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372081034555501134042) (lf 9002893888271801679880) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14094090387) (lf 1134996726899245086) (lf 115458787917846) (lf 14094090387)) (node (lf 4228341787) (lf 819740898920677404) (lf 4228341787) (lf 4228341787)) (node (lf 16846119123) (lf 1157560354231730198) (lf 16846119123) (lf 16846119123)) (node (lf 3293453) (lf 1107962482066145292) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 1116988376039227438) (lf 15570108442) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 9372026940224896368670) (lf 1564849) (lf 1564849)) (node (lf 16443580645) (lf 945863684692525124) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 7748308128972945932302) (lf 3391803) (lf 3391803))) (node (node (lf 3154485259) (lf 1117009266760155220) (lf 1044942872669356070) (lf 3154485259)) (node (lf 51132458639373) (lf 9371927874227233570870) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104664461525) (lf 9076437670186895654920) (lf 139104664461525) (lf 139104664461525)) (node (lf 3441009) (lf 891795194289242132) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9887797121270329483274) (lf 963859940656201752) (lf 10066542614) (lf 9887797121270329483274)) (node (lf 1499191) (lf 783709902878392344) (lf 9224480030123436720196) (lf 1499191)) (node (lf 119311441748167) (lf 88520215789582) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606975676) (lf 9224416946743304585224) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1252047979033067543) (lf 1080956277062393896) (lf 107756703219738) (lf 1252047979033067543)) (node (lf 8389107771) (lf 9371909845535072895004) (lf 8389107771) (lf 8389107771)) (node (lf 6376054863) (lf 1318938) (lf 6376054863) (lf 6376054863)) (node (lf 3408153) (lf 1125976880844161036) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614550798350) (lf 1144013272338382900) (lf 134148203528228) (lf 86441664369572614550798350)) (node (lf 680003) (lf 9150395803058917769260) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 13288874054) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211591) (lf 1044913185855143950) (lf 3211591) (lf 3211591))) (node (node (lf 4094009381) (lf 1144050655733727352) (lf 884774) (lf 4094009381)) (node (lf 14966972559) (lf 1144052852273938504) (lf 14966972559) (lf 14966972559)) (node (lf 1684412239320891446) (lf 675614713446580232) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3424633) (lf 213012) (lf 3424633) (lf 3424633)))) (node (node (node (lf 43433863667727) (lf 837759151358033948) (lf 891795194289373206) (lf 43433863667727)) (node (lf 135252682408119) (lf 6346391615862070296604) (lf 9224480031222948347974) (lf 135252682408119)) (node (lf 9076798002144061571222) (lf 17247191060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153061708849987774) (lf 78074720927756) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 963870386419851410) (lf 927836092177694764) (lf 135247849373722) (lf 963870386419851410)) (node (lf 16980091037) (lf 6862963501421172195358) (lf 16980091037) (lf 16980091037)) (node (lf 778333) (lf 141302814277668) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 108861046964236) (lf 3522847) (lf 3522847))) (node (node (lf 1319065) (lf 954865386523361338) (lf 1098986069003108388) (lf 1319065)) (node (lf 47834058006599) (lf 9298122878036193493036) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722466349) (lf 2105452) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342675) (lf 7748515294555805351950) (lf 3342675) (lf 3342675))) (node (node (lf 3154436111) (lf 6346391609265000529936) (lf 1044943972181000242) (lf 3154436111)) (node (lf 16174948557) (lf 630578723279699976) (lf 16174948557) (lf 16174948557)) (node (lf 2039929) (lf 74769341120520) (lf 2039929) (lf 2039929)) (node (lf 3383707) (lf 7248068628) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 40134926082057) (lf 810737552788455440) (lf 1044943972181000212) (lf 40134926082057)) (node (lf 11879702673) (lf 981863889644355600) (lf 16509747250) (lf 11879702673)) (node (lf 1744981) (lf 1125988426656464904) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 891787497708077064) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 114908697059469) (lf 819744752982736926) (lf 107762206408726) (lf 114908697059469)) (node (lf 12416622761) (lf 774704902646890524) (lf 16778215532) (lf 12416622761)) (node (lf 16711884953) (lf 135250735710228) (lf 16711884953) (lf 16711884953)) (node (lf 3326211) (lf 9002686724887965515788) (lf 3326211) (lf 3326211))) (node (node (lf 50029859659787) (lf 95668450951214) (lf 1044943972181000218) (lf 50029859659787)) (node (lf 12819226783) (lf 8855274911780210950174) (lf 12819226783) (lf 12819226783)) (node (lf 23757406274) (lf 115459526115378) (lf 23757406274) (lf 23757406274)) (node (lf 3260715) (lf 882783596853755918) (lf 3260715) (lf 3260715))) (node (node (lf 57727649128457) (lf 1080976071694614604) (lf 16778215460) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 981883680853655604) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2007157) (lf 630578721870413832) (lf 2007157) (lf 2007157)) (node (lf 3195235) (lf 9530343438) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1812062219) (lf 774708756306296856) (lf 137447141638164) (lf 1812062219)) (node (lf 29140480991253) (lf 711652308840333336) (lf 1044942872938086468) (lf 29140480991253)) (node (lf 134154714497220) (lf 76973061971980) (lf 134154714497220) (lf 134154714497220)) (node (lf 9298289549712696230074) (lf 891787500258377736) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46732801187861) (lf 783718705078321192) (lf 1044917584170647574) (lf 46732801187861)) (node (lf 8254873627) (lf 7896044218846057807900) (lf 8254873627) (lf 8254873627)) (node (lf 8389369947) (lf 17247289370) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 882782497342259212) (lf 3408145) (lf 3408145))) (node (node (lf 103364831715468) (lf 819754099167117364) (lf 134148204101658) (lf 103364831715468)) (node (lf 1548465) (lf 819747495990444072) (lf 1548465) (lf 1548465)) (node (lf 16577798375) (lf 141300398391364) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 78067875921934) (lf 3440961) (lf 3440961))) (node (node (lf 7181017099) (lf 1080981569252753494) (lf 1107993268392067110) (lf 7181017099)) (node (lf 14027432077) (lf 9372080996614564446262) (lf 14027432077) (lf 14027432077)) (node (lf 9298276040563618513108) (lf 74769340989448) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3539313) (lf 10066509844) (lf 3539313) (lf 3539313)))) (node (node (node (lf 112710479126669) (lf 1134996726496591896) (lf 82465922514966) (lf 112710479126669)) (node (lf 65424767508503) (lf 810731500642664472) (lf 9002956972751445442630) (lf 65424767508503)) (node (lf 119311441649815) (lf 945844441963970574) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093889002893577470014) (lf 134149546344456) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 100615582834835) (lf 1144006675268616232) (lf 7248052250) (lf 100615582834835)) (node (lf 4094009373) (lf 9371927859933582409756) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 135250735710234) (lf 6375989279) (lf 6375989279)) (node (lf 3244315) (lf 76973062111244) (lf 3244315) (lf 3244315))) (node (node (lf 855771900802154638) (lf 927841589735833654) (lf 115454224252964) (lf 855771900802154638)) (node (lf 1459208065542299714) (lf 7527109346167288709164) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1117024664621449384) (lf 1126008769299300422) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424585) (lf 1107963581577854990) (lf 3424585) (lf 3424585))) (node (node (lf 59927477723173) (lf 5829855753602429288464) (lf 16509747238) (lf 59927477723173)) (node (lf 5436465225) (lf 9372026966613175435342) (lf 5436465225) (lf 5436465225)) (node (lf 136905775308983) (lf 8559964864919107715080) (lf 136905775308983) (lf 136905775308983)) (node (lf 3539321) (lf 3355738132) (lf 3539321) (lf 3539321)))) (node (node (node (lf 113810124972175) (lf 927831143905607708) (lf 10066640918) (lf 113810124972175)) (node (lf 135252682399894) (lf 6862900449926877265948) (lf 14093746258) (lf 135252682399894)) (node (lf 1777753) (lf 17247289364) (lf 1777753) (lf 1777753)) (node (lf 1056889) (lf 76968230027276) (lf 1056889) (lf 1056889))) (node (node (lf 48929945346057) (lf 963864889196724268) (lf 115454224252954) (lf 48929945346057)) (node (lf 4228341807) (lf 8043555122140730982430) (lf 4228341807) (lf 4228341807)) (node (lf 761889) (lf 134151224066084) (lf 761889) (lf 761889)) (node (lf 3260709) (lf 115458116829196) (lf 3260709) (lf 3260709))) (node (node (lf 160531650773029) (lf 1116994973108994106) (lf 108858899480612) (lf 160531650773029)) (node (lf 127008023109831) (lf 9372026947921477763116) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845393964) (lf 16375881844) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3473749) (lf 9002893891570336563214) (lf 3473749) (lf 3473749))) (node (node (lf 104465417232526) (lf 7526983229984559317008) (lf 1107994367903711282) (lf 104465417232526)) (node (lf 1728595) (lf 141296371138568) (lf 1728595) (lf 1728595)) (node (lf 113643749955257345633878072) (lf 945830694041714696) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3506559) (lf 107756703334420) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 1335429) (lf 102265520676922) (lf 409620) (lf 1335429)) (node (lf 3288719401) (lf 7600815242275805528080) (lf 1098993765584617522) (lf 3288719401)) (node (lf 1522266157846519874) (lf 74769341095944) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905775456441) (lf 1125974681820889096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 113261375783055) (lf 1080953531236483100) (lf 891795194289471510) (lf 113261375783055)) (node (lf 8120639543) (lf 7895918118056491204636) (lf 137453047332946) (lf 8120639543)) (node (lf 5973385289) (lf 107760797122580) (lf 5973385289) (lf 5973385289)) (node (lf 2105585) (lf 945832893064839180) (lf 2105585) (lf 2105585))) (node (node (lf 119309428007063) (lf 1116987276527599660) (lf 135247849472026) (lf 119309428007063)) (node (lf 8523341879) (lf 6862999530218191224862) (lf 8523341879) (lf 8523341879)) (node (lf 1827033) (lf 115459526115366) (lf 1827033) (lf 1827033)) (node (lf 3227943) (lf 127552744914956) (lf 3227943) (lf 3227943))) (node (node (lf 1324087980348211239) (lf 113260637044808) (lf 14093533220) (lf 1324087980348211239)) (node (lf 126458200178887) (lf 927837185985019950) (lf 126458200178887) (lf 126458200178887)) (node (lf 132506789224625) (lf 17249026170) (lf 132506789224625) (lf 132506789224625)) (node (lf 3391835) (lf 108861181181966) (lf 3391835) (lf 3391835)))) (node (node (node (lf 84122371432581) (lf 927831143100301328) (lf 1044950569250865172) (lf 84122371432581)) (node (lf 11879653521) (lf 5829873772398985314328) (lf 891820485607211076) (lf 11879653521)) (node (lf 64327135043605) (lf 88520081489932) (lf 64327135043605) (lf 64327135043605)) (node (lf 13946297033705294348346) (lf 1098953083654127624) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 114908697043081) (lf 927831144039825438) (lf 8560181045397803286550) (lf 114908697043081)) (node (lf 16711622809) (lf 6715425576528734748700) (lf 137455463252086) (lf 16711622809)) (node (lf 67626072694811) (lf 88520752676886) (lf 67626072694811) (lf 67626072694811)) (node (lf 3514795) (lf 882782497342177292) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426366930954) (lf 954858789453594670) (lf 1044950569250865178) (lf 10404369013426366930954)) (node (lf 516129) (lf 963857187447832606) (lf 516129) (lf 516129)) (node (lf 1925351) (lf 2105394) (lf 1925351) (lf 1925351)) (node (lf 3195187) (lf 9529622542) (lf 3195187) (lf 3195187))) (node (node (lf 101166882300040) (lf 963883580894396494) (lf 127550328553510) (lf 101166882300040)) (node (lf 14631420108) (lf 9372080995515052818484) (lf 14631420108) (lf 14631420108)) (node (lf 1675407239156768852) (lf 639585916427550728) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3178857) (lf 137448483930126) (lf 3178857) (lf 3178857)))) (node (node (node (lf 42333143932939) (lf 819738699561877528) (lf 82465788215318) (lf 42333143932939)) (node (lf 93091568025198314593337364) (lf 6715371531134182948888) (lf 1098986069003436100) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 1157559254048997388) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658419804) (lf 9002956938666584981512) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 92363809120296) (lf 134150485868566) (lf 1237015)) (node (lf 137451705696443) (lf 9371783744745506291740) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369933) (lf 107762944606234) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 9395535884) (lf 3178773) (lf 3178773))) (node (node (lf 52228882915351) (lf 927840490224205876) (lf 16778215450) (lf 52228882915351)) (node (lf 2105529) (lf 1144006672785145896) (lf 2105529) (lf 2105529)) (node (lf 66528037642313) (lf 1126007669787672644) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178821) (lf 9529671694) (lf 3178821) (lf 3178821))) (node (node (lf 1342104577880981514) (lf 1135026961187029059) (lf 1126008766681628710) (lf 1342104577880981514)) (node (lf 1504253957957607494) (lf 9150566947541339553850) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 9298276040562678857908) (lf 1044909887320129544) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3162487) (lf 2550349844) (lf 3162487) (lf 3162487)))) (node (node (node (lf 918828891648401540) (lf 774708756574732316) (lf 1044917583901655062) (lf 918828891648401540)) (node (lf 65424633258007) (lf 837753098406936600) (lf 9003056051943247773766) (lf 65424633258007)) (node (lf 135804116164759) (lf 17248141326) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578889919) (lf 639588114242846732) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 100615985488019) (lf 819749701120606252) (lf 3355754522) (lf 100615985488019)) (node (lf 12685107357) (lf 6715371534432717832222) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 10804838436) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 7748515293456293724172) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 1080963977066709046) (lf 135247849472036) (lf 1318945)) (node (lf 125907840311429) (lf 1080958476085690412) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056427) (lf 1157560358258262098) (lf 2056427) (lf 2056427)) (node (lf 3359055) (lf 945833992576712718) (lf 3359055) (lf 3359055))) (node (node (lf 11812577420) (lf 7600743184681767469072) (lf 1044942872669356082) (lf 11812577420)) (node (lf 5436448785) (lf 9372026973210245202010) (lf 5436448785) (lf 5436448785)) (node (lf 135805189939383) (lf 74770146344968) (lf 135805189939383) (lf 135805189939383)) (node (lf 3391869) (lf 7248052244) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 13221568645) (lf 734173610343907344) (lf 891820483057057812) (lf 13221568645)) (node (lf 3288702993) (lf 810727102596153360) (lf 1099005860212703282) (lf 3288702993)) (node (lf 133605361377491) (lf 891801246032773128) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641107641) (lf 945830694041731080) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9346855575561) (lf 1144003926019784732) (lf 10066739222) (lf 9346855575561)) (node (lf 3825541145) (lf 9297870667660967264284) (lf 1099005860212736104) (lf 3825541145)) (node (lf 5973286937) (lf 141302814277652) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 1098955282677137420) (lf 3219847) (lf 3219847))) (node (node (lf 972878685320454280) (lf 1144008874291871788) (lf 1044942872669356058) (lf 972878685320454280)) (node (lf 12819325111) (lf 819741998432305182) (lf 12819325111) (lf 12819325111)) (node (lf 1777873) (lf 311329) (lf 1777873) (lf 1777873)) (node (lf 3375401) (lf 1107962482066817036) (lf 3375401) (lf 3375401))) (node (node (lf 1384489) (lf 131948912115779) (lf 1099005860212703268) (lf 1384489)) (node (lf 40136939708425) (lf 7822239241346715402292) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153054011328954544) (lf 5239505895649074839560) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3408225) (lf 115458251046926) (lf 3408225) (lf 3408225)))) (node (node (node (lf 83572548509828) (lf 1116982327450206224) (lf 1126015363751493652) (lf 83572548509828)) (node (lf 1378133375436881971) (lf 702645109585575960) (lf 9224263857341322543172) (lf 1378133375436881971)) (node (lf 119311307530437) (lf 88520081588236) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204713140411) (lf 8560172030501967134728) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 7674638256168252850312) (lf 1080953531370700830) (lf 9076689879462610255894) (lf 7674638256168252850312)) (node (lf 4094124059) (lf 8043591149838238384156) (lf 4094124059) (lf 4094124059)) (node (lf 14967070931) (lf 17248206870) (lf 14967070931) (lf 14967070931)) (node (lf 3326217) (lf 76973061914636) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069845) (lf 981880387217866798) (lf 1108000964973576218) (lf 51129237069845)) (node (lf 96718788214909369626001440) (lf 9150566932148176764958) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925283) (lf 137449758998578) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 675618012786769934) (lf 3391797) (lf 3391797))) (node (node (lf 1044936280432255112) (lf 1144027565989544014) (lf 135247849472038) (lf 1044936280432255112)) (node (lf 1679437) (lf 1144014369366540342) (lf 1679437) (lf 1679437)) (node (lf 139104933028053) (lf 8559928836122088685576) (lf 139104933028053) (lf 139104933028053)) (node (lf 3285391) (lf 82465922400276) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217707533) (lf 918823944382414872) (lf 891795194289274902) (lf 42334217707533)) (node (lf 16376070325) (lf 6641602569237720039448) (lf 137452107808836) (lf 16376070325)) (node (lf 65426780905495) (lf 675618011645919246) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792886373586534460) (lf 127552476479496) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 47832447049751) (lf 963862690173468712) (lf 9224480004834669281302) (lf 47832447049751)) (node (lf 4094124085) (lf 8043735265026314502172) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 127554154201114) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 76973062012940) (lf 3211543) (lf 3211543))) (node (node (lf 86440483642843358226989070) (lf 1080962877555081268) (lf 115454224154660) (lf 86440483642843358226989070)) (node (lf 9445588753034933305504) (lf 9150368781461153497132) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621357445551554600) (lf 1044943976006484038) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293509) (lf 882783596853886990) (lf 3293509) (lf 3293509))) (node (node (lf 1342130966965370890) (lf 1135039058432458864) (lf 1108000964973576230) (lf 1342130966965370890)) (node (lf 114912858267791) (lf 1080976068271767624) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440148023) (lf 1107960283042840584) (lf 66528440148023) (lf 66528440148023)) (node (lf 3277175) (lf 115454224056340) (lf 3277175) (lf 3277175)))) (node (node (node (lf 25840603766799) (lf 810737553593761820) (lf 1107967979624366102) (lf 25840603766799)) (node (lf 135802102669463) (lf 9372026936926361485336) (lf 134153707094086) (lf 135802102669463)) (node (lf 135804116066455) (lf 1125988427059118094) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118619838) (lf 7748272099076415275020) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 963857191877664914) (lf 94562832375852) (lf 7248068634) (lf 963857191877664914)) (node (lf 16980091061) (lf 7895963155152276619294) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 108862456250404) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 9076680866765797359628) (lf 3408159) (lf 3408159))) (node (node (lf 270353) (lf 102265520717882) (lf 1044942872669356068) (lf 270353)) (node (lf 125358554259588) (lf 9298113870836938735660) (lf 125358554259588) (lf 125358554259588)) (node (lf 59930564993069) (lf 1157559260223012968) (lf 59930564993069) (lf 59930564993069)) (node (lf 3227987) (lf 1098956382189010958) (lf 3227987) (lf 3227987))) (node (node (lf 1433647) (lf 6862891436130552741904) (lf 1107993268392067122) (lf 1433647)) (node (lf 14027448525) (lf 10805583892) (lf 14027448525) (lf 14027448525)) (node (lf 9150697582724241866934) (lf 9127018504) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3506557) (lf 107756703236116) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 22541666230281) (lf 774698305241579536) (lf 13153894420) (lf 22541666230281)) (node (lf 7583703057) (lf 927820693310603280) (lf 135247849947186) (lf 7583703057)) (node (lf 1089988771796639890) (lf 1157552656710696968) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9445854497302006923448) (lf 1107960283042988040) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 82209907429036952849055752) (lf 783715955963707422) (lf 7305793441184017317910) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 8043537106642709839900) (lf 137454523727976) (lf 12416639145)) (node (lf 14564384921) (lf 2105364) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 675616913275142156) (lf 3285391) (lf 3285391))) (node (node (lf 50029725442059) (lf 819750794189783086) (lf 1107993268392067098) (lf 50029725442059)) (node (lf 12819292335) (lf 7822257243650597011486) (lf 12819292335) (lf 12819292335)) (node (lf 1712289) (lf 137449758998566) (lf 1712289) (lf 1712289)) (node (lf 3162411) (lf 78067741655054) (lf 3162411) (lf 3162411))) (node (node (lf 57727112241161) (lf 139648916504648) (lf 135247849947172) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 7822257255745224917044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846348531) (lf 630578717172793352) (lf 16846348531) (lf 16846348531)) (node (lf 3514795) (lf 127552879132686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006739467) (lf 702645109250031640) (lf 1126027458379579412) (lf 1006739467)) (node (lf 1482805) (lf 6420178589958019465240) (lf 9002956971651933814852) (lf 1482805)) (node (lf 1098997070630109380) (lf 945844441829752844) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372081034555501134010) (lf 9224254817156718952456) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 29139004497941) (lf 1144003926154002462) (lf 9002956946363166375958) (lf 29139004497941)) (node (lf 3959840795) (lf 8043600157037493141532) (lf 3959840795) (lf 3959840795)) (node (lf 137453853434066) (lf 10804822042) (lf 137453853434066) (lf 137453853434066)) (node (lf 3326221) (lf 1125976880844062732) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736230924) (lf 1116988373153112110) (lf 1099005860212703258) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 783718698971414568) (lf 1564833) (lf 1564833)) (node (lf 15638241477) (lf 1044942876494856260) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 82472901722126) (lf 3350935) (lf 3350935))) (node (node (lf 7181033517) (lf 1135023665269669972) (lf 107759387836454) (lf 7181033517)) (node (lf 59928551661581) (lf 9372026953419035902006) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461493) (lf 675614712372822024) (lf 139104664461493) (lf 139104664461493)) (node (lf 3457393) (lf 945838390622994452) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9887797121271134789642) (lf 1080953530968047640) (lf 1098960780235325462) (lf 9887797121271134789642)) (node (lf 31339772796967) (lf 7600842268271616311320) (lf 8560235114981610897478) (lf 31339772796967)) (node (lf 135804250415315) (lf 882794047180668942) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754468946108) (lf 9127690248) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10256777044239291973655) (lf 1116985077504344104) (lf 108856349065242) (lf 10256777044239291973655)) (node (lf 4094074925) (lf 8855419025868775440412) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 2105370) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 882782497342373900) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614550765582) (lf 837769597188259894) (lf 135247849373732) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 9297969755648862617644) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 17248600134) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260743) (lf 78072573624334) (lf 3260743) (lf 3260743))) (node (node (lf 3020201997) (lf 1144052854756982908) (lf 135247849947174) (lf 3020201997)) (node (lf 122609439662223) (lf 9298113888429124780108) (lf 122609439662223) (lf 122609439662223)) (node (lf 1684415537855774774) (lf 675614714251886600) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3449251) (lf 134148203429908) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9961593097067841052682) (lf 89620667236380) (lf 945838390623125526) (lf 9961593097067841052682)) (node (lf 1107989974287310998) (lf 6420178592157042720796) (lf 1044950569519480914) (lf 1107989974287310998)) (node (lf 9076770979996205891734) (lf 10804822036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105473) (lf 9224011624975863758860) (lf 2105473) (lf 2105473))) (node (node (lf 1253401) (lf 927836086473351212) (lf 137447141064730) (lf 1253401)) (node (lf 9298010295745849426076) (lf 774706002158518302) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 778321) (lf 7248052257) (lf 778321) (lf 778321)) (node (lf 3178789) (lf 9002902897670079692812) (lf 3178789) (lf 3178789))) (node (node (lf 1319057) (lf 963872585778118714) (lf 1107993268392067108) (lf 1319057)) (node (lf 1468216364308684866) (lf 9298140892434703007788) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 68726792233005) (lf 141303619682412) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375445) (lf 8560172033800502018062) (lf 3375445) (lf 3375445))) (node (node (lf 104465417232526) (lf 6420178585559972954128) (lf 108858899480626) (lf 104465417232526)) (node (lf 14027432081) (lf 725157614459142152) (lf 14027432081) (lf 14027432081)) (node (lf 66528440393833) (lf 74770146426888) (lf 66528440393833) (lf 66528440393833)) (node (lf 3408255) (lf 311316) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1188972293469110281) (lf 819744752043212816) (lf 108858899480596) (lf 1188972293469110281)) (node (lf 16174686383) (lf 1116971880478736400) (lf 16778215474) (lf 16174686383)) (node (lf 51132995625029) (lf 639588115115261964) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979451) (lf 945830694041829384) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 97316511015049) (lf 837759151492251678) (lf 9002893895968383074326) (lf 97316511015049)) (node (lf 12416622745) (lf 7822194192156302082076) (lf 1108019656671527020) (lf 12416622745)) (node (lf 1117012018962530456) (lf 137449758998548) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3350935) (lf 9076473701182937939980) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 95662344003630) (lf 108858899480602) (lf 50031738740763)) (node (lf 17114325167) (lf 9150422816960100646942) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 141302814277682) (lf 1892581) (lf 1892581)) (node (lf 3309867) (lf 891790796242714638) (lf 3309867) (lf 3309867))) (node (node (lf 89464347826477860678582280) (lf 1117004868713644108) (lf 1108019656671526948) (lf 89464347826477860678582280)) (node (lf 14698537165) (lf 9371864822732938641460) (lf 14698537165) (lf 14698537165)) (node (lf 68727597867093) (lf 9076428662987640897544) (lf 68727597867093) (lf 68727597867093)) (node (lf 3228003) (lf 1098956382189486094) (lf 3228003) (lf 3228003)))) (node (node (node (lf 122891) (lf 774702703288090648) (lf 16375513108) (lf 122891)) (node (lf 64324987412517) (lf 7600770210677578252312) (lf 127556503011396) (lf 64324987412517)) (node (lf 134154915848388) (lf 88520082161676) (lf 134154915848388) (lf 134154915848388)) (node (lf 9372076526007534436538) (lf 108860778528776) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1243022086335823893) (lf 810740302842593320) (lf 127553416003606) (lf 1243022086335823893)) (node (lf 94905178124558541550665754) (lf 8043618171436002656284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869853) (lf 3355713562) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 891789696731217932) (lf 3440913) (lf 3440913))) (node (node (lf 103364831715468) (lf 837768497676632116) (lf 135247849947162) (lf 103364831715468)) (node (lf 1548449) (lf 7896026211044618059816) (lf 1548449) (lf 1548449)) (node (lf 15638257863) (lf 13154656324) (lf 15638257863) (lf 15638257863)) (node (lf 3473729) (lf 78068681228302) (lf 3473729) (lf 3473729))) (node (node (lf 3959808011) (lf 1117010366271782998) (lf 945864778902454310) (lf 3959808011)) (node (lf 13758931085) (lf 981886979388538938) (lf 13758931085) (lf 13758931085)) (node (lf 9298276040563618513076) (lf 74770146295816) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3178869) (lf 1098960780235292692) (lf 3178869) (lf 3178869)))) (node (node (node (lf 112711552868493) (lf 1144003925751349272) (lf 82466727821334) (lf 112711552868493)) (node (lf 34638307680295) (lf 7896017195049270280216) (lf 9076743949046417866822) (lf 34638307680295)) (node (lf 135804250415255) (lf 1044923633766301710) (lf 135804250415255) (lf 135804250415255)) (node (lf 115457138711704186634616894) (lf 135249057988616) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 118207768879251) (lf 783720904101576748) (lf 294938) (lf 118207768879251)) (node (lf 8389107757) (lf 9372026939125384740892) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 141303753916442) (lf 8523603999) (lf 8523603999)) (node (lf 3277083) (lf 9395650572) (lf 3277083) (lf 3277083))) (node (node (lf 999887088878010510) (lf 954863187500105782) (lf 127550328553508) (lf 999887088878010510)) (node (lf 1459212463588810818) (lf 8043618180232095678508) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1925227) (lf 14094180434) (lf 1925227) (lf 1925227)) (node (lf 3457353) (lf 1044913185855160334) (lf 3457353) (lf 3457353))) (node (node (lf 59926403915789) (lf 6346364587667236257808) (lf 16778215462) (lf 59926403915789)) (node (lf 7583965263) (lf 9372026969911710318676) (lf 7583965263) (lf 7583965263)) (node (lf 140204310421719) (lf 9002686722688942260232) (lf 140204310421719) (lf 140204310421719)) (node (lf 3187075) (lf 107756703219732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 113811198713999) (lf 954852741669879836) (lf 1098960780235423766) (lf 113811198713999)) (node (lf 1515577) (lf 711654507863588892) (lf 1098993765584830546) (lf 1515577)) (node (lf 5973401685) (lf 10804936724) (lf 5973401685) (lf 5973401685)) (node (lf 1056881) (lf 76968364245004) (lf 1056881) (lf 1056881))) (node (node (lf 84628054252200188107210772) (lf 981879287706239020) (lf 127550328553498) (lf 84628054252200188107210772)) (node (lf 4228341791) (lf 6641611579735509680158) (lf 4228341791) (lf 4228341791)) (node (lf 1056857) (lf 135247849357345) (lf 1056857) (lf 1056857)) (node (lf 3309861) (lf 9002956940865608237068) (lf 3309861) (lf 3309861))) (node (node (lf 160532187643941) (lf 1135009371618508858) (lf 13288128548) (lf 160532187643941)) (node (lf 126458200178887) (lf 9298276000423524368428) (lf 126458200178887) (lf 126458200178887)) (node (lf 1974385) (lf 17248977012) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 9076680867865308987406) (lf 3359063) (lf 3359063))) (node (node (lf 104465417232526) (lf 7895918111459421437968) (lf 1126008766681628722) (lf 104465417232526)) (node (lf 50033618231379) (lf 725162012505718792) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554793) (lf 1044909887320260616) (lf 136905775554793) (lf 136905775554793)) (node (lf 3539327) (lf 108856349179924) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p35925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a145dd8683177a0d1c1a0939700c11c56354871480c31a043428bbb00c2299414987b30d0e2edc5d78547091a0fa43418bbd0cee14546bb85fd0ae21f645d886a50ebe284c1ce87d506ae0f0a509c68100c229945d7801500324e0c50940618d021ecc589806112da14441a68347087e10ec085932d0166002a5cac34706824e5a589c7b30d021a1c5db868517761a0c5de834706822d642b993971aed1ece3408687176e1a145dd8baf0a8e0fa43418bbd0cee0d341a0859d15722d64108857305be16143d986a10fce193c265939095730d2c1a081e48fab010c3408687176e1a145dd8baf0a8e12341f48677052617f43ea86a3162605b435f8ab900b6284c10b80969627010c3408687176e1a145dd8baf0a8e12343418bbd0cee4e2458985711426017c5d840618d021a1c5db868517762ebc2a38683177a2ecc2cf8061172a00449968c4716b24e642b98d68972b0dbc9a685391add01863418681177a1a145dd8bb30b3e1a1c5db8baf0a8e14541a383411a7a2ec41e18043172a4e646bb857316b2017c0308a1315724e54146937a972b14543408683177a1a1c5db8baf1a7a2ec41e180430d0a2eec2a38347068235a42b98b5900be01845098ab9272a0a341248b94a7331a1c34286830a6a16f429485529a7b15c41ac8d3ca72f16849bd4b138d061a045de82e109961a1c5db83ed042e05bc3428bbb0cee0d3458953958d061a045de82e109961a1c5db83ed042e05bc3428bbb0cee0d342cf8489162717f43e987d50d421a8c37286bf0f2204d40498505029601b49b58b12a7270d2c1a081eca72304ec55c538fa5ae1d4a9c6c21707da16129c5c2db0c9d4e2617084cb0bfa193c9c3c7d3270b1fa43f353838a2a0d341a5805f01614e0621587790fa50d6e1ad937f8ea21c040c0537d8dfe1d3e3c5874ea6f7094c5ca53798d521b6a9bbc35d0e8f14743a393758fbe1e6a66dcc4103ae33e2623cc470d024dd466d8ab8a6eb0d341a0813e99b7336c0968c9aa6e70d0419c8bb905891dc6203869580061dc43d786948edf4acc3b7531f8e061aae3ef86aa8e1b1c3498f8378a6e309140c0536f8d0213bc28c4aa38626058a54dca9b05aa0b445514a9b95360b7c562536d865e17ec5dad3570e792eae2e785cb15722eac08c8bb4a6d70ce42858162a6cf14149b3865ea6d3141499e93678fe61e329b2c17302754d8e0b982e7061e0d3a9b0c34326bf0ccc0fb535d80e601c451b53538b2e09da2c7c6870b1d2e1e63c8c77069d28fe51f806f14ad2c9639d832e96072c94039807116052c96592806f170d17c69a9832e8bdb17b429485f0a6b7098c7fd53598b2e17a297fc6a90f311b3e97f86cea6af1a8c3ea53558a0a1b943f4878e827b05cc030813c8ef31fa43bc47958d4e1e5428247658f2e1d929a9c7390fe71fd43f953518fc21b3a397c7e90e5d4d3e094876f0dbb1f3436e534d8a6e0dba616c3fd016930ae6168c2b069d4d2e11082eb03c5340e6808d03069d4d262cb8532a68f0bac125415d82e2057263ecc7b18fa0d3a9a2c17102ea28ca9a1c30f05811c763d7871c821b05d4086534182e20c4c0ae533f8f9a1ae2331c67909ae198a99ec6790cc54cee3f486e4a67319fc2c19337865e1edc3dc873e8af319ec33f8578a66b1fa43d947e38f9a1f8a3bfc7f50efd4cce3d887678fea1d9a3d5c7df0f554cc638281888f3b1e7428e532f8e121b463d786d0a65b0d2c1a0801103d91d663c58758a657010499292c0a65300fc0fa81cea64f4ba438147218d221b7234fc69f0e414c9634c871ea6471a7c38653218e1a0dec98fc69f0eb51a3e347818ca63b1d643c5870a8d2f1ca434b931b8d2a000a3aac7550fc21db25dcc6830d020d0419c856717720b0431d531986c21a2e3a3868b0d131a24001471b8e8e1f7c39246938e3605f434986fa8e031a7c3804bb99772349a962c041255e4b1298bc011077e0dc2202c35508094c5696b876aa62700e496353078ace4c1a964c00325920602983c529260d1b1e3ef86c6a62300e40968126a61f0d542d0859f04664c04202530d8f161dca3d0c51d080a1e84985c7af0ee12ee625a93090b26165c6b08d7f26160ce41a3827509422ee434b87a106aa14742b18d7497730d5434286830e521dc41188bb908091c1628e87050fc21e72985c2651b014c262b393078d061a041a08339260b0b0431b530386aa101c11a93018ee61e2c39552ff8fc21c9a97ec19503154b8628e92e104694bee008800aa5f31a143408347067217a42f5846704e52ee62d185a517711a3e382868f0e4e08d297bc12d01894bd69558726a5e71c9c978c68f0e0a062a977c26504694bb63d0851ca5d71c94974c7df0ded4b9e97292e10a394b9611f82328d631f7c35852e38a3a08cc970c7a125bf1ebc39446918f9a1a4296ec1d125b74abc0e652d98d22000a96bc7df0e8d4b5615b8234a5a7026404352d1831a4aee95d8704a59f157c34dc51d0f461a6634d869900054b360bf92cb80064b2637b87df0d114b1e0968056a58b0734961c1d919f54b0602081cea57f0dec95ec75525771a3c346c68d00054ae628e837b256f1e7495ac7e10ea94ab628e92ad039d4ace3e6871a8f3f1e7c28e52b188ca106a957c51d255b1c6c3e6879e8e331c64955c7e10e0910061aa8400a5530fa410a854b0b05) (ReplayFast.packedGroup 6 0x1aa437a464f99c60ae466245ed8a920a4499b8584876304640898b32833b0af40e641519a1a35c41328d1e80531a1c340834d06820674014813f15bd037e5cf8c4080c312240b582930172040c5ac8132805300a406386870d061a04285834d068e0ce40b08b3501be2f9c08a86a114de0324030815119c6159c9a9863482a31a0c340868717d60d0419c861b0c4217b206fc029018e1a043438511069a0d1c1d886810d0e037c0a88bdf017231d206fc6810d0e0ce42858029018e0d340b08b350682051c0898bcd0c9e2f7c3508a6f0172037c30d82c68d4300a4063937a8c9f1a043438029018e0d34288834702a20ec60858a6e82a31a0434383390a1600a4063834d02c22cd43418beb0d0a2fa433b851109220a4c0658be3081211d425b85c90c36053c2d08cdb1749053e17084cb0c964e1c2fc40df8d061a043438beb05c2132c0b5819d0d0a2fa433b859f0912192c3f387eb0fde1a8435186a70f1e1dec3758505085a35dc1d88bb3073e2f741ee8bd28123102421c4029833a1a1c340834b068e0d0419c81ed16fa00a404881d91855024601486810d0e06741a0834b03da0242014c6810d0e00a435087e70d062fac17084cb0d0a2fa433b8d230c9e2c4c5d2409183b62df2014c6810d0e05ac0ce868517d214541a6834b0daa1f4c0148ba5012229bc2488293020200540588a23002e2d2433b834b068e0d0412981b10b3a15142fe40918a220d341a3810b0fa6067434086850d0e2fa433b8515069a0d2c0a78be30906037c51180b102a200ac5a4855b052230ec64785fb025a024206fc6810d0e053c5f18029174a037c1a683470a22043c00a86810d0a1a1c5f484830f1e1af43418beb099605ac33b8bd307d6141404a84d900da4dac59a414f8d021a1c39d868317d60b840b5868517d219dc07180e5166a01841438305065e1a043438029174a1bbc0b5819d0d0a2fa428a8511069a0d2c1a3810f01be288c01580ad02a2156c0368c8f187604b40a740df833a1a1c3408213041e2d249a58b7c80531a04343868517d200a42468bd280531a04343868517d21b5439e8a6f051a1a0c5f585a10fa6274433b8511069a0d1c2fc85fd021e042c01480df001505460158b4681231e3c37786830d021a1c5f584cb02d606743428be90cee14541a6834b0b9e01840708b3509b214140a8806d012202b451140df8d021a143438be901be03745f185cf00c100a60148b468e7b0a340b58491016e03fa399c32f02021cf436bc7d70dad1b9639e832e8bdb0b145e6419d8d0e1a044e8868517d232f45c4800b033a2cd407380e900c22f8c2f685cf19be34546968bb926e6363415d8bcc833b1a0c340868717d60d045c48cbd13a2002c1a6813b15be0b843998a6f14261674063868517d20a4c248816d0cee0d2c1a383390dca1a8436a873b0fa604042fe85f9002a15142e481af04ea2d24030819d26591b9634186810d0e2fac1a08b89197a2744005834d02762b7c17084cb0e6629bc509859d016605b402186770a161b943f381350c96045430d84b717cd284e34186810d0e2fac3428be90a220d341a383410166093421d813b174a2f7c50985a119352e2634086870e6629bc3418beb0d0a2fa41a6834119b62e942d08b89193602dc09d8ade97131ccc65786810d0e29bc5c489d1197a002c66d8c170d0a2fa43418511069a0d2c1a38341067217046b385bf0a3e148429a8539035210e4016840d08164be404c863502760b145f1827318a62eac6364c1786960d1c60b4d678d0e1a04288850b068e0ce42c8859504f611d46b34cbd8e660d2c1a3800d182f069c60b4b89995e1a04343850b069a0ce40368165166a050c65e86870d020d2c19c806d17112ed65da832e971307dc0fa8b88a71305b40818097261f1b5c3eb86be9acf2f8c06680608e674dec9c480c70d0e1a043418beb0d0a2fa433b80db1762037c06e80b3166a2b7c5f180610bda120c2e78287060a337c6b38d2d022a044c9878bcd0bf24dcc3ee826d0d521cca9c4d3830d0e1a044e8800a8e631fd439853838a220d341a3800d021d4dee1a683470a22042a9aad35502694cd63ed86d98f2e1b62996c305065d35de17081369a4716849c54b478d0e1a045a385471a452d1e3438681168e2f4a6b4c6ed0f191b0636b87d70f211a9635286c09a7b1ec4376c7f50dd9175e2eb87270f931f843e44c93a60208c25cfc6870d061a045cf8c9317d5348e2a68b4897b32d2c2a38bd8968f15245a34cf98d0a1a0c3408bed0b9e2f92649c57517012e7e3438681173d305e34386850ab61a045f48a6f16922f4c2a68bd9803a305a5cfc5710aee2df25b5c6810d0e2f643418bdb173e15cc55c8b6a973f348c67c868119b62e7c11e8c9299b70d1c1a08248988f0d845ddd37d02fd2ede35486c497670d2c340868317b61a1c5ec834103da2dac2b98cda8e474adc28e42118d0a1a0c28885bf0b82165421c41e1842215cc16f81e10b0a4cd43914bb1869a0d0409d4baf8e8e0d825cac79b0a392d6637287e90da91ede35287b696270d1c1a08ab18b3a094a2aec00d03d9156e2ae851f0ab529962fe839d0ebf1f642e3c7b90ebd17062e385230b81284e05d80b915611f56006800a8f671d743eb87b480c31a043438bb70d0a2eec3418bbd00c22d642b987b3172a35da030c6810f66)) (q (ReplayFast.packedGroup 6 0x1e543fe47f586aa000a3f4d30d08051f8634692b506f11f7e20187d7a62a0d823e6c2310d9f1b3c06a47c186aa1a6a3dfc5810f731edc3c746f5891e1bd22f6c2150bd91ebe1f58ade829f19ec0a7451582da1452030c4c500c1078633d81e08f5b4d7451f47a78cfe2992375c67d0dd51e5e00780328e1b05b4386478b8cf6288a3b0c16b1aed0d861a883608bfb19f42fe45fb8cfa17ea09ac16b026904ce0b581328cbf19e432f46618cf2198232ec6790cb90d7e1a8835e86bb0d441ae45f98cfa17e2324c67b0c910de61a98378812f05bc04b409382de024a081c16d020503fe0b680fe820305b4080464b8cf6192a323c67b0c8d193633d864c8b0319fc2c047378f2e1d82379c7970de5000e39b80028e5b1cdc39646cd8e6e1b3235bc7370d6d1abe39b86ae8dc31e2c37046cb8f161b2a35ac78b0d691da63dc87688f031f5c3c0475d8fae1d723c3c7e90f0d1cd63f487348f0b1fd43c247a38f5e1f0236fc7af0dbd1b263d786c88f331f343d646b38f9a1aca356c7e10d591e4e3ef87be8f231f7c3d3451d8f461472282c7990a091e3e3c985048f1b1e4428247418f1e141239fc78d0a090cbe3a0832e8d3b1cfc19740038d3a000a201c3550805101e1aa840682a705a40a9415582d2055204ac16f01290dee1a9837a82af05a40ab458587d2161256ec68115b929be3418a6e8ec700443b1434d82ea0d3209dc16f02752f7633f938c954705c45514bdb853a4d1a058c177016102ae0bb80aa815f05dc05740ad82ee02b209cc173027105960b8816482c305c40b0458d8d0e16322c5c6870b151626343858897b319fc954410f82ea043a084c1750211042e0ba810a8cb31a0c32c46198d0a186233ac6810ce9185e34286168c2b1a1430a46138d0a184a0afc17102bd058e0b881628ce71a0433946718d0219c2337c6810cdd19b6340866c8caf1a0c32b46558d061952329c6830ca529c60bb8a708fcf05d43f3413d85e204f2388c7d70e212f5611a871d03991d0e197850525fe1d0a3cdc51d17121e6a39cc739065d1d1619787450e852f4e0ca8b468e5308d40e7871d8e3a1ca25e8c09900cd080604c808283f707ec19a82008cef0d4c33b4bcfa56a1be23b9cb810d0a1a042f582550a3a1e8c970878b16661dca108c6830d0208425e6d2b50e4d0dde95e8376979708fc0bd4bbd889e0dea03cc03d00f12ee6295800a976717dc2ea4b638d061a045b147cf8f5e1f3a5d3cba71b012ec69579328975707d46894ba79aae111c6b04ba586a60dda5cfc1810def14749ba86f6966b0d4c59a4b898fbe1bdc0be4183832a060a5c0d30716b12df621c85bc96ef01043b84b63896a18d25accd270c9e0d0419c82c706960d1c6ba8cfb0492079464b81d9047a2d425a5c44f16930d4c95f47738ee6101a5a3c70503152cd6990818c8f4b1e9428e4b338c4a188406f4b238a3e2c4e008836c95c32d7c30f8b76942f147495b83768d732f445b18573179d1a465818a1680f3050c03c80030d221ae237ac10307361b6e37a86da95bf0064107804b271116b62d685b50a65161633f82150a96161256ec4e50ce92b1e275847094e30fe411580ae94df0bd432b45838cfe160a532c20b0b01289634182a10b62185209fc173027d288e170864c9427003c3f5c53706d91f9e072829906991c862828d6902ad1c3624280cb01fd04de0b7804d099204da361c33f067a0fdc02e80b08d8308fc1228ffe8d4f000c39081228a2b0a4c24885050d8203fa1a6c4970215037e34186811762037c57042118b2e18da06fc21101be1a0c3408511068e0d0421f8be10d4e02f436142118422037c3418681069a1454288834b068e0d040078011027e02c4129810f15c228945d38a71016e2ff400c8bd484231a0c34089d70422002a33bc70d0315084633b853701be1a0c34086870d0a0d34288834706de154c21d853d081602cc108810b14e119de01486830d021a145f68bd50a8e037c6b78cf50d061a041a383410ced1d8e1df80648d8b1b1437ac7450ec51b0e1298ba68d4f037c3418681068e0d0464d825318f22e9c11f8c808cef323c1298245174d17063dd85bb8f2e1b0a09dc21707da024a06fc0df02761a0c3428687068e0d042a98529049216fa108c6830d020d1c19c85ba82770d341a0813b0d021a0c1088cdb174d0846341868115c2037c2ce868517da00a433b834d0a220d1c11b828d04220d5c2e08a71021e00545ea83e90a8e123453245c18d0a1a0c3408bed005202dc647854717a9037e341868101be2ae45c045bb84ee1a9a06fc6810d0617042dd8ba70a6a0d341a086f50276037a37ac6830d021a145f6834b068e06c45a58b470de9037e06f85350fce074403186830d022b842e085bb174e1a145f6802917aa151c67a8c8f02f202dc5a5802b14e11bd60bc8cf481bf14e43418681069a0d049c986f5027e2e045ed80df00a22b823f3c6830d021a145f6802906960d1c9c1800d17aa29c40d88bd88b830d041a386830d0a09242e046a78d4e2ef23bdc5910a6a14f4299473d88ca03ba06fc0df16d51cee007836c8deb14541e146a78d061a0467c86a717c91bae0b68293092203fc99a85fc8d531e5c37546a7819a32d2351c5390a650ec61d88add158e047c54843b187622c8c08a8bca86b70d441ad464f8c9e0af415b8d308d43) (q (ReplayFast.packedGroup 6 0x1a1c34281510aaa063c5e5821125c20adc65c42119aea2d8c1aa8563172a4ba43428687170200a42aa818f179635841328ce882a32d642b3821102a235d42b18b6306aa347c97082b719a135865ac8567042236025b1cb590ace2d8c6b04bcb83b22f2a345c68b06bd4c269848b58a74f0ebc9b3c3c507514b0e3b98b309b0f04545624d6d806e1a626a0d36500d532d62d58405261a1f0a64bcbfd0809319e1d1853297a31cb41194bbb97760d7a5d5c3bf14252e9e1e983ac96f70d4434d4b7991b6234c2b988b896eb137c186936696e70c343304b7188822fa25b5c7f30cc12bf653a8afd02322bd25b4c099005d1ba609a813b0d4a1ba23f1c293092217ec3ecc5830f6e1f62313c7e3256607342bb8626839f0af40e74b6783b205f25b2cae7167e032c5234b6184c608c25a7c69f03992cce96592b695730d443d2479b88de09d23b9cbc902262b6a362c00d17a11a0e362839a8d034ba40bf464fa6ae1e32288d2ed0a174b7c1184029957200a206fc54b02f900a6a148d750ac6037c1aa86870d0a1a0c2858b7f16f615c45b480290a720d8c67d8d7f282e2db2014cd750a16037c01494290d0a1a1c5bd868316fe15c46a087df192d142e06f80292852193c34185110a1635b429b85351a8210dc6bf8cfb0842100c5b7876b0b42335a285c0df005250a46ba856306aa142c29c8d7f0fd21a0c1a383410b3e168c1258b568a17037c6a094091a82037c6ba8563285233ec1aa850b0d0215343cd4681a8521a1c5b3450b8a8e152419cd3a706bd00a66ba92c30a42142c2208b8101be148c34086850bd236041c383d318ce00fc6ba856306aa1a0c19c85cb00522dac3cf839f256618d45bc81cd1666361a19cc50b06960ce42208b810d0a0e1c1e981fd18ce2eac5a7450b81be0d54291852117021a143408d750ac6142c2f482110882349c3b98d868a171a1c6ba85630c9e2d8406f83550a22142c2388ba7172a4b5ca148b710ae22d9429b85351a8232d46bf4b658d0a2dcc3438b711ada151c5b24b618c9e1484a14868306820ce45ba82111a4e0b0c6c382b916c12dd634185110a1611c45d38b74a8534b0c6ba40df8c9e3582014c0290ae2037a962c3530d35335e97481808c9f14845b1868306960d0419c82c71aea361c3278cd70a72079467d8d7f03b2190c5b04cd79b0e335c6a083511aea15849625427877e0ea2a12c0192711508e0f28062a8430ae4970535582d60b740289354a83f06540c4541da64a4ffaa0dc24502fd501ea038232a64f06540be93270311336e66d837a84230d0419c82c1042150661c68a168ba717dc2e94b638b362d8aa0bc5a5173d505601e8698a8271d1c1af46938d260732a08d3850e81503e5ee85c1027550363a7835ca8170ae401d8bd4a813108c64b5407a6021012a02c17d25e34bc437c46af80462e94357875aa80700ec34c54018f6e1fea9ffc03b03954ff60eb879aa7f70e349ae53f9a71e2e929aecba526ba1d4a9bbc38d26ed4fde14d8616a7eb0b9c09f53f3863a058a9f8c539086a4c5a62ccc5718b214629f7c31727db0a6413a53eb843a02c29f4c29504ed1ca615b8728a7cf192c9f2d38516494f8e059908ea7c30c4c16053df84d2062a9eec441083a104a9edc2c10c7d4f6619e834304994f5e17182c0a7ab099c11a4125a6361b7c0924c3982c2022a61bcc39186e0d3a666cccd19960d3a9e9c3c92666160a9e8c4210b554f3e1fa858ea79b11c407753cb88423fe29e4c49b02154f1e112858c8f9f1f3c38453c59e820e3c6d153c3871e37b29e0d08b071a42121bcc44706f117c62f88660a77f128420253bd83b601529ddc403277311041c253b787de0da238dc71b04654ed6965817ca76718f431b831b15b94ec631f863505d219629d7c00d00654eb614d8614a7574e6c03253a986ba4e9e9be817ca74b1bec95981cca7471c7411953a1883209f6002836e84f309f41998278a73f0adc977539d871a0d729cdc2f103c94e66219836ea72f065c0c55395883a4c629c9c53908660dc29c8c26904ca3cba9c6c2651bad4e2e2e3878e896312c428c53878c7a19641988674a70714e41b6537ba5d24ada9bad1b303ea3dd29b9c59b08354dae04d8062a6bb4b5c1ae535383b63aea9a5c68b06b94d1e1fa858ca66f0fc42c6532d84320792990c42508054c1e2c985350a654bfe0078030a5f3099c6b352bf8d6e1d4295ec00f06dd18ee29f83828c7318ec2968638a56f064c0be52af801e4d32954c53f070937ae9a880d88e5309943944d8da6ae1fe26bbc1f5031935c624a86149adf12842034d698a6e14ca6b3c23f0461355e0f2890e9a6309d4696c29901dd348e19d81e49a2b10741b745d58baa15340c54d1383ea072a686c1d9030133e61c6837899eb02640184ce3872a37aa66fc5f70b511fa63f4851c99b71d542014cc58da24c6a65ec6990e5608c265ac42106c132be11880bb0805326e120823099270bd409f4c8f8fa64e143254c818f261c9263cc1d9187531d61c7837898db111c225906298a710842128fde988345d42118fea9877066c0be4c17831e05f25fed30d0dfd2fb635a871e97d708f45f14be9884a0904649840297cf063c01947df88461f7a5f2c23f17c708c45f0d2eb03012f7e15b8bd48d47164c3514adf847a4b22532c7c90ba928fe17281e89447) (ReplayFast.packedGroup 6 0x283e01f8a0f008200ec613833f0692079450c4a1b99920e3c6004a1982ee05c40b98069073e0212507c04118a127c611e89e597c208ca3b0c38f01211cf60b8817501661cf2373c5ff0b7d1a2e09981530dda1b8a0c3c5130a1a145c62c842318b90246289817702e205cc0ba800528d6061c006868b13e227944fd8761017202dc50c8a0f087e16cc2dc859d143e2884149849105c2132c50d8091143a045409a8cc7180232dc3738bbb26ae066c2fe4a1b82ee05c44fd817513ca05cc4f880ef1436032c6528bff19522eec0c98ca6940b1b5c3724761868a061c19f833706922e1c0068bf90d161d840c98c7c909b137c18681548ec305dc1a28349034e2812345c187001a21345fc868b002e0cfc1a28349066e2e1ca358c850ec20104639476186a205dc0b9868926964ba41d78b3b02f91a2ea35884d02e205cc0ba8a2f147a2ad4088868b098a1d82345cc8506a21a2a3b0c84d28d6321455a817502e228f40b98a2f022a044c5338a6b14ba2bac3188a6114da1fbc354876095d705d40b98a2f02e228f455a811314ce0cfc19b82c694bb0d1419f81750b3a10841298c8b14ba12d42d2865514d92ad64268c7294c3186c3188a6d12870b84325484d830e51ac0b8817302ea250c5178a3d109a0444663817502e2250c51e8173145e51ac0c3884d022232dc0ba8171128628f40b98a2f28d6061c426811102ea05cc5178345067e2ad41af87510d9a030c11e8cc0909b0034575817502e628bc4268a61017a1a2a530c345067e05d45304b3b83a201a2575c175109a303467686890d5600940c98d04956b02f4530c24914b9250e0c3800d28d600145308ab5181a03e46548aeb128608f468c494382ea05c40768255068a0cfc68c8249128632f2575cab5030e00345754ab5830e003455a801714c22cec0208c0096770d440bb817300061a249a5875125d20ebc1af8069017607440c04ab594c20d140b98349177651b2530c34502e60d24602801728da301400b8345069202dc59d8345067e09220c3d46b068a05dc0b88173067e0d2419b8c3328e6061c4fd8a7f17e651bc611418782ee05cc0c38a6113e1061e611947328d630cc1a2833f06920cdc59e8bf3185e298455a8255030e30ac38154778d2e08d2615cc2b28eb4b5c974835f017605fa5f9c17702ea063c00b803517e551ce0b9817514c228baa38c3c501092eee05c80b717752cf60bb817128e929860bb817528e200d4a3580128123144c0484a1182ee05d459e8a61002e2842a38cc2f000a05c40ba8c2328e209540768c2504c630c2a38c18f02ee05c40ba947113ca28f4a39947583de01bc0418c20a8e751ac6198345067e0d2419b8c2b030e1c2c381874f25d20d7c05e817ea8e3063ca358c33068a0cfc1a4833728df02e405b8bbb18552ad60ba8173145e05c453f800501da2ad40648c24a8d70d140bb8173069205d4007801117e651ac4f88a2f002e51b60d38a94a8d7003c0088bf3066e0d241a2833f185651ac0c98c2ea8d7003c0088c23068a0cfc1a4946b016e092459dc1a7167551ae007801117e605c40ba884d147a0094356946d0d192bae1a2817102e60cfc1a4833728d6004461581a717e630bc0c98a9515d651b60888c26a8d70d140b88173069234146068ced034e064c54a8aeb0222331aa20c395071a303a71cc3f3288138b67168e43071a38e2a34c3510d31519e253840683d73c5c0a18fc483cf079c19e81eaa61f085c1f6858288f70a4c2488101261e025223bc47b0a0e11daa32c06f0612055aa31c297043606baa30c2930bf1517e2798164a8bb129c2024b23877e2c8aa2dc4930709516618d84eb0bca19d2a2bc3d3075151562c7945387f200c2a28c4950c25513e213835f018651363668750a897138c1ec544987e21622a23c32109e6058aa22c38f26b9510e2d09090a883087403f80aca87f0c7ca19543d8c7218fc2c98658a877504432551f5a3ea0e3c8f354398056043aa1bc4ef0ce550d61c7835ca86713bc33a543181f20092a17c4e309d2106aa16c4b526e550ae1739364a8530c6407584ed02c9508611082e50591505e213835e98f732ec0968c7aa8134c541b046878a821a1a9ffc3af06c14f9e01f8002a62b4c54202537b832606249bd8702a77b0fc410f858e8f530e342a78ba50eb21ea29b1c4ed02bd4c262498d8189d20b2a6bfc56528411b1604c800d0d8a35d60328d6185e24d92693c5670755347e2ee93ac89ff125430b44fb89f613fc280861f06024f9a67dc0b308ce166420b4ceb816e121407f4ce985f60a045924cd181c2042a65cc28d0b4217e25f6c4eb17d9305e27680eb063205825f6c31b0bca19c25e5c56327fd2e06179865696c71274153810e8e5f127408542478e5e4e1412382bb0c952d660878a13087d1a1e23783868d0b076c9de8bed27fd146624e8618896314ac2928554869f12d41d5434b80d6019411180ae868f42242109084805300a4258434180524d8a165c0290a310b26014834e84a30ae415e8fc8849f0b2419882ca8423094419d824e82a300340828b6880532d6498485931afe33ec6938d61005217dc1a38b592612164c1a0824b069607946ba868503b208fc5aa402996c60d546ba8563172a4ba40148b810d0e1a140a88ceb1a3e076460b855482a32d8c1aa8d750ac62e5497480291702)))) (q (q (ReplayFast.packedGroup 6 0x16742d985b117821dcc262848b287528961358517069219fc4f9c58d17890c961358a2514020c940ba8a6902e62afc0bb8a1502ce0cbc4f98bbe83db010c0f64a2582e22c6c0b9830d060a0ec45678ba8940305cc1358abf02e22c6c19f82d905c22e6456b877293e71b642dd848f155d0c960bb8a150426085c5a1948b178909ae0b88a3104d6044c192848f16511b9628683370c8b176433a432582e209ac089817714020b4c518834502ce05cc19f832515e2005c109828f0c8a0ec45ed8b2d0cfe0fb437282fb16222b3c597854913e64e2404b80b70d7e2c349ab8ab10bf927ce0b88173067e0d24021804b03da2bf2372c28f0426005c1978aa10b762a5a322ca31051e05dc0b881131402084c00b82d302ce145c1a4867906022a84197812d0b76025c1f68644864b05c4135811302ee28045188a2302ce05cc19f89f30dca0c94142829305162c445978b0d29162cb41f68acf076228942e485dd1656135c32f87fd0f2a290c56bc5b10cb128960b8811302ee28041698513068a289430b93ad14862cc42a2859d0c961fb43db930e959f143419b85db0ce91b9615a86e495930d2419b81f88dcb09ac089817702e2280428b83490dca085c32246e584d6044c0b88a3102ee28040b389f305a61b9436b832f0b762abc5944137817204dc9a5842c955f00641f58103152f04b404b49f382e219fc33e8b2d29162cba322c58d165909ae518817702e2059c0b9833f151227cc17f826b15b6196432285b10b5e2abc56782cf051602ec2458bef15422a5ca458ad7042e1b9436b8ac902052a8600b8213140a040a322c33f02e609ac56d865902e22a2417f8a310a2e0d2456c8293092219142c78ad71ae635ec1689485154135ee0b9817713e6085c24882930cfa16742868167066e1d143ee8d7a9ae705cc1358adb067e2ade32b86590b26159c31f464582e62b6433e833f0cb216740b88a8905fe05dc4f981670a2e0d242a285fd0b1a1f7456b82170e8a0b440f28aa08abb143419b862b0ef619d2135c17102e62a2417f817713e628c428b82d504d62b6414984910aba19142a28ab70c8218e424882930cf614340b383370e8a1f746b946458c820a4c248855d0c7219ec0b9817713e614340b3851706920cdc2c78ad7042e1d1419787dd0b761b643228d739ae617ea322c7f10c8218e451186450c9217dc6bc88858b2e159c31e464582e60d2428b858f15ae1fc43ee817713e60fb424882930cf622140b88a891446059c2b486450c9614142cf85a10296051c3d2813b01fe1b3497b46458922143419b86451af751846b9c5c90ce9157633d817302ee27cc0b88a89144614340b3851706920cdc6bd855d0ce20ec426f8d730a8a163c56b82170be135ce0b881731512137c33d817713e6059c5ed8ad7042e0fb43a287430fba19142fe4bdb8a2e0d242c6455d8cf605cc0bb89f302ce145c2e4855d0a8a17ec3ee8745156f083c10b8aa1278e2b5a2aec5c9144635ec33d817302ee27cc0b385170692163c6b98ad7042e15242b98745152e2a843ee85f9197216745ed8aae84d71904518826b0c72288c6bd817302ee27cc55b8ad70ae62a842ae8c1d15930064564455d82ee0cfc1a481750aba00ba55bc17302ee27cc0ba948b152e00d400b8c1c84d7143419b867505aa19ec0b8817315120bfc0bb89f31462059c28b83490b92176c55b80c9050a163456b8217056e1ce4398826a963f1e343c08450958705c40b98b1f022a2b0a5e4c17102e6361a5e1c17102e605d451681151475288e30d850d066e19cc5114ae1827604b407f4a438226132c5984a3182e205cc0ba8a43022628c2327c67d0526124432785fa94470cfc30d865702ee05c40b9851707624b0ca438a151446083c10b8ae1278e2f12511c173157e0cfc30d86571792132c17081711636137c186817514d205dc50a867902ce288c5df83eb091e1d0a511c1711636137c186817514d205dc50a86790a260d140b3828f050a0a4c1458b4317522f1c5cc948b178a0fb4a46861728fa17242ee8bc1267a2f0c23f8a22a91b15142c18bbf0f76123c3ca548b8a2e0d242a8858ea9131a9434e52c382e205cc312861f2585521e0b881730c3a361e6c38b20a90b0cfc1a481e496270efc5895483a8b60b2aa40c0bd06c1314e18f81fe83d707ac7d64c4198a63102a3fc6950809344e0eb817c9a1300fc6894a7f82d605a453f4c1382d605bc01d8052980f34246098195180d34260c9819b1a1133fe694823f19fd4ebe05693af015d51f615085b30c3151ee01e8002a8f310d4165547383b22792a37c041000551b62b383cb075951ae2b685aaa8cf125c24d8412a8470bac124534fa8ce129c9a753b187560fbc1d65309801e0daa654d31b0d924b7c0628ca7823208ca652c1e711e13166211835f0e9a4c2c5d74c2b89e619c2611c3bf074d2ffe2b393b097e70fbc2cd9373261210625ddc42f26992ebe2118404970f075c97b81810d921bf259ec351175d2cee29e8d688f430d543d04aeb8a7e14dc2ab4ab583f2020a536c1df02f91d561bd875508011e6e1a28171066e05d4076879b01dd29ae0bb8175001a00ba533c17702e60cfc1a4942294c335746a88a5d8ac2147251ec4390b8928be01d803f184128862c6855a943f11241319302942f0e3c50b4a1d82ee05c450cc3d30109) (ReplayFast.packedGroup 6 0x3e82586d46f0ee92bf62908ada95e30ea41d683af09425022570c5631ec12b6e3d08b3d15b31284567c3af07552b160629371025607440354ac386c24e9c1bd424785aa091a3f4c3550fd1189e2b1862695830d449a5442d891610b22ddc67f0b75177e0b685de89f705bc27d414982da0522192c16f06491a1601d8684957f126c5ac4abd82d22dd255dc4c926a91ca602087288deb05b437a45ed8cfa17b23b9c2fb0ee5193e0b6864e956f0b3c6744ab386a24b623d7c48f0f5d2ac61a88c4693e70fbc4f9427d8b2a09f2557c35300052a961458cea954314dc2ac4a97801a2da24a1c35317791b5624886d48a2b0fb428a42af8a7a0aba135c53d04d506b62658942835706b41a181aa951f1244a304a7b81664ac253cc29919a129a60ed8bca869f159c1a7478b89961e2a521c49928f928c61908c2a944b0c84a2f4519854e1462511c4951a3d1cbe153872e94370a8c0854a1587e602b2500c17f047e08f479449f38a1e0db41b58539087509f6219827d082d27be19a834304e5221621287a08fdf12342a385fa8f7f08640fb47b98416160a3b9c2cf05021a723a1c21b0e670c5c0fb473186860cf4124426d820209b439886d28dcb147c1dd836c8dc7139433946d5852617ea216c0b9020610b43bc86d48c7351bc3a846298dae04022efc49105261cca2ddc3ed0f722f722dbd2f70d8e1a222dac17102ea001407745b18f3e4acc68445ad8c5235a22b4c59908c6106a2aec5cd1669145610b858089f7085c1f687be899f1e1437144a5998e286c04843b1897a18842564325851e2a82157c5350bfe154a135c5350bfe15520a5c44719b50526149849126d904de2c68a8a825f33540b88173025e04dc08f811902ea289c28683370292052c33a85e10bc603cc5438a7b019a32b20a5c1490a4e288c19f943d1b050526511833f029219640a5833f0cb2143419b8675110a19ca0a4c14902e604bc09b811f02ee05c408c89e917b62a2c1f682170cfe05d45138a2302ce16741358a8f097a0b5432587ef0f2a122c2428491150a2a1c54685b30dca29e41d8828b09f509ae0a48173025e04dc08f817702e204644f48bdb15160fb410b867f02ea289c4308167067e195c2c9826b0b6216e42db8a8d150a14cc1498491097218ac3ca83b106020abc197426b867e195c0978137023e0464135817302e229e419f865702ea289c430862b0b5a2a1405d8c94829304bc09b811f02e605c408c8175144e2184286833f066e133c2688a87076219d433985e50bbe178453d85670a6618f432c85b50b6e2a1453c80bb045a31fa09bc17702e2145c1a4814913f204dc1f6858d163904de0b88149025e05cc53e8137022e2284511833f0296195c967943c826f04bc5e1813715861244149851502e205cc0a48a7d022e12fc4508a230a1a059c19f851706920cdc19287950fb61fbc2c68675163a17242fc859d0cb22f243c585690d350c960978137158605c40b9814914fa12fc5e184cf094a2c642488171113e05cc53e850d067e0cdc33a86730b9217842ef85670c7a14cc32c85b70b3a16d45839461162e02dc9c0414d8cb218f209bc51502e205240978173029a0c9409b84cf09a22c6437283b08a2b05c40a4889f144605cc19f8517069219fc33c867b17e22c741d88b210b1e157432c432582e205240978bc3091e2c520a6c17102ee27e41f58b14826f04bc0b88173029229f425f817713f22f0c0b387950e8214143f7933b0ef22edc9bc8137163a522c5748b1504260a3c5574137825e05c40b9814914fa045c25f817713f22f0c5118217026e16740a68b0705162abc58a414d868a0cfc129413782e205dc4fc817314fa228419f8943164219642d785b1162e2c1c14582d9155e04da0a4c33f02922adc0a6426b8ace50f20a6c1491446052e31c8d82829305cc09781150a2e0d240a4858d15810526097811502e60524552817713de134c5e1850d067e0cdc33a8673029a1724561849104d612f456286590c5616740a594610bc2178c3e88abd15661bb406794648293052409784d3022a2f0c2868173067e0d2419b86750ce617240a68ac3092209ac25e8ac50cb218ac2ce814b28c2178462985e30fa22af40368ab30dda033c0ab426b825e2f0c248829302ee05cc08a89ef07da085c33f814909a6059c19f83490e861e543ed85f90b3a19640f28a9a829b05cc08a8bc302e205d456786e5156603cc0648cac829705cc43a833f097a12e45628abb0b5a19620a4c173025e04541848ac9154904be1358517069204bc4f9414789be2dca09dcc8f0bf904be0ba826b14d20c945e38491052628940b98abf02ee28540b88b1b02ce0cfc1a4821707da052c3b986570cb204ec09782dd03ca2d7a09dc97902ea29a40bb8a1502e22c6c0b9830d029205141848305076211ec5c28ba90aba005400b9463168504be0a383ed042e1d0c197812f026216ec36c813b028603fa0a3c217028d052e10b849105260b8428a8147829a052c0a3832f0b761b64570451585c2132c1f6821709220a4c3a18505029205145db813b025a1452192ca2504d605d45348173157e05dc50a81711636288c289834502ce0cfc5008325051e0a141458b4317522e64a458acf178a0ec41f684df1462196430a87730b922efc265848f16e928c60ba8a6902e62afc0b88b1b02ce)) (q (ReplayFast.packedGroup 6 0xd72570c023293230ea2bdd3150af51dae11e8bcf0ed5046e3b6930326a2046c06c45a78b4e14e429a85211622335c78b8f5915c23d947bb8f1d1b563dd411e819b016605fc79894a10df12b8657085a696d3066c1c98b688b4f1e442908cd7077e3d6c62385a71741175e13385d6988f090c290879119ae0efc7a78f7d188e3c747b2835329653d6e12185210f22335c1df8f4f1efa311c7bc8f65165e3e0266bc005075232a41f9834b815e0d2c19e936496231e4429c8b111ef51a06340875296231e44570ccd71e2e0ebc1a985211eb22c447ad939d0ea21d3c380851d1f362b8411e8f891e412b860bf819515c13e6e7b38f89896a3e0e1d683c527f53d6e1a985351f2a522c7a24b11875e0d4c7ad8b1127393d6e1a985351e463da47ca8f9b047a33a47a24f17875e3c5c29083ad078a0d4c29c8f5b1e9e3d9478e8f791ee7158c11e92ce9eb70d4c29a8f5b0e9e14749fd853528bd2c463a78b110a393d6e9ce946106c13c5e1cf85391ef6523c7934d6f847a33a615d856125c5335e29083a90756138c668cc69195300142264c57884608f4558475588461d523c8c52118ae1e447a88f891e3e090c7b983bf196a2c747c14c578a46148404c86c51eb602d478b817514020eb41ea94671b0d28061cf94a68f2300142908791284e0efc1d584e3196a27cc1ec47918f222e840598a0104863c725d0c2431ee928063c88cd719a2084405a82431eca3cc47a08c571efa0d4c2918521140210745d083ad08260f146c18f7f25f22f344a14ba19ef23df41a984b51f020aec2b092e694033d0479880050a4651ac5d0840b087e35bc24d815f006628e40c7823125d628025d0cce917424d04654811d161151ae7bc8f7d096a10347c086531ea7190c5d14cd78a423d4c1218f4f196b0efc1d5840d26111e46002852107fa02d47ad82430f2251ac78e4b21880a1e8465a876b0ada335a3c8c3fd016a3d6c12187910a4252d41df83ab163a12847cf8b21083a4c22a5ac3fd016a3d6c66883531eca3df4a59cf41084a52bca58c00319521dd420254af80823d027adc0990d8a3c5c0ba80db020a02141ea8d869e2f001401747918a423d6c1218f171e9e0efc3c88f56a82f0e3ca0b54ad8e02506aa55c42306bd045e34c80c5022e1012a27c38f289d286e50d8030a89b091421380c3289a0d82a50c6ad294152a60208fa0a94f0264a4984e7010952969658c78a947158c34d40df81be15eaa50c393033650c2a4fc04122251d562248754a93b158ca4dc04116b152660e8808d00cd525e1df853a963b10941d584a1080a1dac36392e9158b00141228ac48eab0dec3aa875309424b5c58e5495878a2f12a49c09925a60214a48c31d02c1523e2118af18a422bc23c8c3ab0942158c442454f871a4ba496b879102fa4e742ba854ea91b158c57e548b8ac6521ea3787a4a8fb0104557546ba84e27cc1df944ba8960eaaa31c22303c951862118f22a8bf158c7ca543d892610e2a1dd36500c550262328384a7ff06540c98daea7f3361c16583cb07514f46112822b00cd4f1e1d684e1096d4ed61e88d86a75b001401942eb85d607929c0c17302ee018a9b6c72b25c94d56249843ea6970b8c125533b830215f498ac7990df54b3e5ca8bcfa5d234325b4c17f16bf2f3c5d24b4396be2d0c5b452c380822c52958c041056e4b6a7d0c38f15813dbe15b94729e530ba49a14f1b861e0b226c3c3bd0595360e20884571ae535ee291851f1af53606199816499d32e5c2098ba1023e33a26bdc45528b6105a6bac2b7046535ce1d693b11b0135be283843e9723143c21f4b0597222c140658a589617139c0af4a5f8d2e08ca51cca391616032452f4d699e5e0adc7954d1f8532042a51cc0cf019a28e2675c43f082d33a69b18b0899a3311c794823d1edd0d6e0ec835a991f05fc285c50b0df9320618f867298d30fcc1ec4c5389d20f62623c23f048a3c6a5f7d31506bd1e4e97492d70f2605fc1af854d0b512b0e2b18ac297bb32042d54bc1856e501a59ec7510e023432561c3510a3a1d3c2908bcb1109090e1218fa3084e3c9a121cbef1eb22f7412185210a3e318c59e83af07560ea425783cb059611541c2424384862c442d3c5230a422c5c25a83ad276213bc1ec444d9aea019a121c35118ca31847d18f8725da147459e87a30eb21d3c56183af06be12041ba834f07c60e3c1c68fa71b622f0479b8f9d128611345af83b30c861e5412185a70fb617ea615d3b90fd12fce22387e897e311741c24bef9f1e2bf45eec5631f392f2e2508b1c8f9f0654134818b0f9e2eca5e4cc69084e31325e3c37b078a35bc1d64bc5a7f20d7a5e1c5630a392f0605985250fa92efe25a834f17e60eb2561c5210eb21d3c5614ba986a22ea49984bbd836e05f25dbc19506a22e645d481b703864ed25d4c7a50d361c040da817c97330654a0f93310e161c0c34c92e9037a05f25c2c4410fd12dd611f8b6096e711bc1c2456b96be15ac5b4c3610ea21d3438087a328d606022b5c56f0ad60604598cb310b552d7e1a892ed0f4a2cf43d187010b5615dc0c04b59955e1e925a1c56f0ad606049e88b318f461bf2597c2b928e52cb602082b70d2e4b92595c5f50bdd2ca615b92e49643158c3d04b1da7fe0eaa58dc4b7025d2c660208f42962f12d45ff4b158aca1a6a588c5650ac6) (q (ReplayFast.packedGroup 6 0x3e2601f869a9f072b043ad83af26ce2e927a7c441082539761c68bc78eb61d445e0cba5274e4e7258ec431082515be25a83af1f0512fe2908e5d097e14e41df83ab094215bc7a7919521ba45842128241178115be29084bf077e0dcc2b783ab094214e472e8b1d178e485489e823d1f023de63958d74897f397425f83531ef244448f49171047a315c3d28bd1856e2f427bcc4bf1ef245ca7c0c35328293de625f83531ef2527487c4f7986a63dcc72e4f538ac64b3a72ec3fd06e614840028e5d284e0efc4f983ab0ade138c03683d89e9f12845e34e5d897e3f7c7fe8fcb06a640546f5c56303b24ac26d5d2470a6a48f26b7d119056e47c2668c2b7047a51ca5e3c563178d315e2b19244988f08f45974bc386a62f0a616c23d1a192f1e00287a1083a0daa570c195178d1f7e98084068ea737ac39347498e92406429b90348e9314d429c90128d9b0d4ca3d4681818e02d225fc521097e0eac1d484e306e61a040368cd08c9f0adc0e644bf8e92525c2a283af06e61a041a98ae10ea6108c3ef948f06c24c642238445078a1d443a6803d0d9a4c2c3d190d3175e2f141c490e10482031406185a9097e193a3a9c3730d021d245708c4706a60ebc3a98fc4978f098c0c54bb781ee0352570c3af06a62b84211836127ce1d42570c3af06a62b8401e80030ea20d84210903e95c33f5c7e48ae11fa51abe1c684230d5e2f12578c0c71859285e00187558eb61dd45e34753807a4c623a4c53506e61a043a98a170a6a0dcc3408753075e0d743a492b515e22e923a9c3af0ea60e3490683af0ea60e346d59033000a08f42118c5706c2063c3a880330d9a03dc061475386ba2b043a4803d256a2e941e2948f1fa91a060108ba10a421d4c34085350eaa0eb4a478bb71cba36aa5dbc535075e0d4c1ae874f0a3a158c8188bb71add3c5e2b2929c9cbb02649698a97010a0c7427380db02c11d5629a83af078a1d549ae8dab871e0e3472747558a6a0f141d7875526b935be2b191d499d3158c909475581320f541e283bf075e0014290838d14d600c46c3818f02a21d5462b90328eab0e349e0875520052d0e29a90308d031d4c010879116861a04a47903e96870ebc1e294451e9e395c72e8ae1884208fc5a1475380422b843a94af1878a2bc262cc38d1bfd2b865708af1a91e3fa2570c535142e0f141d7935c942f0e348c6475380420ebc3c88e01071e0d743a492b5174a311c357c3c515e11a062108af080430d4c5d0852107520f142b786810a6a14e42a791730d8a48d4059834f195202343a986af00411d4e70d8e311bd237046b78e368a9f14d429083a9078a285c3628ae101660d3c654808d0a9e0e3c010454f8a420ea41e2835316d20e345d2875325d2389462c854f02fe08f46e44c59832a384a5b4ce211c9a37b46e38d6f1ca92b8629083a9078a0014722838f174a1d4c35592e924f2066c5704b5f96be05f250bc5350a420ea41e283530d8a461c1a78e23142e2da25e7d15f032e45225b4c353283237fa340c56f0a420ea41e283ab06a600143c8868118b236ac6748b69250602cc2068ca9011a00841c9836b24812da629083a9078a0eac0028b6901661034654808d00420e4c1b5923e80432e943a986ab25d2008c0108bcf03363fcc07c907896d3481411f8b6924f133a629b8ce923da48dc923834f222a40646b7925299d314dc78b834f23d608fc927924519d2444a78bc537246936ae3408521075636ac0029187081a0dac29d4e23a32615848ce4dab8a8a36aa62cc35318b23802340c52107520f141a9868118b20e3c5d28bc50ea61aac9748bcf23b6109c7fb4c599c8a39747128e57069e08fc6f78ce91cc11a06290868107552fbe8b284271fb92e0e9f19204964309143abc0f9289d1a068c3919922c6464c1a7840d04223fa48ce86530482109c7a9456f974214841d483c50eae14d429c856f0d8a45cc5908b83247a47a4718819b0d0240525c1c3531e2d2c8671986af872648fa2b7c7571742148429a83ab0d8a2c8429083ab094215bc5c1838f18b21aba5c1ce4d071a31646e4456f8a420ea41e283ab09420d4c5c1838f18b22e943a992b525d24b5c3ce835d0ade30ec8194b838a420eac2508e4f071a2fbc2118dca96431284700838f18b23fa23abcba10f2214841d584a107520f145c187571642388c7bc85371f0248549478393033640ec340cba5047a1a027c0c521163a1abe1d483c5195240c4046839303361aba7bcc52107522e0c1d584a1078a1d5c59092470a422c7480a4e238a42396458e8dc8964314841d483c5075612845c1875706a6388c5908f17974a4ad42b1879c96430e4c29083ab0942001478b853706d64a4c906841d047e2c8278bd24b163a405a711c5211e2d1d5e7118ba50eae4c2c2029199084a3fa2711ce01072636ae8b9853723192f3e0028193256e52640114b838a420eac2508b8317de10846d54b838a420eac25083a9078a2f3c7bc8e23071e0d5c1fe8521075612841d48ca9042210f403f8dc9047a108ca038b8303821e82711ce231eb62fba711c38f1c453de67a78f791b5739741c78daa9ef308fc2108b209eb7108c21090089e9f389490d838f08422f1278bce5d163a372a6d5cc59207d311e1ab8c40979f46647008421071e2fba5d0c5a71f0d2c4628e879f172a1d3c3cc92e901be) (ReplayFast.packedGroup 6 0x14d47f24ebd973200841a991491d7a14e47648ec50ac6147473e8ea1084a090408b5149804239f4010835308463a8488ac0411b8943461138a14a06f00f4a58501386ae14845d784a11f370eac7c1d3b107853b0e112858e9caf108c2108e8e9be35254a474dc58a42335e98c8003075e1dd49df83aa996b14d47614bc19d5e2ca47864bbda186414c74d823f056e075c4f24b9986a62e64a01802106a62f0429a8bbd0ac63c345968eae97832e643a78021178232d42b18cd69b07010434c4d75a6f21fc266bc0211e1a3a2c11f8425022e3aba65ac02117792f0629c8bbd0ac63a2c7748bc11e092ef61a98b950f4a4ba4a3e8e7b185a3aba5ccc02106a61bfc395851d173214d42b18bbd03ae060411f823d20752ef62b18e8b1e1a4b940dd937097330d4c28e85630dfe32d45cc8bbd03ae060411e8ff4977b1bfc1a9851d19ae2e661a98b99032a2ef266bc3530a3a158c0108ece996b0d4c28e85630e5632d415b8233047a40c265ac6ff00422f2c0eb8181047a3f4263cc35328063ab2634ce8f185a3c325e5ce89185a3c125e0c38d29552c861db939c822f4c343658353022d1e4601c8698897f2d4c250836307550d6e3a88bcb175d0086290835b0a7214dc1df802100da12fc65a8cd68e8f2dd497a8ae0897f0d6c29c8537004212fc3a3803f06a6528c90147478a420d6c1df83ab094214e429b8021097e0d4c002803f0d324b6438f872b0dba1d1c15b8127025601ac0e881cd0ac608cc93f823f2309153e8c48d8324fd0d6e2a7835b06a643e402094a323d11c6e0ec92328a9f0d6c1a9854f2226010415b86990d361cac2b18233048240522a7c35b0a9e0d4c88a948b248d00861b994970041189e39582328b4f09046ba435b8b4e0d6c059871b0a9e0dcc1a9879100420ebc3138bc1084e4c64020904b21a62c846f34bc1a20a52a471346279f9252a46df45a786b61c6c2a78353007e4c6c36486990e3e1bfc96c85210b4e2f042139319075e0eac1a78ac5094245a48b090d3057a189a5e0d21522ca07642b18d092359169e1a9803f0d321c7c8048fdd200a07642b18d090b4d0d6e5e0871b0a9e12fc1b987910042481c8ae90011c3e0ebc1228427071e0d6c9014bc1897e153c38d8bc106a600fc34c86ff22ba40049b881d924052f068968f810e3e462493f81d90ac634248e64ba1a94e0eb259ec04106a61484a378f82959f0e3429087590e9e2f023abc5210252048c2508acf29011d1e1a994a322511c6e2a7837318f200843c883af0e8e02cc5d08b3d18d2109c120875706c20adc38d4c699f8a52a46dd4b3d847e0d4c5968b3d084e0d8498c87510e021cb49b881b925c92cf66dc8fd3167a50d25d0cba121c252a47014ba186a62e8411e8c6900822b04964838f03b23962634d13d1be230b49be943497433f5ca548dcc8e8f153c1b98c7900420ebc3c884bf06a637145d091850ac61d1c6344ba1847e0d4c5d087510e021cb40c092e51bcb06e40014dc5a312391c93f94350ea21c046c1cc2d205931e663c8d83016637141a9803f0d321cac5b082b7046a08cc1208fdb04c63eb25b0cfc521a2411c1208b609b8b0d4c11f803f0d324b2439592e5037614726c1cc790166153c1a985230a42371467e90e120da00fc15b8f8102864b6439586dd27aa04a48cf84a11b060eac20983af27293716059854f06a600fc346869925561cac6e282b7046a08cc11e8fbf04c63fe26e2d05721e6098c6bb4ca98ac6073263cc4bf230e12fc2a78c7906a632a412084270ad644a415b8f8126d932a67f1823f007e4b240ec902898f30d4c8c4902d047a00fc96481d924fd31d69788b688eaf411c3ab8de48b4f0d4c7f690e70b4e4522634c4bf06e600843c883af286a37f25d0c361286a109c6e24adf8e022da2500c4270c7309142b545a7884e00f47c0931926361bfc1d786c91589153e29a854f0c722e841d785a722de315c94845a78c722e841d7854f0b4e4e743a8835328de437a31cc54f097e461a2d3c5352319153e1a980050c72153c5d08a670b4e280456f8ba1075e14849ce875118f21c04634823d16d206040cd81d91cad31a61a9946f1fa9169e31c837306a6169c8098adfa02e49148f5949f15bd2e861b9852107560ea40108ca9095e01b4634454f8c7212fc91a84bf1742153c1d7939d240a1d44380927d185a40aa5d0c3732026169a5b4c23d02fd18e629a837306a64a747cd8ba1004218e48f3910f1bd648f231cc00514ce28041d7853506a62da471090ff0c7250d25b4c00514ce28041d7853506a631d425a903724a62da48ed838f281931d60028a67140202cc29a83530a4614841d683c507aa361c218841308824b8c63a875923b644d263ac94318ea3772500c0b30a46148450083ad07aa4b3a981c26303264bc40bf5301852a0922971c37300da00841d78521075a0f141ea94450a6a148c2908c151ca6361c6c18b1ca59f361c2188413092e2a5a94ec535097e0d4c89392011bd649da949c03d0d354a461a99291273a521c86a529186a61d1a63cc3531cba1c04a37910118f2379a81bd139206e33449485253a266311c7e84adf83b22b7a920c18f23e302340184f9b8a6a0d4c7cd8f81241a476e395853523b608f46ba4f9b9f3644ca8edcfd11bd640c288cc03f03b24b22809c3530a424f9c72e4f9b8ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x3eaa29dcb9924ed066629a90c282632d0c81d4117807601047524021822e00ec02080211d61045e0988353022e528c8b0411786a61a6439581170262066429d82410d3608cc2b182b721b914eea5191710a7246520ccc3530262528c7f34117822e04c401083531d7606648af853522c22fbc3924117804204c408b819906a61a6439585790e3e1a2435880b30a7614d42be82b70c7208cc12084bf1fcd18e67f5879f232915f65b090e08a77436c29d918a8af33a8473e8cb5056e3b241208232822f04c408b80210af200ec7604579822e04c41a994a3230914ee15b84bf83b632a20ccc3530006066215ac4272631091e01e8eaa83330e342908bc68263045c01084bf03323a5c09880b31d3104c60108117097e066474b813106a640041228ace833304c425f802106a608fc0cc80b3159e08fc2ce8e95056e51cc5de4199826208fc08b802106a62b3c11f8eab056e51cc77d4131897e045c010853b1d2e00ec0eb81310166412c8488fb10a6a14e4096908b210a42341db8b2100af4afc02b41318042045c25f853b1d2e075c77f90fd0c72480c590937f071a075c01d8563076e2c849d4874b0512066435992b30f32304c02b81cd0af215f416c812d02620ad41238b248c73481c29a92008a7712fc01086390a7602cc57e8f5b2026075c442c2b713e118e625f81170c72075c44280b31586060437f86fd0e9e4b7c11982b720a62c847a74ac3847a3efc29a8fb915863eea442c1d7110a060437f86fd0e9e4b7c11982b7170e2c848944885847a22148148ac386a6467a31cc4bf00420d4c31c80b31d2a37ac74d46398042045c1a98eab1bd63bea25fc02106a618e456184bf1be200ec5678e9d0d32091437f8d13032a3fb225fcac30c7200841a98bc10076075c5678245097e40125e0c353000a3a94020946f0d324c6c3a886ff0d923a042139417048a506c0618d99031e03dc0194ac38c7200841a98bc1158600ec74e86990dfe344c0ca8c3b0a7246b25e0c63906a614845e0803b03ae2b3c00184bf1cba2cf69058535242912fe1a992d90d661a6437f80030ea212fc1db8b3c978318e401083530a423a94770946f0a6a397476d4b3da902015a31cc0210c720d4c11f8acf165a3d4c7574acf8076075c964463980420d4c31c8acf0076075c34c92c9047a14742b19038959f0d4c5678d831d6614e47534acf8dfe1cac5678bc10a723ba2567cc2d18d214e4741463986a61484567803b00063974567835300761a645e181d7259208f400187510eb61c7c29d8e2d056e07342b2863923b64112567c02117962b3c1c6870b167a2b847514bcb98f21bfc5e54c7986a61a640208eb30a6a31e25e5cbcb0a6a31a229dc11700420d4c29d8e5700761a6428e85630a9f48cc29c927e8a77045c1a985210a7600ec34c80030dfe153c72e8dc48a9f14d42a7453b822e008429d8acf0dfe3bec6168e86a0273ecc29c8fbe9eb7415c29c904c9e9f415c29a90509dff481c29c91e49d2f3b640598e969cf33a1c0598e7898770d4c74e800521f23ff401c812d23d24b6434481df0d664ba40be8c3b00a6063c8f88e1a9d3b3bfc29c853721fe400c9078e9d24153bfe87c91e71ffa00e429a868923d247b4974835e9d3b091474e4ebd89e20582381cae1032a1c0c9748b689d3b00e40ef92c89caf3bfc29c8ee69c5b44cc29a913c9b8b0d4c34492d725b21acc1ab8373000a49dc1db81df158250d402a817d248238b25ccc53524fd2e1e8938535225922168168535204d18e62918521069e12d41d783ad06c20f1420e8f4f06f514ee77f85351df112fe1a9868925ae4b643598005076e077ca1a805502fa49046df4047848a109c062804706c1045e25f811700420d4c2908ebb007614ec29c8fdd21a6459431c91608a77045c29d84bf22b118e60ed8563110a04b45ca84a10d620eac1d78056897f14ec08b80210c7214e40f38dc51cae08445cc8245084a2e1c25f9100973300ec1a98b9920093a6601d83531732423272bc3531be33b740ec85631d021bdc9b84dc586a62b0c90a803b1733158c5ac4afd9d3a14e474c4ac39dae14e4770474d832a344a31cc3531dae47a401d94a28ad7077c06f453b822e14ec31c85351eb61d342b58afd22ca2b0c8b04afd95fa2e1c2b18b11848a48523a6d48d20091abe0eb93708c7314ec08b86390d5e1d323cfc12d03b60edc02b474d8e9a045ca46920a8c730d4c31c474d8a76045c1a984230c73400c7ee900503ae158c1db8b108a77045c29d85350c7114ee01081170a7516de01c82450b6d1c961db93188ad7108c8699105048a15ac88046398042395c7408ebb1dba18e477046b78072000a29dce8108463b6c1c68df086bf077c9b8411786be3af45cc83530f3e1d34108853b0a6e045a29dd1751882090486a82b725ee08cc3638724822f00841a981e70a761adc1208425097e437415b81170c4d12fe21285210ac612fa35bc03b21c2465415b86b6897f076c25f88848f3f00ec29c91710ac6076c3cf90d52566193a3a6c03b1f8a0adc7f386b78ac6076c96d435f9d7a00ec5cc835306be15148a48dc486bf2e6475e802106a6491c35b838d06be1d343a7930b0a3a158c8098fe68d6f00ec7f290db231604b42b181db076e015c35b87a4a48f0d4c21191491fce467e2b183b726ed45261ab84231882) (ReplayFast.packedGroup 6 0xf4ca2b87d7875a0ebc25087d6a33f0adc8cf51c18e5a4f9c7a3939f1f49467e1328e829cef2e0c81c4baf807639da3ebc7d7175d462e07c80d4a30310849dd517180123f225d8c23d176145963bf84529bcb08f47558bd18e021cb40c08de504652c6e2b28b1a97632f447554b1b85722ec2162c337067e0b1458d51598a822dcc05a514997063fd289ec72d057208ca896c22305d515ee2bd817ca24f2ed42fc4b838ac62b145c141cf8082073a88cc4eb0ce52e0e5c191029f73099c5594f7388723ee2285c50b16d12e0e88c8b8306a23dca616c701185944663e18fd4a22b08fc28850a987a60e1a814c03d028640a498d4bdf8ac607640208bde965f08fc5974f4f807a050c7a7931a9be337c42f450698b7a0bbc12450578846415a56dc42315b5415e2b18adaa0531b4406c4e078572381a80fc5670759404e99e901182ae3ffe35087fe9f93159c9a44fb98bfe170a755c4231d553eae2ff85e89857108c6154f798a7e49e279ec4390b85360e11a8d830e553cee34b93d49d930ae487b4e9d87a618ea74dc3150ce93a662e285bd1a1b0a8427f4cbd8ace3b225c1c7c321bd2ace82c826321e918e62b3859b0a6516de9598ab28377098c9684047804206ec023901f008e00840dd8fe11ffe3f341a88dea808f06ec01085b7223e008402381bb0b6e18e4211852117063a6c87d4b83804206ec2db90d68c73413c059911a8b6f00842db81bb23ee00842db81bb008e421c05991f3084652322dbc5b7016606ec01085210c722e0c11e9259084632d674c8f78970706ec010917c8f2709048c046398b6e3344059863908460d4488a4639804206ec8bc45b78376011c01090a90376011c0108cd120c506ee0dd9007037616dc88085b70376011c65a81bb08461eac7d58f6a8b6f1e4c0dd8047170506ee31c8fd51a1a08f465e85b70e5a08cc380818103763a72770c31f286d343631c90de997b18e40238a5fa0aa02cc89546398f8640e43e182b70c7216dc3968233047a464a31cc0470f8618e411e82b700820d4452f4ac586a2521a3e1c35129151e4e2b18e9c8b6f108c770424384c632f2023c5b7008e00841a8824321ae456c3afc041056e1b1613194768487011c121803f00821eac79d42438b6e090c131804706a21a64395875f048616dc1a88699008e158c362871f056e4ca43abc7ab1eb1090e3ab8243008e45823afd2d521b91d5e01f8041202501e60fa80788e2f0e5456045b78b6e011c0108f4b0f5645322dbc03f06a2011c7f492d90dba1a6439593e70ea2437c0a19163056e16da362c04721bd16de3ab823284c317ec3af839a8487158c5bd40df83b2072a023c0df008e090c1308041084e0d442db8427048a0d4400286990d124c6437f86c7075e506c0618ac5031e03dc07c80331b31098602390068487008402390fb048600fc8094243808e3f2406f8427048a0d4434c868925924c6437f86c7075e031456280511d49011e02380df06a22cb2023c0df04861b141a8826116ea1cac365874f0d3200fc023426181be090c3628261007e1eac79e426181be08fc1a886990d124b2437f872b0f861b1c0bf823304624be47e3820d05a209842138793018616ac2d4867b02911b161a88b2d0042447a121c0df0e3a1b1438b823f1a1a1b2c3a79469008f16743d59011008e090a7b0c0f901851c5e38b8f1984c63bfe0ec8be48e2f1c7401090ea8d8b08fc1a8911881bf1c5c36280df1d0b1eac7b6471781be00848fc46c58d8a037c90946c581be158c7dc422f872a50c206fd02901be010413183510d321c2c3958ae120ae04c411e82b7045d037e81480df0e2e1b143d58f609cd33e5429a8f9e8e2f40a406f86c519a21eac78c46c5a0d2475206fd0291cd2449c1a88eff0042010415b81d90ac65294a3981cd047a1c5c78f8dc301be0ebc1db86c51d09449e01091c120d300f482bc3510d321c7c72bc5631cad3bfe0108eff047a0adca399051a4c614d4936504787ae0f3c165502d88d20f5c1c35029a1e2440c81487031fa940a689a85352285409e28f8384a0271eac79f50118f563c527f5c33503c91c163828d769cd300849354243848639a202bc1df0072015a56cc77526322b645d74057876e04b402b83609f730d448b191ab03b216c27d5c35128f63b823d5c51f1d81037e96b835d0f564ba406f4ec99d9212cc9fc4f5b86a24c627a9c2b904693d3e36f81289dff408c29a901c9dc3147c7554ec9875a4ed41d54ec187a60e0a755c77527753a76211851f18553a6e74c86ff1859343637f8d0c9d331d3c9868e9786c22b642024e8383ea1a3a72bc1d90c9d37c62f7831b286d371622d83849b57421405991e4996b4234059920298f34244059920698d3422c059920098770c4c0b04c13a1fa02cc8254befa00202cc7d84bcba1b202cc8234bc7a2da02cc8304bc39f6602cc8084bc19f5e02cc7f8471d8ac61c7256fcadf0f492ef689680b320ad2e6688680b320992e1e80a853720612d866d585390a6e4a3a3a9c75304691c760ec871c8efb196431b471d856e193c38e92e48b8f171c3be4b438846504a590c04125892bf689380b320a1193e020864e95871b5499a810093e30d4c958479f9f5a02cc7f1474ba05202cc7dd4725a25202cc8294639a30a02cc8344199833242f22bed1950a6a462a2bccfcf0166)) (q (ReplayFast.packedGroup 6 0xdd46a947a781a2057618c80e1160e0592068c16d004e05ac0b48a2713b60c640ae802702d605b40b48a2701a220d43d340d182d605b400681e701a228a24edc16b02da009c0b789db178a28a404c80d0978b05ac0b6802702de276c04c81e693bf1d940b3c9df0015039e0cf87150fb9009e013813881a3034467b81d71879009e013816701cd2c1e07085071a3d059e070831914f2141c0b040e7801a009c18c816d02de059c04c802d1016002c073816109e24b4c4f1c21b03f1059e013831902ce01740b184e709e20e9a4efc83d036621023b2c8490015059e0068027063205b40b3816f0eca00b44ef874313c206cc98a89e295ff088c0f14af38366225a013c027027202640418317146b4d944fcc33d03f127de451800a81a307640ed8c28804f28d44fb802b004e358409c80a513f20344574c33126c928ee44f800a81a30a641a0816702d2095416482ed147606d40d9889f11422ba40688b0694770a640b488930016037413949f993ee04e40528d6102d24d9419882ed13f207f457949f993ee04e451a80a526ca0cc414c834102d227e40fe81b9160127e651a89f70056009c09c80a502d2095419881fd15c6225c44c8aff01a3002c0bc80dd01a2328a4fbcd6102de05a44fa89f913ee04fa4fcc16f02d200346b089f5287627dea158331067a27e40d981f713ed28de17382c0946b05b40b7816913ba28d4178805b027d28d60b7816902da277451a9315147606cc5e28a36a63f08740fe531585ce4d0a662c05d027d2f1610e87328ecb00b414b87648d570fe435547a985da09223d3c0e700151d9617882c90442088c01640d1998a03421dcc16d02d605bc0b48a27004e27a2024c195071a4fec3d49315174a2f143ad84c1264606241bb804907ca0ee43b287bb0f4d4c569fd85750f514c2e18481549e370a5478d5301856e4e8c32752f986aa1a622eac7c925564ad422382650baa0de2117d397032e4c7c1174b058a7e14ca51cca391609329e6538404a5ef520c1ec51cda1e2050c83e4ff19fe246cc8dd84251fdd3fc68e693cb1fe14736213842323994bc61c184769d7b020c75e8086a5c30b3c97052e387f2163a970c2890e711aae11580ac804b1aac0c9947500494b6e2ca8418a5af0c5c10f82c8a5ab16542198416a5a314a4293841908364b3e2498d72a58b124c27082caa57f15cc4ce52b18aa64a7611481a6a5230c6413a526da7624dbc1d652478b7e17bc1769300a3e30b8c12451c189d618fa884c5250a560a741508558a1c725044a383751295436e1b7905789260b2a78bc1df11d93a5e1df836c9b8b07d48e547539262237c2b989388d8f0d44347c2630ea61a3c3634d8586a61a62216c4c508591dc61aa87708b7705bc2dd44fb8cfe13ea1bbc35306ed1a162b18684957b19e455e4cf58aca502a5dfc567177d2c5e2cd8b16888b14d4222419d8aca067266dc5631e2d335e2a08dc4839f15940e74bf187be1ee213ec53904f92ee6007802e96e714fc5f84b438a822dca56dc00d19e92b6613c89148ebf07d401f81ba8ea71a6c36281c1037512ee17282c08047013c011412197723b0208ec75f23820d446f591d48237112413184bb0236048408e87528977098c224931b0ee212ec3624ab9a566395a3afc3510ebe454a373c4e90be511162c886e68303111c5a187d68297335c0c0856715721f5c1e2842302962ae40c08567088a2b6c2b1913f19ae2ae40c08567008e00241c48adb0ac62b649464cd7888a4a425d8c2651aed2ae62228fd48f870e3490844458f86111455c9004888b108c0c0856708892b6621190e29573010455c8bb10302159c56c4bb197622ae40c0856720ad2ec68f8926a8d2f010434b939e96870f1466d4ab995723fa2562d2ab1762062255cc3511bd640e23d0c7750ea2108474b46c784c61e7434d92e1255606fc0c644bb8da2047c06c411b8892046c203444580820d4466b43898a7a4d220c0c1810abe47c45628ab9224a3f64211835116861fa45ca87a107160e2422286c725ae436c1b084bb095a1e146c2873e83032b1455c818121c9438e1c68bc5078a1f5a0c0cac515723f642119109047a438c56d92410e020602871d1f1158a2ae48928ad91fb106060de81808cef0e340ca86769ee717d42ac4ab9958a440c923926d0abe4a7455c82b90e5a08cc11e8241046e157c2118ac5008e0ff41ab835116861fa41c684471ee5436e0b592b09ee714b429390e121c63dcc86d52b182da030294ecac5252347c4890527f892617ba068c16902da0342936d2470aca2b6a923cac51fa93dce2ff8f730a1e0abc8fbc55904521632562cac523ee0d44821949b0abe491a929c4470805491e562804115b3108c1a88aaf15b149063a887751d2d1ade1a886b6a403056c042419d808206728fbc0410aca2dea562d1f1158a159493951f187fa45628f3c227015d4796275866ca32f1594865515986b62e0c909468f838a070c3474e7789424c421adc35b1bcb2e0c93e4bb1831e155a1adce77176245646f2852706b5379673b8bb122b20d446f2919721be3aac396939ea32f2e0c8cb51c186a21d7a8a8c29704e945261908674996b00cc017822703512ec68a484231762149c8789153047a32d25d8d14921e22ec45c1915086b7108c1a891db23821dd41ad47d788461f5c1d451db8846) (q (ReplayFast.packedGroup 6 0x954061872b09560d4c5078698818708c411a82ab025e12d4061823d193e0aec63940c3868a0cfc1a483371a060aec65b40138222004c061424d83264b32088c1110026144c1a2833f0876093464a84250482295c66a41af9f920b12088c0131af9030e19f8345049a144c21d8d63144e322a009c01302ee05d45dc8bdb02ee05c40618ac90105030e08880c3068a0d240d3826a81870d2406183730a2e143419b81ff07b20d6c0618c19072635aa088c0c306e606ba009c2c501860dcc088801314550d6e27c8c628027030c1b9835b058a04441a28177069205d428081a9006a1ed42f3817702ea00d404880430025179e292800a8a0305c40ba82c5022203b407785e701860dcc1ad834502ee05cc19f8349066e3f2400382c1035200bc3da89f7109625bc43b8823118a005c0898c0086b70b142ff853d0a6a3f24003834502ee0d240ba802f034e1562088c0c306e6008408881af0a7a45c20d7c5130a1a0d140b8833702ea11c413a80f28223030c1b98177000a05d4289802f0f6a10e41a281730692357c0a581af190a34dc6068d05032e2a5452480b91689030e06181110a0200240a582c51aaa0d6c2a087091a7d0d6e6aa80c30a0204441a28171066e05d413a80f3192a052c1aa835b08820024002817702e22964508837d06de021420e84030eea1cb452d8233055604bc507800294b708f465b947b18a929660a58d3e86b70d1419b82750a260cfc29c84391a8a321468282490f3609941ad4a2b8a2614340b88175279927b622080ee8a03030c0b8817501de11042808a2a8f37321411e8cec8223030c289843b13da32246398c99067e0d14126817702e205cc1a4817518ee08fc52b8421190a2ee45fc879b000a4d3464681b103362b94549817f02224be437f4a2b825e1284507877093db030c4f68cc919b210941aa833f066e0b0450e812f0b061284a3f49ed818627b4120823d19f927b619f8345049a144c21d817702e605d452b8423084a350c5dc8c1b14b228ac4f68019155529660bb8173025a1d8c6224a5782e205cc5568b09022a044ca0340c38186352a513c241199605cc19f833702ea0b0415b8a5b172e02e45544a11858a1c262b386a2858b1434162435b82e605d438440c38a260d140b9833f066e05d43cd8d07000a0d6c6658c8b1a6a2d0c6b2827504ca030c6b1843b049a0904384cb8f14b202e455340c39a0e09940ba81771772304429c836f083a030c0c7818b0e124b7c9cf40c39422289c11887270e564aac365818b003a030a513c23d19e128360fa933093f727ec5d680cb161d27ee06680c9164d276e224844f1ac91ed63da84fd1a651ef613182691a551ed627e8d370726303238cc7191aed1ec600e801b13c11e9e1a885b08f0f099c67a473782ee05d452b8a0d002e2ce238ac1a70aad1c4e0fa9326856b0d4415a4711845a0632387c19b032e339a2dbc5b703391b466188c25184e0adc7a746ab875e2b0227cc17702e213e2353c1f503111a461a28171067e0d2419b8c4d18fa327c6388c7303ea0af40a18b008d074c940ce4583808200fc6284503825e140619f83370581072e2b181ca89fb510460a838f1a9d13e658184f9141601d44fd44f982ee05c434844ad89420aac09744ab858204ba1a6c2a306990ee630b84ff073b126420b439b892e126c20b432d844e02c2193c2bd0572434a13dc333066209220cfc31901e2057a09bc0f102c1037614f810a81af10e49c1843a81a3123400d854d0d060252052c7870959009e0688299004e0c640708272804f02940688299004e05ac0b7816913d20ee453f88610056027c05080d7062e002c06e827702d605a4539819f026d06861ba839a833f172406e854b04f6068206bc16b004e05a4068816f13d200ac53980a50142027c4308a7f0772005406b8a8b064e067c2e4800b01ba09e2194c3750791067e0b4816b004e005406880a5077229fc0b789e90132028443082990a061404194800b01ba4f24542819f073a0d5c1ac83c31501067e06e87370fb6067a193c5450b1d09ee9ab816b02d21404194819f8bf61cbc54640d782d605a453b88610a0614041968329064e13e42a585830f621eec3da87f30e6e4d5c1cd800b10c60a6406e80d71522198499e85650b9209ec5ac830f037e29f206bc31b04f617242ed87ef15190296068802702d605bc0b48015014a1e9c4f48a7f00561aac5398a8b0a96035c5418a151c72088c53b8a75033e1c440d0c7b517b1067e1968329033e06840fa81d7183d035e2a5816f02d205ac4f485030a02035c548831b09562fc498f8a7689570c6c14c87bb0e6e0e6c1ba8a8701ca179413d40d78a9605a40b588630a061404196832902da09540ae85830aca1eec3de87370e2a0e6c0cf837525da1e9454386d12646039406b8d77189d0576281832d064e13e42c194010cc10296068815d014a0c6407084f102c90296068802702d605bc0b489e914fe00ac05380a514e612ac2a2854b0b1e2a2a255c16b004e05a4068816f13d200ac05280a714fe0574006801509561ccc53b81f518c112ae0b5816914e6218443185030a0213f4196832909f2067c38787130f0a1cdc1ce839b06e60f64271800b1512052c25584a900820af4353415d93b605ac0b4802701a205743f38a8693b711041c0802702d605a43d38a7f1506) (ReplayFast.packedGroup 6 0x31246358c9d025a048a0ffc041095906c62cd8412835f0244664870f0246316a048c0770026144c286833f066e0b040978091035e07fc95441af82ea01a40bb8bb9068a0d240d88091067e0cdc160812f002601dc13b85130a1a0ad40d781ff896a11d2048c33f066e0b04048812e835f06bc0ff4091894201a419b8077143a05cc0bb876300260d1413b8175177227dc1a481fd18c602440fa87bd122e2824280808f183106be0d789f6856b140c60a8c05032a30220ffc9f702e205d45b241af835e033c0669344835f27dc0b88175149a0324577418780d20d140bb8173067e0d2419b8763186d049634c92f906a6352a048c337067e0b1c4fb834502e60d240ba8c2f18fa302463d868301f228b203bc337067e0b040978a0f094201a403b851f0a6e144c1a285390c32148c00982730bde110404887711abd046e40f8185103101de03b809180260d1419b82730692049408d81f90121046e08d8d54824b166428683370a82118c2f980c30ce5046e1a9806902e605dc3b18a2f06920cdc0ff8013067e0b040618c6318863354091812d0d2101de4fb807706a633546af8d1102363492048c17702e2020a03bc077143a355203bc349067e27dc034817302ee1d8c0c38c63024a0cfc034817302ee1d8c1a481e9066e0b04097839f030e07e41a281751aaa2ee42a081af034e18ec03b8c7b012231442da8c00830f0cfc19b82c1025e12841a283490a020d5461b409186920cdc0fc812d18f631342da8bf880ef05cc43a8867036621aa034c091094a01a469f948506a20ebc28b83c3140629ac9c080052632107403b8c7318020ad4211871719b2332c66785350b2a4b6c29f8c6680ef34fc28b8069078652140488a1d094a0ebc56083510d1a4d4496c933f26324e0400289f7076e1c5c0c38c8d189a14fc0a1838309fa0f1400c8076830f287469f89f701f213f40a18187179113f64fb817702e205d406989dd0882006c1c293450a7e27b20c3c41d143a01a40c38c5f25b614fc1cf8382876f01a41d784a51a7e521428b83c306a229ac0488a1d263210743469351270200144fb8bf917ee0ad421181430246306c60880b90b2a034c2208416812312940348d3f290a0d441d780130a26143428b83c30086280c5359381000a024427e83b70ec24c645fc841d0846109c608858318350ede0028d3f06a201a41d780130a2614346448c0f19de0edc98c841d0846352c2c1c59525b6105c1d1877b08f1129602084a5095b00ec61344a5808252140218a6b2702129450e8582876f34fc03483af13ee03e43b0944d1ab1048e4fb931b0dbe048a034c9f7067e0d240348043076e049666a814303d204921dbc069076e27dc1a2833f06920cdc2568c51143a349c01d834f199212842db8ccc895b0edc0bb817106920cdc1a784ad156a3172256c4ad143a318a256c9f7095a11246aa44ad876e159c1d584a100d200e43b8412593d227d2091c143024612b409249e982ee05c40b989e91502012c4fe49e982ee05c40b98051009e27a2513c351000527d60bb817102e62be453a804d13e928460eb93a51a2501a60bb8173067e0d2462181e500d11e6e58a8ce08da3340415e8cb6824b050c092468399760af468b45b788921dc2280c0130da230821dbc33f066e0b0c1db8501025e283c0bb8173142216dc6138cc719c201a41a8856525b916de0bb81730b6e30cc6a380690aca07443cd93008b6f04bc25089f702ee05cc1a885b7189629ac0328c1d0ec235747a78a1d18dd16de4fb812f02ee05cc2db81d100d21a0c3958f5304c630ba341ca0f28d116de1a8812f141e1a0a280c33f066e0b0c0978a0f02ee05cc68c8d2f1862330403481d10b6d0ede19f8337058604bc50784a1076e34646978cc106a20af428043b79422289c6638043067e0d240f483b719a5289e508812f094228a46a38a2703a2067438f8c850dc24c42514ca11025e12841a88043141e0cfc1a481e9076e13e464843b7876e076c5ae4a2793ee04bc507817102ea34ec6a3856103b62f5457a80c914a1284615b82b919c1281e0fa88de9407001c9c049f7802632b24f6c345069206a24f5c23f191d1f861e28b488f6b004c650844f19b9024602180908e7b0d4c39bd2bb03111c6699293288e1f332435bcc89025a30d2281c5030e1e342a2f3cb371406006452245b582ee05c428185b503ea280c0388ae28b6b05dc0b88737140e01bc576450b8cea2ffa281c193032e33ca009c0130a0512ae97c870a86b7064c0bd42c58e324ca2009ca0f0942004c0bb817306b634741aa82c50ec6346453385b5088231fc211869508010b160098cc106b63474250817102ea30c41628d1902961adc3ba89ed080d0b160098c310bce004c618833f066e0b041a481e3002633040bb817302ea31fc09689eb14520b14605801909550b1600782c486b7004c1ad850b18611aae54c8a2901762a7a2f3c1db1a41142e009873d1a36330425a8d2f057a0d4c6608a0f0942140663f84f9a6221b7496c44ab82e205cc5ad8af702262a721adc0130e7a346c5358c0b141e0d6c68c838f0d5605dc0b9948500d10d6e0bb81730ec5030e19f8337096a12aa009c0c300261cf4059817102ea03b412a8cc91aa22f7c67742c582ee05d4017426b847a142a088c3530fc1030e00980b302e20cfc19b817501da)))) (q (q (ReplayFast.packedGroup 6 0x5e446f4ad58c1e14bc54a83f701862b54576c4e707592b9613182651f812b8e460801d12b12b565488a9507ee0ccc1a18ad3952602ba564c4e504ed2b065538aad003a383470e8dc31bf61c0c71d4aad918203344674a9f91ea0dd447e4a0392b223144c58989019a2a1405d8a9f140527ee23b8aa9154e27ea554caa912c603244554aab801203b429583830a4a001c1b688451096213c429885510a220e41ac8375019e425a554c0cb019a2272553d097214e0e546ed49fb88ee27ec462898b150a418c0c98dda953f064c6db4a9d90ee22041ba887c953302ec05b887e952b14bc1d44a9383f2022a548c007054a0a9c0194a8d8086078c09f883d00a220d2545c07f26c12a261a18a87866607e2542d0752102111c83b4a83907606144204a8185a60b7416c8b5094ff0acc26f82b7057229f60a98fff0cbd29de33f82150e7129d626c84df138529ce2d1828d0bf129ae18793ec94cf0adc8974a618a560e1422e817684f71cc413d81f894bb0a6418d827494b711640b04a5992c60dd44ac4a57801203bc9f780f494a3105c27084188e7b064c39e4a4983ae507235ec3e7098e024c32693850d7929160d5800700560a8c08281a9018608841f78066948300540c98a31835622fa517c0bd017620d2516c0070a5e0ef41d483f300c928ae4e989b70b46254a514c5310a4a084414f9068943b00240038979022a28ea50bc52b07a20e0a507c5250a560fd42a94a098356149429582a32561280e7ed8fdf1b763f941ca8197118927fe4fe8a031bf237ec1c689fe940727f40cb914b072a27fe4c88549131927f646988d70a8e23124fbc007005e2164425883b0a9a37fc00d880a93eb08840d3419f833e058a4f6d161232a09047f349e994620c8423381608da31b4475048839fce076c73e4327864e220a4edcc4122da46242138fe2910745a415b90e4906f1c7c37081268fc300ac0d347bd8f7a08f4122920e8f7b40d411f9002820702ec08147b585e61ebe11281e48f371e6c11e8b108f37401411f903a8ee3403411f90448edb001c17281e728c601923b1c21903f11d860eb8ece8da3010c0ed86d08e2f08ac2c6470f8e1e486415e91008e1f0ae415b91408dbf1b7c77282b71d6d1b7e15e82b91d491aa6368832f856e3b72099c32f0d5204ca368c69121b91b364bf897d0b3e25d235bc87f06b221e2348c1d703b23aba341c8f900a226622dbc04b009a23c22dac00700ca44b4035431386264f5a2c1cfbf1ff2098c804450d8a62001c292852b0a0e516c47c8517092a125c22e845b120e23b441e82790a26239c2868033005e089c0d48333053a059447185c31126168c05d80c91f7d145e29583848a2714ac760450d835622e42a6801d0a07384472982651c41009e2a28027180e33940cb8c028a030a442a485fa89fb085c04a406981de03d424d8068897f00240108532831b063499780d8895b1c9c3b68cae894b0bd49b2447988f237dc70182411b7511e623c8e27048a36fa23cc23f047a373223ace511bfe08fc71043b787de0db21a4c4e906da0fbc0094345892611c20b3c1670eca1bac4be4167868a059c0d986eb120d0d1642086eb12690cfe0c48337a63a0dea009c01321b50b2e00990568593004c96b42c780264b3a13bc01324d909760098d7283ff004c96841e980264b120d7c0131e35061e00992f682ef004c8234175802632f20b9c013177d05c60098d86825f004ca3c412580265082014c01300510446009936e8187004c165409180260b22044c3bb075101de0098381258a0eb2034c299021d004e044809100ee01a40bb8173067e0cdc3b180131b1633746ad8c4906a600e496c86dd193a0b1c09782bd1ced004e034817302ee1d8c08880c300ee144c009850d012211e44fb817102e605d4387883710c6032c44140c381860244034817302ee1d8c0888c3500721a64048808914c204464fb80c300d205cc0bb876301120cfc19b8353089e010434c82c7025e128408881250a2601dc009850d012211e40348089066e0cfc163812f096e09f425086990dfe327c6c484f90d5e1b42092c089067e195c34c812514ba3242092c50d066e01dc04486710a26004c048847902e604b427c8ad50c3e2b4a088cc4b14ba30fa061c06902e605dc3b18c270076024466483530f36022603b8089012233243da835300d205cc0bb876303fe159c0618a1719950226034817302ee1d8c0ff8077012227dc08880c3030e35946ad8449024a1c7c3f0806902e605dc3b18c4902e202240f78a691af1061e03b8111018627dc034817302ee1d8c0ff8171030e276ca388b48830f0244061806902e605dc3b181ff13ee352c2258d4b00d205cc0bb8763186a04943b8871f094204bc15584bf1aa1048e007800a822301a40b981770ec607fc03b851300261434048847913ee05c41a2814304ee044409186b710c5048e03b851300261434048847900d205cc0bb876303fe0d1413b81af022327dc0a1806902e605dc3b1817102ea0d4c366844f02461dd45a48111205229041e2825d056a07a409680b90806061a0f4c17102ee27fc0ba8a41067e0d243d781e915f509de034817302ee1d8c0ff80770122356c1a98276868b27dc034817302ee1d8c0ff856700ee024462d8c6b06a6113c0018b49078a0ad43aa8c5c856b159c25a83ac84ef) (ReplayFast.packedGroup 6 0x2bc7048b651baa056c076411b958218440618607140612b40f68007054a0a8414d82a7005a046c7048aad127a2eb45b293612402375208dcac10c22030c297811b15da0212541cb6504d238a208dc4ad05364d8408d829b095a4d8454182a7054a001c0168a0303da0a84549893d122a01cc6d98da5047e36a2549c47917592a0e4ae81851245280e56084ad054a0a6c1538a0301862a4c5ea884510a2202c5ec936115062f125ecc343066607e40434bc5a6c22f140398f6297ab2b0450180c315262c9c2564a0397aa005425681ed0a62002400385250a560a9414d82a70c12125424c8611070e03c41b78417151a00745014a8d95aa21144298a8d1fe12a4e1a18ac1002a02bc1998a930a5e2bb25eac4ad05420a9c421801d12812f2669e815695832b042978bc9179f0fdc1d44bc9854e0a841528ac70c1e0a6c49e84ad06860ccc0fc8bad903a251c4898087030a01cc6d34ac7800e00ca560c2a705360a942568ac706860ccc0fc8ac1175a2efa5e2c841002e20625dfd1d10336454a5d6c2a50a4a14bc295855715a70fd41d44ac795c62112560ca83030a007448e4aad9c12385411f8df48c2700cc23c44ad854a001c1538033095a0a8415288bf0c1f07b423c460d9022001c01688cb1076230400480ed1122021406480711b41180e6e98dd7047e377a256c2a5054e0a8445f829b06760ccc25686030c0e20ec5ae88c1000e14942958383118a006440883f706da2c2411682c11185180e15282a7107612b430181ed0a4a14ac3098557118a0fe456344ad8c060a8415288bf054e20ec14d88c103da14c4004852b018612b4306860f070e03c44678aad0586174446e84e508362a1413286e7a10e111c844460f8c06183415282a70536030c41d88c1001213b4076889101924324847826520f91836153829b054a07b415088bf0c0612b4061801510760d0c199860d09da231400c8ad31021183606185310a5e14ac2f984e5075912b606185310a56044437384ac8c07005415282a71076002400385250a560a6c24a84990c2203c455688c5070a0dbc560838f0726426a256c83b11820024061811109e213a446e80ed1552233c1ebc5d10587424c837823f219907b629880090a5e0a9414d82a706760ccc3078603095a0f5c32d81ed118220ec3068b5d0186138c27884e911a2106c07688911552233c2e89093217229fc1ff88c3119a0b0c2d7863496bb0fcc520c811109f0064462460d854a0a9c0f683d7095a2a44301860f0536213c06183f30c19213e41d88c1001213c427480ed1552233c2e88de08c1b07b415284ad15220cec1a183f107de07942eac8c911a6204400380671172013c2ba8d9c83db0f5c2568a910c06183430782a505420a6c153827f06760d0c5208b5d07b60fcc1f8884f164e17545938b39103e25644b38213091e152c6ff8179047a239c0f69388972f08f46ff4b6584ce098c70b4b5d8012030c27884e901da2d74422883910aa033c59b4b5d818613a42788aa9166e2b8c5accb591bb92cde59b850316b3374c0ca8dd4966f2b54546905d160f066c83c4a8d83262c1a520c009127a210c54680c309e213a40768a3912961744840906f14823782546c3f307e22c9c4a08a8d129d0f5e2568a910c06183430782a505360a9c1998b3716b214c400480c30222138c27884e910be25b4076841b1552270c1eb8a85132e007459c82651bc10f5e27888b706860ccc1eb81f9015e24ec419818500de005c6d34b5986660a6c152860d0c062a442568b370a120fcc1f8884f164e19d44cb89d112da2a362a58502909f12b41f783f3054e2a344274b37a8662372587c4090b892c1e0cb826523212b565e781930336469a256c2a706760d0c2568ad5161d2c0e00d884a95ab0a9c2568ad510160a9441d82a110860a6c4228a910c06183429581790706212c00d8b03160d17562ea8b3896033f6c0cb8fe4951b0a9c152883b0542210c003833b06860ebc58085af10a62a340f2883d00ce05e409f8a2f1cf92c06405833b068621745808b0f83ca20f2580c3af000e07440bc804f0aee019c762494d92ca253411689788bab17541328b5d1c0917566fa823d1b7912b656a8a910c06183430780070a4a14ac15282a105360e0c587836f15f210742d785d512b223145938b370a0612b40ca8df68bab175400e8ac7803220422eac52b070614c42978b37095a2c1c7148e1d1c3e2c042238bf3119e1594563847109c218d471544ad96b212b45ae823d118206546e344ad9b7637ec7028dff1bfa099422385d509592d6649e88bf0a0609940ca8e04966f14ac1c185310a5e382470b8e0d1bea36f4707823d17e6438c2b28ac708e2138431a8e18961f14ac1c18ad51522180c30682a505420a6c59b8b0f16b223044088019168a140c5b2823d16ba36f25b2ce1b071a38725aec23d04ca373a587c93d117e2c9c5888b4516b62c3c7084b5b832a382c1c68e0c96b32c9c5888b45047a371c5a8c1951b792d166fd8c591bf12cde548860d054a0a8414d8959118a25045938b3712de08b459ccb011bed2cde19d833305812c9e00b801d10452c56275863496232c1c5848b00961f09947294b09a3ea0e4c1ca91e2960f37dc8ad839322bd2c0e70282651be92c0670481951c412bee7038df695f3001c292939895ef044c8254af5917a)) (q (ReplayFast.packedGroup 6 0x64c0cd8ff297af3ed45eb8fc09947328c7df909f084642da651cca31f6e109c84c4cb783361ef2657d06d20be09047d64cad8ff21e042294ca3884a10847d940f382c603ca331c5d10cc5059603e81649747328c5b782d71745328e16f82db16a532861f58740993f0dd40388f8a878f0dd41ee83c6954f0dd45534bd7888e3eda568c3eb159b135c6484acb95a22b2c26184c515992b2e5688acb09962f5a568c4c1098e13245684ae380322b8a3cac16f0f2932762d78436993308f41229090992b308c23c4c918cf24da256bc2ef15ad32364aa89471136244c5e4c30917912b2656480c2991705e463f4a41816e02e44a4460d81ee29043064c89845206a2642c89328ca205263fcc7d168a0e541c7917a969b08341038b4c8207122c0814c7d9bf245bc0cb914a96a3371c5a88dba98f736546cd81951b2d17c633c85f09497121c2478a4a854f1274153861698ef0e346ec4c7398e22efc7094c71832606547274c6fa00240242108ffc8cc70c1c3314c01980211425b5c67906022dac9704c6b861a197a633c3f90e2d318e27080110782004a62fc5090a1e11ca62ed39d271e33e262dc24519be0654a5687c498b30eec0614c55871a2312628c4e309ce022a627c5ff0a42149c157929d0ab131361aa8b9498970f2c0444c4988c2030a622c00b089a14bc621c3f307512c3e2ca8631161d310639881ae987f147c29485c2987b0f341d443b78a6e0e141c183b70a6e306261bc539086616549d04c358a420ea2619c5250042002a069c68d26a2034a5dbd351176d30c61c68bf91c4204746ee4c2f84d2063227cc03906a613e2614c541184f118c1c24c25847a481c21191ec956f0b3c1168ab70e6a0afa611cff10326276a610c285019a03fa092c3110249307e88c8add07b2116c0ba41af85c606ba60ec4e318370fbc0614c1989d2004a60ac537001e4aa4957863b092613a41db80c29823126493f46958a7a3eaa201c6950805303e23583d107012f364a18bcd27a930362cc841708ae030a605c03d028611249a74c09801614ac292945b06dd2f8e11f81d717c5301e10d935f034d301614a82750662092a601c265272d30063c087f884df046c13785ee8d0b023c3424bf997f20e349e14bf999c644725d2c1df26751d663ac874f06bb2e949d3835c97ef11948134bf3858e10625edc4b50831280e1908a02951b135c546461389ae184a386c70d05fe136406586d30dda054a5ecc0e102c92f561148297012114061f58a8a86530f7419440e78a92039c2804bc989be01d48094bc58546069a5b9cbf100ea0c245e443df87be4f4a1e4c3df17e24ccc1e444dd860a13740ab41fd86620cf40fe4b658c764aa45b984e915cb0f2c061460f95ca183c7d74b3f863e19c2593c23d04824382581c19304ca31d2577cfcd209e435c88e90fb0e0643aa152c5370aa62bac1528ae79ae24aa2571c04d016e36422e0d30f0b8213f2560c6bf0d4a1b5c3c7832b02010f9633c83e526d11e2e0b584cb28221e2a55dc5af0c3119863fe8660955b18140614a9185fe0552546c5cb0cbd294e2d78614949f139c0b146d18da2293c05c8b528da302f405b8a528d231a443684a8b80de082404a4a7381920a140804489891229ca1f0c16907c201c426e8720949b044c26c8aba948f0a9c24e810c94670384501c4f302c1036e06d93c88e47127415386148c27174432f46098c12184c52680cf148d184e06480cb167d18265778a33019a2b9a2c0c3e50b010ca626a83288c0717646b844fd87da13f22ebc5d722fa076c75f45d783b2075c77941038516040a1ebc0bb07ad12b6065810087af0fac145942486f30ebc2bb835906d63ba2150c42f01850a6e98b81e9184507b61a9872306f1061e0ff93b108ca0f4c1e88187082905de2eb93d482370a8414d82a7001214c40f684ad02361824284850709c613c427784e9175a106c30186130a6214ac2f98177155220e4067885482ef05dc50180171086217c1eb8854940720cc41583d7103905de00a8343151602bc0bb8a0303260614837893b0ba224aa501ca8520ba41c483f823f1295184e00a85310a5617cc1a1884512c62aa400b881f015e05dc542819320d5180e30481ed0536046c27785310a5613a42f982a7175a13c400382a5054200cc3018a83155a28e46ea4603908a24f455486028c130a9414d82a70c12211457182a10536182449e82a703da001c15286128c13046c25681ed0a4a14ac15282a1054e182406183f307e22b1c2ab861108f2253c501854b1281280e7088a89030a244a308cb271606202a304c4ad03da14c400480070a4a0a9414d82a70c12125424c861101e200cc1b78417166e181c56a8a8d01f2183e133935a8c0f2d9459c411b895a002414d82a71582280c08d860715222ce430780c30c1212545b280f116b1183e501811b095a2a4459c860703da14ac150829b054e2eb45ac838304c62ab4706884321c60324276889a8c0f0a9c00382a500660a6c150893d1406183a08dca03158207b400382a505420a6c15386110c0e030c5d6811b00662a0c23c893c95072a0c9c68de09527085410689028237280c0f68007054a0a8414d82a7023624f40198aac8237046c56086110186181c5018007054a0a6c153834300662a4a4efc009000e277a5d6c00901da13b40784a938012) (q (ReplayFast.packedGroup 6 0x17cc9ac811b04e6031c0f086310b92186c1a089c3116e260c4d7899709b20bfc08983750902054c22987810de10d061a084f709b625bc27a88a289ef22ac4bb84f582260fea26dc009000e120426d8a3b114e0c041ba8cad0cbd136e24083fb18d6044c3fc89730f020dd422941e18a564d6408d85310be61724004852f0c3618dc31a830f04e6031c077849d03c230742c58a37068213d426d8995138222d44d6848106ea32b463544f590c222041a08a9d10ee31ac2408cac868313d41a044db8b1614ac29785310c6a4d6400485f3023618dc187827301de12740f08c1d0b92186c26587f7068313dc26b84db0682262a3fbc52b26b214bc29886370c6a17cc1878009023609cc077849d03c2307426582e102d6162c33c80c70b92186c39f830d18d61fdc3fe93850de606b432681570b3a186416084bb067a01b4292852b0e664d1c3a98557179201bc0d3802b104d1cfe45588a709f6228a2c5c52b0a5e14c431a9359001217cc08d8637061e09cc077849d03c2307406385c9138622dc4eb89af09b205a433d82c105ce223c265899709f712041ba83dd22ca1cfa1fdca75061a29f21e3c5750aee273a1d9c79b13d90e46469898d1206322c4a74341934e229c4d7848115790786297852b26b2046c29886370be60c3c004827301de12740f0834119f60e4455f8618872314bc29886370a5617cc187863505820cf49ac8009023609cc077849d0052031c2e480070d2a06a45b181f900620fcc4c388a3132e2f2448e434186820e2e003852506d90d0629593590a5e14c431b85f3061e046c139800901de12742928341188228f21a0c52b26b214bc29886370be60c3c08d827309760784292800901de127430c843713320b041738557093a046ca1c84fa83c314ac9ac80090a6217cc08d852f0c6e0c3c13980ef093a0d040f082c1000e149429882e301ae17120f0c341072214c434a859d0a5e14ac9ac811b0c6e18d42f9830f0976002413980ef093a1724003861b19f600a416085b328560f6c19e82cd00d6162c0d483fb071614544148893116a2244430889b115e01440bc854b03c10d0629580070a4a0db42979359023614c431b85f3061e002413980ef093a10fc2959359001214c42f9811b0a5e18dc187827301de127430c80070a4a0db425d82550b92186c4cc8557198228741a081a700d62b2c0158aab076626741f483c6955747ac8b9924b17c63baa1d9c359076626e41858926943b127408d861903462d8a4ccc985067a0b024c2c52f266e0ea2323c487090226c21c8c52b0a5e14c431b85f3061e12ec2e486950b3a14ac1c280070a4a0db429785310c6e186c3238999130a12044e088fd0aee489c1c8923c9333268c4d081470fee4e140d68a3710f12616414942b0a29191e003852506da224c45a88ab116e22942bb848109ae34e4323482987c605a453a8abd121e275c2bb8646871714ac1c2838b0902175c47e4515898e132444543fb914a268c464894511e205a453a830d051208342f843c79332229465089a286e317241fd8255000e14941b880090b26105c30d8985078e176c2e185bd052a194412443e7943a046408988ac878f14ac1c283e70a2a20a44d888a9133226e426c8c6b07661fec2c483f10ed20f1c4d2482986b2121c20f88a5133620944d1816915a1145693c838d24b50ece1f18359136220a445489b3137212040b784d918d62b343fd83b30f6e14524c2cc57246a48fc8b991b906aa2f4a1f3c9851312208c451898b132e13040b783e709b211fc64843fb8a560e14004859301ea32ec2f985ef0cca199c30080c307b62aac1fd89851312208c4ac88a313162634260816f019e136423f867f218242fc83e906b0e4215d43894aab8236002407a800719120fc40188a4715550fee08d80070a4a0dc41fd8b5d19e6079c03282f1012208840188e33186238fa5aec0150356291c3088b5d107533ce003852506e21cbc01781ab168a31cc2ea4cbb800e149465d81ab19e600ba67ac67f0cfa272a27dc98511da262441188a310ee262c4c684c509b211fc2ba84fa9977149465d8cf3854e28a42e14cf198fe33c40cd8193236933c66738e2e9977001c018800901ea14941b88cbb118a232446688110c1220ec1ac80191bb132ee00480f5197533be297944a9557001c018800901ea2aac3068aa916a133b618f83110c6d339e5ad8b449547139c5514ce589d63a6a671c0731e4d2bfe02f8afe87930dd41e447bb861e09d22c2c01d051e152c2c28ded1c4238bc3dd811d0db20402670c3210115337e6cd812d1bd932ee3088b510c0e2aa44224b518c222d62580cb5119762c0266ec887153a21dc2a5926499b301bc7cb4ca1890e2af243ec14108822aa406788448e83223c4358bc910f9197626f90110cb9191e33d83e3098e1d049c2864693cf05bc2408ca093c3138406149dd889609a44b147ad8f5a279c4ee807513c1300624e872f01ea139c06146638ba230043314cd5803a334e63e8e2f032a382a36ac6d509224cd407f4be197c24b92667c567096a0e925eece6b03b63d5a315c2b7047e2f7497245ad8c5616b2666c599083506760ce82bd106d325e64b937099970a7c9e44cc98dca04bc1b84cc781323af2117c263045d330610d831703f1037e01f80de8adf0d3c2b3856e997b0214a4880869977) (ReplayFast.packedGroup 6 0x98c42a915719960f244a5427194ea31ac3fe86f3060a4204837815700da07d408181250792244a092c31103fa0b02081c2e305820ccc12440bd804e186c45588b7020609e444e83070ba2184c3fc86d7068209c405e8839155212141428c21020242048378193047a224444d829d23e102f601388b7017a22a4081834104e222ac30d8279113a0c1c30987ff0ba219e4665889b07ca09e444e828119624204837823b0e8a07c40e98191112e224c44882a302490f964558279113a17441319157079308f43074271915609e444e85d10012424c28b91fd089250b4138437187a2030a1a0c8ab0c3622dc013810304f2227418386130ffe174405e88a90cf214c400480070a5e18dc51d8341155220e4665889b059e0a041168d29235e459c3a2820303a6064444988910f6a2f1401588af042e203a1a0c009000e28ec13c889d212608b444d83018b720842081c0bd115222dc33c88ab09ae009c2988009000e14bc30d80c714ae03d4077889704aa0a6424d830b0f7618dc31f8a3b14a6128445885cb09062a343fc87ff26ae1e04228921d080a1dd43968231051a0b3c2fc8cff047e1d140f89156817b22dc45580270a620024297841d082e040c05e863f115a0ffc1388279059334b43dd42719156002407a889d0ba248240f0d1cf04c642e2081c8b71156009c29880090a5e18dc45a810302361eec07a889d0ba207842ce85a52696226a0f0c41d0a6214940f091f10b89040e45a841d115614c400485250b7a22c42cf85cb0206078453580f483c348848f08279219a098c44e4103801203bc41c82791552433205ec0090a62107420b88ab08fe22dc01380070c3618c451d8301017a22c42e58a8d0ff24d5c36b84891136040c077883904f22aa454782932172109407f4103883a28a205ec8b70012001c3188a3b1156009c08d81030ba202f444e410395ae226c00480070c6228ec298841d082e22ac013810301ea2274116909324122aa4224883923fa4aa415341038012001c3188a3b0236009c05ec27904ea295c1988335112e07940d98892804f14c400480070a4a14ac30d85c90be64d6408d81e115ae009c05e88ab116e226c26b867904e2105c454847f059218c451d830106de197c3fc87fd0dae0d0424e86050c0203bc41c89db1fe227bc0818193035222421a0c4e3183a030c45283db07e613043ca880e859314c42978f290c7d09c601381e10a564d6400485af093209c4666843a84e312642d780070a4a138c60e80c306da2e4205ec52b0a6217cc05e831703c214bc138863f05d20b02138c0090a6214ac9ac85f3023602f418b827301de127401384e302bb030c06bc3cd03f502f653a80270a564d640f08ad7023614c42f985c90012001c297861b02ba0cc416682f505d209cc31f80c701de138c24e80c3183a0f6ca1680d707ca260c4aa888f13720bfc08984c5017a1a2a0aec52b0a6217cc9a182c90a564d640f080270b9214c400480070a4a14bc31f84e30682030c60e83f106da50b464e83c902ba009c29785310c7e138c06183f107b630742959359023617cc2e480090c360dc406380ef04e202441108a45027e0f944e1898313a2243c4d189b9111e11fc33f8a4c87cb0fec1f28975022621fa1f2c3e5157a11fc323898a87cb13142608878879329d40b488c311ba233c46288cd11a6232417f848109820f921b8c3f307e2046c00389ef16ba06a40f280310ba90d063008658859314ac9ac80270a6217cc29785170592020c1f983710c020d0406143718cb207821a0c4e306810b26295935903c2009c164818f0236001c29283c919de143c1f985570062186455d84f7061a0dc227bc0070a4a0db44d1899713720d6467843c9804e14ac29885f30a5e0e7c1a0d3430c7d0b261f8858902bb17fc32c40278a5e0eb4295935903c22b5c29885f30b920024003861b0c62009c17c8335062e022c0ae8a3b115622dc453889b112e135c32f87fb0f6e0b24448820716d631840fa8d0e8593046c0d485450aa22fc4457415d823629d40ae81a7035200542a28551068231ac3fc87fb0ffa1d743db86f30592248c4c389a907d21ee2164c2c91256247424083dd03410b261648bf112f50d0653a89c3135e24ec4cb89d100ea0f220aeca7502d22b5c0ae8983135e255446e893b040e01d463292e10dda2a440898239894a223a0aec1690cf231ac3fe87f30de6057410a807505923d647b18f6d127e230c11d819104721ce210ac913117a13dc10a820d12621ed446f42c980ea2a4415b8f6c82bb25cc4a388cb1246081c970402783c218c4295935915ae046c29885f30b92186c13980c70682009c0b48a7502ba0b2433c830d18d61ff43f986f302ae01b40fd8741191a0bd4048820309ee2f244b992e1119513de48c92e111790b264c18955111e237417f82cf05ea0a2427b87b5059213d227bc9af02d2274453b86ed02ae01b403a81fb1275057601381e10a564d6408d861b02ba260c44782f50122088410d84f5921e136e0d9893a82bb29d429585310be6046c13980c70b920c3463587fd0de6055c0368743094a1d02013c52b26b2078456b811b0a6217cc2e48009000e186c51d88ab116e218444d830109ae0bd432f80910fe6009c448822104362bcc4494027840619e418092e102de009c0ae880f045622ba1a0c52b0a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7f449540278a6200242978027020600a408589c3017a09e44b1826504ce17344df811b03e2252c56b86370c6a0aac9a584a10b66105c83b87df046507c613c896304ce099413840bd817a042c4e1830d005229d401380090c36031c07a80ef05321eec0f88976847324ec2e58934824b260c2e5897c821700a408180bd14ea009c0928279042a080412c82890ba20afc11c859d021618c42d7896512be11fc1ff84b905ae1ddc21580bb0e5e211216bc61b0f0a12a2085c279042a080414485d1057e08dc11c859d023614c4292861b0b8a25ac24c810b285621f44228871035a35d455242bf8ba20854100811b23e224f2144c279042a080408d8531001225b4132826704e225549a585b3082e145c54242718792417212cc103004e049413c8215040200a4298852f0c6e2b5c12c896d130608b44aa42598206009c0928279042a080429785310a2e18dc56b80bd0012174411c85af082e1cbc13c895f127a21f442280bb17ad08e608d82790a62002400385250e46185443e849906de105c651895e824b00a408180bd14ea009c29880090a5e186c0638a5701ea03bc14c87bb04ea18dc17c8331066a079409281ed04722b5c0f8893e847307b40b481f1123223a410282d7028e17c43fe82890de6230ca3281a7005620820f8c2b702a61bcc33041ed89ea260a092c259024a172c26d8982824b25f40d9893480d301a411e823f204501a63c98fe08053009c05e816914ea040c09281ed0472295c00480ef01ea095414c87bb04ea0cc419a81f10a5e14c431f844703ca096400480ef0a62001c13891612406075c20b839b005201a476e4271801203bc298800703b2076c8ae8ebb082e0e6c0148069a876029c0344259921e172c48341f18a5e14c431b844706a6002430d849d15ae294c20b920303ca45748d281d90ac6243c47488df11c607c45b58b468473111c2278009285a422210ac5cb0b9e25b2100c9d50ba225a2092c12503db145c8fc4125817a270c0818027001250b4100812514ae03d4077892b05321eec13a897706620cd40d981e511f904964e1827912c617344df811b0c2a04944e185cd137e0024a16830d0cf2202453a85310a5e032484481ed083a16bc31a84a108022c3482541eda0e20024a16908920be20240b480070a4a26c4245908d03b2158c47e879d0f4a07b40f392b50d3e3a5c1bd8d09210a0f7420f87208403001c29281e104f2258c2e689bf093212744d8885513160dbc0649085068e0e34848860b211507862988009000e1494077849b020a127451489b106de28244a585c3192a233a092c10b10a9040e05e8a75004e002430d8103235e049407a909315520784067825910aa270c63587f926ae080428b91fd042a01040a18f710a5e2d241e283ad0752021425983f70185080600385250a5611f424d849d070a0dbc4c589bf23fa47bc1c685fa83c3040c0139107004e02f40818125001203d484981e10c3625b44b1887d0a6250ac438811512ca18c428b896b23fa132c2248443157a48241ed839b00510786298852f0c6e255c8838113094a21c2092c027020646bc05e8531001214bc30d8279018e295c07782990f7609d431b82f9024a0b7c0898a57018e46bc53a823918d61ff4379815703ea12944354125801209e4077829904ea0cc417c87bb018e29d41fd815313061bbc124873512aa0b3c15f4103817a009c00481030402078413882ab001214c420b8a750c3609e4092896d12c631ac3fe86f305c6213417284490a2e3a0c8e242e59d06473a171c0090a62105c9428041055608d497c872a83c300240818027000e149412a80f503c2098c171811d06de46f2171c0270012095407a8ab283c30024298841703c22acc17282c380821f02100c0090a62040c20b80bd004e186c1008255060a03d40f0835515660b0c84082e3056e01040f792ad05cb158c86242c3819e0adc4bb42018a6200240818417004e08041aa8a67100d08061008215804e4512100c2b71b05040e05e8a750a620024297861b0206080431b82c301ea25b44b18c6b0ffa1ffc3f986f312ae29fc43e8ccb127a0b3c186867902d20adc426806d279209fc15193610e8a07cc10a42c9847e17e2161c52f0a62080431f84a10c6e040c20e80bd004e002430d8279018e295c0778299093609d452982f906620cd416182c905c70adc16fc983123207d432e42c9a2ae0adc8eb81e503b223a2161ca7502d20fec0a989c31276260c4ea86f10dda19f424193570f02114420287750e5a08c4167828d0e7217e40f8823f22ad08060138009040209c616480f484030aac08180bd14ea009c30d827912da31ac3fe86f3024a08044268e8321e90806081802704f202f44b1887d199624f41009157047a3fea100c027008209e440286c4824b29d413c896d18d61ff4379830d2102055c03681f5024a2452081c0bd02d2009c0048255060a03d413889c3019e420412b82e30402243c16f82c30206255216fd06f03b2074c659861b0b3a0c044eb82df27ca1922100d08105ca12ec19983350622078c49d818503ea237479c8201034d0c0683782e90582431419a81d91aad0b8e298852f0c6e260c116830112a909c620e8a750a6214bc30d8c6b0ff24d5c171908120de0fec138825714fe18dc4bb86410c5643342d7897d090617e2171c0c9019e) (ReplayFast.packedGroup 6 0x96412d80290216002407a80270a62001c292852b070a00cc017822703520a7413890872116111c8449373082e18b420e85bf2122316c7d8427184ca21144b48959127a08f411f86eb0a8e4b8c4b3425b802a14ac29885ef0052042c00480f5004e1494837905f20ce099444e884512d2230426c8485052612b42fb86d320da1bb412d822703520e1414e8c6d0b7e4194316937284b7227440f9465122a0c7ca1f821b010a07da12cc0d10052042c00480f5000e063c01981e196b209640f0410b90fa2aa441c40d180520024068834304fe046c14b8295053203bc13c85c90a4a14ac2ac80070b1e042c01981f398e607ca12cc193160d07f644b80cb108107ce0f081fd019622c40f988ae83fb216442b81f38a9246320f0cb5920ba065c833410b912220ec065906b107622fc46b89fd211608f436a40d1804e0c6c2988009000e1494295827304ea03bc33285db01860e6c24d8105070a28a41b78a090b86156405288d7117e2334462847913b6168c3de8c25072a4062052c5250a62170c003836f014a276c63f8988814b2c0429285310b86001c1b780a5128232dc23c40a58a4a14c42e18b1119e208f44a48951084e108c2a6927a8053009c2988009014a03d4077831b053209d4332802901860e6c0f04029804e002405280f501de0a6401488ab063609d42e485db137e0344495830907b619f40b4810b0122069c16688cf05220a0434e87450d4a1f740a481f3137a1fbc4c541f3a5c620ac4c5801b15150526292852b0ab1042e495810b0292233c0f981fd0b0e12c20fec15503ea2efa0aac155032e066c7a541f38146020a0f8c1f523a105567aa81931ebd052619e892b1156001c5ea8227044206ac4de882b010623f4507806f1336019c2ba804f1ce5042e19e852b0a4a042c5ea85530355042e495852b070a22ac0038525119e042c2c383f107ea262c4d3808b06da339c03a8dae8217233c4df85250a5626f42aa85491c9d03461ed825503de07ec66081f9043a087c0368085119e080c41589bd13160f1414880d1091a006c59a80e68053009c00480a501ea0c6c05e892b0052074c054cf6d03ea46aa014c8ab004e002405280f5063603bc14c8275017a24ac18485db137e186c05489770c5e18cc62089c11376252c25e82db0b42134c085828d005102a600a83db137e19f4455816905fe0adc15681b311fa508c4a5828d0292024410180a90d3a20ac3528a8a8293252c4df85310a4a0bcc4e085bf0b422c9c7eb40bd82aa07e2052c8ab004e14c42958149017a199c13989630bde07c405241d38142020a0aac0a9000e086c01840a5a11e02f40a480270cce09cc4b180a512ee22ac116894b20aa044c3d48880817b02944bb827912c605544df81f3017a0adc0f140bd814a05544df8027017a18b40f9897713820b5433d851704f2258c45582ff02d2424c82f9071210e096c8258113110209640fe86ed0e72080c0e9939b11f9096603681f512560c7ca1f81f7043a269c038882a83fb010413c8963115613745a441f384f209620f8c0c903f902f613c896312ee22ac4dd80bd04e207c20aac27912c6052405289771156009c0f981550c5a26ec05e8271823e3ee20aac5f504f2258c4bb85310a4a2704138894b0b7e08b42d0815484e32704455827912c6032442a85f512ee14c42928ccb0f5226c42de88810b3e044c7dc910483e7052405289771156009c0f8862d04e207cc3d48af7110107ce4e085f50a6214940f9894a84e309e44b18977115608b44a587a91102044c0f141f184f2258c4bb88ab137602f408f81e3a092099482c4149915602944bb82ff02d214c400385250a560ccc1a1833b04fe046c4df81f110aa05244a58295053a258c55485ef119e0a0413882d305a20b5444088fd1382078c02d87b5005a155459b4281840e07e44954271892219f43a285df0fba005459b8545042216742fe414983e2215408d89bf0cfa0d0c19988ab014a25dc17f82cf04e209e414b85c9119e07e44958207029215344c54271846e07c442a811b137e02944bb80270a6214942958963155217bc11680bd0c5a27040f9c5bf288507c608d89bf014a25dc01385310a4a14ac14c829f12c617bc4a5822d017a18b44e085bf0b4242440aad1ad04d2488205ec977115626ec08f9107209609a487340a5804e18bc4e080a502aa07c4554885503e6046c14f80bc83e70294013862f138205540f88aa910aa16749a5894b0b4a4f244d841559156009c18a86331376042c269862f138212f430d8155137e046c1398963060a47c44a582db050200a20aac0a51156009c18a86331376042c269862f138212f430d827112c62aa4182828710aa0a2401482cd05b609244a540298cf605a432587e50fe21bb43a28155040601b40f98028851319ec0b4829f0546252c46782db0c961f943f886ed0e8a0554103820d00da24ac3df88fc84e318bc4e0867b062a05a413c89ef04e60a5c2e481af03f209fc14c88cf129624ac42a82db0612081c5da8a8e84b32aa40fec72f10a907c613c89ef0bb606bc05ec9bf0b42252a052c8ab004e0c5431989bb021618bc4e080bd014a258a085c11505820b9c44040a5860a134c25e861b0149040e82f8c991f6102f631789c10a62149413c89ef0bb606bc4df894b0b7e168486340a582a6029437740298122)) (q (ReplayFast.packedGroup 6 0x25740d087b317e1043644e8897030a22bc292852b1146155c2a581f11ebd039e003945281bb04ac29580d1070a00a4013853101ba070407386670bde07ec1398297053205240fe8ac7021a032c44881f307e20fe44538611101e228c1ba80731b5904365638149000e149441d81f307e20fd41fc885106da18444fb884b06ea2d6c71d40e78382037409581f70a5603441c2850f0052009c13c810b01ce0a8c08680150056081c0678959103e0a7c1f88c9f12b90a7e4ac89690a4a14ac2a989670352151c10d91d31f3207d448a4207855a1494295889d1162228c143829f0aa622bc2a3820723a50a7e1ed83f11912229c2a2826186ea0982073c27902920b4414f80e7113a22c40fd8897030a474c2a688a2840f098c90840e78292033c4b4848301ce07ec48a40e7852200542848007040e19d419a945512ce152407381f51f310a7e13c82d10292143c086834306760a7c9b082d7019e245449e81e511ce05e48ab81f51eb90b5e44e88970c0e06148ab819b23a5070609580d10a12070401342d19182033c44840dd82560344284802701ba0706169831f05ad03760fd82d1025607dc29580d1070a143c01481c104f2424c83790af21023ce416f803f122a246444b8935060a0a1c11682b709b2120c39e891302a61bc406e86d7020221020e0c2d1025600a401385310a56199c2f78273052e09fc14a829902922b1c0f088911076230c45f88bd100202a40e081b3056e1c3411e905d0b623cb216fd08103ea3ce216dc3f706d90b5e298852b0cea07e44f785ee85a7020c1f9808a85a303442978027059f18cc9d8412b81a204ac29793b08593013c15fc01b18f50ab6241848113210a2666e88648257009c00480f5063603bc14c82750bb6031c0fb80d107b600a4297861b0c5a18cc1448089057e0ab4164812b0752035c51683f107e6079c67a82cf116a25fc4d08a4d12150b3e0958acb000e0b3c26c88a9114a228c4078893009a0de2167c16b0a0a1e2c3508753190a15dc95f42ad857e0f6c1f783f507ee08741568cf5059e0b6c0b482d705a226d416989aa85b722a440784c302de1cfa168c16905ae0b444d982d313510b5e4c4891d130e208c261830907c10b460b4854705a2249c49182d3898613ea168c16906122dcc4d28827098601bc39042cf916a274c4ca89ad139e24e42a38b7285930afc00480f501de0a641ed82c9116a26dc44589d3134205a426c84c10f5219f43c6895326ae1222164c5310a4a16f429783a907e20b241678009000e311409c42cf90f221bc443857107650b260048a2901dd0afe241847f13690ab626c84d5114d022628780070a5e10e44f9808885130024a1641f7804e00242e481f701ea297407741f7801250b40fb427180de35a20fbc5c904f214ac06883850052009c12c8257113a07dc1388447051225741568085013a175c0f388e6855b3ccc0fa8071122a207c18f931e851309e4a1f83f3122a020c0fa8f3284e3096413c90a512b20dd44ae943f07e6245404181f51e6907de402852b070a0afc01440d18052009c29880090a56034407a81f7070a09c424e839b0bde09641448257100a0ab415fc9dd089e1a3c8f942ad8a6200241cd825904ae2564003852509360dbc24e852b0dce0ab483290a521320e34859855917ae063c63a42ad92be14c4292844707fe425c4b284210c5a16f485642898a5614c424e85ef00120e6c1c28259000e149424d836f0512424c83790b921422f5c5148423047a2522144c0070a4a126c1b78289245a1b1c8fe42898a6200241cd835308921a3c9044259950a09648e28449239d09c6013852f15910966225844f237d095e13282690dcd07de295838504e207dc01380d104b200a4085800901ea0a241408256851307dc01380d104b200a4085800901ea424ca1686e685030994864427181a221141388969052600a4242889d09b225640fb85250a5615642a98229031e009c12c85450216002407a82810a0e0a244ae943f122a19d41ec8309066601b40d38157002a18a4378428986ea421c83189eb04d61baa140c0c30222257444e8669043a245404580751e6d09c601380d103ee0964014810b001203d42978271159108760fc81fb043a0212138c5310012001c2958499269a182c1c2841717ae08446518949193232ba12cc5310a56199455685ee83ef00a4068810b001203d40138531000e149429581f70236096433280c30c02304420b836f04b6328c0d581e11199096608d810b001203d429880070a4a14ac1dc8617070a1264542836f04b606ac0f08259118a2c246eb425b800e32d212cc1ab03c2230441d88c5150609944fd838f214107de01480d10216002407a85310a5617bc12c81f70356230444888d710760c1424185cf050e3784849908120de096c36987d101fe17e411e859d042222fa12dc4d90dda1dfc0ab8453007e07d439e41f78a5614c406885ef0052042c00480f503ee0e1412bd42d150907de00a82590a5614c406885ef0052042c00480f5000e096c1389093006600bc11381a9066609fc14e8257090a040436c87db050207dc4b482c912790a0645882c91135095e8498843047a3f020fbc4d904be121425686d30dda055c03681f504ae07dc49a425784ae097c36986d90dda1f6c0ab81530bf207d415b823f03124bd4119427181a2) (q (ReplayFast.packedGroup 6 0x34606881ad11e10b96298852f027e1944173863685c7001c292852b00ce019417882df83ca08842ab41d38a5e0ea401383190a120f340b14049804e027429585310bd2074c16a8201021e012210ac08103f501262958385000e14948cd927123ba0b7c10a83c507de0db42a9924d252a0e34024819516bd0b7e8ee919b059212c494a819513f90856043821485ab0c649f642158a560e147d2927123ba07d4495892306ea2472100c215040226fa0f9c5250a56154c29885e905a9074e2958531013a17a41c28027000e14940e983f70aa60db40f98ac705a20b5646e88d7119e27f42e5929485a331cc4ff918c83e7142400482d1044e06ac07881a9014236020e9c1d303e5085610a89c30b9a258a168c31922a10b2618e89e283e72b1c04e82ad03e60afe15f89cb0a96264215fc5490a9a26320f9c09d158e0ab430884b10a5614c42f48e5303e6215442f85cb10b107ce6ff8e11032214ac1c28e3b0a6202742f48e530a060f6c01382bf137e20bc4b4844f063209d40f98a8903ea08e215fce53013a0afc41985cb10550afe7088e530a060f6c01382bf12c60c6413c8275018e2a2423d81f512550afe29583851c76027428483db004e0854227831908f601b40b142ad896214ac29885e911ba235c40888cf107627f446285cb0032394a147ce0118e2384a0e9c0070a4a14ac2a981d283e70a3c109809508f61afc4df86d7055a040206ec8551096037441e41a183f62c0440888bd19c6232a0b3c009000e059a04ec1f3013a176c086852b0a4a154c0d083bb07150a7e54f88ec84e3219c47180b7107906b6068827110cd0686004942d021e07cc04e85db004e14ac1c2850f034210dc108800714f200bc0d580a51022231445f883b003211e20d0c1f3013a176c28785310a4a3cf40f9809d0bb6143c14a82490a6214943288b7c821f14bc1fb8c4281a3034402582be81a3203402788788147220c0eb81d91d15027629780d1004e0c8405194471ac2043c04e8138821f001c08780670271043e1f78a35010d028e295853103e617bc08d810d004e0024003861b014606b40d081e7021e01920d0c61b004e07cc086852b0a6217bc05181ad031e001c292806b053e0fcc2ab82c9034216dc15fc271104906860c78007006214ac2928557059e068435c82bf104906861e381a0859f3b3c76281931b390b260c78007006201ac406886710f20b2443b429f8c36009c0f9810d0a5614c42f780a3035a2a52138c5b700a22052087c3210a1e1424a2381370142043a0d6c18f023614ac1c2850f07b6001c29283ef07ee155c01886190b3a0a7c549806302560a8c138867b099606b43f693850d4a0b3c0258097021e1842167c8fd05a223d214fc3210ec60b52051c52f059e028a138c1e704e226b2051c10d004e001c30d80a307de0fcc032944700da020414f8971124206cc652429f800e01940f382df053e219c54d888b009e0b8a14fc1e70b6e0a7c485897f078e1aa214fc1e70b6e145417082e3120623a414f8571065d0b8e10783c70d790b7e0f38819104206cc40a429f9206219c2db86e881e7205400c883c814714ac29881f30bde046c08685c9004e0c84284829f07ee028c51280f3018e0b5c46988cf1192232c46288650cfe135428a816b09f50b5e11387e0814714ac1c280a3014202740d381e7040d0a7e2958385004e0c8414f82d5810e511a168c8ed09aa279a151c867153a175a14fc00703f207ec3b1821b26d6081a138c9c1121603744ca426f8a6214ac137420b83b23932103c8cf1172232c06e88c483ef087c0fc41f3804e14248a441e1800e0a8c0e9c02f035506864818571121504ae4158815104e208c06ec3750bad034631693b0819f1f642fe40bd85f62ada014c25f2911009e01481f702560374013827921921cbc085402781ba046c09580d10052009c33385db017a043406781a113c60fcc1f783db0012001c297861b05a64ec4316863303a622bc45288b5147615c484682b720a5074e0f9820703a6078448c41d389b205a46b4806f123a248449c848105aa074a103c97b04e224c20f9c4d902d2209441188311042120416a882d03a7131c33f8571282219320d0c21d05a606844538923135219fc10581d3104e07860378f3683a72574491830302d2089c4c381a70122120400a802b059a214453982851409068610e82d307b63cdc0e08227034e06a404880150056151416681d300ea245448e88410902068436d8a7283a7227444b88af10720c0c105816d050a4ce20e0c1c1112e01cc40741c180ea01c440c40cf8256037406880290a560e1401385db017a0434067872f158d033e00385250a56291c06783f707e6155c1b681e1118a2a9c46540cf800e1494295855716a220ec40888c5019e00641f78ddd1bb60db463b410d8a5e039e1f88ad2819f183441d40bd804e03742ed8667023604ac29580d1070a00a40858a47002a02f40e980e70056033c2a88c88819f033c44b88a3101e22bc08688a706ea01cc7c3410d84120024003852f0c360fbc45293b10c5a18cc45a8a3b098e15c416a864d0fda1edc2c040cf87b614bc0b484d9019e24544b38959103e19fc240806f0a021aec35287670f1e0ca44ae83ef12b64ec4263862d12d5039e0e9801507b6001c16880e7021a033c48a8967006225641f984810a96) (ReplayFast.packedGroup 6 0x43e292852b0ab214c4249845b08ae041e2e18101814a07cc45f401b801250b400d406980d247ec360915a804f01a48fd401b8a560e14013827f064214ac298861b020e043c00d80c3035a0a2400481370bde28cca2385c908fa14940b5810110aa2164146849f1096068c145855910762c042a6826115aa08f41208c7f025e463a130cb971671068e4258007002a00bc12d807d0a8a21441ee82608203009c190852b0a62186c083810f0036030c0d68289001204dc2f78a33093e0c84295853101860a2400481370bde28cca2380c708fa1494080828b04b6068c1c9428b8a4a14ac0d381ab0452154a080c5c90a62001c292852b006615641458991118a04045808611016e21dc9b284a50d86491c16a428b846e14c4292828b003a2c0423c8101016e16fc25288888517235c46781010032204403e88cb06ea135422987830efe4de43e88aa51972219425288da82030a2c23c81010b3a1b643ed8a8e82d7009c13f83210a5614c430d8107021e006c06181ad0512002409b85ef14661724063847d07160e440b589511086250414982cd02021b643ed85fb0a8a153412d8a30859b005400e8019117e207411381a682d7006c08780c3004e0c8429585310c36041c0d68289001204dc2f78a330b92031c23e80070a4a508c1248c4104221cc413d82cd05da0bbc2ce812f072a00cc2ac831d19ea05ac17e8991120e235c4e589d30ae6161217ec16d151e0a4c3e987db0fba4e1436c810105fe2de43a9801d169a25bc17e874485ff19244ca89cf0b0a236a0b5c8591082212c41a883b10ae212417f816b07d20bf42f643958a4a14ac0d483938b1a154a1c8c37912910e2e013827f064214ac298861b020e043c00d80c3035a0a2400481370bde28cc20e849e86f70efc09c4137864212742ed813684ff186c0138107021e006c06181ad051214c400385250a5617cc9ac80e109321814300836f04b608440d581f31282252445f88431fe2276c5808cd5032a108c213927a83e706ac10880070a4a0dbc23c81f300d20dec4c4827f11990dee4ed8c230f7a0e4c46242898a620024292852b252245240788517093a0e6c24d810514520a245048559014a233446b88c1119e22fc46e8489060e363430941ad801250b41bd852f0a62009c501810f187618fc250852b02c20c642f986370036030c1c58391094a06b21c8c391228906b61008ad703590e468ee927121924a1415b8a1e835b14ac29885f30716001c2928289040206b424c836f040e3fdc80b86c71f790e2e90e908f240a27748d5437b804e043c289815e86f314c42928211049219442de4347906a20f4025880a8683168c2c1432f82de05b44054133840a04ca18ec01b060b1cc42c74301840e290442142d586da10f2144c5c9093a0b54100410f804e14bc2788aec820f043c19d83330036009c9f082890186041c0b0426f84de0ab63088811109e20ea13fc01d18fe32dc421426f8a4a14ac2ac847912a222fc4a0893f1672153415b8dec83e72c2456a88c483673fc44ba88f90366249a0b2c23d23310526292852b0ab2001c019883b117e23144fe8811003211d2087c10f06764d92087c33b0686079408d801b004e14c400385250a5605240b2829503e613c4137810f0cb2170c09780330ab209fc2c78063055a18441e180d118f50bfe42b883d0ae6217213fc07d275d09be01381f309e20ccc0b0826f0ce907ce0038165052a052419d811b0036009c29885250a5e4f8413f85bf0b860a24097803303e60a3e31683ac83e70d0c08d85250a5615642c7838705a207ca144c5310a5e139c279863e84ff009c19d93e102ca14c42978659021e280c13793b28277046c13f887f136e26d426585a10275081e5178a9910a5074e003806311c621bc45f894f12a620740258573059d059619d8333004e14c4297816509ce13cc9ed41658666009c004813682930ccc0138009052e03c40a481d309e205920e9c0270a5e2bb40138009052e0ccc09b41ad929624f412b8258834307642bd4149800e002414e829701e214ac298811b0bde063c19d834303ca006c0138063029213c40d080d1140608047718ecb1da63a7c748826304d5068608d83330a6214941cf83c30cea2ffc09785c282930ccc013852f075a12cc0b0410d800e00bc29583850292081c3088c7a8037043400d413d87e20ea2087c33b06660376298852f2609006e087801a813b0374428404998e60a3c8a981972319006e0d68027013a143c024811b03a6151430c852b0a62185c2f9831904e603841c280070a4a0fbc12d81ab05fe2b5c55d865106de02441808219027a021c14481a11482212c405883b0036339a180c0070a4a0dbc2a281ab072250ec252820705462c042a58a4110950bfe298852f0c6e18d455193e113f2021a172ce3f1dea023c7c341d3835a0ef40e942e386623faa0e9c1ad07de009c04e8049023614ac1c2850f0a62001c29281e703a60c7416485570062081c30b85f304e603843088e4e83a7009c2958385013a06b41f781d303ce04ac284808705c6012c151813f0662058a171c90f11fa240c47a88ed11be135c10b8a9f00e60f7a0e9c1e71dea0bec14f41ad813a012408d850f0a6214ac0e985f30c2e185417181e705ca03440d682fb9d8e0b9e0ec8f0a835b14ac29885f3121e23f447385d11e21)))) (q (q (ReplayFast.packedGroup 6 0x24744938841117a36bc109803f07ae4b22049c91d126a153445e4089892a149429581ab13ea154c19d87ae80cb01943da8525011214ac17982de81130194179808904420792044c089000e00c4024408980ca0bcc3da81e70086204499688d307da085c01488910c3622f403780930d761fcc37680890c5e18b446188d109a6047c9854089828e2372032c1e7000e04fc061806507ea4f449d54065827e030c014801b0a6214bc171806507de02143df80890c8a12ec31b4089941e022411081e1035101960f3813f05c600a400d800700ca0bc40f2822104320554322808882ab14c42978a370c6d053e1f783d90293116c061413f803614c429784e1162904767ea9017200e04747de413d8382229c413806f124504ee44f882100de2462083c1551b5d022629585250aae001c0188089057e31cc8c640898a5614942ab80831122204445e89fd19b100a629781070052001c00d84ed011204ec5e7809e82770224014801b09da001c09d80c307ee04f40358ae902c504f600d84ed01120b8c0b1413b8036125c24a850f011200a427685250a56058c1998335015e0e4c12d4107811200a400d84ed07e6030c9b1810188ba0f62075c98913662e8c4a489b50a8e04ea04fc0c3092e02b4055822700650226014852f00fa027c14780888137098c6518949045a25d2044c01b020e124c29884950a4a16f424b8089152e13b404f832114b600a403e852b0706084404d828b0ab2040204dc01b020e149424a852b092e022454b84930a6216f410880eb055206ac2a980290136083a044c1e70036041c2498531092a149410185bd013e00a403e852f0112084409c82f70c660eb2044c01b020e124c29884950a4a080c2de84ed013e0c8452d80070a1e004c24b847d01d6186c09f8089027a052441e88e7121623e4483886711c60a142d08ff104ca053a0a4c01b020e124c24a8203092e04fc0448148827b14c429285bd011204f2101c09f005201f4297828e827b068c101409f805201f4295801b020e0e0c27680070a4a143c0098497092a124c07584410a6217ac09e80330132027c2a9825b06760a7409f81a3206641048038ff71fd2408480b82650ced027e014813d013e041c107c50f0b19080e1448c6f11f104f6014807d0036041c27680070a4a143c009849501d61c5c084c5310a5617ac1c185250aa606ac16888c111ae27f446e85cd2529041e014807d003613b429780a3979e030a014c01b0052038c1a6801b092e001c01881088053028c01482ed26c9028e01484a50052006c27685310a4a14bc05181070b7e50ac1468636820f006c2498531000e14942978139285610fc31e8c6306d9028e003802f003614c4292852f0b8a4d94a15833d067618dc0d3860304dd00a6003802f01d6006c27685310a4a14ac014804300ca018c083820f043e1714051822507ea07949e780c3067612544fa85588147068c0518203044204f210fc01b0a621494297852b0926030c1e083f5172250f42df8409023618d44fa85d90aae185a107c107000e00a40318065008603ac00d84ed0f6a0bcc0f28203044204f42498170827b14ac2928557000e00bc0d18b011076230446988c51022292c14283e92849041e003802900c61cc417540898a6214942de8210805300a41088029000e00bc13f80eb0a4a14bc295808915ae09842ac8731279e04f42c74089803613b40148313000e00bc13f80eb0a62149429786370c7a0c8404486450b7a039c0f440898a4a14ac2ab82610bb23432014c02901120522051c007005e149429580a30aa603cc0d582a881471494295811b092a083a044c0a3020e001c01780eb0036149429584930112098408d820f8e2a1862044c01b09da124c06180a3020e001c01780eb0a621494297852b04c2046c2d781a70aae13fc2ec86370c6a2c3c04440a3803613b429780a30926039c06140a38346028c0144107800e00bc00d84ed0a621494295833502c2058c1078229043e021c1f88a610186124c24a8a5b0ab2041a107c33d27c2006c2768335005203ac298852f04c2191431b86590b5e05260d180a281e7001c01785250a560a2c2ac8b01029100a60f38029000e00bc07588e711da205443380f3091e083c13f88b9046e23b4292852b0422097c05c88f90b661564483854d19bd097e6dc8dbf1b763dbc6e4420f90ce09c44718dc91b7236446de8dbf1b762fec16c85630072097c11683250d2500a6075801b09da211414c884b10160fac41a8007005e0cbc025820f04fe20ec3088283005109fe14e8731034d083e40588350096083c0e8884b07d6001c017832f108609fc308883b059a069c199833b0236058c9f0885900da212433e80930d4a1dca166c33d04364f844ef429983ce20f2146c3210c8900a65fa802884ff09fc6ca823d1b210a2674081d71fb909fe6fb81d71b31025e1318265158500a616e820f0096025c6cb80291b310986003802f0a4a14ac2a981ab03ce0984462883b117220444fe88650032012c6cd426183ce14942958553000e00bc3088a93167231ec1a382bf1c2239340ed890711da240c47383e904ca1f8a0d6c1e71cea0bec5038ed08347081c180886e82d72c0405188b881d7006c0758279063209cc14c8007052a13b414b80330bba50a4004810f018605ac0b9847282d714ac09bc3cf0705) (ReplayFast.packedGroup 6 0x3440f280f301160c4410e40f383f6237c7ac80eb83b23e72068c06f015e00a400385250a56030c54a83f70062155c042804903f622f2028c52f01a214240f280510b1a0cd416040e787ea0222072c11b09fd03765ee81d703b239ca068cad3018501be00d852f00de022606e80c280df00a40f78089011601bc7ac80af00b6001c292852b0a122a541fa83f70aae00c402488b903ae05c473a408980de07bc014801b0882002429784e901860b4c0548f5902e6097425080d080df006c29780dd03ea022402d8029018647540ec889300de01d41f988f4815f006c29780af01bb138412e40af815e07bc014801b0882002429780c305a602a40b9825d094203747ac80d19f3a3e3c0688f4681bb00240b980a90036110404481f51b8a43c48ea80d1880e1dbc72b40af8056016c014801b001214bc057817304ba12cc06180d101ce24c2068c0c30a5e097446f800701a2248c60e83f3124220640338575009e3c2a068c57f0186225c003852f0a560f141d483f70706206409e847108e60abc06381ab002a00bc27e87e70d76245437684dc815f00a40fd821b013607e418881e50186028406b8084814f05a40b6883881230244515859f12a102462d28a2a80a304fc17481e48057014419d865900a20ccc00d802b0676516406e4051803600aca2c8051066a0cf4160802b00365164028833d0a6214bc3be405180a214bc298802b01220c3c3be406b84820592031c4df02ad014601580510036288c297833104e609d423680e508be119c061806305ea10ec0d1806b07520fcc1f880f280c700ac1988275003609cc236845f0186119c07280511446055421d81a300c601ae1fb83f501e5018e0158275003609cc236845f018603940288a230a5e0ea44c283f301e5014600d85310a5e4f6414a8c05035e092c2f282ef0c6d00ae02d80070a5e00ac031805100ce01ac1f980a70756006c2749365094a0cc460f8154814f006c01584e9000e016c031805100ce0fcc0618497092a01ac54b80a706620cec17682f5051605540878674814f001c02d80631a820142051c00901da226c49e894910860324651407f80fe07ea028c01b00b600ac031813900a238e4003852506da13a410880a326aa068c24b815c8147034474640518272006c015806309d2016c01480090146030c2498495092e03b410881a31d1a001c292836d202e029c34180af06b2014447640af842225144ad8341133d029e35b887681470fcc16980d10359026e10d8a87034d02260fa915280df224c037881480c7018c09c8063001200a400d802b09d20fbc061849701da125424980070a4a14ac02e802f01120de414582ad0ab2043c23c889b127a22fc42180c9166d0226014833306862ad40514063803600ac27483ef01860024014849701da0224003852518320f0c00d84e907de030c24a805b000e14942958063044e026c19980a301320782051c01b09d214c40a7839f0a15026e11385250a5606a499b85528113124c24b80070422068c24a84410a4a14ac0198559021e2c0446080a70b0500ae01485310a5e00ac10e83310cb233b2015c02900560224633813c811300a4045805b011202bc014808b00b6028a015c0af0052022c02d802b0136028e7a38f591f460adc11f8233100e23a448c92df036e4bb204dc0290116016c044cf4d0152237c0ec8f6a805702bc014801b0a4a14ac09e80a30056046c24a86030c320c8c2ab8227012100ae05186590052006c02d80af03ca04f40518147044e1494295855303520a740448009035600ac076833300be14c4297861b0c7a18dc56e8bcf000e1494061801303d211f422b9365036603ac103809b18dd051e292852b0aa6017c0e0814704220222051c52b003602bc0f28029027a022c29885250a5e0cc419e833b01460bbc31e86370c8a154c0d48a9507ee278424b93ae8147006c05781e5005204f402f805b0a5e022410184950145080e19d833d0a4a14ac2a981a90382051a0f2c01b0a6214bc27091c0828f07c448c8af5045a457a057c0290116006c29880090a5e14ac54a8173075a18cc05789e107ee04f47ce8f471eda3d6438e8fa2815f125424b85eb01da4bc2044c913128e01d444d406584ca099c83e405f913a257403a891480b70194111808900b6017c691825a814f183c80590031fba3ec43e78fec80bf079c032805f0112029c00d852f092e030c27483a880b7079c0328089014e017c292805b003614c4297852b015e154c24a80c309c213ac3b6863e815f079c0328089014e088c2c6408983ca079c03280af03ce019402d805f0052006c292852b05a6022c27480c30926125424b80890ab2051c58085b50345051e003852506da2194466883b118a232405c8359202d02be02d8223145a02ba032c029028e07bc041801b00ca001c24b802f0a4a143c24a852b011215641568203041e3b0c0e0420f83ea36ba101c01b00ca125c003802f01120ab429284950a56156470881c10036019429284950a56001c24b802f011215642878ec2828f006c0328007092e00bc28385250a1e004c24a849308fa079c02180290a56051c11081e1872606aa0a3c007005e0744292852b0ab20ab40f08e2f06a2051c0f2c2e30ec50786292852b0ab2024c10c858f03830afc4fe41478a4a14ac2ac82ad000e00bc6ff80831032)) (q (ReplayFast.packedGroup 6 0x1c9c3e493b91765086e023851f15e2309c8c34203808e1d5a0d7c355206d03f6020803b1d51011e07e8021008e47e207ec04701fa3a120c1c183035e2db42d28b7e835f168c2d08b6e83072d5c5aa859f16a503f60239007008e484c07e8563008e07649b886fb256634248d540fd808e005429c921a80df506c5fe9320808f01bc02380fd0e3a3f5207ec0fd01b206540378747008e2da437c92ab283e4ba40c183550d12070c5ca41838e3a297a07ec0d900de011c38e806f002a14dc010851f01fa44747e88afd03064ee49904183802a14dc7e8876b008d03f60378f19008d01be02380150a7214dc0379137002a14e429b87bd1edd01be06c80150a72450c023806f01fa060c00a85390042497405990ac8307005429c851f070a060c0d7826517bd06be94480b32199060e2318b43216d03f60238ae115721c1a037c3fd016a005429c802124de065481383fd002a14e4010851f000a01bc132826b2046080c23580d588ba030a037c0150a72008493780150a7211bc9514047808e005429c9298808f011c111821b01b208fc0ca80d504aa099403780fd030606bc11992e70e4e4aac0db941e835f0adc7e940fd832a035412a826500de3f4c37e92df165101be11f85230a3e10945b486ff0dfa4c343d1806f264216a40d7913e808f088c00a853701b2011c11f821f24ee02cc89990bd048600f407e421f843e011e00a85390a6e011c1124223802a14e429b804706aa03641118225a51e153c059903b0e06430a111c3550436087e3a381950e961c945b492eb0b4d086e00a853725190716a248382828b000407d87a481fb005429b802124c61eac7ca40fb838a06f44f240d99fee475411e8f6f21e1005602380fd016603ec06c8145002a086c38191b88437011c8b9420d84ca03520eec19503b90516023909c81fb011c91a814501fa00fc1aa80470d320d5462b851c83bb4b2c5b441cd8956507a0d7c441165505163d58144818b158c0624145808e008491440fd808e3dea07dc04723d503162128245008207649b881af0dfe1bec36592b3018a04640e640d9808e405a06ad2f31acd01be37e92df0dfe1b2c2128ca70189005610d8535008e008410f8225002a489c120922a802b086c10f82250a6a011c28f83850882118c00a806f01aa099c88b871d2491035610d821f044a011c29a851f070a1104231801500de08fc205841104220ff46b3872726a2088c5c38dc11f96321c64180d501b22f9464780fb01fa00740a2820d03ba2c945ce8b9b0ef212e421442239ace1c9c9a88535008e462c1118de880df38d4928901901f2099c11e87cc802b087c28f838508161044231821b044a14d410883fd018e011c13c806f046200540238021047e2e3c5c98b8d0452121c25c84290b8e0e62037c26300dd08a628f83850882359c114826a844b14d402380210a3e00148b591751fbe452c1318c9b0e4e4d4495583850882118c11280d522ee37e407b8be727bd089607c844108c645dc13386cf1935087e0238225043e098c8a54225843e098c02391b7043e098c10d8535008e08948dd42418e3a442a112c0470e3a43a210fc21b0a6a011c10f822524663bfc91b4225843e086c0238021044908c629a8047004248ac80c92a9047a09ac22082310453063c3938bb7275908961128b61244e40545b892a8844b0d542b181d917d644543a442239c6a1c74718421f8436011c8b680470a6a45d4010916b255211045f48fde8437011c91f421982961c9210bd1f70aa5084e2f387b11416005c52a420b9ef607d48dc415d8bfe05742f7831b0dc50816278819e840727cc1c1417f833605fa0fcc03b149105b60b68ac0830f02cc0c341e3850a09b20d9c1b303c5079626b8662833b01040ce41e18da21aaa0eac53f054901de1e980768367031c7dc4091883a024206fc56301bd06be2128c96835b13cc4f44165890a12b2031c30d00c505762c8869482ab0c645ec41478b362f6a09fc49914a5041e18793e881e7150481640e78bde13ac2f540d186aa100a067c005015f14fc1db4093800a022c04282db27d501be13391bc80cf17cc2f58c5f09da00c624a80c2805700fc01d8e668053077c95b401b8a4a14c400d802b0062124c24a85c304f600a202dc07f005d00a60158531003600c424a8525092616f432885c300b6125c01488df049224744208007053a442401988bd012600740444029805614c400d8031092a149424985bd0ca2170c014829d049100a6014801b0062125c053849508fa00ac2ce805b000e149429585590066019c22d845d0a1a09e4102806f19ea0704024889111ae20ec4608309052617f406487dd20ce07543a24089841637fa037c03100361254292852b0ab214c401584930b86143c1824067803600c424a85250a56156424b802b00b611f4287859d0b12070403388b9118a235c41d88d3040a0a4c1f480ce80cf00c4287850700361254292852b0ab2162400384970066004c168405180820adc41b92c0806314bc01883a900a2006c29780e680a3006c297808900621424068403180a201b403780af00b6006c00384e901860fcc1f883ef00ce00c40fd88bd11be248449888190aea013c167405180de02bc00d805109d2030c295852507e2155c00383f300620f340fd88bd126224742a5810680a301bc02d802900a2) (q (ReplayFast.packedGroup 6 0xd4c939926b1dea0bdc0ed89d9138e2434312822113010bde939926b0c8649ba17ac2f5074d0b961a981e70bae0b9440b42f580e230d4000840906d10bce179845507963122179c46108aa316417582f18a4e0e0a175cc4b051e0e92000c071000209b6111801105d6002a000c00106aa041c94382bd225500061aa818f0002146c178826d230d0bc677d8a1123090bb693e81db1df908861108a3e85d7149458942e384464bea038c07105be0b361a88355246a119484e426d8002146c136407186a20d5491a82df00e2149c76080c7020e0d449b1828d049e0b34450407185be118422a8ae50706118422a80c706fa01c2166c2cd222501c61a883ad0752087c65e81fb26c6082c492881b113201c47bd42df86a20d4c91442dd848a4cea16cc12d1119084e0a1821285a3004405742cf8a1e10ec16e417782ee27344c9854b11b105de0bb88c70a8e23520bbc54d0a92263a083c177020e159c167859b08c2118c25a8bff19ca4e1a167c17705b20b1416785671896052408382d1042e0d5494292830bee49e2162c56718962e9c1e98ec128ae01dc27094270a3e0b1495e80b0859f041c0bb856705b20b441aa8c4b05be030c276846b11663e3c16790b485bf05dc16c8567020e0b4400d8493092e117411b885b06aa42d4005902b001e03e4722414988d2052210bc53f0a6e085a168cc4b092a030c27484690c765142167c143225505de101859b02ee041c5ff84b50405090e168911a84070d4c1aa925a82ef041c1a8835506a6146c220865b09d6080c0bb925924460d1492e925f08e212548bc82430a6e495c2fb85d313261f2c3e3879925d20b3c1b583af077e15ac77842cf86a20d4c1aa922300223bc41af901a84870d4c1aa8351244645e4000931706d23bc41d781df20360d7c37f86b5258e446a11bc005002a0dba0bbc01b02e6001400a840b06de05dc31c4213825a218a08fc11f022a23ac9fa88688407178400d8fc9002a0d541a9817324b5041e083801502e6084a083c567020e13ac2c9801b06aa0d4c29985e104860b6458982031de208dc238420385b22c4c2b3810709d6312c10180c28487006c2b385930a66041c25a8c37058e05de25a85e10ace196c1a883530882051c05983ad06fa442c91691e3212e0adc0bb41078b26006c1a883530426090c2b384b502e618d431f80150166102c1d684a50c7209741be8495092e06bc807922d23c6425c2e18267020e211c4b080b910e5090e12182ce85bb4edc1c142d18272079c0968868859f084c1a782130ace12d461b8f82848714e4589421386a60d54109925a846f0d441a98355244614e492c851b092a124c1b485bd187e0ebc3208237174a45e2109c2cf06a20d5410193f12469080e00d835106aa080c1be87092469080e2b382d108ba125c24984950a0e143c2c9859d048614e495e85bd06d2324c80f8203016332f405893eb066a30e2101c1ab06aa07ec58582031f1e0d441aa8dc50f5a21b449b821312520a4c21642438a1e0f0ca2b8242859f0b3c23584e108d20d542208567174e4a147c790b5225606348e542dba4ee3e3477c8e4303e21a120c6c26903190b661a8835524690b5662c923485a3006c29f9306859f159c1a883550186312c91a42cd82863dea027c04f00960134479404f90f6013c434424386a20d54220845508ba116c12142c587a6303c1dd80d507010b0668a87e884f7334c63e827b033646d2157c35526550aa69988b95036a2e22152c44106aa2dda14cd1c9240644a434b9280851f12bc061428d9ade0a2e15e82b921f1090e84c8f75247244348d9937504850a2601f94ae850700fc58c427b832631f20e5c27b039509fe11e8ace831b050c0fa818c84f73bac0ef917284e3158c136c1d90d2509ae0ca8a0c84c3108c745425f8aca099415c82c48487050c6174241888e1d520ccc35117a100d607b803481a7034c12f80150a4a06643ea8240833315f45b0835104862b3a098c1d71665034e1368e6904d64144098826116c2147c0698eab0a75034e5b0835117ee409c71681990882034a137c423248109ae13087510eb62d84290826a84db09843a8875b16c2148428f8ec120a209ae1c7835c84c32d841a8946f1c59097e72c85351c99090e59e823d0261090678685351e0908c600883c106d508a624b89e0844b125410fc3f713c1080e1fb80aa822300fc0fa873681a300ec34d4021840645cc00a8b130222437c0108015000a0dbc20e917f043e111c763803901a10446088916284470054589421b87aa030a088c2030222452c8a78527002a086c98b83bf081a0eaa10dc0210222453486f918d01660d4c00a80050a7a455c7ed905d1d72099c3c8872b19360dbc2199154822300848bf9187040645cc10f821b21be0054002836f000a1b94059827904ca14a42938433081a10bc10883ad02222ffc1e282b7049e2f346578b8a843f466c10dc53d2319080e86f918d0a7a466c8b183510d2e454a0d7c431019f115c2094021804201ae8c98b8322e5011e0a590d48043033c8c64015843e005410d8047230e02cc83540158042088c02380150a72466486f806b040610940d74223808e3fa210dc21b043f011c8b140d3828600f407c80d280430084023917e8437011c010917f008e086c8cd8267008e005429b918d0a72466428f8fe91936) (ReplayFast.packedGroup 6 0xea2000c001003a0d441a992290416013ea2b83d305e10006083800106a638fc1aa835324b605dc00e804f06d20dac29c8011224204e432982f71dea0b64810404f86a645fc1aa925b02ee1074219902102fe004477a835324de091493582f7009d05fe1a9835524b610cc937801d22fe4084122841d06da0bdc29b85ab24ca1f14380817e82ef00741a74107800200741aa8353001e041c92d939324de4c241b6917f083a0054810941b048a1bf43d185ab02e60bda083c01d142600041a99265238606548bf404f96620d7a000c213000200741aa810703c100060c182130442071400e8001009e1cec3cb85390a3205da027c2130002060c110835504da49f48e58e45230e3bf40ef8197009d08861aa9278842700740f4c1e9085e08dc6bd836883d307a4625837105d507a61798527070907160c181c505e607a4a24837e83d3149c6258588820f041ca2b41c5830600740f494570a4e07120f4c35503c337147c74183803a14dc1b4863b255213a40008aeb07e20b2a038c529187e009e0c185bc803b0074038802706a20d4c1c0922880f701ec9f9419b885e0a3a013c01d00e20e040134119974e041e29390a8804f00740388221077e04e408382b5004e066c127865303ce04620c3c187056e0af48ff4187a1f60ae4892411986a6240443488eb121a04643109124804f08841dd828f085e08dc013418385de195a013c071003a088415a83bb051e10bc1df8139020e4b543298027049e0d4c0f3821111d607841289024804f0d4c24e81e70422060c01388e4820f0d4c1df85d680e3061c1df8071073e0074083813906aa0d4c92d8ef5204244840cd942d025a194c17b888c820f061c1df810707aa13c4038835506a6496c77a90211f0e02cc09c9121042642aa0cdc4330b2a104a083c107030f01c416f410780e200741cf8c59020e080a047c07d005d01c61cf801d07a2023c038810718b101c600e807125520d4491f407180e20f4c1a8820a80e3007404783a1073e061c1e983d10a8a512460d8cd7070a09e42948413093207ec038408f87a20d541a882d506aa0d4491a83d307de00741df92a9011e066c11b849b0f2e43445dc408f86aa49e40d580ab011d066e0078c08811f0d5472291cb1dfa3e3c04781971025053633a813586620c540a64107885e08dc20a407186a2247c4968937122e24cc2a385cf248500761aa8351026a01c400e8107059a493c91a846108c611540b8924d1dd61e1c8f54135803a0b7a08fc2e1097a04641d884cf026901c61aa8351003a066c0ec916d00e200741a8819b03b6118408f419b86a20074922411f88aa05c47754071803a0d441a9922703b245aa00ec3bb077e007424980c309da13ac0f48107023e01c4101811f803a0d8c1b2811f0926030c27683af00020d546248149142e16240cd8797054e0b920cdc5890926312460c819b0156024c005419b86aa000450c82db03ce0bb445d88ef0a96241208fc01d06c60d9460c863b077e007424980c309d607a4083835506a6047c93092591de2076c0f3890112221874312890d11d60ba432b411f89da13ac0838071986e194c1a981e70bae240444a890d1222047c30e9124809f079c45d401d80e20ebc0008107077e066c179823105ea0a3c114849504860dbc09c8539009e0072121c19b00e20bd41478495046e13846068229081e0efc11882f3075e00040838367027200745c08e99009d00761a985d706a623dc45d88fb11de242441f886907ba0a442a6801d01721bd2118c2f3046e08c4147825d0a5a1062118d2af0a6e00040838495092e2a842ad852918ce163419e83430cae16f412982c6833701c40cd863b04430d4c1aa917924b20efc77881df0486406a0cdc3bf00e200041a8835506a6088462c89e1099a079c1188d4d1a9245e492b85d711ee22ec48088fb11de066c25c83dd090e4e2c1cb423185e20972110c49500020d542c482e480e300041aa835309d201c462c8495044245e41be8217038a05dc8c1422189d2316424a8221077e0ebc000835504620b741be81c505cb05dc93c42dd86aa0d4c28d8ef124ae077c0bb857f1d8615ec477854d121108c624a800106aa0d4c550837d24b50886000835506a649641be8217038a05dc93b407189d2030c22a8497092a08dc1d78001020e0d4c1df839f186e07fc20c8aa10a46004c0078211009e175c45d88ef107e239400e8478809f0d4c28d81d11d8605dc9349263203a499c8bd864305b90006083807100020bcc11084e904620b2c02783bf073e316461b8495092e08dc32984190a46004c0078211065a0b1e1a981e70bae060c4778817107e0064720404f844213a411882cb00e208c411084e900020bcc0838353046e0dac1b49309181a004429c8537065a514409c865303ce175c48688fb102e24242cf804f1ded08c6110807100020bcc1e683f307de0b1c118930905c90b1e038822107de0fc41f983cd00020bcc08383530866102416386530a422c4c1b681e70bae003c48688f3102e24142b88ef31c7a023c7c24221820e01c400082210a72194c290942705e60d4c14dc1e70bae0bdc4864221800201c4110850f0a0e124c22c82f306de0a6c007832d01620b9217ac237083214b41d64221800201c417a83bb13c230dc000807105ea316427583bb13c20efc17981070ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc153801b09c212dc2048061073e027c045808707ee087c114845902c20cc41998cc50492068204fc0a9009d0186153801b09c212dc027809f0186116422a852f075207bc67780610b1a0cd41158ebc80c30a9c00d84e1096e1024004804f013e084c8f2852f0752030c22a8cef08b209e4298839b00c207bc12785250a56154c09f807d064648340e081ab198e096c09c829d0343068c803413f8a4a14ac2a98007005e06ac0e082ad1c41027e297809e80c3138429784950186018404fcc3d015101860f7839f044a021c054404f854e006c127852f00c2027c270813f0752013c24a81710359013e030801b049e0a9c04f852f027e0ea44b784e112fa013c4f0817107ea283c0f3897b11d2151c0d0915e809f0004153809f0036138425b824f00c22464027845708b22cfc13c898312ae17348838565265504fe00d824f00c20a9c04f84e1096e10244ba80090a4a001c1b7844112320f141cf8ee101ae25c44c1896f0186084c1ac8455092a46848f191ef0aba25f204fc01b049e018448c82a70a62002404f813f09c6035c25b839d018506b60f388e903424d4c8b041a183b2075c76e413f80c2006c12789730a5e0ea44bb82a7013e145c0278531001225bc1ba90fb0aca073c38f874f261a04fc20b82af23e504fe1d7841d093251741b091f323c60eec147411383ce23a204fc01b049e018448c82a7013e1394640409f8036093c030897712320a9c29880090a5617a4092809f09c6035c25b80c3082e066c1cd945b23de25bc02d87c323f9027e4bb852b070e25cc8fe837512dd0186153804f0a6214bc2958061013e06841d482dd09ce077c08985e914ae09e410081ac822714bc1d482dd0a12013c00d811b022608c42c486530cae29bc2ff833104ea04fa118c52b070e006c12782530036061c118861f05222702118c9c306ea265a089c2a70a5e0ea416e84e7095e14242958387009e006c29881fb043a02141988317198a4cb42f9813f0e1e044c30f89d10ae6243a089c00901ea27044b5888b116a096412b8113220d04fe08d82a7009e002456b813f1802068c12841df8002006c0308231009e24ec0ef86230c3e24e45c08ad711be244c0bc93312355068604f8061054e013c00d85310012138c25b8417034224ec30f893903be16bc32941df813e24ac030804f0a6214ac2f48239035b0af488341a1809e006c153839f0a4a001c27180090a6212dc20b836d051614ac1c2818701ae030c1cd84990862016c108820305360e344a0409f80c20a9c027801b0a62002400385250882138425b840906de0a2c04f83c5073e0b7c06b80c304260e6c22a8459092a061c13c805b05364ef41c682bf132e25644c8833f0b9a46ba02dc0070a4a14ac2ac805b0135027e027801b00c208c404f893b0c3e24e45c082cd11bd027e00d852b054e14bc1d48383030e0ebc02784e1096e1494003840906de0a2c2208c5d054e1384118804f003612dc292800708120dbc145852f0752027c06184950a560ebc14d85530ab215fc0c7870f0ac2068204fc01b0a560e0c0c3852f0752143c1de83f507ee0b6c36f81e70e1e0e341c781df120620540fd806d0b81018611882a7009e006c00480070a4a14bc29584e5096e0b64204836f05160b841d48383030e018459f821308ae176416d8a0f071a0a6a030c04f054e006c27284b70a4a001c16c840906de0a2c29582e10a5e0ea41c18187123a0e3c0d6808b124e0af41588f3f027a0fdc04f822500ba08a449a886b00c22102170c01b09ca12dc204839f1dc20b7e490892706b2247216cc001054e006c27284b7009e14c400480070a4a14bc2958385030e0b741d48ee105b20db448e828b071a159415e90ff21ce0b7c1cd80c307e22b143ce42df925600240fe80ef20950b7600d852b054e12dc1c2818704620e7c16e817105b61c3c36f81e703be2a7a16ec01b0a5600242988417070a061c21882110406438a16dc01b02e21c3c36f81e71e2d0a9e00d824f05b625e4118852f075a013c16a88ff1702271430f82a713910b6e163804f2206129c90242d9864250da153c27709de0a9a16ac01b059b076438742a7854e0b1c29783ad003614c400385250a5619b4a1b8df106620ccc18d83210932180424e824b06de080c05142a78a5e4ec4027801b049e002400382d5059a04840a482a685ab000429783ad08820f14027856525710b36163804f0036093c87d818723e60b2e2538978858f14c4004852f17e6106a153d1e5015207ec49d892f0c4a246214dc04f057a43fa148c01b049e25fc4ca8375030d094e4b989af0c3e26b2121c0070a4a0dba101c231009e0af410182508463006c193410384220024003893f147625dc3b280cb0205080e1229104838b084400d824f030e01a449f41978a6200241cd845902ef067c077404f8036487a00ec69b000305dc101801d009e07ec000817703ce0712000c00103f6200c1718196820f0f2c08342218a4a0054005421b9c1e390c0ca8dfc838b00041aa82ed11c1065e1aa8351246a05de00e8177069e07a41a8828d003a0d3c0bb804f0002093c0fd891a82ef05dc00e81c505be065c329835306d6004414d42138b32294460641c5838a0b7c0bb84330ca60d4c12782f7130107160bb8353030d065e29c843306d1060e15d823282ff0f3410d410785e2) (ReplayFast.packedGroup 6 0x14942958c110bde046c302860106de096c10881f30145027e554810b10a9024604480130012032c00984e901220f2c06a40918112004c0038091006611041e285250a56027c1f983f100e60ab42ab846701ca07047088e3b041e140c59a409f98a6004a048c01309d20224004810101da058c19a8333066207ec04f80c7009a006c1278531000e149429581a7035200bc2a283f3142a030c12493650086065c24984950b86068c25b85530caa25343d781ed02ce134451580910d9a047c43f41018026110404483c5000e040428783f307e20f2c039802f08ce040c14b81a7066a4542081c007005e0954292852b0aae0ab49fb81c11c2238ec1078b348203004c27481010185035e19b818a8197081407740bb92ee032c51d40b7816e02a2044c0d7002613c49f98089017643c400d824f03ea023c48c40d783f600040448013009a006c2988009000e149429580bb007e035c05482b9016e225c081839b00960b1c061839f07e20f2c1b6891d030e0a341c69139158a1a32081c001009a0acc00d8327015201cc03a82d5125e237c2698b8112720ec43c486a10ebe054a06bc01b049e24640fa90f0817702247a340b7857207d47a440a9809a006c76440898152013415b80130036093c2988009000e149405b83fd07360b1c061839f01ae0db44b8896f1232082c1ac8975081225dc2408089009a0adc00d824f002602a42988009016e0e6c061896f058e0e7c4b88525000e0db406b891904160d644ba840912ee12041f8897b07e620841e580410a5628ec09d84d91eb202ec08185450aae063c138940f076a16ea081cf59009a006c1278a431f2e24fc1c6823d1e3d02ee4b7897b0a4a14ac4be85530a8e3e5a05bc0a9002614ac03980c3092e0e141ec40898152013415b801b049e511c0af81551306031c04440a9809a0adc009801b049e14bc28384e909c613c4025897712f20f9c43a83ab03f624640f083ff12ea0dec21c407589c602aa039c01b0a5e142425b93b0809714c4004942e8027023c009801b049e14bc4b983a9075a07ec48c80a9009602ac1de80730225012e00d824f002625cc29783a9075a07ec48c80a912ee14ac1c384a1009a002400384af09ca139c4c18a3b00ea3e1c0258f8f018e111c5e440ab803614c400484b70736030a039c1d10a560e1c29783a9077a0fdc039812a815308a41de83f703ce2084474807380e6037204fc01b0012511c0778bed01d9023e026801b056e0ae48a3408983ca255a02fc04d056e013400d82b920b501760fe892a804f27bc3994013803614bc00993c700120eb425b84e701de14ac1c384e50a1212841d4804d0a62001c0138089005e089c05683bf00ba07ec025809d013e17cc02f808f0501027e004801b096e139c07785070a6214ac13c829704b609cc0ae8331086e092c0d1811c813b013400d91df21e2470c8e5907d0572302a047caa904c6042c5314089804e006c2978013278e00241d684b709ce03bc29583870a1212840268c0723ce04f4025c01b1f0e3e9c7c78f371ec60ae450f4027803614bc00993c700120eb425b84e701de13942838509075214c400385250a5600cc01380ab14e24ebc1df8557068627bc2f986170211009e15680070066006c2978013075a12dc29783ad09ce07ec09e8db0802714bc1d684a10752006c12780070a4a14ac2578013018631640b883f507ee0e0c0178139004e10240258557055a023c103809d168a0224146827b118502260268bf901123dbc71e409d8036093c4b782db15f5022600d838d17f2395466f80890339023e5808dc71b8631546e0404b800e00bc292852b0356301c2a9811b034e0cd43988a4f034604f479340278272001c06183f7005e079c295838307ea14c40048417033e027467582a301de009c08d85af0b66012c0d38c0713de04f45548f368097001c017813903ce1494295855703a602dc0b5402783ce0fdc29583830256001c01783f5141e06ac08682ad0382012c14f8e3a8027006c29880090a4a004c2188417092a009c2e140138a560e0c00d852f075a12bc0cb8061030e143c02685310012001c1088013082e438c24c822d011e09e44f785e9063609cc14b8033275e0ab423c408f94b22572009c2110a5e0eb4257819702be143c1d4801b000e14942048457092a004c13c808f034604e49b2805d06620cf401786710b1a0422047c00104f2084400d804d0c1e227449e81eb1afe1dc2030c52b070614bc1d6804d0036093c004800712de1d944b980610422071449f837512ee102422b897504f202ec307895680c3143c026801b049e14c400485250862105c1098975092a09e42de8957094a183c027c0b910e9013602780a9009e07bc153801b0a62002462884b7013e05fc1cd8061054e006c02781ef18a212dc04f817f001214c420b843104220e7c12780070206023c03e844d027201344b8896f0eca208449f8ae310e9013603082a70036013c0f78c51096e027c0bf839f000e113409c80090a62105c218821104061b7c4a2886f009a2072081c061054e006c02781ef18a212dc04f817f001214c420b8431042212642958df10cda093c0778279020608041018a392125027e03080090a620a9c00d804f03de314425b8417000e14bc090824f0752021c16e83f712de25cc4bb80c306ea10c40e24061809e)) (q (ReplayFast.packedGroup 6 0x12c18c805101c21d94027807b198207dc41088c3005a016a027c01b049e004c00b80191306009c4bb897309aa01b448c830b267a1fec3b4832912dd006600d86731902338200bc0270026006c29880090a56005c00c8df10be63b84277943706420e1416980c3093a126420b80a28033004c1ea801b049e009c4bb801712ae01744c185d1009e0064009817f0036093c4ab8049004e01342988009093a126407884170366433c85c84b705950176277866c809f006c17c8307286e260a00cc01b049e005c4be80191092009c4bb89570b9e0a1c2418013009a002402780f5010201f448c882102de466c104805d02fe24fc24d8a2880bb19f411f823b224d013e00d824f004e25dc00b89570b9e012486440198036093c013897712ae173c024800901ee03c486440178092006c127802712ee004c0268009000e013c040807d0632014448c8821286e038410489830eca19e4185801904ea454408d8295118600b44be8125127e005c2ef823b1c09006600d824f004e25dc0038009009e01440708765090a004c0408919063250dc4c1830b09ae01f4410820909e2012403685c912de0fac00c80950d7605b43f9877f0cbe11441fe84a3096e25e2027c01b004e004c29880090a56013c02e8df1023609cc077849d02fd01760048d3104f1013e00d824f004e25dc004800714761364024801300da14c4292852b05f20ccc18d831702ae0b4c04186f30ffa017413c80ef00ea0b5c20d88c3009e126c24e8105070a156451480a480bb260c4bb84d90b924cf2028c2790a6214ac50183190bd2046c139404b80ba022a024c01b049e0134024826312ae004c297804b00a20eb425b84e718a2017618b821c80a3031c00d824f009a0124131895704f2009c00985310a5605fc6f8811b093a09cc18c80ba8097031c00d824f009a0124131895704f2009c0098531001214ac20b804b02fe12646f8404b801214c420d84af002614bc02e4049818e006c127802712ee004c29880090a5e0124025841b00a201761d48cbd07ee030c055806080a3009c0048531018e012c20b801b049e25dc00980070a5605fc1cd84990eca37c4066827912ad012e00980270036093c4bb8049000e002429781210a6214942958259096e01cc1d680c31be21264300897506de3fc2024c007001214bc09085310a560f541d684af09ce13946288259043a0c5c2f94027804e1384283852f04b9009e00d824f004e246400985250a56012c061805107f2028404d88c30aae0122028c01b049e01440138919002601b40048007197a021441081590592038c0fb803311861d9402dc97b002e17042a2804880a3012c027c17f0025012e00d824f004e24646408983009a0024003847d092e12543b2897d12de0a4c0278957060e012c028807f042a016c410802f14764ef400c81ab0192070404b8dd480a3006c12780070012125c3b28027123232044c1804f12ae0c1c0258531092a14ac2f5806125e1013e00d824f004e246418b8c1700ba0872013c01300da006c1278009000e14bc0f7802717da305c4c1808b010628ec02884e908fa125c24984950eca25d44be829300ba0cc402f8279018e116403184b70de20eac36b8cc5009e03fa02fc027002607bc60b808b00a2017419983310036093c0038009092e1d9424a897d0526124c4ba8a3b02d213a45f68983061619e4041852f08ae12dc1d58979198a2bfc25c887511d2092408a80b9150204ca02ec495092e001c02e827904e60a5414b8033021d017624a8493092e004c00d824f000e14942958a6108be116413a9151052a00cc46185590149009e0f780130036093c0138849092e0144276805d0185014604582d309d2030a013c01b049e255c18181ef0026002407b802701da2eb40ac91191306012c02880c28097031c026801b049e11f422e845f08b2124c24a84b7048625f44b789790b9a012c033805f222e4954253923880cf448c93a84a724bd017e142838f071a025a025c1e3237a0e3c8e240278036093c4ab804d0012001c01380c904c6099c51d84ed00960174061845723b901760f7801300a314bc61e83cd07ee021a025ca03002614c400480070a5604840338476804f000400d90cb25864152009c01b049e002400380890122012c9b180510eca28ec0098957019207ec48c8f3703ea4732009c0510036093c0488027123209e4009804b12de13a400385250a5e053c1d5836d12e212dc204820b06b225d2028c04b0882024400983c5009a006c02f82b7016e02a41318b35030e0f2c0a481fb15b1012e04880890026014427881fb0096017402f404b802601440fd83d1009613c404880890036093c05d89191e6e07d404e405181220224009804d0036093c00480070a4a067c053851701960ff416384a1073e0db404f876512ee28ec4b880bb12de121426c83e301ca428c82690731e6232ac2b281f500a2467c06a40e58002022400d824f000e00243b28091009a0394795905b209200fc2b2871881cb000400d80e51e6642c458d907481cb000402083e300360e3c34c92d90e561b7409384c901ca4bbc28e85652105039626c848508a22c7c3c1832b26f2059206ac4c9163d027e0048089033e024402f809f004e017602e80b7809a006c15b80b68177002400380bb0ec9032e009851700e60f62051c531000e) (q (ReplayFast.packedGroup 6 0x10849299216829348548cf929e805b010497c871f0a7a00b40fa80df233e484a075c53d0192010497c85670f421c7c3858186805b3c44016929a806705340a481750066159c02080eb1d822c8c0a780591c6649140ec810a80b30f4c02c945681d705540208149006605840b58db101d6042a0b5cc7102050586018826d0296082c0b08041039a3dda0b0c103032a48fa0aac14d029200cc29f8ec102ba05541058f7b00824be438f80df2489055602092f90152159c05087a102d90166283814b0016016465e845d0701053e1e98507029d05260b0814d02923b04020803302aa00cc0a681491d82010497c81610ace02840b58fa301563db20b5c16b01563b7c07b8e2482c305340a4816100f605be007822082c300cc0a681491d82010497c870b02de0584105941f247d0586019814d02923b0402092f90e3e1c2c05487752302062c7d181f5283e3c240eb8160831705340a48ec10066159c2c9807f030e059c0ca8f96830f07d406f941f01a505be019814d02923b0402092f90e3e02a43ba816f0416072c922416f8ace0284760918102db3e8c0b5c5670142151438f81f501be034c06492a3233e486a0b4c04125f21bfc6388d131e0d05961e982c50701055697c86ff02aa06543a681031ce9055663881031f2d05260a680330ace05241e98ba709420a941c04149829a1504019816502923db47d281551ce9059e02092f90dfe037606e817c82cb010429f8f9725f21c7c29f816383ea05840eb8f0682c3071c15b920c82bf08fc15b8be082bb00441df87ea829b0104935812b8ac60072089c563022500ce095803302ba0532063c1d7018d05762b3815d1ef2057ca2b815682bf06541d78efd0072344c0eb86ff0d6a4b1c815415d8a3e2c4c6f2923482b349e40abcefd00263e3a0aac74d25d64e7a0a9c0c324f9053e0a89492829b00cc92d4149832a040a019c12b00660d3c2948541026604fc25a8567075a4ec41be801b0825050e13d8608827f12d42b38175162e141c0a641338a5212d40998567075a4ec41b8413388aa2c72019c173016600cc8fc902121561c0c93240338ace12d40198c3707560ebc9d883ad0a5204ec12e817f082648a47c3841d026504ee294851f0862182c2de8c3f0ca209241a1829d144104ce01e8f5a80d3159c7c1834e806712d429485670266050c0b98b170756001405983ad077e01a4277813b0a8600cc09f4143896a159c0a0c173069e4ec409e801b046d04fe2f08412827b12d42b38f9a80670ebc20e8c1b09362ac40c78195032600cc71d413ba44a478c9158747212d04ce25a85290ace14f458b83ad09de0532098c041003904ae095813124b63b047c7813301924a148cf9204826714dc91a813324f904e62b181d9018d04ce2b181d90f4d04ae09581331d8204c47c781f5283e1c1c95980df24f904ce92d8131819600540b9412ba4ca3b0493c8f97096a502406590bf002a409c0a1856908824a540f88c2e82533f2c3818b98824f2e645a59116824b01cc38f40bd845a330c65f80bc82473ac4090c0311bdd01262ca804881132994044411f83b2025434f8ca8823b01cc313405b982a016a08dc5ff0b221a1c2378df0822b01cc3854113811e4ba45b3400180020aa2088c00104fd043e00093fc81a30004068410d800209aa085c001166504260008298820b00040ee410380020442003c0070e110406000870481ff000456f40f7800204c207ac0011e7503c600081f881df000495640ed800e048a073c0011ad90396000869681c700040dd40e1800e0e2206ac0010ebd033600086c48197001c31c40c9800e3f22063c0010b61030e0008dea8177000458d40b980024a4a03cc00100f102de0008ace8157000459640a9800251ba053c00128f502960038b3a814700049f340a1800e4c1a04fc0010d19027600086888137000496c409780024c6a04ac0010f49024600092ec811f00045ca408b80021472044c0010f39000e0008002810f001c351408380022e7a040c0070ef5002e003800a80ff001c299407d831e3dca03dc00f070a0d241c1407580020932039c0010d3101b600092e680cf064c0274063888e0b02030c0011f11017e000868e80bb08fc981405b800e14f42c885ff0ef6313c5508333052e0a7407385eb088a16b4339405180021bdc014404f80022d1a024c007009101360008510809700046bf40498a6a2c12018c0070fa900b60fa8a68804f126c017401b8b360f0c219842f0ace09dc5ff40199cfa3a247408e7f0e8e3a3a00bca1b005d004e0eb8712801313840184007811e004c00d824f0012009c4bb8049002e0064003866d130600b4025895701ea1744864402d8036093c00c80070cda260c0138977005a04942e8811b2522255a016c0010282006400d804d228a4a9c8cd80410aca2dec28e92e7249a1b849518af90252129c94240078032005c024801b049e009c4bb8013009a14c4004802d12ae013c4c185d1000e139c0ad841b12f206cc86784a72171001e000801b049e009c4bb8017005a255c0098019009e260c2e8897300920134004800701ea28ec0d98bc90082465c956404f803613cc337831f0115006600b8027002614c42958019005a17cc279866b043a022a016c0130096056c02840198b92006c1278017004e004c03685310012001c29580190be6) (ReplayFast.packedGroup 6 0x9b405580e5246e020491c402f80aa009405580e5005d0156018815101690036009803300aa0032013c099004d034e283850f0a7a04ec33a8b1680ab05cc111802d23d500360098023003200cc006805504da02369188041032a01cc37f871b02f90156006856701520152006c00d010f09b491a4085871e3e849d38376801b159c0068025804a0f141d483af295100961c7804106ed003601290b51c8a159c0068ba118660f1456d80e1031e4a14134844f01ad009602b81511c8a0e3c80080250082027202bc56702fe0ea41d684b302e100be72380811c91008e0118019002600cc0178085069e0efc0b980b300ae00b47bb8f310e063c72042c02f05060214039871f0206395c0ca9276810b3c840828f8c805f159c0ae802f02e600540708057005a315c10587291efd015e2b3859b096a0eb41b993b107b213bc31f82ab007a361401a871f18ae4ca2017c567050601cc0178057029e038202bc0e5250900be084808102a9008e0178019002600cc2b380570046021425a834f01660eb41df8f65210a0f1403c4085804600cc0098019005e0a0c02b80730dfe1a042b38c691b562fbc0ca8b23010e506c63c40238032004c0b98283006600bc02b8567004601cc37f80851e423dd47c68b23010e0654a0d8f90810b0a0c039870b0ace01e40fa83c5283e509c9184023802605cc0198019005e015c2b380851e6a008c7ba4085850607d439e81030062086a011c011077e509c4f980230696113202bc02d0ace0a0c55780559cba49e2029ce43144e3972017c013003200cc017815d23d500be902802d808200d2011c03101663d9c7c081f50e3e037c90140198066004c00c856704da008c15b804101524be43958233047a405c72e903280470adc02085450ace02ac07282c325f2158c39580d30466038411e90408033004c136900723d602a42b3826e8027004c01780230082014c00c802d1db2041477c40199d0e12d40b98c37003239e2029c0410ace14dc0708073005a1cac76c939f1e0100be017804100264be437f8f07032a0b9c0be402f8026008c01985670a6e038405482411e21004e0118053002604e4016c1730053005401640138026008c02985670a6e038401681d7007201cc04d86ff0e3e1acc017802901ca395c94040538072008c009803325f2026c37f86b303ae1d340298055258e0ebc69384a1241a0adc27c40558066014c01c92f90dfe1d34819405380724be438f81d70ace2abc120809b0d661bfc29b80e1005e014c3578057032605ec11e921c80a7014c805402f801e284c95780ed075e015404692ff004e00bc0d2817f01b60212011c0231dd6008c0788033008200d477e40f180463bac05482c30ace158c13092408143108c0c040238066008c05040c1871e4adc3ac86fe814300e403986ff0e3e1cac06081d723d6028468940c1807201cc395871f0dfe00d40eb8d13240a028615b8148806b159c25a859b069e02841d64023807200cc97c86ff006a008c060827b1a2503062b38039155e090497c871f03ae042c70d80ab00ad008e01a856700722abc12092f90e3e1bfc01187a100ae1d340b440578a8a397c04080e11c4e395c069403580724be437f803501e2159c01c8aaf04824be438f86ff00ae1514357924d010203848f68e5716c1015e7fe8053815604f201ac0390ace2abc12092f90e3e1bfc3d080350e9a015c72b8111206100d601c80970d92026c35992f90dfe075c689818f027a04b421180530182023401a413da07e02048204139807201cc37f874d24f1008e04f86ad03260e3c08580231f4103c63a6923e8053480c0148e1e805b12d42cd834f02b24e82009c041005a004c0788e711cda041473340f1808201cc09e4013805a010409c81f50026075c07380f10e3e158c0e382b7241504f637f874d1f2d04e608181951e0d03de0ca8a6c81d73454929402d8ace00b407b81390a6e038407541399eca03940558f7f01023df207bc0410066058409c80f70ace14dc07081f50e7a04f40b18a1302b24aba09ecf01233e3b6207bc04101ee075c0fa80e701e2026c38f85630d66071c15b813d1426389209ec3af258e401209cc56702c214dc0708041027a04e20b1cd99233e367a09cc163233e04e4787416382563b7209ec03303ea01040b081d701ce03c438f8563038e0adc2b3853701c204f490b4161808200b42b381611dae467c77780811dda1c74785416183ea075c07380f10e3e158c0e382b723d105661dd84b5003504f655785670481015e76d90030846015c90540a1875e0f14034cf5b27ba2d22016c357005a01a409e815880d300b402080330ace01a42cb853d0102038425f80a102aa01cc0a741559ece02ac7c8414f8e3e1c2c0fa818701be02ac9014069805a01040198069021212d42b38aaf0eb6028405983ad078a3e944a180e51e5d0286a1681470882107405041099ece03947c94069821212d41ab8068821300b40fa804100e61c7c06f810881432d247ad83c5075e333a016c04125f21bfc38f872b005a02840a7819502cd053e7b48e71056e344c0eb8149846a06140e340a1805a010497c871f0e161a9c0ca8162805b159c0168041029202845bd85631ed602ac7cf41498a7a03ae7d280e51ed900b60198041155e159c01680a101d62abc3ba92f90e3e07d406f81490156)))) (q (q (ReplayFast.packedGroup 6 0xec0eb804e8113159490f4085847a3eea03ed1db0846149c5c290a880f70f4c03b826d010901de0b7807b257a0164293807680cb0074020803b1d41012689e80948027004c59090de805b112c0244017801e10d400b83f70135006e016846500360f4c1c0405d808201ca016cc290059013e5a7809480930254991826927be01f4044402d8092440c020802d004a487a024c04920fa4324132804b005a432a024c04923ba098c025802d254d0126032805f005a012c8ef402d80360f4c15a401b803600b417981e9015630a404e83bf04f2026404981ab04fa194c7b18f5900924e4402e8f3880934ffc0279405168215b47ce402d803600b402480ab20d6003486f919d012e458a024c02d003602ac61480930092487402f90c880930274179827d0092423c13280a5001a432a024c049013e440a04ec2f300b2003c1c0902706de0f4415040498092025c638820d228501260068049228d00b6016801b05e607a41df8099015643c48ef91ab013a41f2055c2f300b202cca04852914f6066c20b4099805250b2012c5650039006e0128f6d004a006c055908f000a0262055c025003630a4002921d02e6487c8d58269014b159408040258036001401280a501323cda052c01b1852009400281731f4a099c0258fa68133502429480a503fd009600d8c29000a00940b98099015614a40ff80ad014a097c86440a5895e001405240ada54e467c8a340ab800a05cc61494092192097c86540998036001401280990a5207fc83e84af014b11940bb839b051e0f2c1c04099804a502483e402581aa0094016cc2923b90096016801b000a05cc8ef401b803600947b6921f2356440c02081f50aca026204fc03d00e61c2c134818d25fa1104954920c804b006c0128f59233a454c614825f2335027601e82bb01e9009600d800b013a02cc04f80bb1fee0094878409fa3be451c02490ca812f00f415d80cc809300f404f92ab012e4b7c5708b75252e4a94024855f0171028e11e818281434b7c048409d9ef62e0c7ce402d857200fc07a4025847a00f415d811c803700942b384b502e600541d6946d069e032c016801b0361026e0568343044e4f243cb4099857a03ba049c2f3255101767b88fa91b6a01747ae408d8d620272038c51f00e1021600a8092808f011c5e540838a7e046a03cc3bb06d101a610c911080b30eec08340578a3e332200fc0f9003d015602082b7047a0472021c195000206f40e19326806b06540874023804600ce0c98001038606f49bd402f83320512011c0230039009e092864e8047042c0db873c80430454601401988824aa2006c567001a006425a802f004a05cc1d583bf004200d40194021803200bc0b9800d002a032c01085450ace12d41d583bf01660014012859b00ae150c22b81af08262c5c013849b1406178c0d580430046050c8304043a2b6418c7f0916b045e37ea01ac019096a159c01783ab077e05cc0068035004645ca01ac019005e05cc25a8567075a0f140598025001a3d4403c90628067435c01190d4805f159c00c84b5028100b6274837d07b1008e2cd85670ade008a00cc00d006600b486c400d80aa00bc00680330ace010c25a859b02e60d3c1d693b1174e00541ea80cb003200d403483c5002a00140708c1b17763a9c885803b024d00d600c802f0ace010c25a8ba7001a05cc05980552242017c01a803b1d2900660178567008612d45d3800d02e602cc00a80cb075a0f141a783af00aa00cc02b83bf00322bbc02c93fb226901a62a180590542033c62c40598252443a021c00d006644aa017c00d1e8e00cc0178043004a01540b9800d096a0d3c1df8567075a0f141d780b30b3607d401f805901c62e6202cc06901c6413a012c173002a032c2cd8025026604fa02ac00d2205010e019800d1e8600fc0fa809b2566037c894403380aa00cc136802d006601640219112810308f40ca80988087010c2b380810326030404281bd000102060a5812280b300b488980330102015c016856700b24482040c02d01020a247a0807303ea1c7c06f9110810300b401980810ace052c0418031278a368c3ac81930182021438581b50311020e0a58567007e02140904081a206444c7a38567007e07d4051809f00e61e84955871f1762037c0c3913f004a447a019c03300ab00b486f40538ac60252019c053006600b4040800f18661a4402a8e7b1d4a3abc11e85630105015601d8055016e164c095879a810302040468e7b1d4a364c756823d0326026608280fb01fd02360eb803b013a4ba43a690ff1fa237b411e835a8103159c29b80e1010239ec7528d9316063ad2040c5670a6e038401d8aaf02561d54223913e80ab159c01d8aaf013a1dd497480eb0e9a4514052913480a700bc0198165005a03f4095911e806700bc016856700663a9c0298ea91cf6159c21180a11d6a0154756838d032a397419c9323155e06d4a0f40558ace02047858a011d65014e1e987d71cf500ce0168fd50222440a017c02d1d6200b47a3803b00e61c7c38581d70c3607d40818d77038e064405e80b6805b0034020812b232500962a080c88047008425f40138ac6464a006c013001a05cc0198223005a315c09840198ace12d42cd850f0276034c09a8b16801b0034009802300ae00640198567005e09b40468055004a0104029402f805e) (ReplayFast.packedGroup 6 0x6e0338065264606640df871080330004021401784ca011a001c00301d9005600180308017017c0154009801a007a002c00b00070014015800500be000a002c005013e001e06c805b00ba439a002c6810007001c0028003001202cc00a910d043243f47e790d9001a311c8984015800e00140018009016600546d58bc3178e003411e809124750056003800300f200543cf80270e95005603c8007005a01e4003800500060024059805922f2003401480ba800f002405980031782001400d90ed00aa453a002c00901660014001914f001202cc0018005239243b48d28cd117810016002802d002a001c00480b30006027200ac007000600240598152800f002405980050006025a002c009000602cc11180050156010a001c003000e46aa002c0b3000a059403d4007800e000c8a94007800600140038025015e005400c806d002e3a8c0888fc6802f057c0288041056e00fc11e807d002e2c0200cc2230049000e0018007001202cc0028025001a01ec0388019044602bc03f806725d21cb401a803701463c8c79280f71ccd00de0388f1501023d1201ac007004a003402d806700060024059800500f601c411180af014e039c75680811cf5000e003800901660014012800d00f6088c057807f00ce4ba401a8037000500d60388f691cda03dc7b5402580d2052c8a580090166006c0a58fef00aa43a2003c04d004a024c00390e700c243ba003c04d004a052c00382232371001e049804d004a052c8dc802500da001c8d488851fe9001e012806d002a00140618fed1d9a031401f804f05560af48d880070b26018c01c91af075e00d402b4025808a01a4015806f1f8a00347ec802505723f440278e7b1756008c6dc406f802600ac04c913a80d300ac0a580451f96435404c8068809b053404390eb1f9a003486b911f188e4492023c23d00990026004809f01690026004907100c241ea004d06b005602d4023800d07fa0024033869f0e5a02145de8725165e416a023c047008a4132023c045008e416c0069048808f0114023814b0af2304c11e8048805301bc051401ba34a052c8d040098a7210cc1b4801b0c3600241d18c3680370224014801b238e02f48ec90f71daa076c03a91b0805310cc0a380bd0051022600685950a7210cc00493a107460da2043c02b234500fe02290f2805b00b401f404f805a013a000c02d0001018e016806280ff00b4626407d805a1a4a03ac02d13e10136016804c80e700b40e4406d83b21d8200ec02d00da023c00e92e903724dc2037c02d0141019e016809480cb00b45bd405b805a022a02cc02d164100ae016802a804f00b40ec8027007d01460169300808b0104021c01d005b158c66d800d23a9006600c835719b6410c136802d00ee034a016d19d003e03fc039401f832a064c72a40198032305429b853f0036007c7258e5b16ca02dc0168de2803f006400f919d160602248ce801f00322c0c033826916ca425200cc01900b6467460a853725423994589805900a23c4a00fcc151ba2467481e80c900a20b447494019982a467400c8dd100862d0c7e1900d0ee24c0a00cc019182a398200cc04316864a948ce8193003e0064037401f803630548ce902f2516392c85d8245032603e403a941b0df21bfc35686cb003e3d8405f841d008a4d340088f02808714dc29f807f03aa085c2c6834315cd0096021802480c3030c04c8fc6806b159c33284b30c7d00ae0328073007e00d404d80610056021c0a580311b6100ae00e803b008639c4015853f185500d60328073007e00d404d814b006201f46e58193022640e204dc03f00e6006c6f24035807e0194039809b00fa0f4c31d8e8d006a40ca04dc03f00ca006c1e9863b013600d493c409b818200fa043c193175101ce039809b04da021a04dc03f00ca01cc136801d0082010c74e910e810f01847bd4073807e019403980d1010e3bac0688077182a0254380809b032a043406e409b80c239c2043c0870136064c04a80010fe9026e068809b00c2363a04dce9d1b35021e021801c80e700fc032801b0136021c00d92350036305403b815700e6031c7c6409b807e006c91a803f00ca09b400d80cb0326043c77e407380363b9c60a8ef880cb00fc056806500e201f47f4406580ca09b48b9403fa3f201cc04d803f16f5026e03980130136008c04a8b7b015200040c78adb1bcd026e04d8072807f00fc0208f3e8137045c5bd4073812603548fc809b00e6045c02190ff00462eac6f3408d99d2029400e40598ac24a9a00bc0590e764af403b80cf002d00e601c808d262503568f48563012a02a487c40d3803a00fc5d740cf981e04ba03dc00b00f6056c07484b702310336020803b1d4d032e00d8e448183006c77e40ab8156030203fc01b059d01e600d915880e33d648a9800d019500262ca8539086630dc03f807900e2002413e40cb9c46018201ec23d033100de01e80368193158482140b98aca02e204dc09b242500de01b8ea481833d0c01c8e6e817b14e421993168093159402440bba4c2052c91740b98572047a048c091030502de2b08e6080e701cc674808a815b006c8c340ab806e091a052c0412205021615b8e57010a08ca048d2df0aca024204fc01b012502767ea809924f9026e020812a813330b402940278082009a04bc01322f1024e009917e809f)) (q (ReplayFast.packedGroup 3 0x3672005c007000a01140058193022600348a0400b801a37ca004c009009a0234002800700ce010c00080230d3e002c15c8049001e012a005c00d011a00141368dd1007a38da004c007011a00140068043002600040048193003a3742004c005000e0034000800b032600246f180831cc5004e0468005000e010c008c2b900ce0004024804b0d3e003e0bc801e801b0034003c007000b024c0358005001e004403880130a8203cc09b83d3004d004e009804d00e23a74009804d00e201ac13691531d8e466c8c6803b004201dc7004021804200aa013c687016100960ec802b057202e4025805300021a7c00fc18500e5) (q (ReplayFast.packedGroup 2 0x4400280070012000400a800280130014003800d001200cc6e84009811a0014006800901324a840468005002e001a004c009002a003a004c0090015003e00280070032000e0468005000e019c34f872d0086000c00d802f001e08d2001c0030199002e0468007000a002c15c8025009e010c00380050066) (ReplayFast.packedGroup 0 0x10c0468005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35925 : (runProg 6 (evenMask 217) (s35925,get4 s35925 0) p35925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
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
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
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
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h69 h74 h77 h82 h83 h85 h89 h100 h101 h110 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s35925 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3911,(R (R Z7241 u74 74) u89 89),(R u1 Z14 1)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4779,(R Z7712 u89 89),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R Z2105 u9 9),(R Z5970 u77 77),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3081,(R (R (R Z6802 u55 55) u82 82) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z346,Z4166,(R Z7330 u83 83),Z346⟩,⟨(R u32 Z1414 32),Z5064,(R Z7825 u118 118),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6906 u74 74) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z590,Z4351,(R (R (R Z7439 u77 77) u89 89) u118 118),Z590⟩,⟨(R u32 Z1576 32),Z5224,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2467 48),(R Z6398 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3496,Z7020,Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4547,(R Z7536 u82 82),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z5508,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨(R Z2864 u55 55),(R (R Z6696 u55 55) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3719,Z7136,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4006,(R (R (R Z7261 u55 55) u74 74) u119 119),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),(R Z4866 u100 100),(R Z7730 u89 89),(R u96 Z1238 96)⟩,⟨Z2144,Z6030,Z2144,Z2144⟩,⟨Z3115,(R Z6833 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z386,Z4211,Z7360,Z386⟩,⟨(R u96 Z1452 96),Z5097,(R Z7848 u118 118),(R u96 Z1452 96)⟩,⟨Z2295,(R Z6234 u77 77),Z2295,Z2295⟩,⟨Z3331,(R (R Z6932 u77 77) u82 82),Z3331,Z3331⟩⟩,⟨⟨Z638,Z4386,(R (R (R Z7457 u55 55) u77 77) u119 119),Z638⟩,⟨(R u96 Z1608 96),Z5266,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2507 113),(R (R Z6514 u89 89) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3525,(R Z7046 u74 74),Z3525,Z3525⟩⟩,⟨⟨Z1015,Z4614,(R (R Z7578 u83 83) u89 89),Z1015⟩,⟨(R u101 Z1900 101),Z5633,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2959,Z6732,Z2959,Z2959⟩,⟨Z3771,(R Z7166 u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4066,(R (R (R Z7288 u55 55) u74 74) u119 119),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1317,Z4931,Z7756,Z1317⟩,⟨Z2189,(R Z6084 u118 118),Z2189,Z2189⟩,⟨Z3158,Z6853,Z3158,Z3158⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4266,(R (R (R Z7388 u55 55) u118 118) u119 119),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5144,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2359 48),(R (R Z6306 u77 77) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3395,(R Z6952 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z724,(R Z4430 u100 100),(R (R Z7482 u77 77) u118 118),Z724⟩,⟨(R u96 Z1651 96),Z5361,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2615 113),(R (R Z6556 u55 55) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3618,(R Z7072 u77 77),Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1057 21),Z4686,(R (R Z7600 u83 83) u118 118),(R u21 Z1057 21)⟩,⟨Z1963,Z5733,Z1963,Z1963⟩,⟨Z2995,(R Z6754 u74 74),Z2995,Z2995⟩,⟨Z3847,(R Z7186 u74 74),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z293,Z4122,(R Z7310 u82 82),Z293⟩,⟨Z1372,(R Z4992 u100 100),Z7781,Z1372⟩,⟨Z2226,(R (R Z6153 u55 55) u119 119),Z2226,Z2226⟩,⟨(R Z3235 u55 55),(R (R Z6880 u55 55) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z544,Z4315,(R (R Z7408 u77 77) u82 82),Z544⟩,⟨(R u32 Z1535 32),Z5192,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2428 112),(R Z6346 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3447,(R Z6989 u89 89),Z3447,Z3447⟩⟩,⟨⟨(R Z773 u77 77),Z4487,(R (R (R Z7517 u82 82) u89 89) u118 118),(R Z773 u77 77)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5462,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u49 Z2686 49),(R (R Z6640 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3658,(R (R Z7102 u83 83) u118 118),Z3658,Z3658⟩⟩,⟨⟨Z1121,Z4737,(R Z7630 u83 83),Z1121⟩,⟨(R u48 Z2039 48),Z5852,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3042,Z6777,Z3042,Z3042⟩,⟨Z3868,(R (R Z7206 u74 74) u82 82),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R (R Z7245 u74 74) u89 89),(R u65 Z31 65)⟩,⟨(R u32 Z1209 32),Z4814,(R Z7716 u89 89),(R u32 Z1209 32)⟩,⟨Z2110,(R Z5978 u83 83),Z2110,Z2110⟩,⟨Z3088,(R (R Z6807 u83 83) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R Z351 u67 67),Z4178,(R Z7346 u89 89),(R Z351 u67 67)⟩,⟨(R u32 Z1424 32),Z5068,Z7830,(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),(R Z6198 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3317,(R Z6911 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z613 u74 74),Z4359,(R (R Z7443 u77 77) u89 89),(R Z613 u74 74)⟩,⟨(R u32 Z1580 32),Z5240,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2474 112),(R Z6425 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3503,Z7024,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4562 u100 100),(R Z7549 u82 82),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z5583,Z1819,Z1819⟩,⟨(R (R Z2887 u118 118) u119 119),Z6706,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3741,Z7142,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z181,Z4022,(R (R Z7273 u74 74) u118 118),Z181⟩,⟨(R u96 Z1245 96),Z4906,(R (R Z7737 u55 55) u119 119),(R u96 Z1245 96)⟩,⟨Z2158,(R Z6045 u82 82),Z2158,Z2158⟩,⟨Z3132,(R Z6837 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z398,Z4226,(R Z7365 u118 118),Z398⟩,⟨Z1463,Z5116,Z1463,Z1463⟩,⟨(R Z2316 u37 37),Z6254,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3339,(R Z6937 u77 77),Z3339,Z3339⟩⟩,⟨⟨(R Z644 u9 9),Z4395,(R (R Z7469 u77 77) u118 118),(R Z644 u9 9)⟩,⟨(R u32 Z1637 32),(R Z5272 u100 100),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u113 Z2512 113),(R Z6525 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3559,(R Z7050 u74 74),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4634,(R (R (R Z7583 u83 83) u89 89) u118 118),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),Z5658,(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6737 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3799,Z7170,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z257,Z4078,(R (R Z7294 u77 77) u83 83),Z257⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z4942 u100 100),(R Z7761 u118 118),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2204,Z6094,Z2204,Z2204⟩,⟨Z3180,Z6867,Z3180,Z3180⟩⟩,⟨⟨Z518,Z4278,(R (R Z7393 u55 55) u119 119),Z518⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z5152 u100 100),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2363 48),(R Z6314 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3417,(R Z6956 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z738,Z4442,(R (R (R Z7490 u82 82) u83 83) u89 89),Z738⟩,⟨(R u96 Z1655 96),Z5414,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2646,Z6573,Z2646,Z2646⟩,⟨Z3633,(R Z7081 u77 77),Z3633,Z3633⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4706,(R (R Z7613 u83 83) u118 118),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R Z2002 u55 55),Z5745,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2999,(R (R Z6759 u74 74) u118 118),Z2999,Z2999⟩,⟨Z3852,(R (R (R Z7191 u74 74) u77 77) u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4131,(R (R Z7315 u82 82) u118 118),(R Z297 u69 69)⟩,⟨Z1380,Z5007,Z7786,Z1380⟩,⟨Z2232,Z6158,Z2232,Z2232⟩,⟨Z3253,(R Z6886 u77 77),Z3253,Z3253⟩⟩,⟨⟨Z551,Z4326,(R (R Z7413 u77 77) u83 83),Z551⟩,⟨(R u96 Z1549 96),Z5197,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),(R (R Z6352 u82 82) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,(R Z6996 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4502,(R (R Z7521 u82 82) u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1759 u97 97) u100 100),Z5478,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2736,(R Z6656 u118 118),Z2736,Z2736⟩,⟨Z3684,(R Z7122 u89 89),Z3684,Z3684⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4751,(R (R Z7692 u89 89) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2047 48),Z5870,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3046,(R Z6783 u77 77),Z3046,Z3046⟩,⟨Z3875,(R (R (R (R Z7211 u55 55) u74 74) u82 82) u119 119),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3986,(R Z7250 u74 74),(R u65 Z68 65)⟩,⟨(R u32 Z1216 32),(R Z4839 u100 100),(R Z7721 u89 89),(R u32 Z1216 32)⟩,⟨Z2122,Z6002,Z2122,Z2122⟩,⟨Z3098,(R Z6812 u83 83),Z3098,Z3098⟩⟩,⟨⟨Z357,Z4190,(R Z7350 u89 89),Z357⟩,⟨(R u32 Z1431 32),Z5072,(R Z7836 u118 118),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3321,(R Z6915 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z620,Z4367,(R (R Z7448 u77 77) u118 118),Z620⟩,⟨(R u96 Z1600 96),Z5253,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z6434 u55 55) u83 83) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3510,(R (R Z7032 u55 55) u119 119),Z3510,Z3510⟩⟩,⟨⟨Z990,(R Z4578 u100 100),(R Z7555 u82 82),Z990⟩,⟨Z1826,Z5592,Z1826,Z1826⟩,⟨(R u113 Z2921 113),(R Z6714 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3760,Z7155,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4042,(R (R Z7278 u74 74) u118 118),(R (R Z190 u67 67) u100 100)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4916,Z7748,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2165,(R Z6058 u89 89),Z2165,Z2165⟩,⟨Z3141,(R Z6843 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z405,Z4242,Z7369,Z405⟩,⟨(R u21 Z1475 21),Z5126,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2333,Z6285,Z2333,Z2333⟩,⟨Z3372,(R (R (R Z6942 u55 55) u77 77) u119 119),Z3372,Z3372⟩⟩,⟨⟨Z680,Z4406,(R Z7473 u77 77),Z680⟩,⟨(R u96 Z1643 96),Z5305,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2519 113),(R Z6532 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3572,Z7058,Z3572,Z3572⟩⟩,⟨⟨(R Z1041 u82 82),Z4650,(R (R Z7587 u83 83) u89 89),(R Z1041 u82 82)⟩,⟨Z1937,Z5679,Z1937,Z1937⟩,⟨Z2985,(R (R Z6744 u55 55) u119 119),Z2985,Z2985⟩,⟨Z3826,(R (R Z7177 u74 74) u89 89),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z267,Z4090,(R Z7301 u77 77),Z267⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4955,Z7766,(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2212,(R Z6110 u77 77),Z2212,Z2212⟩,⟨Z3191,Z6871,Z3191,Z3191⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4294,(R (R (R Z7398 u77 77) u82 82) u83 83),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5176,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2404 48),(R Z6328 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3427,(R (R (R Z6967 u55 55) u83 83) u119 119),Z3427,Z3427⟩⟩,⟨⟨Z746,Z4458,(R (R (R Z7496 u82 82) u83 83) u118 118),Z746⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2672,(R Z6582 u118 118),Z2672,Z2672⟩,⟨Z3641,(R Z7086 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z1095,Z4718,(R (R (R Z7619 u55 55) u83 83) u119 119),Z1095⟩,⟨(R u101 Z2014 101),(R Z5759 u100 100),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3018,(R Z6763 u74 74),Z3018,Z3018⟩,⟨Z3858,(R (R Z7196 u74 74) u77 77),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z309,Z4142,(R (R Z7321 u83 83) u89 89),Z309⟩,⟨Z1405,Z5056,(R (R Z7792 u55 55) u119 119),Z1405⟩,⟨Z2236,(R Z6170 u74 74),Z2236,Z2236⟩,⟨Z3260,Z6895,Z3260,Z3260⟩⟩,⟨⟨(R Z562 u67 67),Z4334,(R (R (R (R Z7419 u55 55) u77 77) u83 83) u119 119),(R Z562 u67 67)⟩,⟨(R u96 Z1559 96),Z5203,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2436 112),(R Z6374 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,Z7002,Z3463,Z3463⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4518,(R (R Z7526 u82 82) u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1763 u97 97),Z5495,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2748,Z6668,Z2748,Z2748⟩,⟨Z3703,(R Z7126 u89 89),Z3703,Z3703⟩⟩,⟨⟨(R u21 Z1149 21),(R Z4758 u100 100),(R Z7696 u89 89),(R u21 Z1149 21)⟩,⟨(R u112 Z2064 112),Z5951,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3050,(R Z6790 u77 77),Z3050,Z3050⟩,⟨Z3879,(R (R Z7220 u74 74) u83 83),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3994,(R Z7254 u74 74),Z159⟩,⟨(R u96 Z1229 96),(R Z4861 u100 100),(R (R Z7726 u89 89) u118 118),(R u96 Z1229 96)⟩,⟨(R Z2134 u97 97),(R (R Z6014 u55 55) u119 119),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3104,(R Z6817 u83 83),Z3104,Z3104⟩⟩,⟨⟨Z380,Z4199,Z7355,Z380⟩,⟨(R u96 Z1445 96),Z5089,(R (R (R Z7843 u55 55) u118 118) u119 119),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),(R Z6222 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3325,Z6922,Z3325,Z3325⟩⟩,⟨⟨Z628,Z4378,(R Z7452 u77 77),Z628⟩,⟨(R u96 Z1604 96),Z5262,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6494 u89 89),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3519,(R (R Z7040 u74 74) u83 83),Z3519,Z3519⟩⟩,⟨⟨Z1002,Z4594,(R (R (R Z7561 u55 55) u82 82) u119 119),Z1002⟩,⟨Z1842,Z5603,Z1842,Z1842⟩,⟨(R u113 Z2933 113),(R Z6720 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3764,Z7161,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4054,(R (R (R (R Z7283 u55 55) u74 74) u118 118) u119 119),(R u1 Z199 1)⟩,⟨Z1309,Z4924,Z7752,Z1309⟩,⟨(R (R Z2184 u74 74) u110 110),Z6076,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3154,Z6849,Z3154,Z3154⟩⟩,⟨⟨Z472,Z4254,Z7381,Z472⟩,⟨(R u21 Z1484 21),Z5137,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2349 48),(R (R Z6296 u77 77) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,(R (R Z6946 u82 82) u83 83),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z719 u74 74) u77 77) u110 110),Z4414,(R Z7478 u77 77),(R (R (R Z719 u74 74) u77 77) u110 110)⟩,⟨(R u96 Z1647 96),Z5332,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2556 113),(R Z6549 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,Z7066,Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1050 21),Z4670,(R (R (R Z7593 u55 55) u83 83) u119 119),(R u21 Z1050 21)⟩,⟨(R Z1948 u37 37),Z5705,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2991,(R (R Z6749 u74 74) u77 77),Z2991,Z2991⟩,⟨Z3830,(R Z7182 u74 74),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z286,Z4110,(R Z7305 u77 77),Z286⟩,⟨Z1368,Z4979,(R Z7777 u118 118),Z1368⟩,⟨Z2219,Z6132,Z2219,Z2219⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z6875 u118 118),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4303,(R (R Z7404 u77 77) u82 82),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5184,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2408 48),(R Z6338 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,(R Z6985 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z767,(R Z4474 u100 100),(R (R Z7512 u82 82) u89 89),Z767⟩,⟨Z1723,Z5453,Z1723,Z1723⟩,⟨(R Z2678 u100 100),Z6590,(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3649,(R (R (R Z7091 u55 55) u82 82) u119 119),Z3649,Z3649⟩⟩,⟨⟨(R u21 Z1102 21),Z4731,(R (R Z7626 u83 83) u118 118),(R u21 Z1102 21)⟩,⟨(R Z2028 u119 119),Z5813,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3031,Z6769,Z3031,Z3031⟩,⟨Z3862,(R (R Z7201 u74 74) u77 77),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4154,(R Z7326 u83 83),(R Z326 u3 3)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5060,(R (R Z7819 u55 55) u119 119),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2240,(R (R Z6180 u74 74) u82 82),Z2240,Z2240⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6901 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z567,Z4342,(R (R Z7434 u77 77) u89 89),Z567⟩,⟨Z1572,Z5213,Z1572,Z1572⟩,⟨(R u48 Z2460 48),(R (R Z6384 u82 82) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3489,Z7016,Z3489,Z3489⟩⟩,⟨⟨Z894,Z4534,(R Z7532 u82 82),Z894⟩,⟨(R (R Z1789 u3 3) u51 51),Z5502,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2756 u50 50),(R Z6682 u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3708,(R Z7132 u118 118),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4773,(R (R (R Z7701 u55 55) u89 89) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2076 112),(R Z5962 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3075,(R Z6796 u82 82),Z3075,Z3075⟩,⟨Z3883,(R (R Z7224 u74 74) u83 83),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3919,(R (R Z7242 u74 74) u89 89),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1201,Z4785,(R (R Z7713 u89 89) u118 118),Z1201⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5973 u82 82),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3082,(R Z6803 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4167,(R Z7331 u83 83),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1418 32),Z5065,(R (R Z7827 u55 55) u119 119),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),(R Z6193 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6907 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z591,Z4354,(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),Z591⟩,⟨(R u32 Z1577 32),(R Z5225 u100 100),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2469 48),(R Z6400 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3498,Z7021,Z3498,Z3498⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4550,(R Z7546 u82 82),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z5514,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨(R Z2865 u55 55),(R (R Z6698 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3724,Z7138,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z4010 u100 100),(R Z7262 u74 74),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z4900,Z7734,(R u96 Z1241 96)⟩,⟨Z2145,(R Z6034 u74 74),Z2145,Z2145⟩,⟨Z3120,(R (R Z6834 u89 89) u118 118),Z3120,Z3120⟩⟩,⟨⟨Z389,(R Z4214 u100 100),Z7361,Z389⟩,⟨(R u96 Z1456 96),Z5100,(R (R Z7849 u55 55) u119 119),(R u96 Z1456 96)⟩,⟨Z2301,(R Z6237 u82 82),Z2301,Z2301⟩,⟨Z3333,(R (R Z6933 u77 77) u83 83),Z3333,Z3333⟩⟩,⟨⟨(R Z639 u9 9),Z4390,(R Z7459 u77 77),(R Z639 u9 9)⟩,⟨Z1624,Z5267,Z1624,Z1624⟩,⟨(R u113 Z2508 113),(R (R Z6516 u89 89) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3528,(R Z7047 u74 74),Z3528,Z3528⟩⟩,⟨⟨Z1034,Z4618,(R (R Z7579 u83 83) u89 89),Z1034⟩,⟨(R u101 Z1905 101),Z5636,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2962,(R Z6733 u77 77),Z2962,Z2962⟩,⟨Z3773,(R (R Z7167 u55 55) u119 119),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z247,Z4070,(R (R (R Z7289 u55 55) u74 74) u119 119),Z247⟩,⟨Z1322,Z4932,Z7757,Z1322⟩,⟨Z2198,(R (R Z6086 u55 55) u119 119),Z2198,Z2198⟩,⟨Z3163,Z6863,Z3163,Z3163⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4270,(R Z7389 u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5145,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),(R (R Z6307 u77 77) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,(R Z6953 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z735,(R Z4431 u100 100),(R (R (R Z7483 u55 55) u77 77) u119 119),Z735⟩,⟨(R u96 Z1652 96),Z5368,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2626 u83 83) u119 119),Z6558,(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3619,(R Z7075 u77 77),Z3619,Z3619⟩⟩,⟨⟨(R u21 Z1058 21),Z4690,(R (R (R Z7601 u55 55) u83 83) u119 119),(R u21 Z1058 21)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5738,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2996,(R Z6755 u74 74),Z2996,Z2996⟩,⟨Z3848,(R Z7187 u74 74),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4123,(R Z7311 u82 82),(R Z294 u69 69)⟩,⟨Z1374,Z4996,(R Z7782 u118 118),Z1374⟩,⟨Z2229,(R (R Z6154 u55 55) u119 119),Z2229,Z2229⟩,⟨(R Z3236 u55 55),Z6882,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z545,Z4318,(R (R Z7409 u77 77) u82 82),Z545⟩,⟨(R u96 Z1546 96),Z5194,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2429 112),(R Z6348 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,(R Z6990 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R Z774 u77 77),Z4490,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),(R Z774 u77 77)⟩,⟨Z1755,(R Z5464 u100 100),Z1755,Z1755⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6642,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3660,(R (R (R Z7103 u55 55) u83 83) u119 119),Z3660,Z3660⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4740,(R Z7688 u89 89),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2041 48),Z5859,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3043,Z6778,Z3043,Z3043⟩,⟨Z3869,(R (R Z7208 u74 74) u82 82),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3974,(R (R Z7246 u74 74) u89 89),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u32 Z1210 32),(R Z4816 u100 100),(R (R Z7718 u89 89) u118 118),(R u32 Z1210 32)⟩,⟨Z2113,(R Z5986 u89 89),Z2113,Z2113⟩,⟨Z3092,(R Z6808 u83 83),Z3092,Z3092⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4182,(R Z7347 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1425 32),Z5069,Z7831,(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),(R Z6206 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3318,(R (R Z6912 u74 74) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z614 u74 74),Z4362,(R Z7444 u77 77),(R Z614 u74 74)⟩,⟨(R u32 Z1581 32),Z5241,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2475 112),(R Z6426 u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,(R (R (R Z7027 u55 55) u118 118) u119 119),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z4566 u100 100),(R (R Z7552 u82 82) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z5587,Z1820,Z1820⟩,⟨(R (R Z2888 u118 118) u119 119),Z6710,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3756,Z7143,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z184,Z4026,(R (R (R Z7274 u55 55) u74 74) u119 119),Z184⟩,⟨(R u96 Z1247 96),Z4908,Z7738,(R u96 Z1247 96)⟩,⟨Z2159,(R Z6046 u82 82),Z2159,Z2159⟩,⟨Z3133,(R Z6838 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z401,Z4230,(R (R Z7366 u55 55) u119 119),Z401⟩,⟨Z1466,(R Z5117 u100 100),Z1466,Z1466⟩,⟨(R Z2317 u37 37),Z6255,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3351,(R Z6939 u77 77),Z3351,Z3351⟩⟩,⟨⟨Z671,Z4398,(R (R (R Z7470 u55 55) u77 77) u119 119),Z671⟩,⟨(R u32 Z1638 32),Z5298,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2514 113),(R Z6526 u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3560,(R Z7053 u77 77),Z3560,Z3560⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4638,(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),Z5662,(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6738,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3810,(R (R Z7173 u74 74) u77 77),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z261,(R Z4082 u100 100),(R (R Z7296 u77 77) u89 89),Z261⟩,⟨(R (R Z1355 u82 82) u89 89),Z4945,(R (R Z7763 u55 55) u119 119),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2205,Z6098,Z2205,Z2205⟩,⟨Z3181,Z6868,Z3181,Z3181⟩⟩,⟨⟨Z519,Z4282,(R (R Z7394 u55 55) u119 119),Z519⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5158,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2364 48),(R Z6322 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3418,(R Z6957 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z739,Z4446,(R (R Z7491 u82 82) u83 83),Z739⟩,⟨(R u96 Z1656 96),Z5417,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,Z6574,Z2647,Z2647⟩,⟨Z3635,(R (R Z7082 u82 82) u83 83),Z3635,Z3635⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4710,(R (R (R Z7614 u55 55) u83 83) u119 119),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u101 Z2004 101),Z5746,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3005,(R (R (R Z6760 u55 55) u74 74) u119 119),Z3005,Z3005⟩,⟨Z3853,(R (R Z7192 u74 74) u77 77),Z3853,Z3853⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4134,(R (R (R Z7316 u55 55) u82 82) u119 119),(R Z298 u69 69)⟩,⟨Z1383,(R Z5016 u100 100),(R (R (R Z7787 u55 55) u118 118) u119 119),Z1383⟩,⟨Z2233,Z6162,Z2233,Z2233⟩,⟨Z3256,(R Z6887 u82 82),Z3256,Z3256⟩⟩,⟨⟨Z557,Z4327,(R (R Z7414 u77 77) u83 83),Z557⟩,⟨(R u96 Z1556 96),(R Z5198 u100 100),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),(R (R Z6360 u82 82) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R (R Z6997 u55 55) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4506,(R Z7522 u82 82),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1760 u97 97) u100 100),Z5480,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2742,(R (R Z6658 u55 55) u119 119),Z2742,Z2742⟩,⟨Z3697,(R (R Z7123 u89 89) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4753,(R (R (R Z7693 u55 55) u89 89) u119 119),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2048 48),Z5871,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3047,(R Z6784 u77 77),Z3047,Z3047⟩,⟨Z3876,(R (R Z7212 u74 74) u82 82),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3987,(R Z7251 u74 74),(R (R Z87 u74 74) u82 82)⟩,⟨(R u32 Z1218 32),Z4848,(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),(R u32 Z1218 32)⟩,⟨(R Z2130 u97 97),Z6005,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3099,(R (R (R Z6814 u55 55) u83 83) u119 119),Z3099,Z3099⟩⟩,⟨⟨Z377,Z4194,(R Z7351 u89 89),Z377⟩,⟨(R u32 Z1432 32),Z5075,(R (R Z7837 u55 55) u119 119),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3322,(R Z6916 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z621,Z4370,(R (R (R Z7449 u55 55) u77 77) u119 119),Z621⟩,⟨(R u96 Z1601 96),Z5257,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z6436 u55 55) u83 83) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3514,Z7036,Z3514,Z3514⟩⟩,⟨⟨Z992,(R Z4579 u100 100),(R (R (R (R Z7557 u55 55) u82 82) u118 118) u119 119),Z992⟩,⟨Z1828,Z5593,Z1828,Z1828⟩,⟨(R u113 Z2924 113),(R Z6716 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3761,Z7156,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z4046,(R (R (R Z7279 u55 55) u74 74) u119 119),(R (R Z191 u67 67) u100 100)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4921,(R Z7749 u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2170,Z6062,Z2170,Z2170⟩,⟨Z3147,(R (R Z6844 u55 55) u119 119),Z3147,Z3147⟩⟩,⟨⟨(R u65 Z447 65),Z4243,Z7377,(R u65 Z447 65)⟩,⟨(R u21 Z1477 21),Z5127,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u101 Z2335 101),Z6287,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3375,(R Z6943 u77 77),Z3375,Z3375⟩⟩,⟨⟨Z694,Z4407,(R (R Z7474 u77 77) u118 118),Z694⟩,⟨(R u96 Z1644 96),Z5306,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6534,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3579,Z7059,Z3579,Z3579⟩⟩,⟨⟨(R u21 Z1044 21),Z4658,(R Z7590 u83 83),(R u21 Z1044 21)⟩,⟨Z1941,Z5692,Z1941,Z1941⟩,⟨Z2988,Z6745,Z2988,Z2988⟩,⟨Z3827,(R Z7178 u74 74),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4094,(R (R Z7302 u77 77) u118 118),(R Z268 u2 2)⟩,⟨(R (R Z1359 u74 74) u82 82),Z4959,Z7767,(R (R Z1359 u74 74) u82 82)⟩,⟨Z2214,(R Z6112 u77 77),Z2214,Z2214⟩,⟨(R (R Z3205 u110 110) u118 118),Z6872,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4298,(R (R (R Z7400 u77 77) u82 82) u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5181,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),(R (R Z6330 u77 77) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3432,(R Z6969 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z747,Z4462,(R (R (R (R Z7497 u55 55) u82 82) u83 83) u119 119),Z747⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5436,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2675 u100 100),(R (R Z6585 u55 55) u119 119),(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3642,(R Z7088 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u21 Z1096 21),Z4722,(R Z7621 u83 83),(R u21 Z1096 21)⟩,⟨(R u101 Z2016 101),(R Z5785 u100 100),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6765 u82 82),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3859,(R (R (R Z7197 u74 74) u77 77) u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z310,Z4143,(R Z7322 u83 83),Z310⟩,⟨(R (R Z1407 u83 83) u89 89),Z5057,(R (R Z7793 u55 55) u119 119),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2237,(R (R Z6174 u74 74) u77 77),Z2237,Z2237⟩,⟨(R Z3261 u119 119),(R Z6896 u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z563 u67 67),Z4335,(R (R Z7420 u77 77) u83 83),(R Z563 u67 67)⟩,⟨(R u96 Z1560 96),Z5208,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2437 112),(R Z6378 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,(R Z7004 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4522,(R (R (R Z7527 u55 55) u82 82) u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨Z2749,Z6670,Z2749,Z2749⟩,⟨Z3704,Z7128,Z3704,Z3704⟩⟩,⟨⟨(R u21 Z1151 21),Z4763,(R Z7698 u89 89),(R u21 Z1151 21)⟩,⟨(R u112 Z2065 112),Z5954,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3051,(R Z6792 u77 77),Z3051,Z3051⟩,⟨Z3880,(R (R Z7221 u74 74) u83 83),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3995,(R Z7258 u74 74),Z160⟩,⟨(R u96 Z1232 96),(R Z4862 u100 100),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u96 Z1232 96)⟩,⟨(R Z2135 u97 97),Z6018,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3105,(R Z6829 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z382,Z4202,Z7356,Z382⟩,⟨(R u96 Z1446 96),Z5091,(R (R (R Z7844 u55 55) u118 118) u119 119),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R Z6224 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3326,(R Z6927 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z632,Z4379,(R Z7454 u77 77),Z632⟩,⟨(R u96 Z1605 96),Z5263,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2500 49),(R Z6498 u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3521,(R (R Z7042 u74 74) u89 89),Z3521,Z3521⟩⟩,⟨⟨Z1005,Z4598,(R (R (R Z7562 u55 55) u82 82) u119 119),Z1005⟩,⟨Z1843,(R Z5610 u100 100),Z1843,Z1843⟩,⟨(R u113 Z2936 113),Z6725,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3765,Z7162,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4058,(R (R Z7284 u74 74) u118 118),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1312,Z4926,Z7753,Z1312⟩,⟨(R (R Z2185 u74 74) u110 110),Z6080,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3155,Z6850,Z3155,Z3155⟩⟩,⟨⟨Z475,Z4255,Z7382,Z475⟩,⟨Z1485,Z5141,Z1485,Z1485⟩,⟨(R u48 Z2350 48),(R (R Z6298 u77 77) u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,(R (R Z6948 u82 82) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z720 u74 74) u77 77) u110 110),Z4418,(R (R (R (R Z7479 u55 55) u77 77) u118 118) u119 119),(R (R (R Z720 u74 74) u77 77) u110 110)⟩,⟨(R u96 Z1648 96),(R Z5342 u100 100),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z6550 u118 118),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3615,(R (R Z7068 u77 77) u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u21 Z1051 21),Z4674,(R Z7594 u83 83),(R u21 Z1051 21)⟩,⟨(R u101 Z1951 101),Z5706,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2992,(R (R Z6750 u74 74) u82 82),Z2992,Z2992⟩,⟨Z3831,(R (R Z7183 u74 74) u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z287,Z4111,(R Z7306 u77 77),Z287⟩,⟨Z1369,Z4980,(R (R Z7778 u55 55) u119 119),Z1369⟩,⟨Z2223,Z6134,Z2223,Z2223⟩,⟨Z3211,(R Z6877 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z539,Z4306,(R (R Z7405 u77 77) u82 82),Z539⟩,⟨(R u32 Z1532 32),Z5185,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2409 48),(R Z6340 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,(R Z6986 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z768,Z4478,(R (R Z7513 u82 82) u89 89),Z768⟩,⟨(R Z1733 u50 50),(R Z5454 u100 100),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R Z2679 u100 100),Z6594,(R Z2679 u100 100),(R Z2679 u100 100)⟩,⟨Z3651,(R Z7092 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u21 Z1105 21),Z4733,(R (R (R Z7627 u55 55) u83 83) u119 119),(R u21 Z1105 21)⟩,⟨Z2030,Z5816,Z2030,Z2030⟩,⟨Z3032,Z6770,Z3032,Z3032⟩,⟨Z3863,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z334,Z4155,(R (R Z7327 u83 83) u118 118),Z334⟩,⟨(R Z1411 u83 83),Z5061,Z7820,(R Z1411 u83 83)⟩,⟨Z2241,(R (R Z6182 u74 74) u83 83),Z2241,Z2241⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6902 u74 74) u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z573,Z4343,(R (R Z7435 u77 77) u89 89),Z573⟩,⟨(R u32 Z1573 32),Z5216,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z6388 u55 55) u82 82) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3491,(R Z7017 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4538,(R Z7533 u82 82),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5503,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z2757 u50 50),(R Z6686 u118 118),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3710,(R (R Z7133 u55 55) u119 119),Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z4774 u100 100),(R Z7702 u89 89),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R Z2079 u100 100),(R Z5963 u74 74),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3077,(R Z6797 u82 82),Z3077,Z3077⟩,⟨Z3884,(R (R Z7225 u74 74) u83 83),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R (R (R Z7243 u74 74) u89 89) u118 118),(R u65 Z21 65)⟩,⟨(R u32 Z1203 32),(R Z4789 u100 100),(R (R (R Z7714 u55 55) u89 89) u119 119),(R u32 Z1203 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z5974 u82 82),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3086,(R Z6804 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4171,(R Z7343 u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1419 32),Z5066,(R (R Z7828 u55 55) u119 119),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R Z6194 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6908 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z600,Z4355,(R (R Z7441 u77 77) u89 89),Z600⟩,⟨(R u32 Z1578 32),Z5235,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2471 48),(R Z6410 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3500,(R Z7022 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z941,(R Z4554 u100 100),(R (R Z7547 u82 82) u118 118),Z941⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z5537,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨Z2866,(R (R Z6699 u55 55) u119 119),Z2866,Z2866⟩,⟨Z3733,(R Z7140 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4014,(R Z7264 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z4903,Z7735,(R u96 Z1242 96)⟩,⟨Z2146,Z6038,Z2146,Z2146⟩,⟨Z3121,(R (R (R Z6835 u55 55) u89 89) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z391,Z4218,Z7363,Z391⟩,⟨(R u96 Z1457 96),Z5104,(R (R Z7850 u55 55) u119 119),(R u96 Z1457 96)⟩,⟨Z2308,(R Z6238 u82 82),Z2308,Z2308⟩,⟨Z3335,(R (R Z6935 u77 77) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R Z640 u9 9),Z4391,(R Z7460 u77 77),(R Z640 u9 9)⟩,⟨(R u32 Z1628 32),(R Z5269 u100 100),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2510 113),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3553,(R (R Z7048 u74 74) u118 118),Z3553,Z3553⟩⟩,⟨⟨Z1035,Z4622,(R (R Z7581 u83 83) u89 89),Z1035⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5649,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2965,(R Z6734 u82 82),Z2965,Z2965⟩,⟨Z3774,(R (R Z7168 u55 55) u119 119),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z249,Z4074,(R Z7291 u74 74),Z249⟩,⟨Z1327,Z4938,(R (R (R Z7759 u55 55) u118 118) u119 119),Z1327⟩,⟨Z2200,Z6090,Z2200,Z2200⟩,⟨Z3175,(R (R Z6865 u55 55) u119 119),Z3175,Z3175⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z4274 u100 100),(R Z7390 u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5146,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2361 48),(R (R Z6308 u77 77) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,(R (R Z6954 u82 82) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z736,Z4434,(R (R (R Z7484 u55 55) u77 77) u119 119),Z736⟩,⟨(R u96 Z1653 96),(R Z5375 u100 100),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2628,Z6562,Z2628,Z2628⟩,⟨Z3620,(R Z7076 u77 77),Z3620,Z3620⟩⟩,⟨⟨(R u21 Z1062 21),Z4702,(R Z7603 u83 83),(R u21 Z1062 21)⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,⟨Z2997,(R Z6757 u74 74),Z2997,Z2997⟩,⟨Z3849,(R (R (R Z7188 u74 74) u77 77) u82 82),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4126,(R Z7313 u82 82),(R Z295 u69 69)⟩,⟨Z1375,Z5001,(R (R Z7783 u55 55) u119 119),Z1375⟩,⟨Z2230,(R (R Z6155 u55 55) u119 119),Z2230,Z2230⟩,⟨Z3249,Z6883,Z3249,Z3249⟩⟩,⟨⟨Z548,Z4319,(R (R Z7410 u77 77) u82 82),Z548⟩,⟨(R u96 Z1547 96),Z5195,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2430 112),(R (R Z6349 u82 82) u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,(R Z6991 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z775,Z4494,(R (R Z7519 u82 82) u89 89),Z775⟩,⟨Z1756,(R Z5467 u100 100),Z1756,Z1756⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6646,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3677,(R Z7118 u89 89),Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z4741 u100 100),(R Z7690 u89 89),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2044 48),Z5862,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3044,(R (R Z6779 u77 77) u82 82),Z3044,Z3044⟩,⟨Z3873,(R (R Z7209 u74 74) u82 82),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3978,(R (R Z7247 u74 74) u89 89),(R u65 Z62 65)⟩,⟨(R u32 Z1212 32),Z4818,(R (R (R Z7719 u55 55) u89 89) u119 119),(R u32 Z1212 32)⟩,⟨Z2116,Z5990,Z2116,Z2116⟩,⟨Z3093,(R Z6809 u83 83),Z3093,Z3093⟩⟩,⟨⟨Z353,Z4183,(R (R Z7348 u89 89) u118 118),Z353⟩,⟨(R u32 Z1426 32),Z5070,(R (R (R Z7833 u55 55) u118 118) u119 119),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R Z6210 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3319,(R (R (R Z6913 u55 55) u74 74) u119 119),Z3319,Z3319⟩⟩,⟨⟨Z616,Z4363,(R Z7446 u77 77),Z616⟩,⟨(R u32 Z1582 32),Z5242,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2476 112),(R Z6428 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3506,(R Z7028 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z4574 u100 100),(R (R (R Z7553 u55 55) u82 82) u119 119),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1821,(R Z5588 u100 100),Z1821,Z1821⟩,⟨(R (R Z2890 u118 118) u119 119),Z6712,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3758,Z7152,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4034,(R Z7275 u74 74),(R Z188 u67 67)⟩,⟨Z1255,Z4910,Z7739,Z1255⟩,⟨Z2162,(R Z6048 u82 82),Z2162,Z2162⟩,⟨Z3134,Z6841,Z3134,Z3134⟩⟩,⟨⟨Z403,Z4234,Z7367,Z403⟩,⟨(R u21 Z1471 21),Z5120,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2319 u37 37),(R (R Z6278 u55 55) u119 119),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3352,(R Z6940 u77 77),Z3352,Z3352⟩⟩,⟨⟨Z676,Z4399,(R Z7471 u77 77),Z676⟩,⟨(R u32 Z1639 32),Z5303,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2515 113),(R Z6528 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3561,(R Z7054 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4642,(R (R Z7585 u83 83) u89 89),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),(R Z5666 u100 100),(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨Z2978,Z6739,Z2978,Z2978⟩,⟨Z3813,(R (R Z7174 u74 74) u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z262,(R Z4083 u100 100),(R Z7297 u77 77),Z262⟩,⟨(R (R Z1356 u74 74) u89 89),Z4946,(R (R Z7764 u55 55) u119 119),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2207,(R Z6102 u74 74),Z2207,Z2207⟩,⟨Z3182,(R Z6869 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z522,Z4286,Z7395,Z522⟩,⟨Z1519,Z5163,Z1519,Z1519⟩,⟨Z2401,(R Z6324 u77 77),Z2401,Z2401⟩,⟨Z3420,(R (R Z6960 u83 83) u89 89),Z3420,Z3420⟩⟩,⟨⟨Z740,Z4450,(R (R Z7492 u82 82) u83 83),Z740⟩,⟨(R u96 Z1657 96),(R Z5421 u100 100),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,Z6575,Z2648,Z2648⟩,⟨Z3637,(R (R Z7084 u82 82) u89 89),Z3637,Z3637⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4711,(R Z7615 u83 83),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u101 Z2007 101),Z5749,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3006,(R Z6761 u74 74),Z3006,Z3006⟩,⟨Z3854,(R (R Z7193 u74 74) u77 77),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z300,Z4135,(R Z7317 u82 82),Z300⟩,⟨Z1385,(R Z5019 u100 100),(R Z7788 u118 118),Z1385⟩,⟨Z2234,Z6164,Z2234,Z2234⟩,⟨(R Z3258 u119 119),(R Z6890 u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z559 u67 67),(R Z4330 u100 100),(R (R Z7416 u77 77) u83 83),(R Z559 u67 67)⟩,⟨(R u96 Z1557 96),Z5200,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),(R Z6362 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,Z6998,Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4510,(R Z7524 u82 82),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1761 u97 97) u100 100),Z5491,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨Z2743,(R (R Z6660 u55 55) u119 119),Z2743,Z2743⟩,⟨Z3699,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3699,Z3699⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4755,(R Z7694 u89 89),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u48 Z2050 48),Z5872,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3048,(R Z6787 u77 77),Z3048,Z3048⟩,⟨Z3877,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3990,(R (R Z7252 u74 74) u118 118),Z141⟩,⟨(R u32 Z1219 32),Z4854,(R (R Z7724 u89 89) u118 118),(R u32 Z1219 32)⟩,⟨(R Z2131 u97 97),Z6006,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3101,(R Z6815 u83 83),Z3101,Z3101⟩⟩,⟨⟨Z378,Z4195,(R Z7352 u89 89),Z378⟩,⟨(R u96 Z1440 96),(R Z5078 u100 100),(R (R Z7838 u55 55) u119 119),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3323,(R Z6917 u77 77),Z3323,Z3323⟩⟩,⟨⟨Z622,Z4374,(R Z7450 u77 77),Z622⟩,⟨(R u96 Z1602 96),(R Z5258 u100 100),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2484 112),(R Z6444 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3515,(R (R Z7038 u74 74) u77 77),Z3515,Z3515⟩⟩,⟨⟨Z993,(R Z4582 u100 100),(R (R Z7558 u82 82) u118 118),Z993⟩,⟨Z1834,Z5597,Z1834,Z1834⟩,⟨(R u113 Z2927 113),(R Z6717 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3762,(R Z7158 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4050,(R Z7280 u74 74),(R (R Z192 u67 67) u100 100)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4922,(R (R Z7750 u55 55) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2176,Z6066,Z2176,Z2176⟩,⟨Z3152,Z6845,Z3152,Z3152⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4246,(R (R Z7379 u55 55) u119 119),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u21 Z1480 21),(R Z5128 u100 100),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u101 Z2338 101),Z6288,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3378,(R Z6944 u77 77),Z3378,Z3378⟩⟩,⟨⟨Z695,Z4410,(R (R (R Z7475 u55 55) u77 77) u119 119),Z695⟩,⟨(R u96 Z1645 96),Z5309,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2550 113),Z6542,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,Z7061,Z3591,Z3591⟩⟩,⟨⟨(R u21 Z1045 21),Z4662,(R Z7591 u83 83),(R u21 Z1045 21)⟩,⟨Z1942,Z5701,Z1942,Z1942⟩,⟨Z2989,Z6746,Z2989,Z2989⟩,⟨Z3828,(R Z7179 u74 74),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4098,(R (R (R Z7303 u55 55) u77 77) u119 119),(R Z270 u2 2)⟩,⟨Z1360,(R Z4969 u100 100),Z7768,Z1360⟩,⟨Z2217,(R Z6114 u82 82),Z2217,Z2217⟩,⟨(R Z3206 u118 118),Z6873,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4299,(R (R Z7401 u77 77) u82 82),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5182,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2406 48),(R (R (R Z6334 u55 55) u77 77) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3433,(R Z6970 u83 83),Z3433,Z3433⟩⟩,⟨⟨Z748,Z4466,(R (R Z7498 u82 82) u83 83),Z748⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5440,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2676,(R (R Z6586 u55 55) u119 119),Z2676,Z2676⟩,⟨Z3644,(R Z7089 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u21 Z1100 21),Z4726,(R (R (R (R Z7623 u55 55) u83 83) u118 118) u119 119),(R u21 Z1100 21)⟩,⟨(R u101 Z2018 101),(R Z5788 u100 100),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6766 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3860,(R (R (R (R Z7198 u55 55) u74 74) u77 77) u119 119),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z320,Z4146,(R Z7323 u83 83),Z320⟩,⟨(R (R Z1408 u83 83) u89 89),Z5058,Z7796,(R (R Z1408 u83 83) u89 89)⟩,⟨Z2238,(R (R Z6176 u74 74) u77 77),Z2238,Z2238⟩,⟨(R Z3262 u119 119),(R (R Z6897 u55 55) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z564 u67 67),Z4338,(R (R Z7421 u77 77) u83 83),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),Z5211,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2456 48),(R Z6380 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3467,(R (R Z7005 u55 55) u119 119),Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4526,(R Z7528 u82 82),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,Z5497,Z1770,Z1770⟩,⟨Z2750,(R (R (R Z6676 u55 55) u118 118) u119 119),Z2750,Z2750⟩,⟨Z3706,Z7130,Z3706,Z3706⟩⟩,⟨⟨(R u21 Z1160 21),Z4769,(R Z7699 u89 89),(R u21 Z1160 21)⟩,⟨(R u112 Z2070 112),Z5955,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3052,(R (R Z6793 u82 82) u83 83),Z3052,Z3052⟩,⟨Z3881,(R (R (R Z7222 u74 74) u83 83) u118 118),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3998,(R Z7259 u74 74),Z161⟩,⟨(R u96 Z1235 96),(R Z4863 u100 100),(R (R (R Z7728 u55 55) u89 89) u119 119),(R u96 Z1235 96)⟩,⟨Z2136,Z6026,Z2136,Z2136⟩,⟨Z3108,(R Z6830 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z383,Z4206,(R (R Z7358 u55 55) u119 119),Z383⟩,⟨(R u96 Z1450 96),(R Z5092 u100 100),(R (R (R Z7845 u55 55) u118 118) u119 119),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),(R Z6226 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3327,Z6929,Z3327,Z3327⟩⟩,⟨⟨Z633,(R Z4382 u100 100),(R Z7455 u77 77),Z633⟩,⟨(R u96 Z1606 96),Z5264,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6506 u89 89),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3522,(R Z7043 u74 74),Z3522,Z3522⟩⟩,⟨⟨Z1008,Z4606,(R (R (R Z7563 u55 55) u82 82) u119 119),Z1008⟩,⟨Z1844,(R Z5612 u100 100),Z1844,Z1844⟩,⟨Z2946,(R Z6726 u118 118),Z2946,Z2946⟩,⟨Z3767,(R (R (R Z7163 u55 55) u118 118) u119 119),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4062,(R (R Z7286 u74 74) u118 118),(R u1 Z205 1)⟩,⟨Z1315,(R Z4927 u100 100),(R Z7754 u118 118),Z1315⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6081 u118 118),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3156,(R Z6851 u118 118),Z3156,Z3156⟩⟩,⟨⟨Z478,Z4258,(R Z7383 u118 118),Z478⟩,⟨(R u21 Z1486 21),Z5142,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2351 48),(R (R Z6300 u77 77) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,(R Z6949 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4422,(R (R Z7480 u77 77) u118 118),(R (R Z721 u77 77) u110 110)⟩,⟨(R u96 Z1649 96),(R Z5353 u100 100),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2603 113),(R Z6552 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3616,(R (R Z7069 u77 77) u83 83),Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1052 21),Z4678,(R Z7595 u83 83),(R u21 Z1052 21)⟩,⟨(R u101 Z1954 101),Z5707,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2993,(R (R Z6751 u74 74) u83 83),Z2993,Z2993⟩,⟨Z3832,(R (R (R Z7184 u55 55) u74 74) u119 119),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z288,Z4114,(R (R Z7307 u82 82) u83 83),Z288⟩,⟨Z1370,(R Z4981 u100 100),Z7779,Z1370⟩,⟨Z2224,Z6142,Z2224,Z2224⟩,⟨(R Z3233 u55 55),(R (R Z6878 u55 55) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z541,Z4310,(R (R (R Z7406 u77 77) u82 82) u118 118),Z541⟩,⟨(R u32 Z1533 32),Z5186,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2410 48),(R Z6342 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3445,(R (R Z6987 u89 89) u118 118),Z3445,Z3445⟩⟩,⟨⟨(R Z771 u77 77),Z4482,(R (R Z7515 u82 82) u89 89),(R Z771 u77 77)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5455,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R Z2680 u100 100),Z6598,(R Z2680 u100 100),(R Z2680 u100 100)⟩,⟨Z3654,(R Z7093 u82 82),Z3654,Z3654⟩⟩,⟨⟨Z1113,Z4734,(R (R (R Z7628 u55 55) u83 83) u119 119),Z1113⟩,⟨(R u48 Z2035 48),Z5834,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3035,Z6773,Z3035,Z3035⟩,⟨Z3864,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z335,Z4158,(R (R (R Z7328 u55 55) u83 83) u119 119),Z335⟩,⟨(R (R Z1412 u83 83) u89 89),Z5062,(R (R (R Z7823 u55 55) u118 118) u119 119),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2242,(R (R Z6184 u74 74) u83 83),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6903 u74 74) u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z574,Z4346,(R (R Z7437 u77 77) u89 89),Z574⟩,⟨(R u32 Z1574 32),Z5217,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2464 48),(R Z6390 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3493,(R (R Z7018 u55 55) u119 119),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4542,(R (R Z7534 u82 82) u118 118),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1808,Z5505,Z1808,Z1808⟩,⟨(R Z2759 u50 50),(R (R Z6690 u55 55) u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3712,Z7134,Z3712,Z3712⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4775,(R Z7703 u89 89),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2083,(R Z5964 u74 74),Z2083,Z2083⟩,⟨Z3078,(R Z6799 u82 82),Z3078,Z3078⟩,⟨Z3885,(R (R Z7238 u74 74) u89 89),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),(R u65 Z22 65)⟩,⟨(R u32 Z1206 32),Z4791,(R Z7715 u89 89),(R u32 Z1206 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z5977 u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3087,(R Z6805 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4174,(R Z7344 u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1420 32),Z5067,(R (R Z7829 u55 55) u119 119),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),(R Z6195 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6910 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z601,Z4358,(R (R Z7442 u77 77) u89 89),Z601⟩,⟨(R u32 Z1579 32),Z5236,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2473 112),(R Z6422 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3501,(R (R Z7023 u55 55) u119 119),Z3501,Z3501⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z4558 u100 100),(R (R (R Z7548 u55 55) u82 82) u119 119),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z5543 u100 100),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2885,(R (R Z6700 u55 55) u119 119),Z2885,Z2885⟩,⟨Z3735,(R (R Z7141 u55 55) u119 119),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z178,Z4018,(R Z7272 u74 74),Z178⟩,⟨(R u96 Z1244 96),Z4904,(R Z7736 u118 118),(R u96 Z1244 96)⟩,⟨Z2156,(R Z6042 u77 77),Z2156,Z2156⟩,⟨(R Z3130 u57 57),(R Z6836 u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z392,Z4222,Z7364,Z392⟩,⟨(R u96 Z1458 96),Z5115,(R (R Z7851 u55 55) u119 119),(R u96 Z1458 96)⟩,⟨Z2314,(R Z6242 u83 83),Z2314,Z2314⟩,⟨Z3337,(R Z6936 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R Z643 u9 9),Z4394,(R Z7468 u77 77),(R Z643 u9 9)⟩,⟨(R u32 Z1630 32),(R Z5271 u100 100),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2511 113),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3555,(R (R (R Z7049 u55 55) u74 74) u119 119),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4626,(R (R Z7582 u83 83) u89 89),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5652,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6735 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3793,(R (R Z7169 u55 55) u119 119),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z256,Z4075,(R (R Z7293 u77 77) u82 82),Z256⟩,⟨Z1330,Z4940,(R Z7760 u118 118),Z1330⟩,⟨Z2203,Z6092,Z2203,Z2203⟩,⟨Z3179,Z6866,Z3179,Z3179⟩⟩,⟨⟨Z512,(R Z4275 u100 100),(R (R Z7392 u55 55) u119 119),Z512⟩,⟨(R (R Z1516 u77 77) u85 85),Z5147,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2362 48),(R Z6310 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3412,(R (R (R Z6955 u55 55) u82 82) u119 119),Z3412,Z3412⟩⟩,⟨⟨Z737,Z4438,(R (R (R Z7485 u55 55) u77 77) u119 119),Z737⟩,⟨(R u96 Z1654 96),(R Z5381 u100 100),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2645,Z6566,Z2645,Z2645⟩,⟨Z3632,(R (R (R Z7078 u55 55) u77 77) u119 119),Z3632,Z3632⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4703,(R Z7604 u83 83),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1998 u37 37) u55 55),Z5744,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨Z2998,(R Z6758 u74 74),Z2998,Z2998⟩,⟨Z3850,(R (R (R Z7189 u74 74) u77 77) u83 83),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4130,(R Z7314 u82 82),(R Z296 u69 69)⟩,⟨Z1376,(R Z5002 u100 100),Z7784,Z1376⟩,⟨Z2231,(R (R Z6156 u55 55) u119 119),Z2231,Z2231⟩,⟨Z3250,(R Z6884 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z550,Z4322,(R (R (R Z7412 u77 77) u83 83) u89 89),Z550⟩,⟨(R u96 Z1548 96),Z5196,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),(R (R Z6350 u82 82) u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,Z6994,Z3454,Z3454⟩⟩,⟨⟨Z777,Z4498,(R (R Z7520 u82 82) u89 89),Z777⟩,⟨Z1757,(R Z5469 u100 100),Z1757,Z1757⟩,⟨(R u113 (R u101 Z2724 101) 113),Z6648,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3680,(R Z7121 u89 89),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4743,(R Z7691 u89 89),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2045 48),Z5865,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3045,(R (R Z6782 u77 77) u89 89),Z3045,Z3045⟩,⟨Z3874,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3982,(R Z7248 u74 74),(R u65 Z65 65)⟩,⟨(R u32 Z1215 32),(R Z4828 u100 100),(R Z7720 u89 89),(R u32 Z1215 32)⟩,⟨Z2121,Z5994,Z2121,Z2121⟩,⟨Z3094,(R Z6811 u83 83),Z3094,Z3094⟩⟩,⟨⟨Z354,Z4186,(R (R (R Z7349 u55 55) u89 89) u119 119),Z354⟩,⟨(R u32 Z1430 32),Z5071,(R Z7834 u118 118),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),(R Z6212 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3320,(R Z6914 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R Z617 u74 74),Z4366,(R Z7447 u77 77),(R Z617 u74 74)⟩,⟨(R u96 Z1599 96),(R Z5248 u100 100),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z6433 u55 55) u83 83) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3508,(R Z7029 u118 118),Z3508,Z3508⟩⟩,⟨⟨Z989,(R Z4575 u100 100),(R Z7554 u82 82),Z989⟩,⟨Z1822,Z5591,Z1822,Z1822⟩,⟨(R Z2892 u118 118),Z6713,(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3759,(R (R Z7154 u55 55) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4038,(R Z7277 u74 74),(R (R Z189 u67 67) u100 100)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z4911 u100 100),Z7740,(R (R Z1275 u9 9) u17 17)⟩,⟨Z2164,(R Z6050 u83 83),Z2164,Z2164⟩,⟨Z3135,Z6842,Z3135,Z3135⟩⟩,⟨⟨Z404,Z4238,Z7368,Z404⟩,⟨(R u21 Z1474 21),Z5122,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u101 Z2332 101),(R (R Z6280 u55 55) u119 119),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3359,(R (R Z6941 u77 77) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z678,Z4402,(R Z7472 u77 77),Z678⟩,⟨(R u32 Z1642 32),Z5304,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2517 113),(R Z6530 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R Z7057 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R Z1040 u83 83),Z4646,(R (R Z7586 u83 83) u89 89),(R Z1040 u83 83)⟩,⟨Z1924,(R Z5671 u100 100),Z1924,Z1924⟩,⟨Z2984,Z6742,Z2984,Z2984⟩,⟨Z3823,(R (R Z7175 u74 74) u83 83),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z263,Z4086,(R Z7298 u77 77),Z263⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4953,(R (R Z7765 u55 55) u119 119),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2209,Z6105,Z2209,Z2209⟩,⟨Z3184,(R (R Z6870 u55 55) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z531,Z4290,Z7397,Z531⟩,⟨(R u32 Z1520 32),Z5173,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2402 48),(R Z6326 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3424,(R (R Z6966 u83 83) u118 118),Z3424,Z3424⟩⟩,⟨⟨Z745,Z4454,(R (R Z7494 u82 82) u83 83),Z745⟩,⟨(R u96 Z1658 96),Z5428,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6578,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3639,(R Z7085 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4714,(R Z7616 u83 83),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2010,(R Z5757 u100 100),Z2010,Z2010⟩,⟨Z3009,(R Z6762 u74 74),Z3009,Z3009⟩,⟨Z3855,(R (R Z7195 u74 74) u77 77),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z308,Z4138,(R Z7318 u82 82),Z308⟩,⟨Z1396,Z5053,(R (R Z7791 u55 55) u119 119),Z1396⟩,⟨Z2235,Z6166,Z2235,Z2235⟩,⟨(R Z3259 u119 119),Z6894,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z560 u67 67),(R Z4331 u100 100),(R (R (R Z7418 u77 77) u83 83) u118 118),(R Z560 u67 67)⟩,⟨(R u96 Z1558 96),Z5202,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),(R Z6366 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,Z6999,Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4514 u100 100),(R Z7525 u82 82),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1762 u97 97) u100 100),Z5492,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2744,Z6664,Z2744,Z2744⟩,⟨Z3701,(R Z7125 u89 89),Z3701,Z3701⟩⟩,⟨⟨Z1148,Z4757,(R Z7695 u89 89),Z1148⟩,⟨(R u112 Z2058 112),(R Z5887 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3049,(R (R (R Z6789 u55 55) u77 77) u119 119),Z3049,Z3049⟩,⟨Z3878,(R (R Z7217 u74 74) u83 83),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3991,(R (R (R Z7253 u55 55) u74 74) u119 119),Z158⟩,⟨(R u32 Z1221 32),(R Z4860 u100 100),(R (R Z7725 u89 89) u118 118),(R u32 Z1221 32)⟩,⟨(R Z2133 u97 97),Z6008,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3103,(R Z6816 u83 83),Z3103,Z3103⟩⟩,⟨⟨Z379,Z4198,Z7353,Z379⟩,⟨(R u96 Z1444 96),Z5083,(R (R Z7839 u55 55) u119 119),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3324,(R Z6921 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z627,Z4375,(R Z7451 u77 77),Z627⟩,⟨(R u96 Z1603 96),Z5261,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2485 112),(R Z6446 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3517,(R (R Z7039 u74 74) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z999,(R Z4586 u100 100),(R (R Z7559 u82 82) u118 118),Z999⟩,⟨Z1840,Z5601,Z1840,Z1840⟩,⟨(R u113 Z2930 113),(R Z6718 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3763,(R (R Z7159 u55 55) u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4051,(R Z7282 u74 74),(R u1 Z195 1)⟩,⟨Z1307,Z4923,Z7751,Z1307⟩,⟨(R Z2183 u110 110),Z6074,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3153,Z6847,Z3153,Z3153⟩⟩,⟨⟨Z471,Z4250,Z7380,Z471⟩,⟨(R u21 Z1483 21),Z5133,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R Z2344 u77 77) u110 110),(R (R Z6294 u77 77) u82 82),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3380,(R Z6945 u77 77),Z3380,Z3380⟩⟩,⟨⟨Z697,Z4411,(R Z7476 u77 77),Z697⟩,⟨(R u96 Z1646 96),(R Z5330 u100 100),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2551 113),Z6546,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,(R (R Z7064 u55 55) u119 119),Z3613,Z3613⟩⟩,⟨⟨(R u21 Z1046 21),Z4666,(R (R Z7592 u83 83) u118 118),(R u21 Z1046 21)⟩,⟨Z1943,Z5704,Z1943,Z1943⟩,⟨Z2990,(R Z6748 u74 74),Z2990,Z2990⟩,⟨Z3829,(R Z7181 u74 74),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4106,(R Z7304 u77 77),(R Z272 u2 2)⟩,⟨Z1362,Z4971,Z7776,Z1362⟩,⟨Z2218,Z6130,Z2218,Z2218⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R (R Z6874 u55 55) u118 118) u119 119),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R Z537 u3 3),Z4302,(R (R Z7402 u77 77) u82 82),(R Z537 u3 3)⟩,⟨(R u32 Z1530 32),Z5183,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z6336 u55 55) u77 77) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3434,(R Z6982 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z749,Z4470,(R (R Z7499 u82 82) u83 83),Z749⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨(R Z2677 u100 100),(R (R Z6588 u55 55) u119 119),(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3647,(R (R Z7090 u82 82) u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u21 Z1101 21),Z4730,(R (R Z7625 u83 83) u118 118),(R u21 Z1101 21)⟩,⟨Z2021,Z5800,Z2021,Z2021⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6768 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3861,(R (R Z7199 u74 74) u77 77),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),(R Z4150 u100 100),(R Z7325 u83 83),(R Z322 u3 3)⟩,⟨(R Z1409 u89 89),Z5059,(R Z7818 u118 118),(R Z1409 u89 89)⟩,⟨Z2239,(R (R Z6178 u74 74) u82 82),Z2239,Z2239⟩,⟨Z3264,Z6900,Z3264,Z3264⟩⟩,⟨⟨Z565,Z4339,(R (R Z7422 u77 77) u83 83),Z565⟩,⟨Z1570,(R Z5212 u100 100),Z1570,Z1570⟩,⟨(R u48 Z2458 48),(R (R Z6381 u82 82) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3488,Z7006,Z3488,Z3488⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4530,(R Z7529 u82 82),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5501,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2754,(R Z6680 u118 118),Z2754,Z2754⟩,⟨Z3707,Z7131,Z3707,Z3707⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4770,(R (R Z7700 u89 89) u118 118),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2071 112),Z5958,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3054,(R (R Z6795 u82 82) u89 89),Z3054,Z3054⟩,⟨Z3882,(R (R (R (R Z7223 u55 55) u74 74) u83 83) u119 119),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4002,(R (R Z7260 u74 74) u118 118),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),(R Z4865 u100 100),(R (R (R Z7729 u55 55) u89 89) u119 119),(R u96 Z1236 96)⟩,⟨Z2141,Z6029,Z2141,Z2141⟩,⟨Z3109,(R Z6832 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z385,Z4210,Z7359,Z385⟩,⟨(R u96 Z1451 96),Z5095,(R Z7846 u118 118),(R u96 Z1451 96)⟩,⟨(R Z2292 u100 100),(R Z6230 u74 74),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3328,Z6930,Z3328,Z3328⟩⟩,⟨⟨Z634,(R Z4383 u100 100),(R (R Z7456 u77 77) u118 118),Z634⟩,⟨(R u96 Z1607 96),Z5265,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2506 113),(R Z6512 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3524,(R Z7044 u74 74),Z3524,Z3524⟩⟩,⟨⟨Z1014,Z4610,(R Z7564 u82 82),Z1014⟩,⟨(R u101 Z1899 101),Z5624,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2958,Z6729,Z2958,Z2958⟩,⟨Z3769,(R Z7164 u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4063,(R (R (R Z7287 u55 55) u74 74) u119 119),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1316,Z4929,(R (R Z7755 u55 55) u119 119),Z1316⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6082 u118 118),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3157,(R (R Z6852 u55 55) u119 119),Z3157,Z3157⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4262,(R (R Z7384 u55 55) u119 119),(R (R Z480 u2 2) u9 9)⟩,⟨Z1489,Z5143,Z1489,Z1489⟩,⟨(R u48 Z2352 48),(R (R Z6305 u77 77) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,(R Z6950 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4426,(R (R Z7481 u77 77) u118 118),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1650 96),Z5357,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2604 113),(R (R Z6554 u55 55) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3617,(R (R Z7071 u77 77) u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1056 21),Z4682,(R Z7598 u83 83),(R u21 Z1056 21)⟩,⟨(R u101 Z1957 101),(R Z5712 u100 100),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2994,(R (R Z6753 u74 74) u89 89),Z2994,Z2994⟩,⟨Z3842,(R Z7185 u74 74),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z289,Z4118,(R (R Z7309 u82 82) u89 89),Z289⟩,⟨Z1371,Z4985,Z7780,Z1371⟩,⟨Z2225,Z6146,Z2225,Z2225⟩,⟨Z3234,(R (R Z6879 u55 55) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z542,Z4314,(R (R (R (R Z7407 u55 55) u77 77) u82 82) u119 119),Z542⟩,⟨(R u32 Z1534 32),Z5189,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2411 48),(R Z6344 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3446,(R (R (R Z6988 u55 55) u89 89) u119 119),Z3446,Z3446⟩⟩,⟨⟨(R Z772 u77 77),Z4486,(R (R Z7516 u82 82) u89 89),(R Z772 u77 77)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5459,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2681,(R (R Z6638 u55 55) u119 119),Z2681,Z2681⟩,⟨Z3656,(R Z7101 u83 83),Z3656,Z3656⟩⟩,⟨⟨Z1114,Z4736,(R (R (R Z7629 u55 55) u83 83) u119 119),Z1114⟩,⟨(R u48 Z2038 48),Z5849,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3037,Z6776,Z3037,Z3037⟩,⟨Z3866,(R (R Z7205 u74 74) u82 82),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z336,Z4162,(R Z7329 u83 83),Z336⟩,⟨Z1413,(R Z5063 u100 100),(R Z7824 u118 118),Z1413⟩,⟨(R u48 Z2243 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6904 u74 74) u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z588,Z4350,(R (R Z7438 u77 77) u89 89),Z588⟩,⟨(R u32 Z1575 32),Z5222,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2466 48),(R Z6393 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3495,Z7019,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4546,(R (R (R Z7535 u55 55) u82 82) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1812 u97 97) u100 100),Z5506,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2840,(R (R Z6692 u55 55) u119 119),Z2840,Z2840⟩,⟨Z3716,Z7135,Z3716,Z3716⟩⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z4778,(R Z7704 u89 89),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2084,Z5966,Z2084,Z2084⟩,⟨Z3080,(R Z6800 u82 82),Z3080,Z3080⟩,⟨Z3886,(R (R Z7239 u74 74) u89 89),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35925 ok35925)
