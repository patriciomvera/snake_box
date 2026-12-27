import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24013 : Store4 := (node (node (node (node (node (node (lf 141841429446660) (lf 6420241643651337650206) (lf 141841429446660) (lf 141841429446660)) (node (lf 8523341871) (lf 945863684692525124) (lf 8523341871) (lf 8523341871)) (lf 778333) (lf 3408159)) (node (node (lf 47832447000599) (lf 9297996778346138517550) (lf 47832447000599) (lf 47832447000599)) (node (lf 1646665) (lf 16509747212) (lf 1646665) (lf 1646665)) (lf 69826572574799) (lf 3359067)) (node (node (lf 1474732) (lf 9372081014206750490710) (lf 1474732) (lf 1474732)) (node (lf 5436448785) (lf 1107993268392067110) (lf 5436448785) (lf 5436448785)) (lf 136905775308983) (lf 3539327)) (node (node (lf 30239992635415) (lf 10066599958) (lf 30239992635415) (lf 30239992635415)) (node (lf 972895731106496662) (lf 9076870056433054236754) (lf 972895731106496662) (lf 972895731106496662)) (lf 140204578824383) (lf 8043618169236979400728))) (node (node (node (lf 92919001391241) (lf 7379535385880762466334) (lf 92919001391241) (lf 92919001391241)) (node (lf 466993) (lf 1126027460996972648) (lf 466993) (lf 466993)) (lf 2105561) (lf 3359023)) (node (node (lf 1253401) (lf 9372080992216517935150) (lf 1253401) (lf 1253401)) (node (lf 128106595147913) (lf 16778215438) (lf 128106595147913) (lf 128106595147913)) (lf 1974385) (lf 3211625)) (node (node (lf 1044936280432255112) (lf 17248092168) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 12470404365078758056002) (lf 130855037943876) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 9445854497302812229816) (lf 1135024762163740739)) (node (node (lf 3825639449) (lf 141304022384666) (lf 3825639449) (lf 3825639449)) (lf 16711885015) (lf 3195139) (lf 7600770212876601507868))) (node (node (node (lf 42333143932933) (lf 9371909846634584522782) (lf 42333143932933) (lf 42333143932933)) (node (lf 1450145) (lf 9127116808) (lf 1450145) (lf 1450145)) (lf 136905372803241) (lf 3522881)) (node (node (lf 10478164998020239958042) (lf 9372026953419035902006) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 44535388872717) (lf 7305793441184017317910) (lf 44535388872717) (lf 44535388872717)) (lf 2056439) (lf 3178869)) (node (node (lf 15973466287) (lf 10804936716) (lf 15973466287) (lf 15973466287)) (node (lf 12544308438262711230532) (lf 137453047332946) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 16980599003) (lf 7526983229984559317008)) (node (node (lf 67624059232283) (lf 13154656324) (lf 67624059232283) (lf 67624059232283)) (lf 14832853203) (lf 3211529) (lf 8855220867485170778140))) (node (node (node (lf 82209907429036952849055752) (lf 9371765739143089799212) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 116561924391109) (lf 134148203331596) (lf 116561924391109) (lf 116561924391109)) (lf 62129722466349) (lf 3457357)) (node (node (lf 104464343359638) (lf 9372026955618059157562) (lf 104464343359638) (lf 104464343359638)) (node (lf 44535523106831) (lf 107756703334426) (lf 44535523106831) (lf 44535523106831)) (lf 139104933028053) (lf 3187075)) (node (node (lf 16174686353) (lf 17247387662) (lf 16174686353) (lf 16174686353)) (node (lf 47834326425623) (lf 891820483057057842) (lf 47834326425623) (lf 47834326425623)) (lf 139105067245805) (lf 9150287705672744402968)) (node (node (lf 4094009373) (lf 16375513121) (lf 4094009373) (lf 4094009373)) (lf 14832853149) (lf 3326231) (lf 9297996768450533867548)))) (node (node (node (node (lf 1122313) (lf 6862972508620426952734) (lf 1122313) (lf 1122313)) (node (lf 12819292335) (lf 1157552660871446598) (lf 12819292335) (lf 12819292335)) (lf 761937) (lf 3227943)) (node (node (lf 10256777044239291973655) (lf 9150485876150976970798) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 57729796874311) (lf 10066509838) (lf 57729796874311) (lf 57729796874311)) (lf 69826438094895) (lf 3408225)) (node (node (lf 1324087979945549858) (lf 9372081032898448162936) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14027448525) (lf 13288128562) (lf 14027448525) (lf 14027448525)) (lf 140204310192311) (lf 981870486714081308)) (node (node (lf 93696104730989123407855638) (lf 1062938032812687382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5973401685) (lf 1153061708850118846) (lf 9371909843336049639448))) (node (node (node (lf 92369178460297) (lf 7896044219945569435678) (lf 92369178460297) (lf 92369178460297)) (node (lf 1564861) (lf 1157560360003092588) (lf 1564861) (lf 1564861)) (lf 1153042465383121056) (lf 3277107)) (node (node (lf 10330573028833030774792) (lf 9372026952319524274228) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 119310502109321) (lf 882787994900316182) (lf 119310502109321) (lf 119310502109321)) (lf 111225898279994892218925104) (lf 3457387)) (node (node (lf 15906349229) (lf 1157552656710696968) (lf 15906349229) (lf 15906349229)) (node (lf 120410953392339) (lf 115462009143366) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979499) (lf 5756068777307456864272)) (node (node (lf 8120639513) (lf 2105382) (lf 8120639513) (lf 8120639513)) (lf 14564368537) (lf 3260675) (lf 8855148809891132719132))) (node (node (node (lf 43433863553039) (lf 9371927861033094037534) (lf 43433863553039) (lf 43433863553039)) (node (lf 565315) (lf 107761266884616) (lf 565315) (lf 565315)) (lf 136355549880488) (lf 3260741)) (node (node (lf 1302559) (lf 8043699252721969889338) (lf 1302559) (lf 1302559)) (node (lf 12249052440094493409292) (lf 9224254824853300346902) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 2007157) (lf 3211639)) (node (node (lf 7583703085) (lf 141301337702412) (lf 7583703085) (lf 7583703085)) (node (lf 14832804051) (lf 135255500439656) (lf 14832804051) (lf 14832804051)) (lf 68727732084845) (lf 7896026197850478526480)) (node (node (lf 12752224443) (lf 17248600134) (lf 12752224443) (lf 12752224443)) (lf 1810525) (lf 3211535) (lf 6863008536317934354460))) (node (node (node (lf 12147990681) (lf 9372026947921477763116) (lf 12147990681) (lf 12147990681)) (node (lf 14228750533) (lf 3355754508) (lf 14228750533) (lf 14228750533)) (lf 139104396091597) (lf 3162451)) (node (node (lf 270361) (lf 8855365006862502707272) (lf 270361) (lf 270361)) (node (lf 12322920488879407095878) (lf 13153894438) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 1135043461982617780) (lf 3391869)) (node (node (lf 1378133375436873762) (lf 115459526115342) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 103367511432038939215052822) (lf 1044943972181000242) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445872513899808129212) (lf 7379409281792660979736)) (node (node (lf 12685058205) (lf 16510099574) (lf 12685058205) (lf 12685058205)) (lf 16980353229) (lf 3473689) (lf 9371864809538799108124)))) (node (node (node (node (lf 22541666230281) (lf 6862999530218191224862) (lf 22541666230281) (lf 22541666230281)) (node (lf 17114325167) (lf 1157559258746617938) (lf 17114325167) (lf 17114325167)) (lf 1056849) (lf 3408169)) (node (node (lf 118208171548823) (lf 9371873826633658515502) (lf 118208171548823) (lf 118208171548823)) (node (lf 99135754527527676485861384) (lf 13153894414) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 140203907735727) (lf 3514795)) (node (node (lf 57727112241161) (lf 141303082745889) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432137) (lf 15972810802) (lf 14027432137) (lf 14027432137)) (lf 66528306077785) (lf 981871586225709086)) (node (node (lf 135252682408119) (lf 1125988427595989014) (lf 135252682408119) (lf 135252682408119)) (lf 5973385289) (lf 1056889) (lf 6198817663272125448220))) (node (node (node (lf 900812294652559497) (lf 9297996769550045495326) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 2105535) (lf 1126030759531855982) (lf 2105535) (lf 2105535)) (lf 1908841) (lf 3424565)) (node (node (lf 32437673631771) (lf 7527172402059630149686) (lf 32437673631771) (lf 32437673631771)) (node (lf 8560262142083443769480) (lf 108861718052886) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9445818464107210014928) (lf 3285391)) (node (node (lf 61026049777679) (lf 1157559253780561928) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 134153707094086) (lf 1744981) (lf 1744981)) (lf 68727731871803) (lf 5829873768000938803216)) (node (node (lf 12416622761) (lf 141303082745894) (lf 12416622761) (lf 12416622761)) (lf 1794139) (lf 3350935) (lf 6862945485923151052828))) (node (node (node (lf 1216014783430656015) (lf 8855220874082240544808) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 46734412161093) (lf 129751499767816) (lf 46734412161093) (lf 46734412161093)) (lf 7449976939) (lf 3211591)) (node (node (lf 34636696870927) (lf 8043735281518988918842) (lf 34636696870927) (lf 34636696870927)) (node (lf 15906513101) (lf 13288128538) (lf 15906513101) (lf 15906513101)) (lf 68727329169461) (lf 3342711)) (node (node (lf 11879702701) (lf 134151224066060) (lf 11879702701) (lf 11879702701)) (node (lf 14564368581) (lf 135255768875116) (lf 14564368581) (lf 14564368581)) (lf 68727732019261) (lf 9371864802941729341456)) (node (node (lf 16778756283) (lf 15570108449) (lf 16778756283) (lf 16778756283)) (lf 6241869853) (lf 3440913) (lf 7379535384781250838556))) (node (node (node (lf 12080873624) (lf 6863008546213539004462) (lf 12080873624) (lf 12080873624)) (node (lf 1468216364308684866) (lf 409612) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 138554573168844) (lf 3293523)) (node (node (lf 1319065) (lf 9371900864724097204300) (lf 1319065) (lf 1319065)) (node (lf 16040730831) (lf 15838576678) (lf 16040730831) (lf 16040730831)) (lf 66528440148023) (lf 3506557)) (node (node (lf 11363716799950966136882) (lf 130852689133582) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804250415303) (lf 9002902928456405270596) (lf 135804250415303) (lf 135804250415303)) (lf 69827243663423) (lf 9150296712871999160344)) (node (node (lf 16980091037) (lf 16778535034) (lf 16980091037) (lf 16980091037)) (lf 8523604059) (lf 3277083) (lf 8855419025868775440412)))) (node (node (node (node (lf 9740205143287027277828) (lf 8043600158137004769310) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 516145) (lf 1071984265468428392) (lf 516145) (lf 516145)) (lf 1810641) (lf 3522857)) (node (node (lf 117658348617879) (lf 9371927869829187059758) (lf 117658348617879) (lf 117658348617879)) (node (lf 110514274869385) (lf 15838576654) (lf 110514274869385) (lf 110514274869385)) (lf 139654084812974) (lf 3228003)) (node (node (lf 15637815465) (lf 141296371073032) (lf 15637815465) (lf 15637815465)) (node (lf 14027399313) (lf 108864805060676) (lf 14027399313) (lf 14027399313)) (lf 113643749955257345633878072) (lf 1135007169977540662)) (node (node (lf 135252682399894) (lf 2105370) (lf 135252682399894) (lf 135252682399894)) (lf 5973286937) (lf 2105593) (lf 6715326497336932417564))) (node (node (node (lf 42332338626565) (lf 8043708244528061857822) (lf 42332338626565) (lf 42332338626565)) (node (lf 2105533) (lf 9126903816) (lf 2105533) (lf 2105533)) (lf 66527500509225) (lf 3408193)) (node (node (lf 1270046982769180699) (lf 8855401025763917086774) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1794253) (lf 130851950936086) (lf 1794253) (lf 1794253)) (lf 9445818463007429755056) (lf 3457393)) (node (node (lf 130854635831471) (lf 17247289356) (lf 130854635831471) (lf 130854635831471)) (node (lf 64327672045651) (lf 129756465823826) (lf 64327672045651) (lf 64327672045651)) (lf 67627146502203) (lf 8043483056850111528976)) (node (node (lf 16711622825) (lf 409633) (lf 16711622825) (lf 16711622825)) (lf 67626341195803) (lf 3514795) (lf 9297933718055750565916))) (node (node (node (lf 44531361898505) (lf 8043618178033072422952) (lf 44531361898505) (lf 44531361898505)) (node (lf 11953832472922519257092) (lf 137448081276936) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1941613) (lf 3342663)) (node (node (lf 86441664369572614550765582) (lf 9150566947541339553850) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 130306155323589) (lf 15972810778) (lf 130306155323589) (lf 130306155323589)) (lf 1675407238955171892) (lf 3449251)) (node (node (lf 11879686289) (lf 17247289358) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 137454926381166) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 114852675792889672658419772) (lf 6715317487938654404632)) (node (node (lf 4094124061) (lf 17248911468) (lf 4094124061) (lf 4094124061)) (lf 6241755165) (lf 3211543) (lf 7896044218846057807900))) (node (node (node (lf 14228553884) (lf 7600896323561772761134) (lf 14228553884) (lf 14228553884)) (node (lf 117661570236615) (lf 15570108428) (lf 117661570236615) (lf 117661570236615)) (lf 138554371571884) (lf 3539285)) (node (node (lf 12148121769) (lf 9372026966613175435342) (lf 12148121769) (lf 12148121769)) (node (lf 5436465225) (lf 16778215462) (lf 5436465225) (lf 5436465225)) (lf 16712130775) (lf 3408255)) (node (node (lf 2007221) (lf 135250735710222) (lf 2007221) (lf 2007221)) (node (lf 118211661586583) (lf 8707809066472044118084) (lf 118211661586583) (lf 118211661586583)) (lf 115457138711704186634616894) (lf 7896026202248525037592)) (node (node (lf 8523341883) (lf 115459526115378) (lf 8523341883) (lf 8523341883)) (lf 6376054815) (lf 3440925) (lf 9372026939125384740892))))) (node (node (node (node (node (lf 872488965) (lf 6862963501421172195358) (lf 872488965) (lf 872488965)) (node (lf 8523341855) (lf 1157554859760517188) (lf 8523341855) (lf 8523341855)) (lf 778329) (lf 3490079)) (node (node (lf 47832447049751) (lf 9371783754641110941742) (lf 47832447049751) (lf 47832447049751)) (node (lf 48933166964805) (lf 16778215436) (lf 48933166964805) (lf 48933166964805)) (lf 69826572574767) (lf 3391835)) (node (node (lf 30239724216359) (lf 9372026973210245202010) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965257) (lf 1098987168514752550) (lf 7583965257) (lf 7583965257)) (lf 17114783959) (lf 1116971880478695440)) (node (node (lf 65424633258023) (lf 10805755926) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004270019068054) (lf 9224480053213180903534) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1153061709118619886) (lf 9150539907251877609496))) (node (node (node (lf 110511187435657) (lf 7527109338470707314718) (lf 110511187435657) (lf 110511187435657)) (node (lf 1056825) (lf 1157562558757945448) (lf 1056825) (lf 1056825)) (lf 1777825) (lf 3506479)) (node (node (lf 10330428900450345598984) (lf 9371765743541136310324) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 128107132035269) (lf 891820483057057806) (lf 128107132035269) (lf 128107132035269)) (lf 62129856946281) (lf 3309929)) (node (node (lf 1417261) (lf 88519813251080) (lf 1417261) (lf 1417261)) (node (lf 1522263958689046594) (lf 134153572876356) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 9445854497302006923448) (lf 1117024657037197379)) (node (node (lf 8120639541) (lf 311329) (lf 8120639541) (lf 8120639541)) (lf 14564384921) (lf 3219847) (lf 7822131141761518780444))) (node (node (node (lf 42334217805837) (lf 8855419026968287068190) (lf 42334217805837) (lf 42334217805837)) (node (lf 2105521) (lf 882780298319020040) (lf 2105521) (lf 2105521)) (lf 132506789159081) (lf 3547567)) (node (node (lf 10478164998020239958028) (lf 9372062982216054931510) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 51132458639373) (lf 7748515298953851863062) (lf 51132458639373) (lf 51132458639373)) (lf 2023635) (lf 3277173)) (node (node (lf 3288719401) (lf 141300398063628) (lf 3288719401) (lf 3288719401)) (node (lf 119311307530437) (lf 129757942218856) (lf 119311307530437) (lf 119311307530437)) (lf 17114816731) (lf 7895918111459421437968)) (node (node (lf 34638576115739) (lf 13154394180) (lf 34638576115739) (lf 34638576115739)) (lf 16846135515) (lf 3260681) (lf 9371729701549977747484))) (node (node (node (lf 114361021759633) (lf 8043618180232095678508) (lf 114361021759633) (lf 114361021759633)) (node (lf 116561924391109) (lf 10066509836) (lf 116561924391109) (lf 116561924391109)) (lf 68726792233005) (lf 3490125)) (node (node (lf 1318945) (lf 9372062984415078187066) (lf 1318945) (lf 1318945)) (node (lf 52232104501263) (lf 891820483057057818) (lf 52232104501263) (lf 52232104501263)) (lf 139104933028021) (lf 3219847)) (node (node (lf 32439284441139) (lf 107762944606222) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 1044942872669356082) (lf 65426781003799) (lf 65426781003799)) (lf 139105067180221) (lf 6420178589958019465240)) (node (node (lf 8389107757) (lf 16375881844) (lf 8389107757) (lf 8389107757)) (lf 14832804045) (lf 3375385) (lf 9371783744745506291740)))) (node (node (node (node (lf 13745036271621) (lf 7895990176750040891422) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819292319) (lf 1062958374515998790) (lf 12819292319) (lf 12819292319)) (lf 729169) (lf 3260711)) (node (node (lf 1252047979033067543) (lf 9371846805035894243374) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 57729259986953) (lf 213006) (lf 57729259986953) (lf 57729259986953)) (lf 13503521126143666798638) (lf 3440993)) (node (node (lf 1324087980348203042) (lf 10805583884) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14027448521) (lf 14093533234) (lf 14027448521) (lf 14027448521)) (lf 66528440393833) (lf 810734798842003486)) (node (node (lf 135802102669463) (lf 1071945232067444758) (lf 135802102669463) (lf 135802102669463)) (lf 5973401673) (lf 2105473) (lf 9150566928849641881624))) (node (node (node (lf 109961364504713) (lf 8043618172535514284062) (lf 109961364504713) (lf 109961364504713)) (node (lf 1564857) (lf 1126029660020228204) (lf 1564857) (lf 1564857)) (lf 876611) (lf 3309875)) (node (node (lf 10268893321) (lf 9372080995515052818484) (lf 10268893321) (lf 10268893321)) (node (lf 128106595131529) (lf 10066640918) (lf 128106595131529) (lf 128106595131529)) (lf 132507192107241) (lf 3178861)) (node (node (lf 129754989985965) (lf 1157554855733985288) (lf 129754989985965) (lf 129754989985965)) (node (lf 14430150867) (lf 127556637229126) (lf 14430150867) (lf 14430150867)) (lf 69827377979483) (lf 5829855753602429288464)) (node (node (lf 12416639157) (lf 108862456250406) (lf 12416639157) (lf 12416639157)) (lf 16711885001) (lf 3293443) (lf 9150296715071022415900))) (node (node (node (lf 43433863667727) (lf 9372026940224896368670) (lf 43433863667727) (lf 43433863667727)) (node (lf 581699) (lf 108860778528776) (lf 581699) (lf 581699)) (lf 131957033337000) (lf 3293509)) (node (node (lf 17044242358287) (lf 8043708259921224646714) (lf 17044242358287) (lf 17044242358287)) (node (lf 12249124504285802504204) (lf 311322) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 68727597867093) (lf 3252619)) (node (node (lf 3288670225) (lf 141302814277644) (lf 3288670225) (lf 3288670225)) (node (lf 14295916741) (lf 137454523727976) (lf 14295916741) (lf 14295916741)) (lf 68727732084829) (lf 9371765723749927010320)) (node (node (lf 137451705696443) (lf 14093533217) (lf 137451705696443) (lf 137451705696443)) (lf 6241869909) (lf 3244303) (lf 7896026204447548293148))) (node (node (node (lf 14295474329) (lf 9372080991117006307372) (lf 14295474329) (lf 14295474329)) (node (lf 1630279) (lf 107756703236108) (lf 1630279) (lf 1630279)) (lf 139104396091565) (lf 3195219)) (node (node (lf 270353) (lf 9371873840927309676616) (lf 270353) (lf 270353)) (node (lf 12322848423588720590862) (lf 13288128550) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 2023543) (lf 3416479)) (node (node (lf 1482805) (lf 141301337702414) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 7748524331441874059332) (lf 119311441748167) (lf 119311441748167)) (lf 9445872510601273245884) (lf 7895918115857467949080)) (node (node (lf 16980091061) (lf 16509837430) (lf 16980091061) (lf 16980091061)) (lf 14832738461) (lf 3490073) (lf 8043708243428550230044)))) (node (node (node (node (lf 40133852274697) (lf 8043591150937750011934) (lf 40133852274697) (lf 40133852274697)) (node (lf 17114325151) (lf 1108000967859552338) (lf 17114325151) (lf 17114325151)) (lf 663585) (lf 3424553)) (node (node (lf 118209782161559) (lf 8855392014166615818286) (lf 118209782161559) (lf 118209782161559)) (node (lf 114912455614661) (lf 13288128526) (lf 114912455614661) (lf 114912455614661)) (lf 132507191861423) (lf 3539297)) (node (node (lf 89464347826477860678582280) (lf 134151224172660) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16174948557) (lf 16375513138) (lf 16174948557) (lf 16174948557)) (lf 66528306077753) (lf 1116979577060089886)) (node (node (lf 1107989974287310998) (lf 1157562553255018518) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 8120901717) (lf 1056881) (lf 6346391615862070296604))) (node (node (node (lf 900812294652559497) (lf 9371783745845017919518) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1548473) (lf 1126035157578367094) (lf 1548473) (lf 1548473)) (lf 66528037642313) (lf 3359031)) (node (node (lf 50029859676187) (lf 9371846809433940754486) (lf 50029859676187) (lf 50029859676187)) (node (lf 8560262142083443753096) (lf 115458787917846) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9445818464107210014896) (lf 3375473)) (node (node (lf 11142328850567662002190) (lf 1107974028146950152) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 48933972369477) (lf 135253218738246) (lf 48933972369477) (lf 48933972369477)) (lf 69827243630683) (lf 6862891436130552741904)) (node (node (lf 12416622745) (lf 141303619682342) (lf 12416622745) (lf 12416622745)) (lf 51133398278171) (lf 3416479) (lf 8043537106642709839900))) (node (node (node (lf 1187857) (lf 9150368779262130241576) (lf 1187857) (lf 1187857)) (node (lf 46734143692805) (lf 130851011411976) (lf 46734143692805) (lf 46734143692805)) (lf 8255283307) (lf 3227975)) (node (node (lf 52228882915343) (lf 8043744288718243676218) (lf 52228882915343) (lf 52228882915343)) (node (lf 14832738501) (lf 14093533210) (lf 14832738501) (lf 14832738501)) (lf 1675407239156768852) (lf 3375481)) (node (node (lf 11879702697) (lf 141303619682316) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206597) (lf 137454792163436) (lf 134705007206597) (lf 134705007206597)) (lf 68727329366109) (lf 9372026932528314974224)) (node (node (lf 16778772667) (lf 15570575464) (lf 16778772667) (lf 16778772667)) (lf 8389369941) (lf 3457297) (lf 7527109337371195686940))) (node (node (node (lf 14228357272) (lf 7600878309163263246382) (lf 14228357272) (lf 14228357272)) (node (lf 1468220762355195970) (lf 13153894412) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 138554573168812) (lf 3342675)) (node (node (lf 1319057) (lf 9372026965513663807564) (lf 1319057) (lf 1319057)) (node (lf 16040714439) (lf 15972810790) (lf 16040714439) (lf 16040714439)) (lf 1684412239320891446) (lf 3539325)) (node (node (lf 1387172460931514421) (lf 141303216979982) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 119311441649815) (lf 9076689904751377694788) (lf 119311441649815) (lf 119311441649815)) (lf 69826975227999) (lf 9297870665461944008728)) (node (node (lf 4228341815) (lf 16778272890) (lf 4228341815) (lf 4228341815)) (lf 6376087583) (lf 3293467) (lf 9150566931048665137180)))) (node (node (node (node (lf 9740205152083120300036) (lf 8855256897381701435422) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1056831) (lf 1157555961688080488) (lf 1056831) (lf 1056831)) (lf 2105565) (lf 3391789)) (node (node (lf 117659959230615) (lf 9150666020136072118318) (lf 117659959230615) (lf 117659959230615)) (node (lf 128107132035271) (lf 15972810766) (lf 128107132035271) (lf 128107132035271)) (lf 131957436039342) (lf 3260771)) (node (node (lf 12416524425) (lf 88519812956168) (lf 12416524425) (lf 12416524425)) (node (lf 16174948497) (lf 115461874925636) (lf 16174948497) (lf 16174948497)) (lf 136905775554793) (lf 1144014369366392867)) (node (node (lf 3825655833) (lf 141302814277658) (lf 3825655833) (lf 3825655833)) (lf 8120901657) (lf 2105585) (lf 6862900449926877265948))) (node (node (node (lf 24740957921293) (lf 8043735266125826129950) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515697) (lf 945830694041518088) (lf 1515697) (lf 1515697)) (lf 1621357445551554600) (lf 3440961)) (node (node (lf 1270064576834289691) (lf 9150548930943806783542) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1794255) (lf 134150485868566) (lf 1794255) (lf 1794255)) (lf 2023669) (lf 3482023)) (node (node (lf 15973351599) (lf 270348) (lf 15973351599) (lf 15973351599)) (node (lf 64327135158341) (lf 130855977467986) (lf 64327135158341) (lf 64327135158341)) (lf 13946306041455445884986) (lf 6420178585559972954128)) (node (node (lf 16711622809) (lf 1318962) (lf 16711622809) (lf 16711622809)) (lf 67626072694811) (lf 3547567) (lf 6715398554930970476572))) (node (node (node (lf 44533509398537) (lf 9371864816135868874792) (lf 44533509398537) (lf 44533509398537)) (node (lf 11953868501719538221060) (lf 7748515291257270468616) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 68727060930667) (lf 3457353)) (node (node (lf 10738720918) (lf 9298140900131284402234) (lf 10738720918) (lf 10738720918)) (node (lf 130306960629957) (lf 16375513114) (lf 130306960629957) (lf 130306960629957)) (lf 16980549845) (lf 3473785)) (node (node (lf 16174686381) (lf 270350) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 135256305746036) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700) (lf 6862891440528599253016)) (node (node (lf 8389107771) (lf 15972810785) (lf 8389107771) (lf 8389107771)) (lf 8389369885) (lf 3227927) (lf 8043618171436002656284))) (node (node (node (lf 1237015) (lf 8043618181331607306286) (lf 1237015) (lf 1237015)) (node (lf 13826064583) (lf 15838576652) (lf 13826064583) (lf 13826064583)) (lf 1957999) (lf 3359063)) (node (node (lf 12081004712) (lf 9372081009808703979598) (lf 12081004712) (lf 12081004712)) (node (lf 5436465169) (lf 107756703334438) (lf 5436465169) (lf 5436465169)) (lf 16712130743) (lf 3441023)) (node (node (lf 1499191) (lf 141303753916430) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 8781596042767016542276) (lf 135804116164759) (lf 135804116164759)) (lf 115457138711704186097745982) (lf 8855256894083166552088)) (node (node (lf 4228309023) (lf 141302814277682) (lf 4228309023) (lf 4228309023)) (lf 8523604047) (lf 3473693) (lf 9372080982320913285148))))) (node (node (node (node (node (lf 4630585349) (lf 8043555122140730982430) (lf 4630585349) (lf 4630585349)) (node (lf 12819325103) (lf 1126007669787672644) (lf 12819325103) (lf 12819325103)) (lf 778321) (lf 3162407)) (node (node (lf 1252030385236410391) (lf 7600959373956556062766) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 57729259987013) (lf 945863679390810124) (lf 57729259987013) (lf 57729259987013)) (lf 62129856700463) (lf 3318163)) (node (node (lf 10846928735012546469922) (lf 9372063014101892137072) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5436416017) (lf 1108016358136594470) (lf 5436416017) (lf 5436416017)) (lf 17114783927) (lf 711654507528044572)) (node (node (lf 65424633258007) (lf 1044923634303172630) (lf 65424633258007) (lf 65424633258007)) (lf 1108004270018969750) (lf 1153061709118619838) (lf 8855401009271242670104))) (node (node (node (lf 110512261177481) (lf 7600896314765679738910) (lf 110512261177481) (lf 110512261177481)) (node (lf 1056817) (lf 1157559260491448428) (lf 1056817) (lf 1056817)) (lf 2105553) (lf 3162419)) (node (node (lf 10330573028833030774806) (lf 8043618184630142189620) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 114912455598217) (lf 945863679390810126) (lf 114912455598217) (lf 114912455598217)) (lf 111225898279995991998988336) (lf 3342697)) (node (node (lf 11068532865974057410572) (lf 945844441561317384) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1522266157712302146) (lf 135253084520516) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 9445854496202495295672) (lf 1135043453861691459)) (node (node (lf 3825541145) (lf 1318950) (lf 3825541145) (lf 3825541145)) (lf 14564368585) (lf 3227907) (lf 7895918118056491204636))) (node (node (node (lf 25840603766799) (lf 9150566932148176764958) (lf 25840603766799) (lf 25840603766799)) (node (lf 2105505) (lf 1098953083654029320) (lf 2105505) (lf 2105505)) (lf 136904835670185) (lf 3178821)) (node (node (lf 14832607389) (lf 9372080996614564446262) (lf 14832607389) (lf 14832607389)) (node (lf 59928551661581) (lf 8707745990788493377558) (lf 59928551661581) (lf 59928551661581)) (lf 2056403) (lf 3309941)) (node (node (lf 3288719377) (lf 108862456250380) (lf 3288719377) (lf 3288719377)) (node (lf 14564368595) (lf 130857453863016) (lf 14564368595) (lf 14564368595)) (lf 1144052860663316666) (lf 8043492064049366286352)) (node (node (lf 67624193450011) (lf 17248583748) (lf 67624193450011) (lf 67624193450011)) (lf 16846119123) (lf 3293449) (lf 6862999529118679597084))) (node (node (node (lf 936845490254913672) (lf 9371864818334892130348) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 13691846853) (lf 213004) (lf 13691846853) (lf 13691846853)) (lf 13429788193594314407980) (lf 3359055)) (node (node (lf 270367) (lf 9372080998813587701818) (lf 270367) (lf 270367)) (node (lf 61028197523471) (lf 945863679390810138) (lf 61028197523471) (lf 61028197523471)) (lf 136905641074869) (lf 3244411)) (node (node (lf 1378131176279400482) (lf 141300398063630) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 65426780905495) (lf 1071964470836232242) (lf 65426780905495) (lf 65426780905495)) (lf 9445872513900345131228) (lf 6641539518842936737816)) (node (node (lf 8389107741) (lf 17248977012) (lf 8389107741) (lf 8389107741)) (lf 16980353237) (lf 3408153) (lf 8043681221830785957916)))) (node (node (node (node (lf 40133315338245) (lf 8043564129339985739806) (lf 40133315338245) (lf 40133315338245)) (node (lf 17114325175) (lf 1157554859894734918) (lf 17114325175) (lf 17114325175)) (lf 1056857) (lf 3309863)) (node (node (lf 1252047979033116695) (lf 7822347324439237607470) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 57729259970569) (lf 311310) (lf 57729259970569) (lf 57729259970569)) (lf 13503584176538449985582) (lf 3473761)) (node (node (lf 1384489) (lf 10805583886) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 15570108466) (lf 16174948559) (lf 16174948559)) (lf 66528440393817) (lf 837756396606275614)) (node (node (lf 135802505322647) (lf 1098966829831716886) (lf 135802505322647) (lf 135802505322647)) (lf 8120901719) (lf 1056895) (lf 9372026936926361485336))) (node (node (node (lf 109962438246537) (lf 8855274911780210950174) (lf 109962438246537) (lf 109962438246537)) (node (lf 1564849) (lf 1108016361022341230) (lf 1564849) (lf 1564849)) (lf 876579) (lf 3326259)) (node (node (lf 119307280507017) (lf 8043618185729653817398) (lf 119307280507017) (lf 119307280507017)) (node (lf 8560262142083443769540) (lf 10066739222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507192074417) (lf 3211631)) (node (node (lf 1433647) (lf 1071945231127920648) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 129755660517446) (lf 14698602707) (lf 14698602707)) (lf 69827377979451) (lf 6715299469142098378768)) (node (node (lf 12416639145) (lf 115459526115366) (lf 12416639145) (lf 12416639145)) (lf 14564270233) (lf 3318163) (lf 9297870667660967264284))) (node (node (node (lf 1215997190170869775) (lf 9372080983420424912926) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 680003) (lf 115457848393736) (lf 680003) (lf 680003)) (lf 136355079848104) (lf 3342661)) (node (node (lf 34636696870935) (lf 8855364999165921312826) (lf 34636696870935) (lf 34636696870935)) (node (lf 100344827939109294114897932) (lf 409626) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727597867061) (lf 3277175)) (node (node (lf 7583703081) (lf 141303082745868) (lf 7583703081) (lf 7583703081)) (node (lf 16443416787) (lf 130857722298476) (lf 16443416787) (lf 16443416787)) (lf 68727732084797) (lf 8043618164838932889616)) (node (node (lf 137451705696443) (lf 14094180434) (lf 137451705696443) (lf 137451705696443)) (lf 6241869901) (lf 3375377) (lf 8043600157037493141532))) (node (node (node (lf 14295670937) (lf 8855247898978539700270) (lf 14295670937) (lf 14295670937)) (node (lf 47834058006599) (lf 108856349081612) (lf 47834058006599) (lf 47834058006599)) (lf 132507057627309) (lf 3227987)) (node (node (lf 1319071) (lf 9372026963314640552008) (lf 1319071) (lf 1319071)) (node (lf 100949364644900102929432590) (lf 14093533222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69827109511255) (lf 3441021)) (node (node (lf 64325255864371) (lf 141302814277646) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415315) (lf 8560181070686570725444) (lf 135804250415315) (lf 135804250415315)) (lf 2089087) (lf 8043492068447412797464)) (node (node (lf 12684992669) (lf 17248993398) (lf 12684992669) (lf 12684992669)) (lf 6376087639) (lf 3522841) (lf 8043735265026314502172)))) (node (node (node (node (lf 40134926082057) (lf 6863008537417445982238) (lf 40134926082057) (lf 40134926082057)) (node (lf 516157) (lf 1126015366369067090) (lf 516157) (lf 516157)) (lf 106390194915959185433296928) (lf 3457321)) (node (node (lf 118209782210711) (lf 9371900848231422787630) (lf 118209782210711) (lf 118209782210711)) (node (lf 119310502125765) (lf 14093533198) (lf 119310502125765) (lf 119310502125765)) (lf 140203773255855) (lf 3162467)) (node (node (lf 10920940896786848227336) (lf 137449759055994) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 14027432081) (lf 16509747250) (lf 14027432081) (lf 14027432081)) (lf 113643749955258445950812216) (lf 1134993975838007326)) (node (node (lf 135252279746710) (lf 270362) (lf 135252279746710) (lf 135252279746710)) (lf 5973385241) (lf 2105599) (lf 6420178592157042720796))) (node (node (node (lf 15944059559941) (lf 8043681222930297585694) (lf 15944059559941) (lf 15944059559941)) (node (lf 1548465) (lf 675614712372756488) (lf 1548465) (lf 1548465)) (lf 66528037642281) (lf 3350935)) (node (node (lf 50031738724379) (lf 9371864823832450269238) (lf 50031738724379) (lf 50031738724379)) (node (lf 14698537165) (lf 127553416003606) (lf 14698537165) (lf 14698537165)) (lf 9445818464107209818288) (lf 3408241)) (node (node (lf 91277957943850287122137102) (lf 1125988426656464904) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610195) (lf 137452242026566) (lf 64327403610195) (lf 64327403610195)) (lf 69827243630651) (lf 7379400270195359711248)) (node (node (lf 16711622837) (lf 137449758998566) (lf 16711622837) (lf 16711622837)) (lf 67626206978075) (lf 3449251) (lf 6862963500321660567580))) (node (node (node (lf 9346855575561) (lf 7896026211044618059816) (lf 9346855575561) (lf 9346855575561)) (node (lf 46734412128261) (lf 134149546344456) (lf 46734412128261) (lf 46734412128261)) (lf 8255299691) (lf 3260743)) (node (node (lf 52231030431771) (lf 9371909862027747311674) (lf 52231030431771) (lf 52231030431771)) (node (lf 15906480325) (lf 15570108442) (lf 15906480325) (lf 15906480325)) (lf 1675407239156768820) (lf 3408249)) (node (node (lf 16174686383) (lf 135250735710220) (lf 16174686383) (lf 16174686383)) (node (lf 14832804037) (lf 134156391448686) (lf 14832804037) (lf 14832804037)) (lf 68727329366077) (lf 9372080975723843518480)) (node (node (lf 4094124085) (lf 17248878696) (lf 4094124085) (lf 4094124085)) (lf 6241820701) (lf 3490065) (lf 7600896313666168111132))) (node (node (node (lf 116560313417880) (lf 7896026214343152943150) (lf 116560313417880) (lf 116560313417880)) (node (lf 1468220762757849154) (lf 13288128524) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 131957301805228) (lf 3391829)) (node (node (lf 319523) (lf 9372062994310682837068) (lf 319523) (lf 319523)) (node (lf 130855844044998) (lf 16375513126) (lf 130855844044998) (lf 130855844044998)) (lf 1684415537855774774) (lf 3359103)) (node (node (lf 1515701) (lf 134151224066062) (lf 1515701) (lf 1515701)) (node (lf 135804250415255) (lf 9224263857341322543172) (lf 135804250415255) (lf 135804250415255)) (lf 115457138711704186634747998) (lf 6715371531134182948888)) (node (node (lf 4228341807) (lf 17249026170) (lf 4228341807) (lf 4228341807)) (lf 6376054863) (lf 3375389) (lf 9298140883638609985564)))) (node (node (node (node (lf 9740205152083657170948) (lf 9150404802561591132190) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 499769) (lf 1157559260223012968) (lf 499769) (lf 499769)) (lf 1810593) (lf 3506477)) (node (node (lf 963870386419859607) (lf 9298239972726016966702) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 114912455614601) (lf 16375513102) (lf 114912455614601) (lf 114912455614601)) (lf 1144046262788145326) (lf 3309923)) (node (node (lf 15637881001) (lf 725162012505718792) (lf 15637881001) (lf 15637881001)) (node (lf 1728595) (lf 127556503011396) (lf 1728595) (lf 1728595)) (lf 9445854497302812360920) (lf 1144014369366499382)) (node (node (lf 8120639543) (lf 130852689133594) (lf 8120639543) (lf 8120639543)) (lf 14564384981) (lf 3162371) (lf 7379409283991684235292))) (node (node (node (lf 42333143965709) (lf 8043744273325080887326) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515681) (lf 9126920200) (lf 1515681) (lf 1515681)) (lf 1621361843598065704) (lf 3473729)) (node (node (lf 33537051025421) (lf 9371909859828724056118) (lf 33537051025421) (lf 33537051025421)) (node (lf 14631420108) (lf 135249997512726) (lf 14631420108) (lf 14631420108)) (lf 2056437) (lf 3506545)) (node (node (lf 130854635831471) (lf 1318924) (lf 130854635831471) (lf 130854635831471)) (node (lf 64327403610181) (lf 134154512400466) (lf 64327403610181) (lf 64327403610181)) (lf 13946297033705294348346) (lf 6862900443329807499280)) (node (node (lf 33539064487963) (lf 2105394) (lf 33539064487963) (lf 33539064487963)) (lf 12765696389844770185298) (lf 3383707) (lf 6862972507520915324956))) (node (node (node (lf 82209907429036952849072140) (lf 9372026945722454507560) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11953868503918561476612) (lf 114700) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 68727060930637) (lf 3490121)) (node (node (lf 104464343359638) (lf 9371927876426256826426) (lf 104464343359638) (lf 104464343359638)) (node (lf 1062970472298815684) (lf 16509747226) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16980549813) (lf 3506553)) (node (node (lf 11879653521) (lf 1318926) (lf 11879653521) (lf 11879653521)) (node (lf 65427317907539) (lf 137455329034356) (lf 65427317907539) (lf 65427317907539)) (lf 114852675792889672121417788) (lf 7895909108658213191704)) (node (node (lf 4094074909) (lf 15973228654) (lf 4094074909) (lf 4094074909)) (lf 14832853205) (lf 3277079) (lf 8855274910680699322396))) (node (node (node (lf 30238650343447) (lf 8855274920576303972398) (lf 30238650343447) (lf 30238650343447)) (node (lf 14362935495) (lf 15972810764) (lf 14362935495) (lf 14362935495)) (lf 69826572574827) (lf 3424599)) (node (node (lf 1409192) (lf 9372026969911710318676) (lf 1409192) (lf 1409192)) (node (lf 5436448841) (lf 108856349179942) (lf 5436448841) (lf 5436448841)) (lf 140204444672215) (lf 3473791)) (node (node (lf 31339772796967) (lf 137449758998542) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 9002956971651933814852) (lf 135804116066455) (lf 135804116066455)) (lf 115457138711701987074490430) (lf 9150404799263056248856)) (node (node (lf 8523341879) (lf 141303082745906) (lf 8523341879) (lf 8523341879)) (lf 6375989279) (lf 3490077) (lf 6862945487022662680606))))) (node (node (node (node (node (lf 4630618117) (lf 6715398556030482104350) (lf 4630618117) (lf 4630618117)) (node (lf 12819325087) (lf 945864784204152902) (lf 12819325087) (lf 12819325087)) (lf 761945) (lf 3211559)) (node (node (lf 1252047977422454807) (lf 8855337970971087274030) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 40136939708425) (lf 1108019656671526924) (lf 40136939708425) (lf 40136939708425)) (lf 69826438324303) (lf 3375457)) (node (node (lf 1324083581899038754) (lf 9372081028500401651824) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 7583965201) (lf 13153894450) (lf 7583965201) (lf 7583965201)) (lf 16577650871) (lf 837755297094647836)) (node (node (lf 65424633159703) (lf 1157552657650221078) (lf 65424633159703) (lf 65424633159703)) (lf 1108003719927611542) (lf 1153061709118554302) (lf 9150548914451132366872))) (node (node (node (lf 110512261243017) (lf 7822257243650597011486) (lf 110512261243017) (lf 110512261243017)) (node (lf 96718788214909369626001440) (lf 1108015261510713452) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1712289) (lf 3195187)) (node (node (lf 84628054252200188107210760) (lf 9371864822732938641460) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 128107668906181) (lf 10066542614) (lf 128107668906181) (lf 128107668906181)) (lf 111225898279995991730552880) (lf 3359083)) (node (node (lf 15906250925) (lf 1044923633363648520) (lf 15906250925) (lf 15906250925)) (node (lf 1522266157846519874) (lf 137452107808836) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 2056315) (lf 1144052852273938499)) (node (node (lf 8120639529) (lf 1056806) (lf 8120639529) (lf 8120639529)) (lf 16711885013) (lf 3252619) (lf 8043492070646436053020))) (node (node (node (lf 43432789811215) (lf 9298140884738121613342) (lf 43432789811215) (lf 43432789811215)) (node (lf 9445588753034933305504) (lf 9127215112) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136355549880520) (lf 3195205)) (node (node (lf 120958896832669) (lf 8043681238323460374586) (lf 120958896832669) (lf 120958896832669)) (node (lf 12249124504285802504260) (lf 9002893895968383074326) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 137455464251602) (lf 3162487)) (node (node (lf 3288702993) (lf 115459526115340) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785989) (lf 134155988795496) (lf 121510330785989) (lf 121510330785989)) (lf 2072701) (lf 8855220860888101011472)) (node (node (lf 67623924949019) (lf 13288128545) (lf 67623924949019) (lf 67623924949019)) (lf 137453719216338) (lf 3326217) (lf 8043591149838238384156))) (node (node (node (lf 936845490254913672) (lf 9298140892434703007788) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 14228717765) (lf 311308) (lf 14228717765) (lf 14228717765)) (lf 13429788191944845393964) (lf 3457359)) (node (node (lf 270365) (lf 9371864833728054919240) (lf 270365) (lf 270365)) (node (lf 61029271330831) (lf 409638) (lf 61029271330831) (lf 61029271330831)) (lf 139104664330421) (lf 3375485)) (node (node (lf 1378133375302656034) (lf 108862456250382) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 103367511432038939215151126) (lf 1107993268392067122) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513900345000124) (lf 6862900447727854010392)) (node (node (lf 12685058221) (lf 16509747233) (lf 12685058221) (lf 12685058221)) (lf 14832803997) (lf 3424537) (lf 8043699236229295472668)))) (node (node (node (node (lf 40133852209157) (lf 8855220868584682405918) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819226783) (lf 1157554860700041298) (lf 12819226783) (lf 12819226783)) (lf 729121) (lf 3326247)) (node (node (lf 100615985504407) (lf 9298086850338686091310) (lf 100615985504407) (lf 100615985504407)) (node (lf 99135754527527676485877768) (lf 409614) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140203907735759) (lf 3490145)) (node (node (lf 57727649128487) (lf 141302814277665) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448465) (lf 15838576690) (lf 14027448465) (lf 14027448465)) (lf 66528440393785) (lf 954849988058832926)) (node (node (lf 104465954168982) (lf 1157559254720086038) (lf 104465954168982) (lf 104465954168982)) (lf 5973401625) (lf 1056893) (lf 9372080980121890029592))) (node (node (node (lf 109962438312073) (lf 9150422816960100646942) (lf 109962438312073) (lf 109962438312073)) (node (lf 1564833) (lf 1157560360137310318) (lf 1564833) (lf 1564833)) (lf 194620672196642) (lf 3391797)) (node (node (lf 7969822190145161576584) (lf 9297996782744185028662) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7969930299079227113608) (lf 107762206408726) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507191877809) (lf 3244399)) (node (node (lf 26941189316623) (lf 1098966828892192776) (lf 26941189316623) (lf 26941189316623)) (node (lf 119861130461395) (lf 130855172161606) (lf 119861130461395) (lf 119861130461395)) (lf 68727732002875) (lf 7895891089861657165840)) (node (node (lf 16711622839) (lf 141302814277670) (lf 16711622839) (lf 16711622839)) (lf 16711884953) (lf 3326211) (lf 9371657643955939688476))) (node (node (node (lf 1216014782356914191) (lf 7379481348182792060968) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1613893) (lf 127552476479496) (lf 1613893) (lf 1613893)) (lf 1117024664621220008) (lf 3162439)) (node (node (lf 52228882915351) (lf 9371873833230728282170) (lf 52228882915351) (lf 52228882915351)) (node (lf 14027432133) (lf 13153894426) (lf 14027432133) (lf 14027432133)) (lf 66528305913909) (lf 3309943)) (node (node (lf 7583703057) (lf 130852689133580) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771141) (lf 134156257230956) (lf 134704738771141) (lf 134704738771141)) (lf 68727732019293) (lf 8043681215233716191248)) (node (node (lf 137451705696443) (lf 17248698450) (lf 137451705696443) (lf 137451705696443)) (lf 8389369947) (lf 3408145) (lf 9371765730346996776988))) (node (node (node (lf 14295670941) (lf 9371756733043346669614) (lf 14295670941) (lf 14295670941)) (node (lf 12027664488512367419458) (lf 134148203528204) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 139104127393965) (lf 3277139)) (node (node (lf 1319069) (lf 9372081006510169096264) (lf 1319069) (lf 1319069)) (node (lf 14027448519) (lf 15570108454) (lf 14027448519) (lf 14027448519)) (lf 69827109511223) (lf 3473789)) (node (node (lf 64325524299827) (lf 129753177489422) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441748119) (lf 8707755023276515573828) (lf 119311441748119) (lf 119311441748119)) (lf 69827243729007) (lf 8855148807692109463576)) (node (node (lf 16980091053) (lf 16778215457) (lf 16980091053) (lf 16980091053)) (lf 6376087631) (lf 3244315) (lf 8043744272225569259548)))) (node (node (node (node (lf 9740061028098951421956) (lf 7896026205547059920926) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 516153) (lf 1157554862176436328) (lf 516153) (lf 516153)) (lf 1810649) (lf 3506473)) (node (node (lf 100066162573463) (lf 8855419035764380090414) (lf 100066162573463) (lf 100066162573463)) (node (lf 128106595147973) (lf 15570108430) (lf 128106595147973) (lf 128106595147973)) (lf 139654084813006) (lf 3195235)) (node (node (lf 11879653513) (lf 88519812939784) (lf 11879653513) (lf 11879653513)) (node (lf 16174948553) (lf 16778215474) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445145505848) (lf 837765192699297838)) (node (node (lf 1107989974287310998) (lf 1318938) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 8120901705) (lf 2105597) (lf 6641539521041959993372))) (node (node (node (lf 24740152582149) (lf 8043699237328807100446) (lf 24740152582149) (lf 24740152582149)) (node (lf 1548449) (lf 74769340923912) (lf 1548449) (lf 1548449)) (lf 62129453998121) (lf 3375425)) (node (node (lf 50031738740763) (lf 9371900852629469298742) (lf 50031738740763) (lf 50031738740763)) (node (lf 1695949) (lf 129752439291926) (lf 1695949) (lf 1695949)) (lf 9445818464106941382832) (lf 3441009)) (node (node (lf 12752126127) (lf 10804838412) (lf 12752126127) (lf 12752126127)) (node (lf 51132995625029) (lf 127557442535506) (lf 51132995625029) (lf 51132995625029)) (lf 69827243499579) (lf 7600761199080276983824)) (node (node (lf 12416524441) (lf 141304022384678) (lf 12416524441) (lf 12416524441)) (lf 52232909905947) (lf 3482023) (lf 8043555121041219354652))) (node (node (node (lf 44531361898509) (lf 9371765736944066543656) (lf 44531361898509) (lf 44531361898509)) (node (lf 97926090784102505085681668) (lf 135249057988616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1630370142700273771) (lf 3293511)) (node (node (lf 52231030431767) (lf 8855419042361449857082) (lf 52231030431767) (lf 52231030431767)) (node (lf 15906611405) (lf 15838576666) (lf 15906611405) (lf 15906611405)) (lf 1675405039931916340) (lf 3424633)) (node (node (lf 11879686313) (lf 17247191054) (lf 11879686313) (lf 11879686313)) (node (lf 16443416773) (lf 135255903092846) (lf 16443416773) (lf 16443416773)) (lf 114852675792889672658419804) (lf 5829873772398985314328)) (node (node (lf 4094124077) (lf 15839010924) (lf 4094124077) (lf 4094124077)) (lf 8389369933) (lf 3522833) (lf 7822257242551085383708))) (node (node (node (lf 14228553880) (lf 9297978763947629002798) (lf 14228553880) (lf 14228553880)) (node (lf 118211393167559) (lf 14093533196) (lf 118211393167559) (lf 118211393167559)) (lf 1135039063399170220) (lf 3424597)) (node (node (lf 417827) (lf 9372081008709192351820) (lf 417827) (lf 417827)) (node (lf 5436465229) (lf 16509747238) (lf 5436465229) (lf 5436465229)) (lf 17114800375) (lf 3383707)) (node (node (lf 1548469) (lf 141303619682318) (lf 1548469) (lf 1548469)) (node (lf 135804116164807) (lf 8560235113882099269700) (lf 135804116164807) (lf 135804116164807)) (lf 115457138711704186634747966) (lf 7895990173451506008088)) (node (node (lf 4228341791) (lf 108862456250418) (lf 4228341791) (lf 4228341791)) (lf 8523604055) (lf 3391773) (lf 9371927859933582409756)))) (node (node (node (node (lf 9740205152083657228297) (lf 9371765731446508404766) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 499761) (lf 1108013062487457896) (lf 499761) (lf 499761)) (lf 1777873) (lf 3522861)) (node (node (lf 117659959279767) (lf 9372062977818008420398) (lf 117659959279767) (lf 117659959279767)) (node (lf 128107668906183) (lf 16509747214) (lf 128107668906183) (lf 128107668906183)) (lf 139654017433774) (lf 3342691)) (node (node (lf 15637749897) (lf 9127075848) (lf 15637749897) (lf 15637749897)) (node (lf 50033618231379) (lf 129755526299716) (lf 50033618231379) (lf 50033618231379)) (lf 9445854497302812360888) (lf 981886979388497978)) (node (node (lf 3825639465) (lf 141303619682330) (lf 3825639465) (lf 3825639465)) (lf 14564384969) (lf 3187075) (lf 7526983236581629083676))) (node (node (node (lf 42334217707533) (lf 8855401012569777553438) (lf 42334217707533) (lf 42334217707533)) (node (lf 2105529) (lf 9127018504) (lf 2105529) (lf 2105529)) (lf 136905372803273) (lf 3506497)) (node (node (lf 51129237069837) (lf 9298140897932261146678) (lf 51129237069837) (lf 51129237069837)) (node (lf 1679437) (lf 137449020801046) (lf 1679437) (lf 1679437)) (lf 2007251) (lf 3539313)) (node (node (lf 130854635831471) (lf 2105356) (lf 130854635831471) (lf 130854635831471)) (node (lf 12544308438262711230546) (lf 135254024044626) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 17114833147) (lf 7379409277394614468624)) (node (node (lf 67624059232307) (lf 13153894433) (lf 67624059232307) (lf 67624059232307)) (lf 12765696389844770185242) (lf 3178761) (lf 8043564128240474112028))) (node (node (node (lf 82209907429036952849072136) (lf 9372080988917983051816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 117111747322053) (lf 129749619949580) (lf 117111747322053) (lf 117111747322053)) (lf 68727060930605) (lf 3391821)) (node (node (lf 12751995039) (lf 9298239979323086733370) (lf 12751995039) (lf 12751995039)) (node (lf 1695823) (lf 16778215450) (lf 1695823) (lf 1695823)) (lf 16443416757) (lf 3539321)) (node (node (lf 16174686377) (lf 2105358) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003847) (lf 137455463252086) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792886373586534460) (lf 8043483061248158040088)) (node (node (lf 8389107765) (lf 17248927854) (lf 8389107765) (lf 8389107765)) (lf 14832853197) (lf 3293463) (lf 9150422815860589019164))) (node (node (node (lf 47830836387863) (lf 9150422825756193669166) (lf 47830836387863) (lf 47830836387863)) (node (lf 14362984647) (lf 16375513100) (lf 14362984647) (lf 14362984647)) (lf 62129856929871) (lf 3539287)) (node (node (lf 1474728) (lf 9372026971011221946454) (lf 1474728) (lf 1474728)) (node (lf 7583965261) (lf 1071964470836232230) (lf 7583965261) (lf 7583965261)) (lf 140204444672183) (lf 3506559)) (node (node (lf 34638307680295) (lf 141304022384654) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108004270019068102) (lf 9076743947946906239044) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 140204578889967) (lf 9371765728147973521432)) (node (node (lf 4228243487) (lf 141304022384690) (lf 4228243487) (lf 4228243487)) (lf 8523603999) (lf 3359007) (lf 8043537107742221467678))))))
set_option maxRecDepth 524288 in
private def p24013 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102c1cd877f004e045442b4c379726193a488c1a70352215c013877e881701a44958a17055616542cd88c1185a0bfc35b85b50dae179c48885991186165c462858b0a32145c266840b1146029c61b42ff80d216542cd88c10b16109420d84a905fe30d616e88b4985b05340a78857004a1d2a205c07b09d601a42ca8421142e0a84506838506ca22f21aec0690b2a166c4608597118a097c45a845d12560aac50b432b8a4e073a034c35d08b216542cc88c30b3623042cb88c50b16108420d8471065601a4203840b071a0e4c1cb839b117a22dc459877f04be0d64264806b0f9e079425d855f07061ba405585b3186a1ad43a5814f095101a6195859b0b2e11c42ca859911862314210841b00d2132426588b705aa0d62034c35d08b216542cc88c30b3623042cb88c50b161094122824300d21f3c1ed81e50826157c11081a703521ba442b877f0b661ad42548303060e22cc3a5802700cd01a62cd835d08b216542cc88c31182162c61685190daa1b5c36e85b30b6a16e437486b70bd601a43bf80e90152002461a874b1867053c18384a880d3165c2ca88c50b1601ac03488b711460f4c618c1df0abd30b60d481a30efe01a4451441383ca0f6c28c855f0daa0cfe37586e8865716542cc88c3185a215c0d3831d0b2e0d74462858b067e22dc618832b0a3213344518413186630d43a58011186f01b43bf4c35884a091412180669867166c2cc84491251104e2ca859b118205342cc88c3034e0d7422c858b0012045430986150b6a16dc35b85e90952104c1818307015222cc3a580230efd0cae2c585970b2a23142cc88c306ba0c746168857034e0cfc45b838d065622f2618c5950b3623040a685991186069c1ae84590b16109412282430dae1b6c2da85b70d6e18542548115060e0024033874a867f132c1c983d30a320cfc60086d4985f16642cd84488c971a143254c2d8b36165c23985950b32230c46284bf18590d761ae84bf185d30b607c8c2c985f16542cc88c30b2e166c460843510ae11cc07c85950b32230c2cb88c5185b30b445145ed8b2a1664461859b118210cc459843510ae009c07c807689bf16ec2f6435d86ba16542cd88c10b32230c21988b3086a215c22c8597118a162c239847101f2228c26681df09be093c12f88b707260f4c2af86ed0b6a19dc1a044df8b2a1664461859b118210cc459843510ae10c4212842108360d64159802700ed0d762cd84590b2e11c415f8bbd0b2a1664461859b118210cc459843510ae109421884210566009c3bf839b035200943a580eb001213242cb88c50b16106c122823906ba137c45181df015217942d986e90abe0f6c363c0c70f9d0d762ca859911860e6c0d4859b11820c1c0a780eb099210cc2cb88c50e3a162c45b83d3015217942f385eb0b6616d42dc86750ba21a2c36e8341067e018420a8515000e09641ae84f50c8a1b843634c2d899a2792615c0b50a622682614c3270cdf000433786b10b512f4600d86058c0a16fe37085be8c1f183c5e88272974f06045d34c2786f209fa612c3e1018d1ee6220852483c7078c0ed81d70f71078e3da81e30fc1308e603863a982f0c4460b4c05980a030a605c5951815308611880de983f10542bc86f50d0d3076317817298370d5c03b4c1982a204aa60bc25f055d30561d282688973166c18b84b894d306140c38a689827166c25c4c1187ba0f7c1344c0f8c72089a606c4a309152ffe5ff82269817126417a4c098b761a4a603c5b50dad301620a85f70dd61a2230dc6eb0c35300e07783eb018d300637586748d1f16e434784148cc71a443314bff8c6e1bd637b86f48bb31b8c2ec4bfd8dd618ba336c0bb0cda17be36585ee97f7071c5834bf987260d025fbc4450a491dce3b984cd0ee118c606181730bf21b643184bf584be0aca5f9c9bd1376091a4d2c9a51352091a5e2cbc50bb12fc607883ad015d2fbe07880ae8c0f2f1430346538b96194a5f6c1e517d1172e36585ca97d70d2c594457d8b1a15f25f4c58f07b6089c061863917cf1bac2fb4be58b26129c5f1c2270d721aec31e4be18d961b925efc29704f12f7637b867a8ccb1bdc33246ab8dc21aaa5edc17902012f665d881068d2f1a5c21745dd8d6217725ebc13112bd2f5621282450486018a5e6cbcd04e1195e34286568b4b16940004b97972e17ba2d6c0010b5716b42d545b18b62183a5e9c60f04ea2f462d886588b47168c125865104e92f261268bc88b931b8c2e44bcf86f2027a5d3c0f5174e042a5d2c0f503062e945cf4bcd8cae1a143064bcb8b36165424b4bc984ea0c9c5e3c651178b1b8c3354bc384ba2f06322859f0b3b16740004b9f81ea2e7a5dfc9e5067627125dec59b0b2e2eba192c24d06492eee5c98668975303d45d446718d0a19c234dc69b085d2ee612684d1176f10bc192869b8d362ed6358866e97670a5c2234bb1885e181c3718696975f0b542384bad849a0c9c0b48bab8ce21a143154ba98262042a5ccc42f173205a25d3c6070b46189c0b44ba582162e8e5c686269743059431385a30c0e04225cfc18302d12e7634d842e97370d2c03c4b998d3618a63588628972f1b2c2d24b95869609a25c9c6e10c892e4634b8b8f8dc619422d3c5a70d331a642174b8d8dc6181a5c5c0f513512e2622889d8970f03d40854b8581ee0592190c24d0641) (ReplayFast.packedGroup 6 0x3e416e88a908b222ca02cc0e70185015e2ca859b01ce166448285e500ae1e341cd81a90149015e02b88f3131d015e2ca859b084a091412180570ea602ac03340578b2a16642cd8905012223fc1c686890c02165c48383db01ce162c0498217033a01a404780ab10960fe420a80d900b2015c48c40938daa16542cd863111521664482809111fe0e3404986390b2e241c0f280e70b1608e4118822711e614542788069011e212c0fb81c911c1024e2cd859513f902462ca859b0c6222a431c8597120e07940738599120a162c212824504860244049884b00d206740fd82270156019c3a989fd8296051c42e80f910d118c62ca85990b3624142f289fd0f1a18c42cb85950b36241c2cc8905099a280c4c7c98f11ce0592501c5950b36109412282430156019c3a9803d11ce0522318c5950b32166c48281a30b2e241c26681e507b618c24fec1a301ce0e6c05249d58bd2185635d861490c303a443049b1844e029c31d89578db2179a498c63b044d24ae61182269253166c2ca842518161272205c0e9081523d62f386d90ba123ce2cb85950b36241c2cc89050996133447e806d115118ce37b863291e30f1c293855a91cf166c2ca842508360914121823905720adc4818063018e308447c87530ff2212c02380b312ad230e05486dd11831a442f548b7938a272414289d4916b079406148b3899a30c2453c5b901d217ac05448a38bfe1a1a432c4150ba7179c36c868a8b6f16dc2e945ff8dee17fa430c0a90bda030a42dc4f50c4e1b2637186c88b5316a40004857847e08c425d81908f9f03d45d044638156026a230c59b0b2e16542318461120d1c6e4fe8a29047e08c438d416582ca1f3a3f4c17901fd1f3e121823902f204ac08047518b32165c2ca890909e22402230c46110d5118e2cd859508c51d2e2cd8599089e1654482878d10ba23b421c80151251118e22e846310d11c761ab82688baf0aac13245bb8b76175a137c26f0cb72e44217463181ce18c20a4c165048608e409581488c4b0e6c0544149829216542cd88f302ca165c47b886508be2f6c51241498b2a166447a859b11e6196c21988e7086a216c34a875102ca165c47b84cd0996229c47880f910ca05243124695884a0914121802500cd196e0b285990b2a23d42cb88f70b3623cc32d88a70e3a1d2c07c869510ca1fa422f8a2500de132c478474b82ca090c11c812b01f91c762ca865b02f2229a34ac5950cb6229c34a81650b2e23dc2cd88f3084a091412180f9023e219403381490ea1196e0b285990b2a23d42cb88f7047e08c4266865b144a27f425d8a290e371b1c4d8465b8b2a165c47b81650b3623cc12182390cb51b1e0c886b7830601a234ac23902ca090c2ca859b11e6165c47b8a170cb7117c09588648c8b1a54217462580de1fa22f6c5f70dd6179217fc5b70d7105962cb859b08e1052622f803b1299035e35d865a80d316542cd88c102ca22cc1818599118610cc2cb88c50bda218422f858b029212a435c85b70d1a18f435b85b50bce18940348a25099a228c322877f035203a417f839700de029406b87ce8c8b0bfc2ca859b118216644618165116610cc1cb8597118a162c322806d1146077c0d185190daa16cc60e464585fe16542cc88c30b2e231426686448c4b166c2cc8165088e16542cd88c10b32230c0b288b3086601a42cb88c5084a106c50b845d116a189416e464580da228a312c35705ff05941338595116e106c21280690b2a165c462859b1182059445982ff1869167e2cd8599088d0bfe22e8251140505962ca8165116a0bfc0048425048a090c03386c70e95059617f800900d216642cb84250842215c4958a2502ca10c4159825f02f213a20b2c85700d224ac51282bf084a106c50b891105fe0a0403485950e361c742cc8597084213a40b584bb097e28a450789fd02ca18942cf86451262280c14b8a0d06fe0d7c45e4931800a0962495c0690b2a16644618597118a109420d84cb116e244612f82dc90af165c2ca88c50b36230422f88610bdb01a4121823902550bfe03485950b32230c2cd88c10b2e2314212842105fe10c421a88570bda24ac159845f08ba218445a80f904be228c27484cd126117b62ca859b1182166446182ff086a215c012874b0bda1b1c45a46d78b66197c16546c78b2a166c4608597118a117403482430472253401f812b10c117b62ca859b1182166446182ff086a215c012874b00d2109420d824504720b7412f86d70bda218401d86c68daf165c2ca88c50b32230c45b84cb00d2166c460894d12a6117c27480f910c1102e030835d8ba216d42f380a881af01ec2cb8595118a162c122823107b6079420a822701ae037440f42ff80d216542cd88c10b2e2314212841b05fe117445a86d708160d7416e46d78b2a166c4608597118a117c43085991186069c0d1885701f2228a205c5950b32230c45b8597118a132c2cd88c105fe117c430840b125224c427480f90891102e2ca8599118622dc1c98597118a132c2c585190db616dc30a859b11820bfc22e88b508be21840348425083630b416e82ab143a045427480f910ad0bfe03485950b32230c2cd88c10b2e23142c5892b142e0aac61682ff0d6e16d436b8911081622dc26583930a31102e2ca8599118601a44958911142e0aac2cd88c1185a0bfc35b85b50c26)) (q (ReplayFast.packedGroup 6 0x14462ca8597060616644848043071a10d442f80270f1e1d5407580210532113c0a680090b16090c11885130a2202a420585eb0bce1a4436c86bd0ba2017c16484a508f604fc450813113510b262cb8595084a106c22c82c905ba1fec01e88f6871b16542cb875501d60c0c227814d0012166448480430b160e3423d84a70d721afc35d86430bd218641cb885f004e1e3c0d48624872f069c08a438d80420c0c1508a1b12da165c2ca824304620e344d743038012008413585970b2a166448480430b16090c11888ef060610cc1cb828f0cba1a4435e859f12da2f543aa814f094e26bc1c9c47b071b04c42ea40218b2a165c2128243048a00840328755046217dc09b89288043165c2ca85991212010c0048021086610d4477885f029a009c012878f0eaa06a41cd8307081616542cb80430b322424010843311de10d442f80250eaa009c212842108620ab40a680090bee11ec02183070b2e16542cc89090f1e0e6c0d480e90b1602a42f586910d7a129416487fb071a00f443588f701f2097c03b42c9848a106c11c80c68043165c2ca8599121200841c98021059216542cb8bd50eaa03ac00485b30d2217ac2cc89090bfa217c01386250f1d17f60868c2e8b6716542cb8bd50eaa0084227814d0086162c35e84a708f617da227c5970b2a010c12284250486113a164c021029a010c2cb85950b160914212824312da28242fe82c9094e113e18380630ea90b2600485970b2a1ae435d82c90f1e02ac30042c98bd21b6c4878a090b2e16542cc89090b1610840d4839b0a2e029c275836500f616ca0a6c0430b2e16540a6814f10be00943aa40218b2e1654010844f059117f62cb8595084a11ec17282f511f517de2128243046217da227c0a1048a10941218063005500862cb859511de0024122823101c22134010878f0b3e17f44c340218b2e1654118824501c221342cd85990c02113c010875512be165c2ca82430462011409b88a08c03165c2ca8231048a0384426896d130e032c4cd45fd81ca165c2ca859912120e5c02184330b1610840d4807f12020e1427588c30a2d17de17a813f0b79175609f88a08b7b165c2ca88fb0086228424285970b2a23ec2cd88a1093a01244b945b98d2217522dac14f060e01722d9c38512010e4e0d381a910be009c3c742c981561e3a0b2c35704cd03060b285970b2a091420d823904620ae40e480df018e239406087fa82930f6c45a82c90abd014e2cd859700a605221c6c0430b2e165422f803b0ff50cae14c826485931bc4128c6910bf9024604887f70fc602dc3d74091812220cc05988dc833b26644fa81c7137903062ca80911331024e5f184a8812302d40588848811f16543e185970b2a228444c8c2b1105019e05a89a080af0a6401540438472106c12285950b36010c06387f880a711dc230894c8087166c2ca8053120616542cd8231008601ec12280dd10960fcc0598597120e07941ed80e7047203042fa85bd0d020efc2938531039a2382029c5970b2a166c48381e507b6039c02b80670f1a23cc060899f0bfa16e4378805280cf015c2ca859b0462010c03d824501ba212c2cb89070b322414210807f00fa23fc0348067011e23f2033c1a9073607941ed80e70b1608fc11884cb018217dc033819280af16542cd8231008601ec12280dd109608e406780b111c2024447e832b00ad02462ca859b0462010c03d824501ba212c048878d019623cc15c816512ed02462ca859b0462010c03d824501ba212c210807f00fa23fc034808f8652141c1c140678b6613ac36a851480af165c2ca859b120e07941ed80e70b3224142c58425048a090c26583930ab61ba437686f10b6616d42dc85e50d1219dc2fe8415068222d41608149056a23e417d82f90ea623b403386950046002442e878d034e02a2029c1e507b6162c20d84c9097e23c2021c5970b36010c47384708087014c02b85b30cea165c2ca859b120e0f6c2cc8905084a106c02182dd049e097c47e84cb17f1010e2ca859b0b2e241c02b85b3029217dc1ed80e7048608e445a8043025621a2029c0570b661ba433a85970b2a166c48381e507b61664482858b084a106c476839700a623f4265855f08b2099c16e814904a20d02029c08f00ae16cc31785f70b2e16542cd890703ca0f6c0738599120a10941228243116a024c454805300c61d4a029c59b0b2a014c01d809110d1024e26681a302e5024607c803380da00ca047c0570b6617dc2cb85950b36241c1ed80e70b32241421282450486019c3a9809111fa024c26688a9116a00ec43480f9011e01b43a5408f8b2a166c2128243048a019c3a98597120e0f6c07380570b6617dc45a803d0292024447e8421011e2fd2049c59b0b2a015c2d9809111fa1ba42fb8597120e07941ed858b0ab6157c22c85270b2a166c2128243048a019c3a98597120e07941ed80e7083622d4060803d02920b741ab834b078e28441dd8902812316542cd84250486091403387530dd219d42fb8597120e07941ed80e70b3224142c5841b09960e4c2af8459116a0d0401e824f05ba0522047c5950b361094121824500ce1d4c02b85b30cbe165c48383db011e093c12f8149007a0c04164408f8b2a166c2128243048a019c3a980570b661ba42fb8597120e07941ed8599120a162c20d844900b200ec01e88690292) (q (ReplayFast.packedGroup 6 0x9ca3e1c0ab005d1f0614582728f731aec21747af84ca09a414083310f1f09cc3c6cbc706451d5604587538bba16a23a8c0050b591d2e2d687478c562e1238dc33106451bde36a833f0ab51bae14082728d730a1c139456d8ada1ae2371c32317562e12370c12d0942126a36cc33b06451b0e05580728d831a3c37f46bb8ce20c8a358c4a50d530bfc34440678762019a2cfc0e718090f7e18283de891312242cf40af81d202ba0a4c0e70291104e2c784128d4f039c5f446a181ce2fb2227c395089d09162c782448d23164445946858b321ee232ec1ad031d190e2cc8bf684bb092412e45198b22146228bc5910a2d15e62c685788af716342bd45758b1a15d22bbc58d0aed095e124825684b7092412d42598492096228ac5910a2915662c7855884e7092c139406181d6018202ec0eb00b912a62c984a8815303a405440a581d20292051c0e90145029e07480a68ab7163c2ad455f8b1e157a2abc58f0aad15762c7855c894b164c252461f8c86187a31ac6910cb9180e3488602800318d4000462d8c6a18b22f0c6350bc1171e31a85c68be71a142f945df8d0a177a2e2c6850b891a2e35d868a8ccf1aec33346618d76198233ec6d90cf91a0e375868288af1bdc22b46818dee1a0234ec6b10d8517c635885f08d271b8c35045c18dc61702346c6e10d81115e35384568d171aa422b442f8d3a10ba20ac69308291a2634684148d0f1a2c20a463f8d12105231ec6870829089e31f82268b5f18f411340018b5e00022d0c5a100010c8e1268322864f0934193405f81d6017a0b3c0f702cd042607a8108820b03d4082410781ea041a13ac24b04e9036607280d8828311540a0439381e60e4a2dac0eb0b691ba62c98c328dcb0e9460b46cd81de3092032c0f300c9018e0798062818f03bc06340dd81da037225bc59b096d12d62cd84b48967166c25944b18b3612c22b5c5970ad514962cc85248b1316542c445238b32148a290c5990a41147e2cc851e8a3b166428e40db81da036a06fc0ed01bd161e2ca85868b0b16542c245838b2a160a2b4c5970ad1159e2cb85668acb165c2b246cb83da300a31dc2270c76184e36c86128c83089c20a8c090c8118de31b82268d8f089c32186408d73128424c414188a22d4a09dc13b045a0502246c455091911fe125847e8c431bdc310447f81ea0092021c48708fe010a35bc0f717591abe5c786268c63165c2ca88791122223c439852d0c6226da356c50b09e51a7e12582750d3713cc32a86958d621b32312c19d0bf910de2cc84368c3318644f644378c4a10dc4298433109d19ee4d4813113bd18664e7835f139105a607b816884e3092c13845bd8c3225fa2d9c5bd0b66165c03485bd0a5a22fa33bc451173919d61258bd3170d11862cd859508c1197e1258bcd170d194636586ae8b4f169c372463981ee2e62312c59b0b321892085c10b0b5700042d5860c8c6327fc0c089928c5f10bc00085ab0d3910de21a84371111189644d88510872221a30cc231047e06444b9895912f625842b786b68c1f12142cd8595119a120c46746018002194437185a08bfb166c2cc859510f2220c43f887d10e213bc2408a2e8bef1a6c19345eb976204222f3c9ed048608c411f8239134a1b1c5f9448d8ade12322eac6e30d59174e34f842e8b7b165c03488ad0a5622ba2d9c5370a6200822cfc4810e8e011c407458b8902225a288c8630a5a219a033c067090b1224242804280cf166c047848110fa1f0429b8066894f03d45ec4477808e01244064461910a23ac24188e8889f039c0d280a887bf004c0a3803b08150e4e0ac8062871b0c441ef842886bb164c25343038b2e06d4271852085930564095424583ca15720d3c39f061610a20a6c41511460362061c0eb007a0f6406140e181ce078401d80c2818300045cb80b8815f06a41cd8053882a174c05240258c1e0422011c0eb03520e6c1ae805e8043165c2ca85991212010c12284250486008c0328755004a0084477859f08660382010c0af0142009401080c10b2e16542cc89090e4e166c140814d052e1124086805312ee2594002801d0b8e18d4326825904b60afc267833b115625ac07c84c308c211dc38d40538b3605342cc802108920a5c14080af0142165c2ca8025084a090c122802300ca1d5402a810d0182165c2ca859912121c9c4a18953000a00742e386350c9a096412d82bf099e014c07c88aa829b165c2ca8025084a090c122802300ca1d542cc8909008608fc090885f086a03864b68055129502be2cb85950f1e16542cb84250486091401180650eaa03ac057807b0b3224241cd81a9014a179c36c85d10bd61a4435e80250022217c00988ef00860c1c0a780210b1608fc118812108620a5c25484a7059211ec2da813f114204c449c40af804a16542cb84250486091401180650eaa03ac010826b084208fc11880af01c21e3c426801311de053413b81370b7905362cb85950b3224241cd81a9047e08c4480807f07f202942f186f70cf60da42758751032e2312012c9210047165c2ca85991212010c0048303029a0e34012802310be1e3c21a81a7072e03a41cd89d501510e3618180210532113c0a680090182165c2ca85991212010c2c5824304621d54075838d086a217c013878f0a2226cc0d4839b0152102c4bb85eb05921a4435e83930949) (ReplayFast.packedGroup 6 0xdfa4bfc04503fe03620a9c1ad02a604824bdc3bb064925de1d2839d04f925ce0948127033925b65dd825a929324fc54748c384ee252413283e304cd12e625c88c3182525ae2c384c10b1125961d0851c92c316fc00d44b186c20c8a186c30d0961084e10980de92bf0cc403b495981ee03d45734953850a09624a6c2470a89252e106858482ab125c24f8155182525260d385ed04cd074e13d81d304fd251e06e855a92871704323825a823705d408d80fe927f015400d4929862e12da47dcb69050e2d8a472c3e303a1238e07e81e701fd07ae0f58100885b142c216843c91bf0a1412d41d3873e074a0d7c4fb035d22de169829503a1229e07b89ba913f2f6c1ac48818ce60c8a43bc0ef01e201ca3bdc0f301e200a2012c24b0049190e239847503d60fa42b34619861a124c0aa84b6885b195c351442b885a10ac00185a08bdb0e740e845e7971a2e3c13984f10211166e07a81811135165e27d81988b2b14040cc440f880e1034207852d03f223ea230c1b90c8510a630d81248347068c2668514883707bc2378568871b044421e846102110c862b48247897a15aa121c37d04fd08e62f680a4846312ac0a88211092d0546255849a804300840a841d380420e320d3c021034d07460108428833b0084123404383a208a40e940218042010c1d882390462165c2ca81c90a89010e02189d9004213144e78b8b033a0934121861913920c9c5da8b9d08a2277c5e582df1791090e0218021097a13144e78b8b049a0c844ef8b89085e19c4193832506b60cc45df85fd04d1067626080218b361654010841b093100864ef80210976179c4fa408f89e2238a010c9e513ea023c010804310ed023e02189d9033a023c25d877b13e906760ce89df047208c40e5859b0b2e090c46f84830272220244ec889108d225605987e091072204441852b10f5224e08680fe911b0ffc1018c1e900b080c2bd475d8f4a01f43ae47598f3201fc3ac48038fce20dc05888c88f271e4c40280b5100517ae07a85ea91170444083402581ea0d940c380248e47142c25187229113236c05887f480a3172402848778a922762437cc070d0d21b619d825a90af2e743148b84903703d45d88ba88ef715244f2467b9052205404087668c6314ac41946258aaa1902137c4ed04dd16ce275857888cf22242334507830619d2244c2df0ce9121644f816688c316c43524437821a2392047c08f13bd109644584a488431e3413a40438086106e1218231026d0c862cd859505e6125a157c131020d08fe19d832081bb0cfc31f406981ee10ba021c043177a2712033c77b00fe206a021c59b0b2e11c415b8043098a121403484250836093c210835900ce279419d89ce80cf166c2ca8895112612044464043890a165c2cd847100d2109423982af1252165411c8231039610dc07c8bd5047e130c2de82b704fe141c1be80dd0c622e2c0338461076227940218021099a21ba021c0430b36165c244848112d622745dc886c847f08c411f8191056e08e411881cb0c4910de11c8231039612142cb859b08e210941578929047e30bc21b8191056e189221bc67b04fa09ec21b850706fa0ad44d78a2313f6261c0c085b28cf70ae403385fd856e09fa033c41b0472141c1be82770c62031c033458b830218e2242c425048608fc11c823117ae2692047c9f50ade27b2033c59b090a019c2c5808e80d3165c2cd8471097612f4212892900d116f615b827a80d317f411c82310396165c42b80690b7a21c443b852d13e916f633d85bc8c1f11f421745fd847208c40e5817b056e067430785fc8bcf27b42b785e6913f2eac192489b8b560422445c2ff0df9221e2e8859992ae02a22b8c8a7044d1186242859b0b32165444d8481113d109649489de855f0abc2b88421084a2ef4156892913be22dc2cd859508c21214443848111150abe5de859b0b32109421084470892047c1574571977a15c416f89c9116e250c4e28007127d250e138864f172609644e24939986e09c2494c59b0b2a12622b8c59b0b2e0afc2384513829e0c1c0f283db01ce1bc435e855d0abe129425485130ae2089a490c4950b1106be0d78522923303ac34486870b6e255c02f82210151243e06381e900ed24260f6812a920f083c06f4905874a0e7413c49038502112a480c35f04e91abe3578b8491ff0a0413e48fd930e261412348fb8ab623e619f8c0e91ef060c08448f3830a05a20a8c1e702a2091a478c949128e091a477c50b087923b619d84d891d7060c5c248e9821a041a189c3131825239e0ad84b491cb05ac07f48e1830621fe084810d10fd237608f80fe90ff21fc07f48cf8aaa0f3c32048cd815600aa435c36310d523161af827291870c3413d48bf97fe15ea45ac35b04fd22ce18a8392915f047c150844a91570c8c14088a986b609f2451c28104cd228631485a891330f2c12e422b83d615aa0ccc1af0a4106560cc822b0329225e088810891230d2c133488f862e0e9415648898d561912442cbc104b121fe0b58b8490fb00142d24879861a12d2439c2ab04cd21ae0c3808c90d30a6413348678352190242fc29304f5217614b827a90a7061c5c348518c06089a35dc6bb0d9d213e14b827c8cb7196c139484d866209a2425c3a10a41203e14087fb8662099a3fcc4f3087204223fbc27305021c6c13347e3850a)))) (q (q (ReplayFast.packedGroup 6 0xc1c36386410dbe154c28c467f81da03bc3d383ff0b1e03cc39c80e3084e090425a847b0af61bec37f8701180e1b1c28c81450aa61efc347849305f61faa2bbc58f01de03cc39c805b01da038c21384eb0cfe10c428b86d30dbe1bd43638147028a053c3db87bf0fe2239c248847b0aee024233fc4eb00b628ac2c780ef01e61ce407184270482304c51087f1029e10d422f86c70f661edc36f81a30aa303e43e3418983b6163c2a380ed01de1e9c0fb80f30e7214a402d8423047a038c2138241031215140488a2b0aa2304c291852514421fc427584c90946053c2bb86f90e020cfc363855b03420f4c3e3867d89ca1fb22a8c05b01de03cc39c854d126a004c00887e5088a1eca2a6c0f301e220fc222802887f300c400889348313108c11e822f031209be2c284bd0a41062607680ef0f4e14a407884ff09fa1f3404e807d1305016e07680ef045e03c4293826f0b0a062427f84fd013a016c1fc85290a9a02c43f787cd0106260a2a6c0ed01e2027440c883d0102260a1fcc0ed01e2027420e82370a4e15a407980e301de109c120882b0e9a236c3ed878111a622b42c783db03ca020c1c783f9033607ec4c48549131a146c60988d7029e0c1c320405b8a4e08bc2c284eb0b0e107411b856901da038c07883b507760ee410d83890eda163c02d80b30a9e19ec414838f06cf1a1c33e836680b7163c07680f1013a03cc07180ef0f361ccc3e487d900fa066c0fd838f06ce262433f8bdd0aa2137c31b863d00b6029a10dc0ed01de15320c4c26f083a08dc293856901da03bc0c4821b0a9b02dc05a85310f59086e293822f0b0a13ac2c380f301de1eec10d854d0a9e02cc399830705f61f7424787d48a9b0e241cd81a9083a08dc29385690eda163c1dc83b501e6038c07784270482144434784310dba304c28a854d0c821d6c0598733029e1f723adc0f301da1cf40a7882c8437107411b85270ad21db41c4822f0b0e11ec2c284eb0eb6086a3ddc0ed01de20bc05987de8edb03b407788948eb703cc077854f016607fc39987bd060e12443ee454f81e603b439e830705f620b42478824871303b407780f10eb602cc3b3421b8432085c10d83b9076a03b407180ef084e09041cd85110d1e10c436e86bd182614542a484a5105a02cc3ee41898a4e08bc137858708f61614275841d046e15a407980ed01c6109c12080f10312304c36d854f10561d3446d878111b2235c2c781e503520e6c0a783070712137c36380cd0149153e07980ed01c607040e285290162211442387450a9e210a36dc0f301c603bc07887db0fea1fcc39c875f0fe207040e2854f8b1e06a41cd814f060e1b1c1c4c6df0d7e14542a484a48313149c117826f0b0a13ac2c3841d046e15a407680ef08620e240e381c1038a153c0c486338fe602c442241898a5213ac07980e301de16440d4839b0a2e1b4c36d86df0c660bfc363876d0a2221bc05883fd07f2033c39c87eb0fde06240a284950a121eea437c47b01e603b43a28987028a210c248880c8edb11ec07980ed0e3e02c43a2898705f6210c24788388e3f11ec07980ef0e72261c17d87f1091e1faa2a7c41d046e149c2b480ed01de15f43fa854f13ad15f605883db108d14a607680ef01e21db4058875e8a2316440d4839b10de145a1c4c47b01e603b407180ef01e220ac3a688db0fb61e0446c858f07b606a41cd85170db61b7417f898711ae123c46583fd05f61a3a137c41d046e149c2b480f301da03bc213824101e202442c689d913aa20ac3a688db0fb61e041ff83db13da09bc0a3814f0296051428888d710b2220c4738c130882110c24988d9118e232c1cd8013060a011c48c426f81de1f6c20e82370a4e15a446d83db03ca03b441583ff040603c43c080f30e9a1634071842704820e2411386c70e021b7c2be84eb13f6235c609843104de236421f88c7060a0e64320426f81de1f6c20e82370a4e15a446d83db0a5203b441583ff01e21e04079874d0e3e163445380e309da0e6c469868f0a320c1417d8549118e09bc4658277141527ee07186c70d7e03c43c080f30e9a108c11e8307130e1904218839b0a4623621c4c0ed10560ffc10180f10f0203cc3a6858d084608f407181a5033606a40d08859115a236445289f511ae0c1c4fd8523036a13ac28088d10afa234c1c486c093f710c4222835d118e1af41cc868e93eb109c1208441182527b620e82370a4e15a407680ef012227644ea8427048211ec25a88d70906220c4f2c241045e04e24efc05f0b6e16ba428c07d0336214406c49d981da03bc29b852d1139275607680ef0a56225644a8830939f03a40728361010d196e12582850cb5272625e8584836b06d4272852486a70564032434f869e0d4c0e849c581ea000224ec27d061609fa1c9c393061e0c6c24e49bd93360eec33649b7853209f24d9c34304cd26be1f4856492db1a643288c0c917b09345db48b9852e112a2d1c5a30cd521062bf8496907f03cc078802a847f0cec4b6823e8f0b03b407888b9107e01f43c2478981da03c445e884100fa1e22233c54908cd26a60528957126108e610a8217047201624d0c1e50ab522864508168933f0cc403a499b87760c9a4ccc2a104f5264e014802f06320e4a397c74300fa1cba4c7c1ab01fd261e0a7830706b923d60d4839b014e23d402f4985873e) (q (ReplayFast.packedGroup 6 0x62212bc0ef046e10741e783cb0fc21f5c123c4db0ad5062607980ef0e660c1c0a785930846038c213868f0c7a105435e86650b760d74176805f086210cc135800905621f42082c0f301de04cc05987330e0e0e2402d88a701da086410180d1019a07fc0fd80910f7a1f241fd84ff0fba1eec18388f50022002c2d6860d020a27944da857f10dd04ce07680ef026620ac0c488d7048e080c0ff809107f621ea123c0ef02661f6c076882b084e09040c488d7096a151c44481e507b611ec078878104ae23641cd81a9048e03cc3a6805b01c61b0404883ff0af61bfc380868f0d8e0bec0a288cb092621ea360c427048212d4079874d01da20ac07183fb091e21ec465814507fa0bec320467f87fe2012309c6f70a31062607881330f02095c46c839b0352091c07787db01e61d34076882b01c608dc20e814f060e113c444856b031203540ee81e1017a2294431840b0b6b004407c8858831303b441580ef0406062404840d581aa0c1c0a78641044e02fc2dc88c10b6a032c05240d5829e0352227c14f073606a40f2844f01ab035406789a8889f07941ed8307029e0e6c0d48641019a02ba12bc247026603c43c080ef0fb603cc3a680ed1056016c211823d01c608dc20e86c104ae06940cd81a110b222b445289f509fe235c048830707fe113c2b5852108c2222427588c707b60e64446444f81e21e0407787db01da20ac07184c909ca138c468888907aa0e544a34247826603b4415805b01de08dc20e858f122a091c44442578266239c360825701e21e0407787db01e61d34076882b00b6108c11e80e3044e303c49888c1067e184c33f88590022113c46888450a4a10c408a467f8266239c360825701e61d3402d89f50cfe0c1c46b48e781da20ac077820303f6024427f88ac8d8303bc09987db01da20ac11b841d03ba079445286c1111119fe078878101de1f6c079874d01da20ac21180e3044e303c460833f11a6231c230884511a20f541ca867f0c81234e46083990fe9211626484e111120f6c2ad425781e61d340a5814f10b227d446b413380b603cc07680e301de14a409980b103b21d1412b8403081a101c1ca838f07320e6c41d883d106a211438f84fd01221c4444a86c70296053c3ff883f1085225621180ed034a06843ff881309ca1182388c423047a03b438086f30af213ac29084c909c21c4227ec423047a08bc27e826e8e3f03b407781f303f2206430ac4ff0121095e0768133016203cc3a281d90a52038c07782570ffe00440a581a50e3e024444a88430b2615c40f9881909fe211421a81a50296004405485e90c2a0e5a2b8c1a50ae1225607980ed0e8a038c2138241096a123c1fd8839101a0bec23b81f5121a277a38fc529034a03cc07680b10e8a0764071858d03f215c212bc0ed026602c407987450a52016c07180ef046e107438f8257042e066c0d481a11032211440989f510860c1c27f80910ae613ac280883d07ee15e437f868f0afa1b06271856a8ae703b407780b109fe02440798745060e0764211823d01c60c0c29181990afa211c2a28431099228cc2ad86ef0de20bfc3478573130d13fe211822f09fe27240cc4257826602c4076805b01de095c0fa81f303f2203440c809113ca1b04437c23d045e0642360c57f13e119e60c4856a87f7109c12084910969095e09980b10e3e03cc076874500b6038c0778237084e10741208257028a053c4068843096a20fc23d8493092220d441c8091129a0c141fd85690af615f43604257826602c438f80f301da1d140ec852900b6108c07186c712621bcc4ab87f5106a095c4098679108a118426484e30afa1c462ad88468cf304cc05880ed04ae204c29480f30e8a038c38f81d91262255c11387f5106a20fc42182510d8e19e43798711114e08dc20e886f0ad61324273883b07aa220a12bc0e3026602c438f81d91262255c29482570151220e05480c30682002c442486f82660764058805b01da03bc2be8847048a156c266845f102603e43c9483f884e09042218c128feb004c054471f81da164c2c8884313ea211212bc0ed026602c411b841d04ae163c190884684af04cc07680b10e22229c29480f30e8a002c000864d002620d40b581d900b6108c07180ef083a089c12880c310061c7c41d825704be281425e87f3898a0d6238fc0ef01e2267a310c4e309c201d22b8c011029615c2099c0ef0266151c3fa457780120ac22a9c9dd13a6128c4eb4547883a08dc1904189845e12ec4e4413381da03bc3d381f701e61ce429484270a8e076c0c487f303520e6c2a985450aee10c40998147028a053c3db87bf0fe2124447341338a8e15141cd81a90b1e03bc079873901da1e9c071822f0d8e18dc36f86bf0c42145c275858908f61c7c5f287f1091e12443f587bf008e04ca2bbc54703520e6c2a985450b1e03bc079873901c6109c120822f18261fc40a783070d8e089c36f88c10aee145c5f284eb08f616222bbc6f300b615dc2ac850b0982289a2bbc0ef0482109c60987f108661f940798739060e0e6c0d4858f01da1e9c071845d100615dc20a867f819e02922bbc0ef084e10741e989110fd9154e2c780ef01e61ce407687a700b6038c2138241045e28ac2bb858501220ffc2a9843118261fc40a784a3117d154e07680ef0f4e0ffc2c780f30e72038c33f87f1029e) (ReplayFast.packedGroup 6 0x156c264814d0f3a004c0fe87ab13ea148401889350afe15120fec0ed01e203bc3ab81a9015105360c480ed01de03cc39880f10eae053441f87ab0f2206a400880a8831303b407880ef0eae0e641cd879d029a1eaa09ac10501da04cc05b80b501de109c12084b50a8e1eb40ed858f08f603cc39880f10eae016c071840505f60c143d0879d03fa124c0a680910f2a1eac0fc8145035222fa082c13300b603cc07680e301de08dc213841d04820e24082879b0e7a134409a87bb03520624202830705f620b441284b503fa124c190847b012220243b68201028a079445f418982660e2409a87bb073606a426880ed01de04143cd83d101e61cf4071818901220fc420a84df07f21fd42868821002220fc3fe43f982660e2409a87bb0736038c07680ef020a1e6c1e884d1031202441f8868f0d7a1bc437f8415035203cc39e870d00b6229c11b841d105a143400585ad07f60fe423d82570af615d42b482150a16156c3b643fb8c1e261a1fcc0ed01e6041439e8133071203bc3cd81350f760e6c26883d101c6062404883f1105a1a3c02d8237083a0c8407680ef01221db42a28513094628c20c4c133071204d43dd839b0352134407680ef020a1e6c1e880f30e7a1c3402d88a701c608dc213841d048208bc22e868f082a1b743788189096a162441684eb0a1a145400584c90ad61db4122845b0c5d06262688133071204d43dd839b01da03bc082879b07a2038c22e841509be16ec34786dd035203cc39e84270482143c412818918260fec2188547101214643b681450092132c3fa805d104e0fe4410418981da0414287882508f613440998389026a1eec1cd80ef0f360f44071845d082a137c31e8665035203cc39e8423084e06243fa850d10420024158826b05d1143e2688133071204d43dd839b01da03bc082879b07a2038c22e841509be06a4079873d0846109c0fe81890fea2084286800905e60ac2286c4df0151117609980ed020a08bc1f683ef1052209422e82f30a1a140c2c2450d8afe108c262837e88bb08bc137c5030b110626218810501da20b40998389026a1eec1cd81a901de1e6c1e880f30e7a016c23d8547130e1db435a81e5067e184c12284cb099a117422f88271022208c0c4879283fb109c120848f096904d626880ed020a04cc077826f03fa04d41f683f1105213f404844d181da04140778237083a16342c780910cf220c20fec0ed020a03bc3cd81330712108c11e8395071e0e644138829104213f4048814d0eb60fe426885230a4a06d428084e1102220543b681df034207f435344d1829a1d6c076882d04de03cc39e8241045e10c422287fd002201842dc86bd06ba11ec241813910110fe607680f30e7a03bc3cd8427083a00f44888822829b109c120814c84df03b4079873d084e09041838305105a20840a6c43f182504d609980ed01de04143cd83d101e61cf41c480e3084e0904347863f082a1bc430b8be71802137c09a882d182627d421f87fd104206943fa4135826603b407781050f360f44079873d0712016c211823d046e109c20e84a1029e04d4264856b0a4a1db4218824508ba117c4118793029a209c0c4881103421fd448888208313109c20e82dd01f2097c225414d81da03cc39e84d1102203e43fe8011034a045209ac0ed01e61cf4077879b0e1a229c11b841d134220c42b584e109c6209c40881a103ba1fd44414105883a08dc190818901e603bc09980b30e6605343ee8307029e03b409a80910b1a04141f9838900b6038c3b68545079e28ac51884a3144209bc3dd81a90736190434785550dba1462137c0f301de1ccc2a68935002600443e884450f61062607980ef026602cc399814d0fba0c1c0a780ed026a02442c6810507e60e2402d8423047a038c11b841d08f615ec37e86ff05fe0d7421882570ad21db41e7868f07361eec0c4852484af08dc20e894c8313132437c833f0dfe038c07783cf0ab61a3c0ef83950f8a13943eb414d81da03bc09a80910b1a0414079813301661ccc1f9838900b6109c12080f1096a304c23d84310a8e15ec3b685450df61bfc38083cf1456301c0a687bb13ea10fc1fc87b0829b03cc077873301c606a41cd85190d1e155417d86c70faa051424987bc826b041407980ef026602cc39983f300b6108c11e80e3084e090409a87dd096a0fec24785470f7a1f5412b876d028a011417d896f12fa163c2bf84bd12f214844ba87bb0a1a143c3124135820a03bc09980b30712016c211823d01da08bc078814d031204d43dd84ff09fa1f2404e807d132215fc137413588f603cc07780b30e661ef40228307029e164c38383f30712229c071839b04ae1a3c31e84150c461af42ff85bb026a0d744bf805f086a01f4084800b0b55062609980b3020a08bc0c4414d820a04cc059822f029a06262c484eb03121eec12b813307120e6c0d480f301de02cc3998307029e164c08283f301c608dc20e85110c821a3c21a86dd0f621454264856b0eda078c360c1df0a3703e43e24189845e162407980ef01661ccc183814f0b260fcc1c4823d01da038c11b841d048203c427f84fd0f9202743ec807d033626241c7898b094623f428d856b131a233c3b6414d81e603bc0598733060e164c1f9838901c611ec24a87d5008e095c0c487bb09fe13f43e487d900fa0e3c0a641898736))) (q (ReplayFast.packedGroup 6 0x1e040d483f903360d742118596847303c43c08423099208e40cd81a906ba165c1fc423981e61d342518863028e02f40788781132e038c11c840d080e0e6c07083f904a2239c1134239846e1074264823911b6159c079874d0946218c0788781132e108c07680ef07be231c20583d907aa200c468825f0fe5102e079874d01e21e04251886307be231c01d8147099202f4076882b132e108c07180e110c217e4128801112ae21640528461019a0fe42c88226847303cc3a684a310c600ec0a380f10f0203b4415899707b6102c1fc839b03521a84066823888171324079874d0946218c0a3840b11ae163c05e80f10f02265c211823d01c614944738685087e216446381a511a6089a251c4c9017a03cc3a680f10f0203b4415899700b6108c11e81dd081e163c1ed81b50442052c0a7885911ae1a1423683f911920e6c180803d00b2167c2fc80cf12ae02920dac1dd081e0f6c079874d00b6116420588d708da2324180803d036a03cc3a6805b03ba103c20588d708da232405e85fb0185102e1ed858f017a03cc3a680f10f0203b4415899700b61164211823d01c603bc227830707f2149447384310dd21af435f82ff0b721b1c251819b10b20d7423084ff118e02441cc83ff0d11077605e80f30e9a016c235846f11ae232401e83d903ba17ec02c41dd81e61d34183805b08b206d633082ca817b265c02d821d043e078405e81dd03ca218c45288db08d6235c28a80f30e9a0c1c078878100b611642118061081616e41ca839b0d7a23441fc84a9086206d228ac863114a03cc3a680f10b6a1e02289c55f06020372049c14f060e024a288c0ef01e61ce43ed899700b6051c0a787b708d61172287c46913a9141e18386a90dd1139e180803d0dae18fa22fc99709ba016c25e84c908b203b407780f108b6024431080ed01de1e6c10183f301e61ccc1c48423047a03c43b689d5079e155c37386ef0dea0bfc2bc857b09d611ec29184310dd21f74220843f08be1ec226ec05b097a13244cb8459084608f407980ed01de03c405a80b70e621d5c22d80910a6e0fc40fc84d10f5a076c2ac86e70dde1bd417f85790af613ac23d852308621ba43d48441087e117c3c844d181e203bc310417181da03bc4cb84bd08b602443d381f70a52132407181c113b2071c27187c70342303c5fe817088bb03b407787f10162210a00ac0ed01de265c11785850122108c11e85230a52016c07980f10956110421f803109a2117400880150e9d134607680ef0f6602c43ff44678976119a251c011034a018405e86c688cf108c11e852301e61d34078878100b612ac220843f10b2117e018801108bb24d4499856f1259116e11784bb0b090fe64cb83f911b1103e4cb80ed01de22721fdc1f90af10fe607680ef0c650d764cb80ed01de22b440a80b30f910c862a284c11241095e2558498848f053c25241a3829e0c1c35841998736219a0a6c56f09e9016e02d8996826b047c07e413388a6119a082c35f0a0d01d603a85310a5a212203ac6311055016e211823d01e603b407180ef046e1074078805b0266041405b80b50eae1cc409a87a90b26053c183814d00ea11ec0cc809104ae07e42b4857b0f5a1be437e86f5079e076c19f82ff0c7a156c1ae839b099210c429287aa833301d423d814d01de04cc08280b701e603b405a8731026a1ea4183859301c608dc20e81890332261c35e82470d1d06660998105016e02d40c48075029a03bc07980ed0e6204d43d483070b26016c211823d01c608dc20e8431033213ac2bf856914561eb41e781db08be18fc3438793067e301c2ad84c90a4a1eac21a81a30f2203e43cb41998862062407780ed01e21d5c211823d046e107411785850a461eac0d481990642091e1e783cb0f5a091c3d14321831203bc07980ed0e620c1c2c980f10eae038c0fec5990d0d066607780f301da1cc4183859301e21d5c38288a701c608dc20e800b0b5a12f42b587ad079e076c217863f08b60cfc2ae4075829a03bc0998105016e03cc07680b50e6204d43d48307029e164c078875700b6108c11e8237083a01d42b587ad079e076c0fe809103f206641c7839b0f4a1eac27c8520833303b407880ef0eae108c071863d0c821bd40cd81a90af21e643d584eb033107f6117896a831303bc07680f10eae0e3c1cd87a509fa1eaa03ac14d01de04cc08280b701e603b405a8731026a1ea4183814f0b2603c43ab805b01c6132403a87ad079e076c2ad86f10d1e0e541c7839b0f461e943d584e509fa1e5c04881a1081d01d6264814d01de04cc08280b701e603b405a8731026a1ea4183859301e21d5c071807509c6139c3d587a303520e6c1e58687180e1464218855280eb03bc07884db00e905360998105016e03bc07680b5045e0fb41f887a5012209bc0778133020a02d405b80ed046e10740a681db03aa1eb43cb84dd0ad505360828133016e02d407680ef07e202441f787a1092a1e540fa847b01e21d5c1f687a509fa1eac0d4840301e61cc409a87a9060e053c2c9842301c6109c5f28227086210cc460879d04ee0ac400480a8826b04cc08280b5016e03b40778427048212d409a83f107de024424787a0826b04cc08280b7016a062409a80ed01de109c12084b50a8e1eb40ed83cf0b1e03cc39880f10eae016c211823d01c61a3c20a86f109be) (q (ReplayFast.packedGroup 6 0x1d7c02d8459084608f407185cf0b720cfc11385590352132429083f8829303b407780150f4e03cc39c8241045e01143df813d002a03bc07687a701e61ce402387eb008a1efc4cb80dd0122030c06a80bd0fb6016c22c847b092619fc212845c81bb03bc07680150f4e03cc39c80dd0fd6052402287bf033312544f24149802a03bc06e87eb081e030c1e987ed01da265c1eb880308021f6c0ed858f017a1e9c0fb80f10ebe03cc39c80e310a21f3427f83f9035216bc11385b70c06017c06c8009002601fc3f287ef04ee1b9206ec0ef002a103c06183d30fda03b44cb83d7100610043ed81db0b1e02f43d381f701e21d7c079873901c6011c42887cd09fe0fe40d485af0b6e199c02f800900261f94372826b05d5035620780ed01de00543ed8997045e149c296854b0122161425d89e2818703bc00a87db081e076c2c780bd01da1e9c0fb80f10ebe03cc39c899701c6030c296809101621fac02383fd10a206643e684ff07f102c6293822f01da03bc4cb840f002a1f6c29680910b0a13ac2c3847b016213dc36d40c381de00543ed81db0b1e02f407687a703ee03c43af899700b61164211823d01c6157437386f10de61bd4363819b035206843e683f90f8e13fc04883ff0af21a3c27583950cfa148205ec0ef002a1f6c07687a703ee03c43af80f30e72265c02d84590846038c208840906020c1c17d880308ba1fac2368469081e078c058855d0de61b1c0d2819b03521ecc3e683f9088206ba058c99701da03bc11785270a5a0176048848f0b0d00564cb805b08b203b405e8529016201740618015042e071438f83f907360354207857d048a1bb44ab80a9132e02f405880ed01e61d14294805d0186005410b805b08b2071406a857d081e091437888d3106a1bbc17f81f5101a07cc40c800900221ffc0a9843108861ba422e40d5932e02f429480b100ba030c00a80ed01de07d440681f3103203cc3a281d900b6116406a845d060e03743c9846f106e00f41ec81490d7a198c165414981e603b43a28307048208bc12380e188f604e206ec3070076049430e861b0b721ad403084a90012004421881530ffd035607680f30e8a11a441b803d1279030e07980ed132e02f4058874500b6164c2c7845d108e11a441b803d1215017607980ed132e02f40588745045e05140a7880d08ba06d407980ed132e02f40588745029e117402d80ef028e1e4c236883708d615f420781d908b201d412286f104a2030a00ac0ed132e02f405881d90a52038c0778237083a00542018407071e0e541cd8399107a20ec1fc883509fa225404886c70e22149c4ec84e10acd00560768997017a02c4294805b08b203bc02e819b0352068440c83f9102613fc04880bf081e15f42a289d9048a1bc437386f501aa0fdc41e8501002a15cc22e40d581e603b44cb80bd01621d14071868f060e15e422e84eb002902fe2118237083a0c0c27184c10acd017607980ed132e02f4058874503b214a402d84590846038c07784270b5e1b1c607822705fe1bcc5f388c111a620d406a857100ba02fc320857d07b20f5440180a9107611a4004825f08ba0acc2188092817f265c05e80b101da1ffc41a80f30e8a076402d8459084e090420080bf094a117422184b701ba103c2ae8075091e124423b883881bb03cc0768997017a02c43a2805b01de11ac0708792817f03b44cb80bd016203bc213822f08f60b9c41c82f504ee20f41fb896b0121017607180bd03b2303c06a86c70de616bc17f85b701e603b44cb80b10e8a016c22c80ef045e02fc02e8401007600f43c9880308de11b4207845d0aba091c293807508f6161a06ac0f301da265c05e80b10e8a076402d845901de0c04183880308ba11b43c9803b085102f64cb805b047a03cc07680e301de08bc078882b0f021d3405e82390292088c1fc85910736037425e845b0122080c1ff80d511ae0f7c21883db1196186443d84bb028a0114428819106b90f6e071899701da20ac079874d01e21e0411183f90b220e6c0a480bd01de016c06e84bd08b6024410180d511ae0ffc11c845905f6011c05f814710c611ac20783db0d1e1bc42af40bf8b5e19042db80bf00b90376078878104460fe41cd8591029202f4079874d01da20ac4cb80e301de08dc20e80dd11ae113c06a88db0406159c0eec53f01210376076882b132e03bc11780dd040607fc048887b036b12444b540dd81e21e0411183f90736052411c80bd01e61d3402d80e3084e09041ef8431096e03740da88630076254206ec0f10f02088c1fc839b0b2208e405e80f30e9a03b4415899700b6116407180ef028e0514431887b03ba11b4248840f119202441ed855f06020ffc06e43df8b221164209851911b61b7c23586c7028e218a111c149047202f4079874d01e21e044cb805b08b2108c11e80e311ce088c48985250862024c46b8685087e21640188011125d088e4cb88e7029208e405e80f30e9a03c43c080ed1056016c22c80e301de12f422d80910b1a088c46b814f01aa1b1c20383950de623442af84e111b5088e07680ef132e12f422d84670121052611c80bd01e61d34078878101da20ac4cb805b08b2038c0778223033606a40d0835d07f2229427f809107fe0f7c27184e5081e23441ed83950abe0524378803b007a1a3c4318803060e11b446b43df81e2) (ReplayFast.packedGroup 6 0x20bc268876d03ca0f4402d84590abe1bbc17f86e70dea03bc25e845b012227541f8803d01e61cf4211823d00ea085c2bc84eb0a4610c422080a5095220b203ac4c90146265c00a80b5016603b441784d10eda07941e8805b08b2157c378803d01da03c43b380f30e7a108c11e88d31042111405e403d802a265c05180b301da02d441780f10ece03cc39e80ef0ffa004401e84bd08b6134404889d50ef624d201ec997002a028c05a80f101da02cc3b380f30e7a00440a5882f00b61164211823d01de148429280a50162018401d803d0f26208c237876d09ee13ec27c84c100ea19ec04e8990816303b4079873d047a108c29280a5086203c43b38011029606942e885b912ae1af4254882d087e034c41040a5860e0c14416843f1041028e00a899700b61164211823d01e603bc061845f0162149405280cf07121ccc05180d9060e0c143ee843f0fa1036607980ef0e661ec4008814b01b2017a051c0f301de1ccc3d88011034a03b43cd823d0846149421884590196011c3ea81130fba1ba435e88c10145044e079842701e210fc255803105ea247406ec37d04f9036607980ef0e661ec4008814b034a08f42118525086217442dc89570d7a12a43ee843f0fa2034e1cc80a8819f08f4211801508be149421880b109d6265c02d80f301da03bc07880b70e621d5c0678791034a052c00880d30f5210fc25580310f3a24b41cc830501b2185c08980dd110e017a06ec0ed01de09041178131027e1e5206cc0ef01e603b4398830501e21d5c1cc84270b7218d402f828f04d60b9417a87a081a703b407880ef132e005405b875701e61cc4008805b08b21ba435986bd0dea034c0c480910a6e0fea069c8c1034a02a2052c997002a030c11e842308be1494218805b08b2029423080d3114e03cc07680e301de0e2439987070f361f743e883f30b26053c18386e90732004c35e85b90c6a1a3c0308291079a0f2c0038bc281a708f4211801508be1494218899700b6116445380f301da038c07780f1016e1cc438287570f521e742c9814f060e1ba41cc80130d7a0bfc2dc863500c20a4400380010c9a033c34483cd1131033e00a899701da03bc1f883ed012213f43d240c381da03bc3dd80b70f5502c600a8423047a117c29040a5802a108c11e80ef014a1f7c22f8684814b00544cb8423047a03b407780b70f5613743424015932e108c11e80f301de00543ed8739014a052c0a787b308ba02c41fc8685088202f625d852281630054052899701de1f6c0798739029e117405e814b0f66088407687a701e21d7c117839b0162029c03d807d0cba1f32058c015014a144420780ef01e61ce40a387b700b6265c3ed814f08ba11b43f383d70602087c11280ed0f4e116407185e512ae0cfc343855d07fa02c43f540bf8196034c43280a6817b03bc079873902961ecc078875f047a090400480130fca110c09040a581da03bc00a87a701e21d7c3ed8997018602f406580dd043a07543e380bf07f20e6c05280ef002a02f407687a701e61ce402287bf008e1fac0cc87db132e024406780d303ee178c37a80d881bb03b40778997002a030c05e87a701e61ce402287bf008e1fac0cc80910b1a033c06980cb0fb607dc078875f084608f4071814902e20fe406e863712621bd44ab8579014e13ac1ca852109c21fb20b8c39b035226c20a4c0cf01de005407687a701e61ce405e80450f7e265c06980c30fb607dc078875f0e12229c07180110026002c3d987e50b5a05241fc8591035218dc49886f5180e06bc0ee80d9848208bc070857a819f03bc07980150e7203b43d380bd132e032c06187db03ee03c43af8709114e038c11b841d0a4e07042b3845b0122163429a817107f20e6c0d4893112ae035405340bd818602f407780150fb6265c07687a703ee03c43af80f30e721c2445380e3046e107406785270382159c22d80910b1a14d40b883f9035216bc2db805f01ab002c31740cf81de00543ed80f10ebe03cc39c80cf00221ecc06a81d703aa15443db40d581e203bc00a875f018603cc39c80cf00221ecc00987e502920fe40d485910fb603b43d388a70e12002c2d681f701c6089c31b89310c061bd460381af0a7e03bc00a87db01da1e9c0fb80f10ebe265c11e80e3045e024426083ff01b2214403d80d4835f03c407780150ebe1ecc3f2814907f206a41cd86a30fb603b43d381f70e12265c4538237083a159c264845b0a3202441ff857b0c1e10ea0a4c0f101de108c3108460819f030c05e80ef002a1f6c07687a703ee03cc39c8423047a038c02f85b9019e05241fc852101ba0c0c25e87c7122a0754113414981de03cc00a8739017a03b43d380f10ebe08f411788f500f601f406ac1930f99033e07780f3002a1ce405e805f0b9a1bd42dc87db01da1e9c0fb80f10ebe265c27580d507f223d403e807f019e1f343f785790a12024206ac0c301de00543ed80ed0f4e07dc07180dd0292089c0ea80d4829303bc4cb80ed0b1a077448a40dd81e203bc00a875f0342035605f87c6818702f407780150fb6265c07687a703ee03cc39c840f018610041eb83d310061fb406a80dd012215140a481c500be17340d786f50b65071607880ef0ebe03cc39c8709114e004c00587e5110a06d612f8a04835f030c06a80ef002a1f6c20781db0b1e03b43d381f701e2))))) (q (q (q (ReplayFast.packedGroup 6 0xe240d4839b0b2211644118011017a03b4079873d01c620b418381fc802303b441188210e1a03cc39e839b0b22229c21184270012004400587fd0b5a2214061804705661b5412f8c010682209a01bc023097a265c00a8389114e03cc07787330e0e00dc009800b0fa201141e683cb076a1f4c44281b50fad011600a899701da03bc3cd88a701e61ccc1c4803700161c1c2d680130022016c01184bd08b6024410183f3099200f40d4839b0b2211640718045008e1b7436f868f0d8e0c0418387d30fba11b423481e2808f1a8c0d4839b0b22229c07185190876183c0d1404581de03cc3998997002a0e2401b80130fa200443d8814f0fba110c066403781da03bc4cb805b004612f422d8091002a1e6c1f980f30e66132401e838903520e6c2c8845901c600dc02287dd008e087c0a387b508da11ac3e985130ed9011e07780e3071203cc39980ed0f360fcc02287dd040602bc18080a30a1e1f4a022c14f060e02ba01bc997004612f400a83b5076612fc50a4023807a265c00a838903520e6c2c8805b01e6038c077807507e602cc399805d0fba053c18380230f6a00dc05783cf079a1db423787d2806f03bc00a899700ea02cc01187b501e61ccc02e87dd060e0fcc01e83890736164402d84590846038c213800900261f4401b876d08de1f4c1e685070d1210c433082b3049e0b1a01bc015132e01d405980ef071203cc39980110f62008c3da805d0fba0c1c0a783f3007a06a41cd859101c60f3c20a80a50d821b1a011c0ef002a265c03a80b3071208dc20e805f079e0f341e583b30eda1f5c2b380bf00b6265c00a8075016603bc079873300ba1f74183814f0e0e00f41c481a90736116445380ed0046032c0228047014e1ef43ea85e9033216dc17f809100c2129423e80370c5d02fe07787d30e0e03cc39988a70026002c3e8888504be1314500402381e603bc3998307029e008a02fc0f301de00544cb807501661ccc02e87dd060e053c1f9803d071206a41cd859100b6116407180d30a0e10543d884310b76033405f805e819b08f412080090241029601e8997002a0e241cd80f301de01d4059873300ba1f74183859107e6038c20a85bb00b6116428384310352034c3d8814f01a207fc0fd805f0f7a0d74004815280bb03cc0778015132e01d4059873307e600f41c481a90736164402d845901da038c11780d900ba1ec405284150d121a3c2dd86610de2044c3da8147019e1f4c23480cd0eda078c293852b0c8202440ff858709221ef2089c0d901de1164235876d0d22146a067c0f301de1ccc2118427028e00fc03082cd0012004c12787d108860aca066c0d908b203bc236846903c615743b640a5802a265c03a80b301de01743d880f30e6600f41c481a90b22016c076830105f60c143e987d50fa211b422187b5014a051c0488203019e028a02ec05b132e005405980d901e603bc39983f3007a0e240d4839b0b2203b4071822f01a60c0417d87d30faa11a43b680cd0a4e14ac02e40cd816603bc079873301c60e241f980d901a60c043e984690eda11b40f1801102961164051855d019a1bb44ab80a681b303bc1e783cd0eda11a43e940d38022052c057c0bf082a16ec02f40a381e603bc399845901c6102418087d308da11a40f1876d0d8e1bcc2ae4075807a265c00a838903520e6c02d80f301da03bc39e879b07a2028c3fe801100ea02bc1808307104620b405ec46d0f26078401d886080eb03b405187fd007a00544cb805b045e01d42a7896a80eb0e2407680f30e7a0044077879b07a206a41cd859108b2038c11b841d0a1a1bcc20a83b900e9028e07680f30e7a265c02d80ef084e0904051875b028e05143c9880908da208c18080af017a124425b40a3802a03b4077879b07a203cc39e803d132e0e240d4839b0b22016c22c80e3014602441f880b11042030c06780af06020c1c17d8823105a209423684690c321e4c3b6880903c2157410088f8815f265c00a80ed01de024406783f10f360f4401e83890736164402d8459084608f40718237083a08bc078868f0de209143b6856709821314057807b03260e0c33d40cf846e1074293856713a9030e07680f30e7a038c2188443018502c6009830503f9028e00a80ed01de1e6c1e880f30e7a00f44cb838903520e6c2c8805b08b2038c05180b1086202f4061c507105902f611784ab12d502c607680f30e7a108c0718427048202c441684b7014a11ec2a78491104a18f420a88090cca137c286804905da1fd4004826b05622082058c45901c608bc0d1847b12d5028e0768997002a0e2401e805b08b208bc20283ef07da209441480a3014a20b413780ed01e61cf40d4839b0846109c23d82f3048e1af435f88d30a1a15dc41040a5884e090424784b6814703b41f68829080a11641178431014612a441684ab04dd028e07683b901de1e6c1e88459046e107435a833f00eb09143b6853f0acd00f600a899700b61164211823d01e603b407180ef01e2028c05983d1016a1cf43b3882f007a01d423085250d0a208421880a5105a0e642c986e90d7a234c347819b07e218541ae4075807a00544cb80a3016603b405a882f07a2016c22c80ef084e090426484bd08b61344048876d07e227540f2855f0dce1bd403a82190eb615ec220847b096d01d626480a3132e005405a80b301da) (q (ReplayFast.packedGroup 6 0x16a405385dd0c52023405b88f2829b11540a643df8942122a1edc5ab17510f660658131100d0f5e55084bd15390f560c18ba887a70d8c191838f83020e3a1e8caf908aa2bca1e7c45514b10ef65a0845516750c06124875085d703dc180409381ee092404985a9014e17bc31482ea87730cec147426f867609ba1b4cbdd06d10ed629888ec839b0cec45e40d9845e107411b81cd01b10ece555818515ed0d76065835d0b510e6e5ac84bd16a90e661dd81c705cf032c17385a8828b214c1b18144871f19ac3398b8d0c5a042421b88ea8713001c2d6435d8bba02320a6cb9d0d2a05321a0c363036a23ca10fc007043d0cfe4498108864303dc183cbb1060b060405e84370211042e0c0810a860706043a543018302228210fc249043d0bfe19d8b1285db09245e142eb8176020c0b442e78be202ea166c363030a1aec35642cb826e126a163c209026d0a4e065866d06490a3e339864d04df22ac12d425183022ea2123c45115e509160e38b348473023405b8168844f0a140eb4225849618040eb42238d36008a110c33b0961087e1628bc283b303dc12581d8843b075c5e384b084370d8419d878d03ad070607b83bb038e114c2d381c084330b144a942178676237a10ac5c9009d080e3158166840318345c341ff849616b20fec24b000107ee34185e483f3043447b41f7830611fa0f9c36103e6075a0facb0f08a22c420f9cbc7064d078e1438270828f0a1c0a341e18776115445e41dd86c209d20edc3610b4612c2022cbc10089076633784b083af0d8413941d586f209f20e2c1b307462fba0e0c5490a7906d65d58322835f09242fb41a98cb209ca0d1c29d0055066e07880ef00e1066621c84d683132a6c22a8aa082e30a1c12d4153853e0dcc13e414f85e609fa0a5c0a100ed05262e386a4828f24e412d41458c0e0c8a09fc2a104f904962ec808a8227133c21e40e1838e0eec35b40d9878e004206ac1c707761212069caa108a62a62068c90506b1033e5f78bf1019b0e8c13c40c38ce625ea05fc281015d02f607b8856816b11444b640b1849a1ee2057c2491109029e07b8c28814b03dc00040a3852622da049c24910f9024612589c480eb06b44c74061854e26ca02fc3a10b2901761f4841a80b7179c21e4047918a0d7c3c64045800a0a3412d403f85aa0caa01ec4ab089100de17281310ce9008e1b28272802b1944304401181da03bc117805b08b2265c00a8011016a02dc0118091007e00dc200840507de1e8401e87ad03b6157437782ff12d603bc07980ed0e6211ec24782470f5100f607680ef132e008c048853f046e107401e403f846e1074293821b007b116c2b3403781da03bc4cb8023012200f400a8011016a03c405b8757073603cc398859100b61164071822f008a08540fa879500ba00dc3d6855d0de21a3c18382fb0f521e8424883210b0d00de02d803d0b22265c00a8011016a02dc07680f101de1d5c1cd8045042a008c04881f50f2a017402f861f043203cc398845901c6090411780370d120bfc023879f007e1e4c23587a901c2068a01fc03f0249011e01b845901da03bc23480470f51017607680ef046e10741e783cb0f5a1e8c29f84db0acd011e120822f01c21292022c0ed01de265c0118091007a005400880b501e202dc3ab839b01e61cc42c8805b08b208bc02286bf008e1e4c0eb814700be10241e783cd0f5a1e7c23487a900ba129202fc6f308b203b407180ef082a157401b87ac808f03bc07980ed0e62038c023841506020c1c3cf846d0f51011e07680ef00bd011601e8997002a004405a80ed01e203bc05b8757035203cc398859100b6038c0238793008a017e1e783cd0f5a11bc3cf4045932e03bc0768015002202dc071803d0b2202d4079873101e21d5c0d480470f26008c048839b00b6116411780450f5a11ac3d481a300bb11ec29f8586808f075c0a386c6808b00f44cb8015002202d407680f101de02dc3ab81a9073603cc398859100b6116407181db0aba1b1c378814f028e1a3c3d48793060211b43cf4023807a265c00a8011016a03b407880ef016e1d5c0d4839b01e61cc42c8805b08b2038c29b83f103f2008c3d683cf03b6157437886f30d1e1b1c1808307028e1e7c3d4846d0f25008e00881f9002a0fc429b803d132e02d407680f101de02dc3ab81a901e61cc42c8805b08b2108c071842700460f341e5879f0f4611a423787a90f26053c0eb80930d8e10c421987010f3a15ec2bc825f090213b415687a104ee1e92011c05b132e005400880b5016e00dc0fc83f10a6e00f407680f101de1d5c0d4839b0b22038c011879d0c7a105437a868109be15ec2bc84eb09da1e94022831d0779011607680f101de1d5c38280f30e62229c211837f070609dc03d87a1014e121c06a403781de03cc076873106020c1c3cf84690f51008e00881f9002a0fc429b803d132e02d407680f101de02dc3ab81a9073603cc3988591047a038c1178013060a18f420a86f509be15e405384eb09de01ec0c98798802300f42c88015132e03cc07680e301de0e241cd81a9004612f401b80b307a21cf422d809107e202c400a80ed01de265c02d8023097a00dc059845b01220fc4079873d07a200f41c4839b0b22116407184e7002a265c01b80b301da03bc02d8023097a116c04883f101e61cf41e884c9007a) (ReplayFast.packedGroup 6 0x6b204ac05f011226040c5818d01c602ac0bc8bdb01fe01c44b9806b82ae242202fc9e1011226040f689cb01c6017c198833b137e02ac03b8073035607a443989d100d6279c0c6819d022e00a40ac80fc80d702ac07480e509d6147c2858771012a1e1c366831f0f15017e4f08089130202ac07a816b00be02244c080ab01ea05ac038807501c6082c07d8029022e01aa07dc07101c603ec035c06b033903ee0ac815d01f503d6044898102f626e40f689cb0156268c5c2862b0ce20c8c1ad809902f626e45c28627171a172407580e512b62ea4026804f13b604b416f8213093d02260f689cb02f602244df80f5000e24ea07ac24d051e03d44d1428f8ea6102a044c089138e273c1b085dd0caa1bac4e785d90cd6098e3fd84b0811303a40728299115202242ec866b06460cc40f8c5bd04c507b60bd828f03da260407f810d1346102c2ee860b021107b614780ab00ee01c41a480c700d707b4080405f80e201dc04c805f03f607c4035428f937226540b580e701ca05ec5c2862b0be602e4129c1c7047313144f7406b81ce039411c806b0f2e1eb426687aa847303a407287730ec9089e0f681fa844309342d640b78d922e345c7835f03061fe4462401d8b8a192c00e80b704b50866055899283f701c403b83e7018d07de1af81f683e730441e341ef870e0e0c1cf827a82c302ac04c406382c2018a011cb850c4e2e3c01141e18542047c3e141d98956070623a847103de06f61f2856683430f742f6419f861e09ea0a6c20b0321052e0e38af88287099c132839d11c9042e590813115d102fe07a83da815304c458840a7814e001c0498a64814f02fc1b0824901ea07fc11281af05d6166c053842f050e067c29c80a8817f024c0858ad1049203d40a582f301ea050c1b1838f064e0ec415e82bf017e09ea0a1c0930285052e19d866f03c1050e56e84bb15b5042e12481430296042c19d83d3049203d454f84c115421154183414b81262b620a1c181049203d40a1814b021704c4085414b953a12ec1eb814d153d050e0c080f516aa12ec5ab839b000219cc20385d2822b09340e040f7800e0862053c24d014d03361d680cc815303dc12485a90bba000433981810126029c3aa8323011a0cdc19983f3077e07ec054408b8116052c5c240b78142257a049c11506c203dc0498285044e07cc32a86590bba18a420082390302299a049c115012602dc5774115822a001c5338143022a001c0c081a1029e0d6c0708a5d0196023454185d9097a19ac53f833b03c106860c0813b14ba29f40988ba7038e2a0c03d80db07b213040ca417382020fdc07e4143822a001c53a412582be12e2085c0f7021504560928115024a03dc124818107e22ccc54f835d0b420d6c5c68ba9029e2d5a092c1250492130454681a115f1049612481af086e166a06ac2df0579024e04980d50286001421880b707fe03fc0b5807b076604945c2414381aa10c404980b7022b09241f88af6816f092408a80b681ab12ec06a4125880618aa06ac4310126076408a8005148210c404981d9022a047c26080ff02d6035419d8af481ab035457c4115800a0d840c084030c1a18ac5c3810902d22e140a181bd033e045430b861111822ff40b98221043619ac141812483b312ec0ec40b783020d8407b85a9014e02dc175414b82d6052a0ecc0930492076419d836115ea03dc0c08292834303dc1cc4093812606841298255097a06141b180e1000e2a0a12ac0071501094e0d0809304920fc41248253097a2d7a129c0f70776071c1738a9e8343024c218825306760954003800515020d8c0c283410646070c0de866b0ce617645c686c90c5a022c2058b85034205ac14788dd14810a3e27a84f310a604242c681430c760e5a12ac25504a6024c12483f106762a0407b8401051d0956129833b01262ccc1e98aea84a7024c5988303000e01ec0ca8a8714de061400283d304aa094c52a899905420adc458430384922d6c07b8363030a0a4e1ae8a9c835f03dc18140938982024a09fc16b00f1024e09f809309762cd41798999035e0cec5ae41af81ee09240f08673035e29620f0c2f3116a0c8a0d7c005000104fe04984bb035e04fc19d81e103022bd20f0c2f3116a038209fc1c712f604fc339862d02d2060454641af867e071c07b897b0ce618b40b48181080229b2049c09316b2024c0d7833b09762d520d7c1c712f619cc316816903022bca09fc1c707760a4a049c1e10676024c25d8b5c8127078412481c708aa162c1dd81af06b612ec19d8b03027e29140028092835f11541dd80f7035d078607b81e1060a0f4454183890c1a0944550430581ee09242e985b1060a2be20f0c0f703c10f7e1ef83f88853158423c44258956111a20dc0a10139105614288c50827195432c8629082316c447041b586be06d21fccb8f171a09c41fc8106881f0cec3c741258152049205bc5dd016e023219fc33b166106d60da83230cd619cc5c6862d067e23aa206c18110fd0cfe0b58163067d06d61af81b5173d102e07280e901091026226815f0969101e1b183270a7214cc42d8168880b0d7c19144038cae19c40eb825309611006124800700010ffe08f8a40829b0d8c0a6406582ba01921fecbc506450fee255844a87f30434481438984920e221fbc16b021a1f3a0d6c1ad03210fc61b1818501ee))) (q (ReplayFast.packedGroup 6 0x85602a8215060509ce064835b013d09061d5852081171774314808a826f08a411a8136847b213c42e829701dd01260248106846f03fc017806d04cd08ce0c1889682ab15fc4208155095e0c4a117c1b70241089e13282670612020a02bc0ab00ae0c54041421187d601ca0e9c907013d074614681ba8397126c0d884968377060c1c341b9921e01ca024c049003501fe14b885d02a60bbc03f803505a609820d8c2110b09069e1a3826883470bcc42f8347068600d20d0cbb3117206e4425884e833f0a6400589b682bf057c2218928833b0a9c133419b87c6065e188803483270c541a9418f875e06ec29041478956125a0a1c1c714b104f647d828b051a2d8209cc3190069045e14d803481f7020c1334095812a037a07ac0ab044e01c2079c455103503c618482a304c903be1328309001500b6150802c81db08cc0d881fa81b30e741bf40b1853a067c0d140a3800a051a005c00b0285020e00580f48103002c0d0407f80160d3a03ec00b03a5019e00589728083002c461403b8016028a010c00b004100e600581a6806b002c0e8402b80160672008c00b05e607441f2801080270b54134401188e211e40ad8928801f1fec058400d84ba2e4c106400b822e00e44cb803513d2003426283f70016003c503824d06c60004339871b10ed003e01a8423066e00341c284c507ee004406580f3001603b4078824b06ca003c18d876b0e860a040c280130056248a008c3f7006a0034005896712f2092c1b2830305ce06a45c78bb5050213144b4832306620fdc1b280f301e200ac139400f80160fdc1c681a8801b08dc11780fb001a0cdc2118035078a0e0c0a781170a82003c14b8265056a09e2007c337084600d41e28383022e03cc117823d032603c402b8237084e090425b803b175e04f40958121001e0044211823d0a4608bc2c483f700821e2443a88bb10aa120c21a8a188083108c11e8523045e16240768041100e207c40e848309da28b2020c423047a148c1fb80f100fe0fcc1c48775086a287a01dc3f701da03c401d80670f0900461fb80ed01e2004403e400f845e00d42c4823d066e065c211838307ee003c19f848312f225a41b18788801f253c4ce800f12e100ee1fb80ed01e21e1404180810edd00461fb80ed01e20d42006c237045e0034008403987a60362007c241045e04e41fb80f301da03bc06583db0e761e5401d8800801b0f4c08b400b801624f4006811707a600d4001892512460fdc19b8423047a08bc0c9838312660d8c0c2800e801b045c07980f10556047c018400b801624f408b83f7066e108c11e80f301da03bc11780f107a600d40c98383001900d608b83d307650036006800f00fe1d6401a872c801f03cc07787cb006a1d22006c3f701e603b407780f101061d7401a872e801700e4005811704ce0cc41fb800d001e249c1e98357124a248c49782cd076624ca007c11707a603c408b80f300ae0cdc211838107fe03c408b80f300ae00c4020819a801b045c07980f1122e0f4c02b818e801703b4078800f001600343b4418f845e08f411b824111e20fdc19b8423070225141b0818e8073045c1fb823d046e0904117840100720f4c47883630766255201cc1170072097c43b404181f20fdc0208361135a072c4fc404187ee26ac0e589f6807303cc07680ef00821cc401c879e808303cc0768041006a1d02200c93d07fe045c19b842307a60ecc1c1418f87ee0cdc11e80ed045e25040c789370302205a1ffc0f301da03bc3a180350f490f5e15f80ae839f001c05741cb830205ca03ec80b00fa1dda08bc11707ae072a008c1cf002210741e341cb927a08dc11781cb137600441d883f7138227c44cb8249000e071c0c5895c87ef0cdc4c143f38efa01fc45d400f81e603b4078873f001e1caa100c1ab04010fc632a86950d590f6e19f89dc871f09341c74273923609cc35c828104ce258a19bc33713750e3e1c7832687af08dc11783c501f506a612581a8873306ac3a3433787ae0e6407680ef01e20cda1ebc237045e03ea1e9c0ef01e20d2c03943bf85aa09921d9c4c101b10e664e680ef01e201cc0cd833102d603b40788097013205ec1ad86e2872f0a5c1334393800606aa1c7c0010ce506a600081a8871b0d841b28a1287131df43bc84ed0efd0e1e285838c86bb04b424443518102020c3b1434184e2000432c433f847a08dc120822f0262269219bc099065201ca199c959113508864ac8220863f25641c4421f92b2087a0e6c95903990c6e4ac835c83fb25640fe422592b208920ffc95903fd01164ac8044861f256432d413392b204ca183c9590c5d02d64ac80b4860b256433b40b192b202c2181c9590b410c064ac859c85db25642d242e792b216a2149c9590ba50a3e4ac8b9c841b256432241ed92b21a620f4c959085d06b64ac8696835725642d6400192b20002060c959018106464ac830083172564173415d850e02be4ac80ae82b325641764117884603bc20e80f1033601cc0bc835881f7072400840f586a20d540e840e392b21934324864b0c5a1a7421781670a5e136204dc15702410256105809b01b5022631f8683077d018e18d806280bf045c07e402980be05e403a809502020644104820b041a268c04a8089130203a407280ab00521d8c4ad83930262276a014c0e901d6039439580290416) (q (ReplayFast.packedGroup 6 0x2c40cb807d05e60af410683dd00262c6a0cbc07d05e609ec0a7839f06ee0aac15e83c1032d06ce179827b029e0ca40cd82bc8163055405881a383460bcc109827a816301f417980b1057a0f0413d814f073e0ddc0cbc035062e072a058c2f304f601ec06d807d06220b7425f83e9016205de5938bfb159d02c65938b1f1522010c59180b1159d0556179815504f600ec58d415596360bcc15e81f300fb0bcc03e82bd078609ec0a7839f006a0c5c2a184968233001c11f40cf800e0e12066c111087503160d980ce80fb01f406680c505e6053c16881c5042206e203ec0cd018a0bcc13d827f06e6065c03e831105a200ec16b83eb07d204642a281c9093d046603981b304f609fc1b982b30b0205dc0ad811900550336179899904f6053c1cf831105a2131401a82d707d60554063c07301560e0a062c0c7045208d412f807700f203140664197832e09ea066c2f3019a09ec165803484bf08d411482f304f60b4416580f0818f031c179827b04c6039412f80f084c7031c179890505a2098c15e83dd097a0d621e2cb0d148e222c57342d1833609ea063c2f300f2031c36683eb05790a7e1798151028e12ac1e281b10a7e11c416882d704f60a7c01a43c585e6051c281814e82b73064095815b09350ee60c3836507e21f8a1d9c41703710ebe143840e811b032c1b0808c826f04dc60c433d867a0a0c12d41df89ae134c0ef855c8757163c2c884d284eb0a3449f42018496080404685dd05cd080612580910cb209d402582008753032c1c042cd86c60b321c9c24d16510d1e0c08346871b044415743898812111a085c10b15210e1e1e08034870b0b14057436986fa0584055809480b70a2c088869300b50d4e256844886a3299453881c715050d06125834082bb00140ae421580060852022c24900890d3e125839281df0a64077419b874a066a00fc01f139500a6014891e805f00bc4e34087810e26fa022c0050089041e5e88106868f061458042cb862e0b2a09cc39f02710be61b88034840b0fd417c4069849a088403441c9840a04dc0e442f9871609b417c833f86d218f218ac2a301050aae16882d700690a860ad84b680670aac43988dd023e00ca131c3c50579094e16a8c15077d08e60bc8078844f0d940c3803684470bbc0418227042700ec134420d878e0af20ddc39f074210920cfc2cf0069064e126820c816b04c405a40f1857a020413f40eb85ca076a074c34b065d039e12581e881cb0bbc42f40c1879e294a05cc347006902c62a482a0810b0dd401a406d80da00bc4e380b1093a021401a83ad0133025404c4085803e272c036808507820cba042c0b10502021c4df8029123e001407480eb06620d4a014c06d0052118c4c089a312b626e4036802f138e03a40728181010a17743058251029e276a058c02f138e01b413e408780da00bc4e389b7134601b401789c7109e274400f89cb097e278448f801f139601b401789c7098626e44f388ff037501b601789c7003e272c1bc8981132a0d6c07480e701ca021c2ed85ef0172094c4dc404f85be078a017c93b005e26fc003824b132a26e400f89cb009e08e2032c2bf0579013e07380e5038e0302017c01f139603a40178029009e21cc4e8826705020aa426184bf13ce14744dc89e11346142c1118183130202ac3be404f803e0d2c4e5402f923e007c4e5834b1276092c07480eb000601b200fc0e9009e260403280e5003e271c04385d90cd6177432a802f137e01be0eb828104c5013e032801f138e256c02782e505be276c078891f00de0cc405840f1805202ac04b8213120e127a058c01f138e268c032893b00060244440406f923e0cfc037404f81d60394027865304e901be01789bf049a03a4075806d86061704451801880cb007c4e3836113020d6c1a780b1005e26fc133826501e203f4080806d00de03a407380eb0e520c5403240f1923e00bc4df826704ca0f8c00f89c701d2039c07581930d961ca439a828b04da274439b80f1075200d2058c9a3050202c40bd8029033e247a058c01f138e0d844c0835b08c602c20cfc0e901d6067c08680ff02d626e45c286270b820d420cfc0e901d6067c08440b18502247c07480eb01620d4600c833f800624ea058c5c1123e093449d80030605007e01789bf01d20394058898106a20a6448f801f0b86177419f438186c60ff443540ef81de26da1a8c02f137e09f4077c0ef04f5007e07480eb05020a5c1a8801e833f181400f40b1870a00bc4df83810162067a1c2c0ab0703256c49d891f005e26fc12680e901d60394001821506060b7c2e0885d002e0d464e88111134500be017891f049a0d444f0800501d203ac3f4810d002e17041814351805e247c00280e901d60cec1a889c7050e0d4e4a1801886a300bc48f8337800a07861268001077100be19b8981015600bc198833b00ee05e44f0402f866e2604014846301560d6c0f089c7064619ac5c783510dd600ba1a8c11f0fc627421a7c02908c5078619b89810052078423180ab06e60df41a7817901ea2f6a1a7c9e713a2093c18e80e901ce278428e833b0a161e0c3b083e706b10cfe04289a3030226e219bc9a3014e26e218cc35f0d3e09d421084cf0d5d0c4e1be814e859b032c153c6ad011a178436842a1819620c2011c1850045088e2858365030a088a08cc11901f9) (ReplayFast.packedGroup 6 0x6b2130c1310161080e0d5820284bf2ed40f742598356183205ac0010c99002e00580b4842b002c10a40f3801603ca126c00b0731038e00580e28497002c19941af801606ba124c00b0b15091600582ea847f002c190422b80160c6a052c00b0149084e005859a8423002c18241f980160c0a0f9c00b060107c600582ec83df002c17341ed80160a4a0f5c00b051d07a600581ec83cf002c0f441ad801606b20d5c00b03550006005800083cb002c31c4085810a118a0e7c00b060d072e2ea83de83930d6c23141c5830e065a0d9c35f0d71009e0bc8165004e306a099c00b0266152415f884d09b1037614b80dc80af0cac02b88688347104c0d141b186be0a2c21687c0834706d40cfc80f1189066e0058183073206ac0b5860d03f203fa016c11f115e018c0164197801617aa0c5c35f075d003600582c5001902f600580bc817f002c05f40cd85be03320a7c2a9032d03a61bc832e8163002c2534039838e2a2a005c0390496093459480b1001603940418268816309341248b1b0073131400580e9007602c401c824902ee062a058c0e9049a0924058813a82730af4092c2f1006903a6124824b01d22c6208bc317077d02ce0e38166807302cc01c824d018d02ce05980e980162e5206cc3bf0965031e5768131152902ce01c847b0492042a02ccb9f174623da01cc03900b209245904039801600e406c8268807300e4005803b80760d0c14a8260807703940634039849a09240588b3a801700e4005827f0166002c01c827f0075017602e81eb0ad1031608b8b088083079c095403b8016053c15c80e8807300e415a800b04920934125804116d6031401d82aa818b00e4124804104962dbc1268b6b056a0c2400584c509860cbc5ba8b73097e0f8c5b88565006a15241d387210e4a13c42768719018a1c9a020c039049a092c00582b502aa2ca41a1832e80770d141974039856a00e4005827d03360cba01cc00b04fa00ec092400b8492002c01c8b1f049a092409c80b10016010401c8b2716422c6c1bb8583164a15bc25f8b230a9226bc39341398166002e167800a822f0914568400b80160e7c0aa40d9849a092c5f540b981b20dac0aa82ef04ee02e413040d990be0dac0aa83870579016603980b28083131406c804100b2039401a80d900b20e7c1ce81f081a30a5c1c44059849a092402c84c116fd016606884eb049a09245728aa500b22b0c06d80cb0e260e841c1405981a213ac02c824d01b209240208373006a2a1413d80d9097a09241268139053a0a6c52d896500aa1c0a068c24d0492016457284bd16fa010406c850b16ee0344552819f15860dcc08b827a833f00e403d80cb01b61c3c26784cb0e1608ac38a4059849a12f41248b7d01b2016401c804105de09dc01a83a106e22dfc1c4824d04922dec5bc830d0e462dda020c0d9049a09242628b1b0786106416980410579065e152803481b3130426280d9130a092c126824904ce2daa0aac2d3033d00e601c8155049209342628b1a81ab0ec406a4039807201cc0aa8249027605dc085818b80861c5a0aac0390103004c16a80e501020af413b83be807300e40a7c24b072500e601c80b38496092458c403981660b5401c80c7834e00d201cc2d5083209a419480c700720efa08cc2d9054a0992059c39f073a099c059811881130f2c0444125849a092458d4119882e0924126824b16d6046419680c68233092c1248ae3049a2dac1b78ac106da2dcc1d0841f15460bd406d80cb03761c4c5b6850b097e2dc2063c2bd05560e741d181b881670924126836b163501ce179807304f60c4c059812505e601cc13f837304f60c4c0598317006a0a7c16b82bd01e20f84009818a80fb001c0028a3480e70bcc02c8073029e09ec140807d02320af415f80c7015d04661ad83b1071e031e0038a65012629c203ec2f300fa016418e8073029e09ec140835b154e298c55f83bb02322aec25d81ee80e7016418e807d05e6055407280c7029e02041e381f107c20a640394155955e2b3c548805900fa2c9c065814f06b605dc4de40c785e609ec01d82bc818b14144a5407380f20314039405981620bcc063805914ee001c13d828107ae0af2063c0b100b2093c03e82f304f6053c1cf83c708320f841ee8197053e0acc063807d016201641d88313049229dc0038154832f0bcc13d8197024b068c2218124834703f4471815a832f053c17984970a0602ca0c5c6c3056505565a08ab3152a2b4c58581c7031504fe59c84531681033644586e1019902ce03e82f30395016602c82f304fe09ec1b581c5070d016617982bd057e09ec1408059039e299202cc07d05e604fc0d984bf184e0cbc06d82bd057e0dac155827b0502071401a83e907d60f24261826b039e010c1a88a830166016452f854914c1016623d80cb0f3620c4412882b03ca016429583ef0bea20cc33281b105d2126c17d80630e7904fe0d982f3184e01f413f827b06d60a040e28387006a0af41f582bf154e055412c864d0c5a2ab455f81c7027e059a0aac00714c502c605881550366068c179819704f6071603e82f3062e126c24b827f06ee06c20cbc19705e6309c554807d15920cbc15e84bf06d6036c021817705562b1c01a8ac50a920fac1f480b390621f8405988da832f0bcc1e0803506d609fa058c0b1032e071416a8b1a838b)))) (q (q (ReplayFast.packedGroup 6 0x21e1278087166a27cc5a08b1716962a0c1548a5901422afc0c0808901cb1834315840c814302ac04c835b06ea05543d74051806603bc25d845900a2114c0d68b8d01422d1c52a8073071a2d52050c165011a114c11f80730446090c55c408d80e62c42028c26b01422d2c039811101ba09845ac40338066116402e84c68067116402e808d047a039422984eb0066014452681ed14ee000c05240518066048c0998b3114aa2d54172813100a229fa099c165025f045456c412388a600cc0918a5514fe000c0344123849e021c229843108b215240c981e9017a1aac3468be1025e048c09b813308ca058c14a412f817a05fc0be81ed0c5a064c346810101fa05ac08684d909aa059c05883350b22145c0df812f12550676525807514e9059610882d70d3a043407f80fd02d6048c09940e588a600cc5238b0903da29c400181fc811b11640468b350066039458b811d827e2964541842b0006023c5c781ef035e2ed413b804d0fed03960468b35006629640f3834f150500ce2eb8135116600ca02ec35702ca1fa438e8179088a0174274408d872e0d5407282230119040e00181b081b305e460d40c9823a09d2008c3a50021028659a80ef14b1023617c8bde81030b6c1aa8268802701cc0098081036e213c06c81a7046a06f2044c3610cae177c33881dd03ae02341918089064d027619d821e809b0d6c0bd81f30b7e07c42e58055002e09b400d80190206028404e804c802f05ec00181f30b7e015402882150206032420d8016828f07fc306819d05be051c0a884f7025a23a401e419d83f212ac1a0828107f2109409684f704ad00d616782d30106067401a41d985aa076205fc007017d08060c1836504010a562b6853a851700e458c4225850a089213ecb2108aa2c9a13bcabf08a62ada139cb5108a22d5a0d3cbaf022e069a138c3611335095658f8453164d094653d84531505035600083410ce60352126c001052907660ec826884970bfc5854249962e114c587424596be114c5a8422d9506115453e4149829223ba115c0b510d908a617281e2839317c431481c883ab0eb415841c9976a02ee0e383bb133605a413980ba81e3039411e82d5002609944bb80f08363015415240f1802203c20a9c153162105065ae845516a903760a080dc834f069c1508bae832b0a6c53d418794a21144529415388aa2c5a06ecb4d08a62d62061c001018503461ea8ba311d501fe072884f10ba01fc06e81530102034209dc3650455003619d800c802b0f5400a813a812b02ac1bd809502c10146001805500a207e20c2c2d50e39018644880610546068401a413b85ca09f2095c1110361033614580cc81e70a2c0888003009209c2065c0cb054d0336066827081d30b941a040df8006073a06dc0f50201023e12584370499010e0bd81c8807718b4208403980762a2c039803b153600ec01c808f00862a3a047c37902a612741c38035069203a2021c03b007213145508455038e07940f5817b0be218a45e78167019205ac05d83b1184e03a406f82b712ee0754114822d020200440954039807601cc54d803b151e00ec54484c5154200e4546403b8076010a03ac0030355010e2618043098a2b340398acb15be2b740798ad88087130c0c284c5008601cc58b8b1100ea29c2021c185098a01cc0218b5716be2a0403ac4550555010e06d8185098a010c039813b011e09dc00280750571023e0398af315f215bc1e88379097e160c04c88d5031e023c0f2413b838e0d4457c8b59000e0a3a06dc4c5008601cc06d8195155a04ec5558abd15722afc0c18131038e21c20c2c4c500e6042c2618177160e2ba45d28b2481b7130c06d8add098a036c5928b1500e609540d5860d15ee09141288b8281b701cc26280db15962b7c0c38ad881b7131403980db035618340c28ae70152214a0c2c18504920b7457c40db819601cc26282cb000e01ec0ca80db00860d445348814859701ec0ca80db0276042c27582cb05a10ba60e3827685cf1b4435640b98222096201dc03b017217f216ec0bf16b10b6600280be84ef09dc5cf42d78262115405840f3830603ca124c1c705ad09160e382448073115401c8248830f061c07942d784ee23ca168cb6715c22d9457d818707b10b2e56783470196201a162c005148d0ace00282b880eb0de4159807508c5084e10982b8857f060c05ec197086e02f215ac2b51486000c53542b99472001c52442b5800a001c51b4213800629ca0d7c213086e06ba04dc0ff013604020a6c2b5157101d603a814c80d703fc035810084eb05d407f41918322079a115c185045508ee0038274801b001c00641b785aa0702076c1b701d9036649480d880bb0fa402e4027804e1fa20d3c2d508f1068616981a680230c2c008401d800a0072068c1a101a221e411d852081130b84171839101110ad61ea8abc854f0d940c382a685670de40b0427382f609ca0e5c2e50262072a155c007039d0aa6001805505160444152c96103e50a7e568807315b10a760c1831884eb044413a409d8192027214dc45114f90a5e0c1824c80170b9400540d581aa0c9214ac6730cb2067e0cf84048527078c1438048815b0dcc056809884bf097c192428f830602fa12cc259055d09fe0c1824a806f0d7c01b427d82621232131c26303c509ee19e836684ef06ac3154263971e) (q (ReplayFast.packedGroup 6 0x24455d404b80ee008c0258b0d16120a145388007097a08ac589407d87f6090401e404b80ee008c5478b0909822c5425e824b1626062c5238087155a012c0ed40778046002c58340238046130405f800b163501c600380051475008e011807100ee01cc05384c114c6001c0544077804601c403b800b09822abc0c084bd163a2a445918b25059a2b3a03bc00b098200b40398077014e01f4054c1ab0c1a05345444077805a042c5928183170e183410981aa80e3008c005807700e602a405b8369015a01c40b58a8114fa034452e40b780e613045408a7d14ba28e40c182d88153008c054807700e6002c05b8369015a01c40b58179000e0a5c0038b49153e2d5c5ad81ab04b20cec11586c5033102de03984c1000e06ac30680b7052e10dc47b40b79692295c54f838d16ad01de0548023001601cc05b8369015a01c40b58a91164203445924071815603d403b807107ce227a05bc00b00e62c745248213152202e459040a9804600b400580a9016e12f453f8337147102de29384c100e612f400381f303de2e4c5da826f16b60e6c1478a9c8153130401680a18426066c592409d81da048201bc00704b1008e0118b29006e027426084bd0046002c5958b1916662cc40e880a11495008e01b84c10045022e055808a8047002c01180bf1635022e080812903f5008e25e800b016e03bc14280f302d6022c01a802304362d6a01acabd006a2aea045c00b016e03bc045810d022203dc03a80a914ad03de540803514fd022e00580b701de0a140fb87cf16b605ec207835b08c6022c54f40f3850a03fc08681f716b62a04003809081df2d1c01a8b48816f2c9458e8b2303060d7c01d82e68123085c048864c813b12f400580b7013a2ca205bc037098202dc0778b39166e0a140678a7681df03bc20a8b4716860cec10f8a7881df2d245a88285019e2a0205bc4c1006e002c0178b2516362c8c4e18b1d016e060c1af829d0c4e19ac5c281690d5a0c8c193816d02de1b3c36883cb066a0fbc32b85b1159e231447b81c30512043c32040b7964a2c6c05b8b1c81bf2ca458c80a7156103665318ab501ee2ada04ecb31165a2c6404e8a7481af2c745488a730552292201bc4bd006e130400580cd96322ccc53a80a98306023a034c5810a7e019c2394037806e00bc0548069098202fe59f8183011e29da034c47b0a4e13040348b5b030629fc047c007011d01a6218833b036a2a04003821f00d207fc0488159011e115c362864d058605f436986e7067a145c0ef40a980162c6c00589c3164610c454884c1164a060c0da803b053a0ce419a865905c60b843448a73118a035c04780030521015e0438212806f002c260803715262cbc58c8b33030602fc53a40378982002c01b8a9d152a2a4401a8a9e806f002c02b803701522cec59f82e50262060c113865f15660a1c0438a4c8153029c19d81b516ae2af417280a314ae021e08f8074806f2d6c59e8b55030600da02bcb2105ca2c6c592810b020900d619d81b48017002c2628057010e00d403980ef01e207d40d68b8d02462a3a043c23d006b015c01a8b0880af021c07780f1019a01cc02b818301b20654013818680af021c05480cd00e62d5c06f803f00ae09cc11f8abc81bf2a0454f8b4901b2295c2158b8d0719036615f8a5701be2a02054c23d010d02860c1811b16622cac01d81730da2019c356835b06c62ac4231820b02c1021e07d8035019a2ccc5258a750306009a03ac21901f900d607d8075001600d41358087098202a203ac0fb019a01d401a80a1019b130400540a981b22c32050c08b03462cdc52682a914ed022e52b8a8105522d22042c10d020501d654a81a3153d01865ca81010d962e6a005c00b06962e541338311010a0d2c0d081b900c201d2042c00b019a2e5203ac03903aa2242018c44d031e00c2025c3810096051202ec49706ba1262005c00b05aa09a438e81c10067045c041400b801600ca02dc08102320212019c033006a016c5968b0f16722d0c55b818106c21ebc16780cd01062944045860b112d016e01a8033165a2c3c59c8b431532068c5a88a7b055202845284035806a099418a8268806700cc16a80138e3a004a019c07301ba00cc55b823f161d00ce03980dd00ae294406f8a7a804f000c047400b80162a5422c8027153a2a8454781151515009e013805d010d002e00580a908b200cc02d845300ea092202dc027035a07b40f58b8f176a016c03a803b167e2d6c08a8adc80eb2d7c59a81a31681016e5858b15033e2c22019c033001602a4043805b08b2114c124811d1669016e0d681ed03ce2e3c2e08b8d00ea03640ce80f30346016c52640f394ae03cc54040d996162c545238b1302562c22054c00b08b201cc06e80d9053221a411b82230662043413c81ad03d602c41ad8b8d176a04c405488f706462e0206cc459006601cc06e800b010e06b40f68b8d0246014401d8b5b02ca2d5a043cbdb0fd203640ab822e80eb2d2401d8b0c80a32d7c58b8b4b04662962005c03300a2021c25d8075026604dc0058b3b16aa04bc5884137966205945974133968e05945a2412381520f1203ac07501f70334132826906aa053a066c2d3059e053c07d40758976021c22981ad0d262e345c781e7011201d40ce80cd149a295408a8a3e80eb293c03a8a788113291c58480cd1619) (ReplayFast.packedGroup 6 0x2d244f58b5b050a07f405783410352193417b82c305c609ea00dc00d003a001408d80230036007c01084c3004e034c1288277048a001c100402783ce08fc32580d88043047c09a88dd0986238c1648041006209041a9401f804603740d681e7047e192c5448ab90396036200dc00d004600140438075021a025400d8251048a001c13f401b815a065c021830e800b00140058b0700460034002800b164e130c592821305d22b3a002c00d000a12fc00f80390016291c5478b0d162604f408884c314e22c540a4823a800b032400f800d0072008c5848a47151e001414380210492054c2618a71097e015403e810d020e006c09685bf02a2193c0274021951e003425f800d00722c241438005019207b413185c70b62130c16f82e500922c4408680fd11c601f40ad401f801a007c25f80390046008459580c51662292c00280a5051a044402282030d4a044a010c00d003e12fc0108a3d153a2a5c0e884c3153d0086006801f097e0084011800b002e0acc04d81ff03f205ac31585c102ce02cc1a8814304762d2a010ca3f15aa2b6c0e884c315b9007e00684bf001a00e4005801f0986012a00fc00d0046130c00f8a8b14ba2a8454f831f038e18ac5cf401f801a130c00582b30046008400f802594ca2a0c1748a80804328fc52c82e914ad007e00684c301920a1c00f8021010a01f2010c027035203a40c0804d1571007e0068027019e060c2618b50803b05e40358036802f05d407680fe801b002c0068b1b001a2c2c00e8023001a01cc1de8b3b018e07b4058810d0fd2029400b8070803b0034585801d001a2ca4006801717b61fa40bc810d023e03d459b8ab3050a009400f4017801a008c0058021027e005c5598a77005b06040474021801a079c18f8a76803b0034585800d149a2a540068b29001a007200fc4bb167d007653b8287000a0d3c0d4860d0c561034047804d1565003600687e9021a05e45ed802300160074583801f01ea2abc0c081090c1618a40bb8168803f002c00e8b07001a002c25d80a0803b00343f4810d02f22f6c011801d003e054c03984bb14e22c2458a80070042291c08f80f5161a08945564021800e06cc143864f0b7e252200fc17917b6029c00f80f514c612ec003819b1579007e3f4810d0046007c0c48a3d00e612ec5498a9f050e07da00fc00b05661fa40868021033606ac30682af09762d5c0398b32803b00343f4810d003e007455681c509762c5200ec023162e1fa40868bdb02f203d45478a4703ce0b5c00e808d050e2c2200fc01f014e07b401d84bb157900860cd8001035607e432c860d0b820a4c010401f97b605e407a801e804312ec52b401f80160acc0e74017810e00b2006c023001600345838b1704962c4c00f80170cd22ed45c981eb0492054c0398a711612001c10b886d161a0a0408f83fa803f002c5838b1300462c5c5238005003e09240a98073161229c414380a310da0b7c547864700aa2e3c2e08b8d0d26006c044810d019208c40a880ff004203f200fc1eb176a005e4bd8acc801b008c0058017001a2c9c00f803504aa09f40398b19005a030201ac02300162c9c0f58035155e06040bb81e4806b0724567401f8016008c00f827d00e6035c58c401f8016084c0e7400d802e008c00580a7001a007c01a800704a200b45314035814e002c0118035007a00b6055808b00ea03e43218063119a057c18b8073055a223c1d9401f803e00b201ecabf0152115406f8073157100b600582b3014e008c01681ef03f207cc3148bb50d3a2e345c9803d06761b64436825d064a0eac17e838b07da0f3419f84eb173e14e4028403d828201cc598402d807a02d4016403d94fe295454e8b4702220a1c0814035817a03742298073169e2d0c0488b2c801b008c0f380b9019a05ac00680ff0202055c04e808b063e02da006c02303ce02e405f81eb176a0cec4bd800c805b21b410b8287149d005e011800b00f200d400b827d00e612ac58c84c7028e084c02b811f155e00f40c0836109ee017200bc02300162c9c00b802d010e2c64060caaf06c206040708ace802f084c00b81af155d005e524821314e62a4405081f9004e030458c824306fa0b7c00b40c18396051c5904035803e008c053803513e62a0c5ae8abf000e0cec5508087011e29640008159030619cc32682c30db221b41ad8205002d00d603c80d10046002c22a80350566038c19d800b01a2115401a82b300460004339864d12f603044364035814e00b40438ab114c62ae401a8007028d030614f81b5050e295c0a380c081c705040398b31028e131a068c02303d6079c5da80bf067602e4066897b02d623740c88a3e81730c7c5414079804602e4053807902d602f4066825101ba114c13b800700e62d3c0438b2d0676038c0b88a50819b07ac0f386290d3a059c05f83b5039902fe18f8a7e817b2d7419d80bc80f3002c01188dd00d60acc03c8331017a00040e7867308a625ec56b40bd9506087c5a940b98016008c12a823f155e015c0e740b7847e298a056c2ab14f101de0058b07017a06040c180d7155e0254592404b819a2c22011c4c5004500de1a68238804700dc0118b0a801b2b5c56d800d14c900de02580770046130425e8b151626092c5668a8f07522ab40568b0d008a291c03a808d14e2043401b40ad805a0b140f040a9956a))) (q (ReplayFast.packedGroup 5 0x2baa008c005003e005400b82d5077e09a4140833100362bb45338003004a097c03f83b100220af2012c0d515d5006e00f82d504d2094c0408139024a150c0418117092d005e0028aed002a002400282b5002e2a3457481f9171e12f42608af500360784575401b802a006c1728aff03662c1200dc01503c624045804017800a007c093801500120ad403984c103f207bc5c78629002e019c2c0801b013605ac012802702f608245c2849f15f6013c57e402780e6027c04b83a306fd009600f80670b02083c1038025093e11ac15d8544803701cc00f84ab0036126416381d2804b007c0348498803f0094039801f00430014575401f804e00a400f80208053009c00a800515d2299c26284c100062bb41268af6804f0054143800515e2033c5334025800a091c578402195f2114c5784015800a005200fc00b04a9005600a80291482009400f8aed01f62ba45338af108a62be4010821e804b007c576807315d603ec57489a708f611640038acb14ce07f411081ef0ce6193431585f1004a2aac01380c302b2096c12f868b05860b0414183b70d11009e0108af901762b9a012c2710962008457c401f80e62bac54680fb15d22b2c00381ff0c56007c55584c515f22b9c059816b01b5007e2618af702762b9a003c00714cd00565208af307a21144578801f15d200fc26282d504ca2bac57682690bae0a0419881a7043a011c2b18aab15ee016c08d818d0029007e1e8801f00471314576401f95e60f44010801f15d6299c00384bd03c22bd2010c33b097a2bd200fca8d01d62aac533800703fa19cc055832306b6026200ecacb1556024c574401b83760dfa00ac02b00ce017a006c3b100c9001600a800500160a2c0064005801600545838005002a006c0058a910046003425f800b04aa09f4261811b00422c8c5928b1d159e060c0658173155e086407c80f4803708fc0068005002a002c557808700ed005600a800d00722c2400a801b001a12fc002811b0046054c12484c300422c3400e8aad16260ee458a401d8046001408d824902a600342618021161a0a1403a810d003a2c4c4778b14803b1a8c35286570b621f8c02181088037079c18f8a70802b003401c801514ea006c0168ab0803700140068039001602540254015801a12fc00e801b000a046c011801f002a008401280e5063e29fc54083b914f1009655f8a63157a001c1748aa68043047c03e40158046005411f80e5063e08b200aca89157e2ae400a8abc803f130c006401d800a0034011807b010e01d40868095003a001c1a880591501007600684bf0046007c00e8024803f09fc54f401d801a00e4017831d0336) (q (ReplayFast.packedGroup 4 0x140058a67069e03ec5204003800a299c004800314820a64111827906b6003a006c00515d100060028001000a0032000c01115d200045334007800e0022000c31f000100362628af915ce00343168acb016605ac030401180722baa000c00101cd003e000800e801b00040f6400b8002079a004c1cf000300440028009002a2b9c5558aeb1596299c001834f03f200043158b8f0ce6004c005801b0019004e002800915562be40a5827111e62bb42618af68023007c002803915da002457380f1003900360028009003a008a005c005002a2bcc0058ae904522a32005c005098a01bc5764009803e0054004800d00220b54134825304ca004c00b82b10032076400583d0803300440c2801e802f007c16a8419022e0c2c0db84bf0419004e00f801105aa00340094011801a0044039800507a1004600a8009000a0ad4574800500f601b457589a714ce2a3400a8055050e07e4000815d02060d042e0864d05820b0c171801904b60e540d28052801b0044002801f14ce003416f82b708522bd4012802315d20054001833b03c2005a012c01f002a000c00284c504ca09a45768281066203c4012400d802a001453380030022007c2628aed001a2ba416a8269006611d2006c005097a2bd419d825f001a0562008c4c50021005e00a8ae90146) (ReplayFast.packedGroup 0 0x5000e0004001800515d9000e00680030042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24013 : (runProg 6 (evenMask 217) (s24013,get4 s24013 0) p24013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h73 h74 h82 h83 h85 h89 h101 h111 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have good : Claims4 f s24013 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z5208,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z6542,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2456 48),Z3462⟩,⟨⟨Z522,Z5540,Z522,Z522⟩,⟨Z1818,(R (R (R Z6980 u21 21) u70 70) u85 85),Z1818,Z1818⟩,Z2795,Z3733⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5862,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u48 Z2045 48),(R Z7595 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3035,Z3886⟩,⟨⟨Z1374,(R (R Z6245 u21 21) u85 85),Z1374,Z1374⟩,⟨(R Z2237 u111 111),Z7828,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3252,Z5007⟩⟩,⟨⟨⟨Z184,Z5258,Z184,Z184⟩,⟨(R u32 Z1636 32),Z6670,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2482 112),Z3536⟩,⟨⟨Z565,Z5586,Z565,Z565⟩,⟨Z1854,(R (R (R Z7117 u21 21) u71 71) u85 85),Z1854,Z1854⟩,Z2840,Z3794⟩,⟨⟨(R Z1040 u83 83),(R (R Z5984 u21 21) u85 85),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R Z2105 u9 9),(R (R Z7648 u21 21) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3101,Z4687⟩,⟨⟨(R u32 Z1425 32),(R Z6348 u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2274 112),Z3319,Z5065⟩⟩,⟨⟨⟨Z265,Z5302,Z265,Z265⟩,⟨(R u96 Z1655 96),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2672,Z3619⟩,⟨⟨(R Z694 u10 10),Z5704,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1937,Z7353,Z1937,Z1937⟩,(R u121 (R u113 Z2930 113) 121),Z3842⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R Z6058 u70 70) u89 89),(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R Z2162 u10 10),(R (R Z7672 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u121 Z3137 121),Z4775⟩,⟨⟨Z1476,(R (R Z6454 u21 21) u85 85),Z1476,Z1476⟩,(R u101 Z2326 101),Z3352,Z5111⟩⟩,⟨⟨⟨Z379,Z5453,Z379,Z379⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6898 u70 70) u71 71),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2750,Z3675⟩,⟨⟨(R (R Z775 u71 71) u111 111),Z5749,(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨Z1984,(R (R Z7434 u77 77) u89 89),Z1984,Z1984⟩,Z2984,Z3866⟩,⟨⟨(R u96 Z1247 96),(R (R Z6128 u71 71) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2204,(R Z7688 u89 89),Z2204,Z2204⟩,Z3189,Z4918⟩,⟨⟨(R u32 Z1533 32),(R (R Z6481 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2378 112),Z3430,Z5146⟩⟩⟩,⟨⟨⟨⟨Z141,Z5224,Z141,Z141⟩,⟨(R u96 Z1603 96),Z6580,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2462 48),Z3501⟩,⟨⟨(R Z535 u9 9),Z5548,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1824,(R (R (R Z7056 u21 21) u71 71) u85 85),Z1824,Z1824⟩,Z2807,Z3759⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5872,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u112 Z2058 112),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3044,Z4171⟩,⟨⟨Z1383,Z6274,Z1383,Z1383⟩,(R u48 Z2243 48),(R Z3262 u111 111),Z5046⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5262,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1643 96),Z6684,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 (R Z2487 u111 111) 112),Z3559⟩,⟨⟨(R Z591 u10 10),Z5649,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1859,(R Z7297 u77 77),Z1859,Z1859⟩,Z2866,Z3806⟩,⟨⟨(R u82 Z1139 82),Z6008,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2110,(R (R Z7653 u21 21) u85 85),Z2110,Z2110⟩,Z3107,Z4733⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2281 112),Z3323,Z5069⟩⟩,⟨⟨⟨Z310,Z5306,Z310,Z310⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6819 u21 21) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2676 u114 114) u115 115),Z3637⟩,⟨⟨Z724,Z5720,Z724,Z724⟩,⟨(R Z1946 u37 37),Z7361,(R Z1946 u37 37),(R Z1946 u37 37)⟩,Z2946,Z3852⟩,⟨⟨(R u32 Z1216 32),(R Z6076 u70 70),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u74 Z2169 74),(R (R Z7676 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3163,Z4843⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z6460 u21 21) u85 85),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,Z2348,Z3384,Z5127⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5505,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z6960 u70 70) u83 83) u89 89),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2774,Z3697⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5764,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1998 u37 37),(R (R (R Z7568 u21 21) u83 83) u85 85),(R Z1998 u37 37),(R Z1998 u37 37)⟩,(R Z2998 u114 114),Z3874⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z6142 u71 71),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2214,(R Z7699 u89 89),Z2214,Z2214⟩,Z3208,Z4927⟩,⟨⟨(R u96 Z1557 96),(R (R Z6486 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2388 112),Z3436,Z5164⟩⟩⟩,⟨⟨⟨⟨Z158,Z5236,Z158,Z158⟩,⟨(R u96 Z1607 96),Z6644,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2468 48),Z3509⟩,⟨⟨Z545,Z5565,Z545,Z545⟩,⟨Z1844,(R (R (R Z7108 u21 21) u71 71) u85 85),Z1844,Z1844⟩,Z2822,Z3763⟩,⟨⟨Z999,Z5934,Z999,Z999⟩,⟨(R u112 Z2067 112),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3066,Z4235⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z6290,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2253 48),(R u48 (R u32 Z3283 32) 48),Z5057⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5266,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1647 96),Z6698,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2628,Z3566⟩,⟨⟨Z621,Z5663,Z621,Z621⟩,⟨Z1869,(R (R Z7334 u21 21) u85 85),Z1869,Z1869⟩,Z2887,Z3823⟩,⟨⟨Z1167,Z6020,Z1167,Z1167⟩,⟨Z2136,(R (R Z7657 u21 21) u85 85),Z2136,Z2136⟩,Z3115,Z4751⟩,⟨⟨(R u96 Z1450 96),(R Z6432 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2295,Z3328,Z5077⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5336,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1723,(R (R Z6824 u21 21) u85 85),Z1723,Z1723⟩,(R u49 Z2682 49),Z3644⟩,⟨⟨Z738,Z5733,Z738,Z738⟩,⟨(R u101 Z1953 101),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u101 Z1953 101),(R u101 Z1953 101)⟩,Z2965,Z3857⟩,⟨⟨(R u96 Z1229 96),(R Z6090 u70 70),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2177 74),(R (R Z7680 u21 21) u85 85),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3167,Z4875⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z6469 u21 21) u85 85),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u48 Z2352 48),Z3394,Z5138⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5521,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R (R Z6971 u21 21) u70 70) u85 85) u89 89),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R (R Z2781 u114 114) u117 117),Z3704⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5801,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u101 Z2006 101),(R (R (R Z7573 u21 21) u83 83) u85 85),(R u101 Z2006 101),(R u101 Z2006 101)⟩,Z3009,Z3878⟩,⟨⟨(R Z1330 u10 10),(R Z6154 u71 71),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2223,Z7738,Z2223,Z2223⟩,Z3226,Z4934⟩,⟨⟨(R u96 Z1561 96),(R (R Z6490 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2404 48),Z3446,Z5183⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z5253,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1629 32),Z6658,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2478 112),Z3515⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5580,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1848,(R (R (R Z7113 u21 21) u71 71) u85 85),Z1848,Z1848⟩,(R (R Z2835 u115 115) u117 117),Z3769⟩,⟨⟨(R u82 Z1028 82),(R Z5956 u70 70),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u112 Z2074 112),(R (R Z7643 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3078,Z4507⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R (R (R Z6304 u21 21) u77 77) u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u48 Z2260 48),(R u112 (R u96 Z3309 96) 112),Z5061⟩⟩,⟨⟨⟨Z260,Z5287,Z260,Z260⟩,⟨(R u96 Z1651 96),(R (R (R Z6719 u21 21) u70 70) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2648,Z3615⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5694,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u101 (R u69 Z1906 69) 101),(R (R Z7339 u21 21) u85 85),(R u101 (R u69 Z1906 69) 101),(R u101 (R u69 Z1906 69) 101)⟩,Z2892,Z3829⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6052 u70 70) u83 83),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2142,(R (R Z7668 u21 21) u85 85),Z2142,Z2142⟩,Z3125,Z4763⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2311,Z3337,Z5100⟩⟩,⟨⟨⟨Z360,Z5368,Z360,Z360⟩,⟨(R Z1735 u50 50),(R (R Z6828 u21 21) u85 85),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2734,Z3651⟩,⟨⟨Z749,Z5744,Z749,Z749⟩,⟨Z1962,(R (R (R Z7430 u21 21) u77 77) u85 85),Z1962,Z1962⟩,(R (R Z2971 u50 50) u57 57),Z3861⟩,⟨⟨(R u96 Z1241 96),(R (R Z6120 u71 71) u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2183,(R (R Z7684 u21 21) u85 85),Z2183,Z2183⟩,Z3180,Z4909⟩,⟨⟨(R u32 Z1522 32),(R (R Z6476 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2363 48),Z3424,Z5142⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5534,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z6976 u21 21) u70 70) u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R Z2785 u114 114) u117 117),Z3715⟩,⟨⟨(R u82 Z920 82),Z5834,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u48 Z2035 48),(R (R (R Z7577 u21 21) u83 83) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u121 Z3028 121),Z3882⟩,⟨⟨(R u82 (R u74 Z1353 74) 82),(R Z6162 u71 71),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2230,Z7749,Z2230,Z2230⟩,Z3234,Z4996⟩,⟨⟨(R u32 Z1576 32),(R Z6506 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2408 48),Z3454,Z5189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5211,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1582 32),Z6552,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2457 48),Z3465⟩,⟨⟨Z531,Z5541,Z531,Z531⟩,⟨Z1820,(R (R (R Z6981 u21 21) u70 70) u85 85),Z1820,Z1820⟩,Z2796,Z3735⟩,⟨⟨Z941,Z5865,Z941,Z941⟩,⟨(R u48 Z2047 48),(R Z7602 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u121 Z3037 121),Z4039⟩,⟨⟨Z1375,(R (R Z6246 u21 21) u85 85),Z1375,Z1375⟩,⟨(R Z2238 u111 111),Z7851,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3258 u111 111),Z5039⟩⟩,⟨⟨⟨Z185,Z5259,Z185,Z185⟩,⟨(R u32 Z1638 32),Z6672,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2483 112),Z3542⟩,⟨⟨(R Z586 u10 10),Z5597,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1856,(R Z7128 u71 71),Z1856,Z1856⟩,Z2841,Z3799⟩,⟨⟨Z1095,(R Z5986 u89 89),Z1095,Z1095⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7649 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3103,Z4711⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2275 112),Z3320,Z5066⟩⟩,⟨⟨⟨Z267,Z5303,Z267,Z267⟩,⟨(R u96 Z1656 96),(R Z6808 u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2673,Z3620⟩,⟨⟨(R Z697 u10 10),Z5706,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1942,Z7355,Z1942,Z1942⟩,(R u121 (R u113 Z2933 113) 121),Z3847⟩,⟨⟨(R u32 Z1206 32),(R Z6064 u70 70),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2164,(R (R Z7673 u21 21) u85 85),Z2164,Z2164⟩,(R u121 Z3143 121),Z4778⟩,⟨⟨Z1478,(R (R Z6455 u21 21) u85 85),Z1478,Z1478⟩,(R u101 Z2329 101),Z3355,Z5114⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5459,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z6920 u21 21) u70 70) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2754,Z3677⟩,⟨⟨Z777,Z5751,Z777,Z777⟩,⟨Z1995,(R Z7444 u77 77),Z1995,Z1995⟩,Z2985,Z3868⟩,⟨⟨Z1255,(R Z6130 u71 71),Z1255,Z1255⟩,⟨Z2205,(R Z7691 u89 89),Z2205,Z2205⟩,Z3193,Z4923⟩,⟨⟨(R u32 Z1534 32),(R (R Z6482 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2385 112),Z3432,Z5147⟩⟩⟩,⟨⟨⟨⟨Z152,Z5229,Z152,Z152⟩,⟨(R u96 Z1604 96),Z6582,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2465 48),Z3503⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5550,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1828,(R (R (R (R Z7070 u21 21) u71 71) u77 77) u85 85),Z1828,Z1828⟩,(R Z2810 u51 51),Z3760⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z5879 u70 70),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u112 Z2061 112),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3054,Z4203⟩,⟨⟨Z1396,Z6278,Z1396,Z1396⟩,(R u48 Z2247 48),Z3264,Z5048⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5263,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1644 96),Z6686,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u49 Z2500 49),Z3560⟩,⟨⟨(R u74 Z593 74),Z5652,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1860,(R (R (R Z7320 u21 21) u83 83) u85 85),Z1860,Z1860⟩,Z2867,Z3810⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z6012,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u121 Z2112 121),(R (R Z7654 u21 21) u85 85),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3108,Z4734⟩,⟨⟨(R u96 Z1440 96),(R Z6414 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2285 112),Z3325,Z5070⟩⟩,⟨⟨⟨Z320,Z5309,Z320,Z320⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6820 u21 21) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2677 u114 114) u115 115),Z3639⟩,⟨⟨Z735,Z5727,Z735,Z735⟩,⟨(R Z1948 u37 37),(R (R (R (R Z7411 u21 21) u77 77) u83 83) u85 85),(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z2958,Z3854⟩,⟨⟨(R u32 Z1218 32),(R Z6080 u70 70),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2171 74),(R (R Z7677 u21 21) u85 85),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3164,Z4848⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z6465 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2349 48),Z3385,Z5132⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5508,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1765,(R (R Z6961 u70 70) u83 83),Z1765,Z1765⟩,Z2775,Z3699⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5767,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1999 u37 37),(R (R (R Z7569 u21 21) u83 83) u85 85),(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z2999,Z3875⟩,⟨⟨Z1307,(R Z6144 u71 71),Z1307,Z1307⟩,⟨Z2217,Z7734,Z2217,Z2217⟩,Z3210,Z4931⟩,⟨⟨(R u96 Z1558 96),(R (R Z6487 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2389 112),Z3437,Z5167⟩⟩⟩,⟨⟨⟨⟨Z159,Z5242,Z159,Z159⟩,⟨(R u96 Z1608 96),Z6646,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2469 48),Z3510⟩,⟨⟨Z548,Z5568,Z548,Z548⟩,⟨Z1845,(R (R (R Z7109 u21 21) u71 71) u85 85),Z1845,Z1845⟩,Z2823,Z3764⟩,⟨⟨Z1014,Z5943,Z1014,Z1014⟩,⟨(R u112 Z2070 112),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3067,Z4243⟩,⟨⟨(R Z1409 u89 89),Z6292,(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 Z2254 48),(R u48 (R u32 Z3284 32) 48),Z5058⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5267,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1648 96),Z6710,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2645,Z3572⟩,⟨⟨Z622,Z5671,Z622,Z622⟩,⟨Z1870,(R (R Z7336 u21 21) u85 85),Z1870,Z1870⟩,Z2888,Z3826⟩,⟨⟨(R Z1172 u21 21),Z6022,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2138,(R (R Z7658 u21 21) u85 85),Z2138,Z2138⟩,Z3119,Z4757⟩,⟨⟨(R u96 Z1451 96),(R Z6440 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2302,Z3331,Z5083⟩⟩,⟨⟨⟨Z353,Z5337,Z353,Z353⟩,⟨Z1727,(R (R Z6825 u21 21) u85 85),Z1727,Z1727⟩,(R u49 Z2686 49),Z3645⟩,⟨⟨Z739,Z5738,Z739,Z739⟩,⟨(R u101 Z1955 101),(R (R (R Z7427 u21 21) u77 77) u85 85),(R u101 Z1955 101),(R u101 Z1955 101)⟩,(R (R Z2967 u50 50) u57 57),Z3858⟩,⟨⟨(R u96 Z1232 96),(R Z6092 u70 70),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2179,(R (R Z7681 u21 21) u85 85),Z2179,Z2179⟩,Z3175,Z4900⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R Z6470 u21 21) u85 85),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u48 Z2360 48),Z3395,Z5139⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5524,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R Z6972 u21 21) u70 70) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z2782 u114 114) u117 117),Z3706⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5813,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 Z2015 101),(R (R (R Z7574 u21 21) u83 83) u85 85),(R u101 Z2015 101),(R u101 Z2015 101)⟩,(R (R Z3023 u51 51) u57 57),Z3879⟩,⟨⟨(R (R Z1333 u10 10) u18 18),(R Z6156 u71 71),(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2224,Z7739,Z2224,Z2224⟩,Z3228,Z4935⟩,⟨⟨(R u32 Z1573 32),(R (R Z6491 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2405 48),Z3447,Z5184⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z5254,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1631 32),Z6660,(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u112 Z2479 112),Z3528⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5581,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1850,(R (R (R Z7114 u21 21) u71 71) u85 85),Z1850,Z1850⟩,(R (R Z2836 u115 115) u117 117),Z3771⟩,⟨⟨(R u82 Z1029 82),(R Z5958 u71 71),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u112 Z2076 112),(R (R Z7645 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3080,Z4509⟩,⟨⟨(R u32 Z1419 32),(R Z6328 u77 77),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2261 48),(R u112 (R u96 Z3310 96) 112),Z5062⟩⟩,⟨⟨⟨Z261,Z5293,Z261,Z261⟩,⟨(R u96 Z1652 96),(R Z6724 u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2651 u50 50) u51 51),Z3616⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5695,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u101 (R u69 Z1912 69) 101),(R (R Z7340 u21 21) u85 85),(R u101 (R u69 Z1912 69) 101),(R u101 (R u69 Z1912 69) 101)⟩,(R u121 (R u113 Z2921 113) 121),Z3830⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z6053 u21 21) u70 70) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨Z2144,(R (R Z7669 u21 21) u85 85),Z2144,Z2144⟩,(R Z3127 u57 57),Z4770⟩,⟨⟨(R u96 Z1458 96),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2314,Z3339,Z5103⟩⟩,⟨⟨⟨Z372,Z5389,Z372,Z372⟩,⟨(R Z1736 u50 50),Z6841,(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2736,Z3656⟩,⟨⟨(R (R (R Z772 u71 71) u77 77) u111 111),Z5745,(R (R (R Z772 u71 71) u77 77) u111 111),(R (R (R Z772 u71 71) u77 77) u111 111)⟩,⟨Z1967,(R (R (R Z7431 u21 21) u77 77) u85 85),Z1967,Z1967⟩,(R u121 Z2978 121),Z3862⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z6121 u21 21) u71 71) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2189,(R (R Z7685 u21 21) u85 85),Z2189,Z2189⟩,Z3181,Z4910⟩,⟨⟨(R u32 Z1523 32),(R (R Z6477 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2364 48),Z3425,Z5143⟩⟩,⟨⟨⟨Z512,Z5537,Z512,Z512⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z6977 u21 21) u70 70) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2787,Z3716⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5837,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u48 Z2039 48),(R (R Z7578 u83 83) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u121 Z3029 121),Z3883⟩,⟨⟨Z1360,(R Z6164 u71 71),Z1360,Z1360⟩,⟨Z2231,Z7750,Z2231,Z2231⟩,Z3235,Z4998⟩,⟨⟨(R u32 Z1578 32),(R Z6512 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2409 48),Z3455,Z5192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z5217,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1600 96),Z6566,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2458 48),Z3498⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5543,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1821,(R Z6994 u70 70),Z1821,Z1821⟩,Z2797,Z3756⟩,⟨⟨(R Z958 u51 51),Z5870,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u48 Z2048 48),(R Z7628 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u121 Z3038 121),Z4123⟩,⟨⟨Z1376,Z6270,Z1376,Z1376⟩,(R Z2240 u111 111),(R Z3260 u111 111),Z5043⟩⟩,⟨⟨⟨Z186,Z5260,Z186,Z186⟩,⟨(R u32 Z1640 32),Z6680,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2484 112),Z3553⟩,⟨⟨(R Z588 u10 10),Z5603,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1857,(R Z7130 u71 71),Z1857,Z1857⟩,Z2864,Z3800⟩,⟨⟨(R Z1119 u21 21),Z6002,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7650 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3104,Z4723⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2279 112),Z3321,Z5067⟩⟩,⟨⟨⟨Z308,Z5304,Z308,Z308⟩,⟨(R u96 Z1657 96),(R Z6815 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2674,Z3632⟩,⟨⟨(R u74 Z716 74),Z5707,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1943,Z7357,Z1943,Z1943⟩,(R u121 (R u113 Z2936 113) 121),Z3848⟩,⟨⟨(R u32 Z1209 32),(R Z6066 u70 70),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u74 Z2166 74),(R (R Z7674 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R Z3155 u117 117),Z4779⟩,⟨⟨Z1482,(R (R Z6456 u21 21) u85 85),Z1482,Z1482⟩,(R u101 Z2338 101),Z3357,Z5116⟩⟩,⟨⟨⟨(R Z404 u71 71),Z5480,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R (R Z6934 u21 21) u70 70) u77 77) u85 85),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R Z2756 u50 50),Z3680⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5752,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1996,(R Z7446 u77 77),Z1996,Z1996⟩,Z2988,Z3869⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R Z6132 u71 71),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2209,(R Z7693 u89 89),Z2209,Z2209⟩,Z3205,Z4924⟩,⟨⟨(R u32 Z1535 32),(R (R Z6484 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2386 112),Z3433,Z5152⟩⟩⟩,⟨⟨⟨⟨Z154,Z5230,Z154,Z154⟩,⟨(R u96 Z1605 96),Z6584,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2466 48),Z3505⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5559,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1834,(R (R (R (R Z7095 u21 21) u71 71) u83 83) u85 85),Z1834,Z1834⟩,(R Z2813 u51 51),Z3761⟩,⟨⟨Z989,(R Z5883 u71 71),Z989,Z989⟩,⟨(R u112 Z2064 112),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3055,Z4211⟩,⟨⟨Z1405,Z6282,Z1405,Z1405⟩,(R u48 Z2248 48),(R u48 (R u32 Z3274 32) 48),Z5053⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5264,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1645 96),Z6694,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2501 49),Z3561⟩,⟨⟨Z600,Z5658,Z600,Z600⟩,⟨Z1865,(R (R (R Z7332 u21 21) u85 85) u89 89),Z1865,Z1865⟩,Z2873,Z3820⟩,⟨⟨Z1148,Z6014,Z1148,Z1148⟩,⟨(R u121 Z2121 121),(R (R Z7655 u21 21) u85 85),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3109,Z4739⟩,⟨⟨(R u96 Z1444 96),(R Z6422 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2286 112),Z3326,Z5071⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5312,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6822 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2678 u114 114) u115 115),Z3641⟩,⟨⟨Z736,Z5728,Z736,Z736⟩,⟨Z1950,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z1950,Z1950⟩,Z2959,Z3855⟩,⟨⟨(R u32 Z1219 32),(R Z6084 u70 70),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u74 Z2172 74),(R (R Z7678 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3165,Z4854⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R (R Z6466 u21 21) u85 85),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u48 Z2350 48),Z3392,Z5133⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5517,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1770,(R (R Z6962 u70 70) u83 83),Z1770,Z1770⟩,Z2776,Z3701⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5785,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2002,(R (R (R Z7571 u21 21) u83 83) u85 85),Z2002,Z2002⟩,Z3005,Z3876⟩,⟨⟨Z1311,(R Z6148 u71 71),Z1311,Z1311⟩,⟨Z2218,Z7735,Z2218,Z2218⟩,Z3211,Z4932⟩,⟨⟨(R u96 Z1559 96),(R (R Z6488 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2402 48),Z3439,Z5173⟩⟩⟩,⟨⟨⟨⟨Z161,Z5247,Z161,Z161⟩,⟨(R u32 Z1627 32),Z6650,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u48 Z2471 48),Z3512⟩,⟨⟨Z557,Z5571,Z557,Z557⟩,⟨Z1846,(R (R (R Z7111 u21 21) u71 71) u85 85),Z1846,Z1846⟩,Z2833,Z3765⟩,⟨⟨(R Z1015 u18 18),Z5951,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u112 Z2071 112),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3075,Z4247⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R (R (R Z6301 u21 21) u77 77) u85 85),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u48 Z2255 48),(R u112 (R u96 Z3300 96) 112),Z5059⟩⟩,⟨⟨⟨Z258,Z5272,Z258,Z258⟩,⟨(R u96 Z1649 96),(R Z6715 u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2646,Z3613⟩,⟨⟨Z628,Z5679,Z628,Z628⟩,⟨(R u101 Z1899 101),(R (R Z7337 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2890,Z3827⟩,⟨⟨Z1173,Z6026,Z1173,Z1173⟩,⟨Z2139,(R (R Z7659 u21 21) u85 85),Z2139,Z2139⟩,Z3120,Z4758⟩,⟨⟨(R u96 Z1452 96),(R Z6446 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2305,Z3333,Z5091⟩⟩,⟨⟨⟨Z354,Z5357,Z354,Z354⟩,⟨Z1730,(R (R Z6826 u21 21) u85 85),Z1730,Z1730⟩,(R u49 Z2692 49),Z3647⟩,⟨⟨Z740,Z5742,Z740,Z740⟩,⟨(R u101 Z1956 101),(R (R (R Z7428 u21 21) u77 77) u85 85),(R u101 Z1956 101),(R u101 Z1956 101)⟩,(R (R Z2968 u50 50) u57 57),Z3859⟩,⟨⟨(R u96 Z1236 96),(R Z6094 u70 70),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2180 74),(R (R Z7682 u21 21) u85 85),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3176,Z4903⟩,⟨⟨(R u32 Z1520 32),(R (R Z6472 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2361 48),Z3397,Z5140⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5526,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R Z6973 u21 21) u70 70) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R Z2783 u114 114) u117 117),Z3708⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5815,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z2028 u71 71) u111 111),(R (R (R Z7575 u21 21) u83 83) u85 85),(R (R Z2028 u71 71) u111 111),(R (R Z2028 u71 71) u111 111)⟩,(R (R Z3025 u51 51) u57 57),Z3880⟩,⟨⟨(R u82 (R u74 Z1347 74) 82),(R Z6158 u71 71),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2225,Z7740,Z2225,Z2225⟩,Z3232,Z4940⟩,⟨⟨(R u32 Z1574 32),(R (R Z6492 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2406 48),Z3451,Z5185⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),Z5255,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1632 32),Z6664,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2480 112),Z3533⟩,⟨⟨(R Z563 u67 67),Z5582,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1851,(R (R (R Z7115 u21 21) u71 71) u85 85),Z1851,Z1851⟩,(R Z2838 u115 115),Z3773⟩,⟨⟨(R u82 Z1030 82),Z5966,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2083,(R (R Z7646 u21 21) u85 85),Z2083,Z2083⟩,Z3099,Z4511⟩,⟨⟨(R u32 Z1420 32),(R Z6334 u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2269 112),Z3317,Z5063⟩⟩,⟨⟨⟨Z262,Z5298,Z262,Z262⟩,⟨(R u96 Z1653 96),(R (R (R Z6736 u21 21) u71 71) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2652 u50 50) u51 51),Z3617⟩,⟨⟨Z679,Z5697,Z679,Z679⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R Z7341 u21 21) u85 85),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,(R u121 (R u113 Z2924 113) 121),Z3831⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R (R (R Z6054 u21 21) u70 70) u85 85),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2150,(R (R Z7670 u21 21) u85 85),Z2150,Z2150⟩,(R Z3130 u57 57),Z4773⟩,⟨⟨Z1472,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1472,Z1472⟩,(R Z2316 u37 37),Z3341,Z5104⟩⟩,⟨⟨⟨Z377,Z5414,Z377,Z377⟩,⟨(R Z1737 u50 50),(R (R (R (R Z6889 u21 21) u70 70) u71 71) u85 85),(R Z1737 u50 50),(R Z1737 u50 50)⟩,Z2748,Z3658⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z5746,(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨(R Z1976 u70 70),(R (R (R Z7432 u21 21) u77 77) u85 85),(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R u121 Z2979 121),Z3863⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z6122 u21 21) u71 71) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2201,(R (R Z7686 u21 21) u85 85),Z2201,Z2201⟩,Z3182,Z4915⟩,⟨⟨(R u32 Z1531 32),(R (R Z6478 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2375 112),Z3427,Z5144⟩⟩,⟨⟨⟨Z518,Z5538,Z518,Z518⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z6978 u21 21) u70 70) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2789,Z3719⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5849,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u48 Z2041 48),(R (R Z7579 u83 83) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3031,Z3884⟩,⟨⟨Z1362,(R Z6166 u71 71),Z1362,Z1362⟩,⟨Z2235,Z7751,Z2235,Z2235⟩,Z3236,Z4999⟩,⟨⟨(R u32 Z1579 32),(R Z6516 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2410 48),Z3456,Z5197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z5223,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1601 96),Z6574,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2461 48),Z3500⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5547,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1822,(R Z7034 u70 70),Z1822,Z1822⟩,Z2801,Z3758⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5871,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u48 Z2050 48),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u121 Z3041 121),Z4147⟩,⟨⟨Z1380,Z6272,Z1380,Z1380⟩,(R Z2241 u111 111),(R Z3261 u111 111),Z5044⟩⟩,⟨⟨⟨Z187,Z5261,Z187,Z187⟩,⟨(R u32 Z1642 32),Z6682,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2485 112),Z3555⟩,⟨⟨Z590,Z5624,Z590,Z590⟩,⟨Z1858,(R (R (R Z7295 u21 21) u77 77) u85 85),Z1858,Z1858⟩,Z2865,Z3801⟩,⟨⟨(R u82 Z1134 82),Z6006,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7651 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3105,Z4731⟩,⟨⟨(R u32 Z1431 32),(R (R (R Z6403 u21 21) u83 83) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2280 112),Z3322,Z5068⟩⟩,⟨⟨⟨Z309,Z5305,Z309,Z309⟩,⟨(R u96 Z1658 96),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2675 u114 114) u115 115),Z3633⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5712,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R Z1945 u37 37),Z7359,(R Z1945 u37 37),(R Z1945 u37 37)⟩,(R u121 (R Z2942 u89 89) 121),Z3850⟩,⟨⟨(R u32 Z1215 32),(R Z6074 u70 70),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2167,(R (R Z7675 u21 21) u85 85),Z2167,Z2167⟩,Z3158,Z4822⟩,⟨⟨Z1485,(R (R Z6457 u21 21) u85 85),Z1485,Z1485⟩,(R (R Z2344 u77 77) u111 111),Z3359,Z5122⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5501,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R (R Z6959 u21 21) u70 70) u83 83) u85 85),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R Z2759 u50 50),Z3684⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5760,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1997,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z1997,Z1997⟩,Z2991,Z3873⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R Z6134 u71 71),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2212,(R Z7695 u89 89),Z2212,Z2212⟩,Z3207,Z4926⟩,⟨⟨(R u96 Z1556 96),(R (R Z6485 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2387 112),Z3434,Z5160⟩⟩⟩,⟨⟨⟨⟨Z156,Z5231,Z156,Z156⟩,⟨(R u96 Z1606 96),Z6636,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2467 48),Z3506⟩,⟨⟨Z544,Z5564,Z544,Z544⟩,⟨Z1843,(R (R (R (R Z7107 u21 21) u71 71) u85 85) u89 89),Z1843,Z1843⟩,Z2821,Z3762⟩,⟨⟨Z996,Z5930,Z996,Z996⟩,⟨(R u112 Z2065 112),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3056,Z4227⟩,⟨⟨(R (R Z1407 u83 83) u89 89),Z6284,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u48 Z2249 48),(R u48 (R u32 Z3280 32) 48),Z5056⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5265,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1646 96),Z6696,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3564⟩,⟨⟨Z616,Z5661,Z616,Z616⟩,⟨Z1866,(R (R Z7333 u21 21) u85 85),Z1866,Z1866⟩,Z2876,Z3821⟩,⟨⟨Z1154,Z6018,Z1154,Z1154⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7656 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3114,Z4745⟩,⟨⟨(R u96 Z1446 96),(R Z6428 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2287 112),Z3327,Z5072⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5330,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1712,(R (R Z6823 u21 21) u85 85),Z1712,Z1712⟩,(R Z2679 u115 115),Z3642⟩,⟨⟨Z737,Z5731,Z737,Z737⟩,⟨(R u101 Z1951 101),(R (R (R Z7424 u21 21) u77 77) u85 85),(R u101 Z1951 101),(R u101 Z1951 101)⟩,Z2962,Z3856⟩,⟨⟨(R u32 Z1221 32),(R Z6086 u70 70),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2176,(R (R Z7679 u21 21) u85 85),Z2176,Z2176⟩,Z3166,Z4863⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R (R Z6468 u21 21) u85 85),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u48 Z2351 48),Z3393,Z5137⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5520,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1786 u51 51),(R (R Z6968 u70 70) u83 83),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z2780,Z3703⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5788,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u101 Z2004 101),(R (R (R Z7572 u21 21) u83 83) u85 85),(R u101 Z2004 101),(R u101 Z2004 101)⟩,Z3006,Z3877⟩,⟨⟨Z1314,(R Z6150 u71 71),Z1314,Z1314⟩,⟨Z2219,Z7736,Z2219,Z2219⟩,Z3222,Z4933⟩,⟨⟨(R u96 Z1560 96),(R (R Z6489 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2403 48),Z3445,Z5178⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z5252,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1628 32),Z6656,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2477 112),Z3514⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5577,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1847,(R (R (R Z7112 u21 21) u71 71) u85 85),Z1847,Z1847⟩,(R (R Z2834 u115 115) u117 117),Z3767⟩,⟨⟨(R u82 Z1027 82),(R Z5954 u70 70),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u112 Z2073 112),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3077,Z4379⟩,⟨⟨(R Z1411 u83 83),(R (R (R Z6302 u21 21) u77 77) u85 85),(R Z1411 u83 83),(R Z1411 u83 83)⟩,(R u48 Z2259 48),(R u112 (R u96 Z3306 96) 112),Z5060⟩⟩,⟨⟨⟨Z259,Z5280,Z259,Z259⟩,⟨(R u96 Z1650 96),(R (R Z6718 u70 70) u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2647,Z3614⟩,⟨⟨Z634,Z5692,Z634,Z634⟩,⟨(R u101 (R u69 Z1901 69) 101),(R (R Z7338 u21 21) u85 85),(R u101 (R u69 Z1901 69) 101),(R u101 (R u69 Z1901 69) 101)⟩,Z2891,Z3828⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R Z6050 u70 70) u83 83),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z2141,(R (R Z7667 u21 21) u85 85),Z2141,Z2141⟩,Z3121,Z4760⟩,⟨⟨(R u96 Z1456 96),(R Z6448 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2308,Z3335,Z5097⟩⟩,⟨⟨⟨Z357,Z5362,Z357,Z357⟩,⟨Z1734,(R (R Z6827 u21 21) u85 85),Z1734,Z1734⟩,(R (R Z2705 u21 21) u37 37),Z3649⟩,⟨⟨Z743,Z5743,Z743,Z743⟩,⟨(R u101 Z1958 101),(R (R (R Z7429 u21 21) u77 77) u85 85),(R u101 Z1958 101),(R u101 Z1958 101)⟩,(R (R Z2970 u50 50) u57 57),Z3860⟩,⟨⟨(R u96 Z1238 96),(R (R Z6112 u71 71) u77 77),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2182 74),(R (R Z7683 u21 21) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3179,Z4904⟩,⟨⟨(R u32 Z1521 32),(R (R Z6474 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2362 48),Z3399,Z5141⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5530,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1796,(R (R (R Z6975 u21 21) u70 70) u85 85),Z1796,Z1796⟩,(R Z2784 u117 117),Z3710⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5816,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u48 Z2032 48),(R (R (R Z7576 u21 21) u83 83) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u121 Z3026 121),Z3881⟩,⟨⟨(R u82 (R u74 Z1350 74) 82),(R Z6160 u71 71),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2229,Z7748,Z2229,Z2229⟩,Z3233,Z4973⟩,⟨⟨(R u32 Z1575 32),(R Z6498 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2407 48),Z3452,Z5186⟩⟩⟩,⟨⟨⟨⟨(R Z166 u3 3),Z5257,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u32 Z1633 32),Z6666,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2481 112),Z3534⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5585,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1852,(R (R (R Z7116 u21 21) u71 71) u85 85),Z1852,Z1852⟩,(R (R Z2839 u115 115) u117 117),Z3774⟩,⟨⟨(R u82 Z1031 82),(R (R Z5981 u21 21) u85 85),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2084,(R (R Z7647 u21 21) u85 85),Z2084,Z2084⟩,Z3100,Z4535⟩,⟨⟨(R u32 Z1424 32),(R Z6340 u77 77),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2273 112),Z3318,Z5064⟩⟩,⟨⟨⟨Z263,Z5299,Z263,Z263⟩,⟨(R u96 Z1654 96),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2671,Z3618⟩,⟨⟨Z680,Z5700,Z680,Z680⟩,⟨Z1924,(R (R Z7342 u21 21) u85 85),Z1924,Z1924⟩,(R u121 (R u113 Z2927 113) 121),Z3832⟩,⟨⟨(R (R Z1199 u71 71) u83 83),(R (R (R Z6056 u21 21) u70 70) u85 85),(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R Z2159 u10 10),(R (R Z7671 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u121 Z3132 121),Z4774⟩,⟨⟨Z1473,(R (R Z6453 u21 21) u85 85),Z1473,Z1473⟩,(R Z2319 u37 37),Z3351,Z5110⟩⟩,⟨⟨⟨Z378,Z5417,Z378,Z378⟩,⟨Z1749,(R (R Z6896 u70 70) u71 71),Z1749,Z1749⟩,Z2749,Z3672⟩,⟨⟨(R (R (R Z774 u71 71) u77 77) u111 111),Z5748,(R (R (R Z774 u71 71) u77 77) u111 111),(R (R (R Z774 u71 71) u77 77) u111 111)⟩,⟨Z1977,(R (R (R Z7433 u21 21) u77 77) u85 85),Z1977,Z1977⟩,(R u121 Z2982 121),Z3864⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z6124 u21 21) u71 71) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2203,(R (R Z7687 u21 21) u85 85),Z2203,Z2203⟩,Z3184,Z4916⟩,⟨⟨(R u32 Z1532 32),(R (R Z6480 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2376 112),Z3428,Z5145⟩⟩,⟨⟨⟨Z519,Z5539,Z519,Z519⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z6979 u21 21) u70 70) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2790,Z3724⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5859,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u48 Z2044 48),(R Z7593 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3032,Z3885⟩,⟨⟨Z1371,(R Z6168 u71 71),Z1371,Z1371⟩,⟨(R Z2236 u111 111),Z7752,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3248,Z5001⟩,⟨⟨(R u32 Z1580 32),(R Z6532 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2411 48),Z3460,Z5203⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24013 ok24013)
