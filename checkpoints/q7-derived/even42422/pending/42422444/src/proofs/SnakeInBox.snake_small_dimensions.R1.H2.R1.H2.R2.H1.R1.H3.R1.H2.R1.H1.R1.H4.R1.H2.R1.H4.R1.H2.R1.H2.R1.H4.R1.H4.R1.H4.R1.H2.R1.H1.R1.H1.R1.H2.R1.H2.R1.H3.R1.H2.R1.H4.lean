import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s36182 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 9076870056433054236754) (lf 90117)) (node (lf 3288719399) (lf 7379517380278345973806) (lf 3288719399) (lf 3288719399)) (node (lf 59928820162635) (lf 1062939682818326564) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129453998121) (lf 6051225692985136201750) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745353871) (lf 9372026932528314974224) (lf 11745353871) (lf 11745353871)) (node (lf 16443154611) (lf 8855364999165921312826) (lf 16443154611) (lf 16443154611)) (node (lf 7583965257) (lf 1157552661676752978) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 9076536759274302636058) (lf 2007157) (lf 2007157))) (node (node (lf 405355854179819530) (lf 8855419025868775440412) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 3959840795) (lf 9298239996915272777818) (lf 3959840795) (lf 3959840795)) (node (lf 1108004270019068054) (lf 6567788564747913576460) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139654890217658) (lf 8560235096289913225252) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 28589986979844) (lf 7527172394363048755240) (lf 28589986979844) (lf 28589986979844)) (node (lf 1564849) (lf 1107974028549603342) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 9224065669270903930894) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 9076680887656518287410) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4899151877) (lf 7600761199080276983824) (lf 4899151877) (lf 4899151877)) (node (lf 1071961176731410574) (lf 9371873826633658515502) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121509793849485) (lf 909818392851595302) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722466349) (lf 9224110709665224228886) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850316) (lf 9371765728147973521432) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65425170161703) (lf 9150512912042392404040) (lf 65425170161703) (lf 65425170161703)) (node (lf 6040485971) (lf 1157560360003092588) (lf 6040485971) (lf 6040485971)) (node (lf 139104664330421) (lf 7748515301152875118618) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020239958028) (lf 9297942726354516951070) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1126003273486450842) (lf 1157507577001721868) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384921) (lf 7453367388276404027404) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131196) (lf 9076870031144286797860) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100067236446375) (lf 9298113868637915480104) (lf 100067236446375) (lf 100067236446375)) (node (lf 42336097181701) (lf 1157540563022135318) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087583) (lf 8560036925811680657422) (lf 6376087583) (lf 6376087583)) (node (lf 3424567) (lf 8560199085085080240196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033385995) (lf 7600833256674315042832) (lf 5033385995) (lf 5033385995)) (node (lf 16174686383) (lf 9150503893848021368884) (lf 16174686383) (lf 16174686383)) (node (lf 44535523139599) (lf 1157552659529269298) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826572574799) (lf 9224173760060007530518) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447049751) (lf 7600770212876601507868) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 9372081006510169096264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771155) (lf 7453124193896525578252) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 7453232293481722200100) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696838159) (lf 7600959365160463040542) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 1071945231396356108) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 9076743917160580661260) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578824415) (lf 8707745999584586399782) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1044936279962468516) (lf 9371765739143089799212) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 704584) (lf 909815645750247450) (lf 704584) (lf 704584)) (node (lf 778329) (lf 7748515294555805351950) (lf 778329) (lf 778329)) (node (lf 3457359) (lf 9224416979728653418564) (lf 3457359) (lf 3457359)))) (node (node (node (lf 112161729937549) (lf 8043618164838932889616) (lf 112161729937549) (lf 112161729937549)) (node (lf 12215287987) (lf 9371873831031705026614) (lf 12215287987) (lf 12215287987)) (node (lf 131405666967695) (lf 1071964474259128388) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 8781695096670051434518) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 9371765730346996776988) (lf 5972893719) (lf 5972893719)) (node (lf 12416639129) (lf 9298140911126400680014) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907539) (lf 7231817308207136849932) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775456441) (lf 9224173767756588924964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8191210140627843072142) (lf 9298275992726942973982) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 1157522970298957838) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356763) (lf 7748308128972945932302) (lf 138003676356763) (lf 138003676356763)) (node (lf 3449251) (lf 8781695105466144456742) (lf 3449251) (lf 3449251))) (node (node (lf 7315365933) (lf 9371864818334892130348) (lf 7315365933) (lf 7315365933)) (node (lf 50033081294923) (lf 1125988427864424474) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 8781596013080202592270) (lf 1712289) (lf 1712289)) (node (lf 3457393) (lf 8707908148962381332554) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 565253) (lf 3441023) (lf 9224471042715391262824) (lf 565253)) (node (lf 7449468967) (lf 7600896323561772761134) (lf 7449468967) (lf 7449468967)) (node (lf 59928551710733) (lf 1157559255659610148) (lf 59928551710733) (lf 59928551710733)) (node (lf 61579698176040) (lf 9002704744784033169430) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 1187857) (lf 6862891440528599253016) (lf 1187857) (lf 1187857)) (node (lf 16443154597) (lf 8855419042361449857082) (lf 16443154597) (lf 16443154597)) (node (lf 14027448521) (lf 1157560358258262098) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 7453232287984164061210) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073885339) (lf 9372026939125384740892) (lf 120409073885339) (lf 120409073885339)) (node (lf 94905178124558541550665754) (lf 9298276037806919712880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 8560036924712169029644) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 9076743930354720194596) (lf 2072701) (lf 2072701))) (node (node (lf 12148088997) (lf 8043681228427855724584) (lf 12148088997) (lf 12148088997)) (node (lf 1548465) (lf 1157509776696098838) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 7453223274187839537166) (lf 14832853197) (lf 14832853197)) (node (lf 3359007) (lf 8707773027779420438578) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899282961) (lf 6862900443329807499280) (lf 4899282961) (lf 4899282961)) (node (lf 3288719401) (lf 9298140893534214635566) (lf 3288719401) (lf 3288719401)) (node (lf 121509793800333) (lf 1044926383820439590) (lf 121509793800333) (lf 121509793800333)) (node (lf 61579966644268) (lf 7748380190965030502422) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 14295474329) (lf 7896107267041817853976) (lf 14295474329) (lf 14295474329)) (node (lf 93696104730989123407757334) (lf 8855392028460266979400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14363033811) (lf 1157560360137310318) (lf 14363033811) (lf 14363033811)) (node (lf 69827109511255) (lf 9224254827052323602458) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 103914386186381) (lf 7379517371482252951582) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124061) (lf 1157515273583230988) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 8781532961585907662860) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 9224480012531250675748) (lf 2089087) (lf 2089087))) (node (node (lf 3288670247) (lf 9298239969427482083368) (lf 3288670247) (lf 3288670247)) (node (lf 41786274258948) (lf 1098966829831716886) (lf 41786274258948) (lf 41786274258948)) (node (lf 8523603999) (lf 9076545759876487626766) (lf 8523603999) (lf 8523603999)) (node (lf 3506491) (lf 9076707919149887209540) (lf 3506491) (lf 3506491)))) (node (node (node (lf 24740957921293) (lf 6862972500923845558288) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 8855392017465150701620) (lf 11879653521) (lf 11879653521)) (node (lf 7449731147) (lf 1157560356110778418) (lf 7449731147) (lf 7449731147)) (node (lf 69276749652046) (lf 8707745990788493377558) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 10671562903) (lf 7379454319987958022172) (lf 10671562903) (lf 10671562903)) (node (lf 3825655861) (lf 9371873843126332932172) (lf 3825655861) (lf 3825655861)) (node (lf 14295916741) (lf 9002650696090946486284) (lf 14295916741) (lf 14295916741)) (node (lf 136356019486902) (lf 8781397866791225835556) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 86441664369572614550798358) (lf 9298077834343338311710) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 1125988426924900364) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357895706) (lf 9224416948942327840780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099733975230) (lf 9224254833649393369126) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3154485259) (lf 8043618180232095678508) (lf 3154485259) (lf 3154485259)) (node (lf 598085) (lf 945840592800858138) (lf 598085) (lf 598085)) (node (lf 1827033) (lf 9002893891570336563214) (lf 1827033) (lf 1827033)) (node (lf 3424599) (lf 9224434994127162933316) (lf 3424599) (lf 3424599)))) (node (node (node (lf 25840603766799) (lf 9371783738148436525072) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864371) (lf 9298239977124063477814) (lf 64325255864371) (lf 64325255864371)) (node (lf 131406606491791) (lf 1157560357318737988) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279995991998988336) (lf 9003083047152732979222) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 972878685320454294) (lf 7896044218846057807900) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622837) (lf 9372062995410194464846) (lf 16711622837) (lf 16711622837)) (node (lf 7986733143) (lf 9002704739286475030540) (lf 7986733143) (lf 7986733143)) (node (lf 2056315) (lf 8707745998485074772004) (lf 2056315) (lf 2056315))) (node (node (lf 270361) (lf 8855211866882985787432) (lf 270361) (lf 270361)) (node (lf 12819292319) (lf 909815644944941070) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 9002686725987477143566) (lf 138003407790235) (lf 138003407790235)) (node (lf 3383707) (lf 9003074048749571244070) (lf 3383707) (lf 3383707))) (node (node (lf 97318390243469) (lf 8855392013067104190508) (lf 97318390243469) (lf 97318390243469)) (node (lf 49483258363979) (lf 747687706754334756) (lf 49483258363979) (lf 49483258363979)) (node (lf 1908933) (lf 8707908115977032499214) (lf 1908933) (lf 1908933)) (node (lf 3375481) (lf 9224416983027188301898) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1237135) (lf 6715299469142098378768) (lf 1237135) (lf 1237135)) (node (lf 131403519221927) (lf 9150422825756193669166) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 801731996492808225) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803273) (lf 7231862349700968775702) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435957263) (lf 7895918115857467949080) (lf 5435957263) (lf 5435957263)) (node (lf 65424767508531) (lf 9298239979323086733370) (lf 65424767508531) (lf 65424767508531)) (node (lf 16174948557) (lf 1157555961688080488) (lf 16174948557) (lf 16174948557)) (node (lf 68177573347380) (lf 8781397861293667696666) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 981886983952629915) (lf 6862963501421172195358) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911276699) (lf 88520082333708) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 9224119711366920847372) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019261) (lf 9003056033251550101540) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 30239724216359) (lf 8855355982071061905448) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515681) (lf 747680004065992726) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 8781388847497343172622) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 8560235103986494619698) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006739467) (lf 8043492064049366286352) (lf 1006739467) (lf 1006739467)) (node (lf 3288702993) (lf 9372062977818008420398) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 1157555957258895398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 9002758787979561713686) (lf 16175177901) (lf 16175177901))) (node (node (lf 14228357272) (lf 9298140881439586730008) (lf 14228357272) (lf 14228357272)) (node (lf 135802102669479) (lf 8855401035659521736776) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972369477) (lf 1126035157578367094) (lf 48933972369477) (lf 48933972369477)) (node (lf 69277286588502) (lf 9002920919765170602010) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 8117414157133615939724) (lf 7379535385880762466334) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 882794047046451212) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 7748542315054057996300) (lf 1794139) (lf 1794139)) (node (lf 69826975227999) (lf 8707664934791293583398) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7046766629) (lf 9372080988917983051816) (lf 7046766629) (lf 7046766629)) (node (lf 13758963909) (lf 738678859909857306) (lf 13758963909) (lf 13758963909)) (node (lf 14967070879) (lf 7748434229762512535566) (lf 14967070879) (lf 14967070879)) (node (lf 3440961) (lf 8781596042767016542276) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2804103266384421666820) (lf 9297942718657935556624) (lf 2804103266384421666820) (lf 2804103266384421666820)) (node (lf 1466419) (lf 8043618185729653817398) (lf 1466419) (lf 1466419)) (node (lf 61028197556239) (lf 1157536168062566468) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 9224254824853300346902) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429659287) (lf 8043555121041219354652) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 8855401037858544992332) (lf 3825639465) (lf 3825639465)) (node (lf 14832804037) (lf 6124994649384040972300) (lf 14832804037) (lf 14832804037)) (node (lf 66528440295513) (lf 7231925407792333471780) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 105014032031895) (lf 8043735266125826129950) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341883) (lf 738668406630522894) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 9003083041655174840332) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056893) (lf 8781559997477323096102) (lf 1056893) (lf 1056893))) (node (node (lf 3087368202) (lf 9371783753541599313964) (lf 3087368202) (lf 3087368202)) (node (lf 7047094345) (lf 1062938033081122842) (lf 7047094345) (lf 7047094345)) (node (lf 1810649) (lf 8560199055398266290190) (lf 1810649) (lf 1810649)) (node (lf 3408225) (lf 9224471022924181962820) (lf 3408225) (lf 3408225)))) (node (node (node (lf 43433863667727) (lf 9371846788543219826704) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136882) (lf 7527172404258653405242) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1071978771065200782) (lf 1157552661139882058) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 132507192107217) (lf 6567779565245240213530) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 50029859676187) (lf 9297996768450533867548) (lf 50029859676187) (lf 50029859676187)) (node (lf 1531963) (lf 9150666041026793046100) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 7453223273088327909388) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827243499579) (lf 9224254832549881741348) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319065) (lf 8043564134837543878696) (lf 1319065) (lf 1319065)) (node (lf 516157) (lf 1157540562485264398) (lf 516157) (lf 516157)) (node (lf 9224371956933029609626) (lf 6567734522651896659982) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457297) (lf 9224471006431507546150) (lf 3457297) (lf 3457297))) (node (node (lf 130304812884109) (lf 9298122878036193493036) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410416455883) (lf 882795697723179044) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941669) (lf 9224416950041839468558) (lf 1941669) (lf 1941669)) (node (lf 3473785) (lf 9224471026222716846154) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1677860869) (lf 5829873768000938803216) (lf 1677860869) (lf 1677860869)) (node (lf 131404458745999) (lf 8855337970971087274030) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793849541) (lf 882796795087323174) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664621220008) (lf 8707601875600417259542) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 97316511015053) (lf 6862963498122637312024) (lf 97316511015053) (lf 97316511015053)) (node (lf 65425170161715) (lf 9372080998813587701818) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948497) (lf 1157562558757945448) (lf 16174948497) (lf 16174948497)) (node (lf 16712114357) (lf 7453286331179692605466) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237069837) (lf 9150359766565317345310) (lf 51129237069837) (lf 51129237069837)) (node (lf 855787295844221082) (lf 141303619682337) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901657) (lf 8560090967907697573900) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 9003074047650059616292) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100617059377319) (lf 8855364989270316662824) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 882787994900373526) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 6567788565847425204238) (lf 16980353181) (lf 16980353181)) (node (lf 3375413) (lf 8781695112063214223410) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1812062219) (lf 7600815242275805528080) (lf 1812062219) (lf 1812062219)) (node (lf 7583703057) (lf 8043618184630142189620) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898083468) (lf 1125991177113255974) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 7748434234160559046678) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 9372080980121890029592) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 9298239987019668127816) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135158341) (lf 6051171644292049518604) (lf 64327135158341) (lf 64327135158341)) (node (lf 69277219209270) (lf 8781596019677272358938) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 52228882915351) (lf 8855274911780210950174) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107381) (lf 1157540562351046668) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 8560235083095773691916) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711701987074490430) (lf 9224173768856100552742) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104984289447) (lf 8855220876281263800364) (lf 128104984289447) (lf 128104984289447)) (node (lf 5839118409) (lf 801729254693158938) (lf 5839118409) (lf 5839118409)) (node (lf 17114587343) (lf 9002812826777043746830) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 8707908145663846449220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552868493) (lf 7379535378184181071888) (lf 112711552868493) (lf 112711552868493)) (node (lf 3892756531) (lf 9371783759039157452854) (lf 3892756531) (lf 3892756531)) (node (lf 61029271330831) (lf 1157552660737228868) (lf 61029271330831) (lf 61029271330831)) (node (lf 139654084812974) (lf 9002920917566147346454) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 118209782210711) (lf 8043564128240474112028) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639529) (lf 9298276018015710412876) (lf 8120639529) (lf 8120639529)) (node (lf 5973401683) (lf 8707538819708075819020) (lf 5973401683) (lf 5973401683)) (node (lf 113643749955257345633878072) (lf 8707664933691781955620) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7010483411371519295630) (lf 9298140884738121613342) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 747675606019481614) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 6124994650483552600078) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 8781596026274342125606) (lf 2105597) (lf 2105597))) (node (node (lf 3288703013) (lf 7896125292435443646508) (lf 3288703013) (lf 3288703013)) (node (lf 127557845983428) (lf 1098966830100152346) (lf 127557845983428) (lf 127557845983428)) (node (lf 1777873) (lf 9076707889463073259534) (lf 1777873) (lf 1777873)) (node (lf 3514795) (lf 8781596046065551425610) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10671497359) (lf 9371864802941729341456) (lf 10671497359) (lf 10671497359)) (node (lf 103915996995749) (lf 9298059835337991585850) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436465169) (lf 1107996566926999585) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107210014896) (lf 8560027925209495666714) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 32437673615371) (lf 8043699236229295472668) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341811) (lf 9372062998708729348180) (lf 4228341811) (lf 4228341811)) (node (lf 135804116164759) (lf 8781388846397831544844) (lf 135804116164759) (lf 135804116164759)) (node (lf 69277487677498) (lf 8781559996377811468324) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 29139809902597) (lf 7379535391378320605224) (lf 29139809902597) (lf 29139809902597)) (node (lf 466993) (lf 1157554856136638478) (lf 466993) (lf 466993)) (node (lf 6241869853) (lf 8559982882616152113166) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 8560172053591711318066) (lf 3490073) (lf 3490073))) (node (node (lf 1062952877965025420) (lf 9298276000423524368428) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14631403723) (lf 945846087204503585) (lf 14631403723) (lf 14631403723)) (node (lf 1099008067021340836) (lf 9003083042754686468110) (lf 1099008067021340836) (lf 1099008067021340836)) (node (lf 3391869) (lf 9224416987425234813010) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 81924) (lf 3359103) (lf 9003074085033454960744) (lf 81924)) (node (lf 3288719375) (lf 7896026214343152943150) (lf 3288719375) (lf 3288719375)) (node (lf 51132458688581) (lf 1157554857613033508) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500509225) (lf 6125012669280108625942) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892837519) (lf 9372062961325334003728) (lf 13892837519) (lf 13892837519)) (node (lf 12416622757) (lf 9371873833230728282170) (lf 12416622757) (lf 12416622757)) (node (lf 5436416017) (lf 1157554860700041298) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 9224110711864247484442) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 405355854314037258) (lf 9150566931048665137180) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 8254873651) (lf 9372026973210245202010) (lf 8254873651) (lf 8254873651)) (node (lf 1108007568621101206) (lf 7231871351402665394188) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1144052860663316666) (lf 8707809048879858073636) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 28590255415300) (lf 7600959370658021179432) (lf 28590255415300) (lf 28590255415300)) (node (lf 1564833) (lf 1157560353694859278) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 6125057700878335901710) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 9224254840246463135794) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4899282949) (lf 7895909104260166680592) (lf 4899282949) (lf 4899282949)) (node (lf 8781505959783715618958) (lf 8855392014166615818286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 945847192018108454) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 6567788570245471715350) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936845490254913678) (lf 8043618169236979400728) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 65424633159703) (lf 9298086864632337252424) (lf 65424633159703) (lf 65424633159703)) (node (lf 6040502355) (lf 1126029660020228204) (lf 6040502355) (lf 6040502355)) (node (lf 16443416757) (lf 8560172040397571784730) (lf 16443416757) (lf 16443416757))) (node (node (lf 10537361549) (lf 6862999530218191224862) (lf 10537361549) (lf 10537361549)) (node (lf 1126004372998078618) (lf 725164211797442572) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368585) (lf 7748515293456293724172) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 9224443983734231646244) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1384489) (lf 8855401018067335692328) (lf 1384489) (lf 1384489)) (node (lf 46734143692805) (lf 1062938032812687382) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523604055) (lf 8707610878401625505806) (lf 8523604055) (lf 8523604055)) (node (lf 3359035) (lf 8707773037675025088580) (lf 3359035) (lf 3359035)))) (node (node (node (lf 614411) (lf 7895981161854204739600) (lf 614411) (lf 614411)) (node (lf 11879686313) (lf 9371864822732938641460) (lf 11879686313) (lf 11879686313)) (node (lf 7449747535) (lf 1157554858552557618) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 7453367393773962166294) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47281013456919) (lf 8043492070646436053020) (lf 47281013456919) (lf 47281013456919)) (node (lf 9076653869361651925158) (lf 8855365009061525962828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368595) (lf 7748272099076415275020) (lf 14564368595) (lf 14564368595)) (node (lf 139654621749462) (lf 7748380198661611896868) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 52228882882575) (lf 8043681222930297585694) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685058205) (lf 1157555955514064908) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 8707908114877520871436) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578824383) (lf 8781532975879558823974) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1044936280432255142) (lf 7527109346167288709164) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 704590) (lf 1157536165243994138) (lf 704590) (lf 704590)) (node (lf 761945) (lf 8560172033800502018062) (lf 761945) (lf 761945)) (node (lf 3391829) (lf 8781713136357328388164) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112161730035853) (lf 8855274904083629555728) (lf 112161730035853) (lf 112161730035853)) (node (lf 12483723443) (lf 9371900852629469298742) (lf 12483723443) (lf 12483723443)) (node (lf 131406606491851) (lf 1157555959272161348) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946281) (lf 9003056025554968707094) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028833030774806) (lf 7379535384781250838556) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622839) (lf 9150666037728258162766) (lf 16711622839) (lf 16711622839)) (node (lf 7986667603) (lf 7748326142271943819276) (lf 7986667603) (lf 7986667603)) (node (lf 9445854497302812229816) (lf 7453367401470543560740) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1318945) (lf 9372062969021915398174) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 882783596853862414) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 8559964868217642598414) (lf 138003407855819) (lf 138003407855819)) (node (lf 3482023) (lf 9003056034351061729318) (lf 3482023) (lf 3482023))) (node (node (lf 7315234829) (lf 8855364991469339918380) (lf 7315234829) (lf 7315234829)) (node (lf 43435877294091) (lf 1157562553523453978) (lf 43435877294091) (lf 43435877294091)) (node (lf 9445732885817342951584) (lf 9002956941965119864846) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3482023) (lf 8781695125257353756746) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 2483134469) (lf 3506559) (lf 9076897092324469669996) (lf 2483134469)) (node (lf 7449468943) (lf 7896044228741662457902) (lf 7449468943) (lf 7449468943)) (node (lf 59928551661581) (lf 1157560355171254308) (lf 59928551661581) (lf 59928551661581)) (node (lf 65977744687144) (lf 9224065673668950442006) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 1140973581) (lf 8043483061248158040088) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 9150566947541339553850) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948559) (lf 1157562557281550418) (lf 16174948559) (lf 16174948559)) (node (lf 68177774944340) (lf 7748380193164053757978) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 120409073901723) (lf 9372062967922403770396) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399648923) (lf 9372063014101892137072) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901719) (lf 8707610877302113878028) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084845) (lf 9224317882944665042980) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12148121765) (lf 9298059825442386935848) (lf 12148121765) (lf 12148121765)) (node (lf 1548449) (lf 738672804677034006) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 7748371179367729233934) (lf 16980353243) (lf 16980353243)) (node (lf 3408159) (lf 9002920932959310135346) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4899282969) (lf 7379409277394614468624) (lf 4899282969) (lf 4899282969)) (node (lf 3288719377) (lf 9371927869829187059758) (lf 3288719377) (lf 3288719377)) (node (lf 130305886822541) (lf 1044926381672955942) (lf 130305886822541) (lf 130305886822541)) (node (lf 68177036410924) (lf 8560036930209727168534) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 14295670937) (lf 9371846792941266337816) (lf 14295670937) (lf 14295670937)) (node (lf 101717107957927) (lf 9150539933640156676168) (lf 101717107957927) (lf 101717107957927)) (node (lf 14631469267) (lf 1157562559160598638) (lf 14631469267) (lf 14631469267)) (node (lf 69827109511223) (lf 7748542322750639390746) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 121506572230797) (lf 8043600158137004769310) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107771) (lf 747686058225090572) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 9002893890470824935436) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 7231925408891845099558) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 57727649128487) (lf 9372026945722454507560) (lf 57727649128487) (lf 57727649128487)) (node (lf 46184320770052) (lf 1157559254720086038) (lf 46184320770052) (lf 46184320770052)) (node (lf 14967070935) (lf 9224119712466432475150) (lf 14967070935) (lf 14967070935)) (node (lf 3522875) (lf 9224281871739832057924) (lf 3522875) (lf 3522875)))) (node (node (node (lf 42333143965709) (lf 7379481334988652527632) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 9372026952319524274228) (lf 16174686377) (lf 16174686377)) (node (lf 5302214671) (lf 1125997774183022642) (lf 5302214671) (lf 5302214671)) (node (lf 69276749652014) (lf 8781532967083465801750) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 100615985504407) (lf 8043537106642709839900) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655849) (lf 8855392030659290234956) (lf 3825655849) (lf 3825655849)) (node (lf 16443416787) (lf 9076437672385918910476) (lf 16443416787) (lf 16443416787)) (node (lf 139654554370230) (lf 9002758795676143108132) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 86441664369572614550798350) (lf 9371864810638310735902) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341815) (lf 1157507577135939598) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 9003074034455920082956) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099197104318) (lf 7748542329347709157414) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3959791627) (lf 8855274919476792344620) (lf 3959791627) (lf 3959791627)) (node (lf 7047094345) (lf 1157540563290570778) (lf 7047094345) (lf 7047094345)) (node (lf 1827025) (lf 9076680867865308987406) (lf 1827025) (lf 1827025)) (node (lf 3359067) (lf 9076870048736472842308) (lf 3359067) (lf 3359067)))) (node (node (node (lf 43432789811215) (lf 7600959357463881646096) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538661834789) (lf 9372026953419035902006) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071978771065200842) (lf 1126007669787672644) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 111225898279995991730552880) (lf 9224443976037650251798) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1269787) (lf 8043618171436002656284) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 9372081009808703979598) (lf 12416524441) (lf 12416524441)) (node (lf 7986667543) (lf 6125057699778824273932) (lf 7986667543) (lf 7986667543)) (node (lf 69827377979483) (lf 8781532974780047196196) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270353) (lf 9150359772062875484200) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 1157536164438687758) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 9076473702282449567758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375377) (lf 9224434977634488516646) (lf 3375377) (lf 3375377))) (node (node (lf 130304007577741) (lf 9298113870836938735660) (lf 130304007577741) (lf 130304007577741)) (node (lf 42886054371338) (lf 801730896981164065) (lf 42886054371338) (lf 42886054371338)) (node (lf 1908901) (lf 8781695092272004923406) (lf 1908901) (lf 1908901)) (node (lf 3408249) (lf 9003074068540780544074) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1368207) (lf 6862873421732043227152) (lf 1368207) (lf 1368207)) (node (lf 131403519221903) (lf 9297996778346138517550) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 1157522971909570598) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803241) (lf 7453223278585886048278) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5435957261) (lf 8043492068447412797464) (lf 5435957261) (lf 5435957261)) (node (lf 65424767508519) (lf 9372026955618059157562) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 1157559260223012968) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 9002758790178584969242) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119859250954395) (lf 7379472335485979164702) (lf 119859250954395) (lf 119859250954395)) (node (lf 138001528610995) (lf 88521021857818) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 7231925394598193938444) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366109) (lf 9076843009546522525732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3087335463) (lf 9150503887250951602216) (lf 3087335463) (lf 3087335463)) (node (lf 2105529) (lf 1157516373765963798) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 9002749776382260445198) (lf 14832803997) (lf 14832803997)) (node (lf 3506477) (lf 8707809056576439468082) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1812045835) (lf 9297870661063897497616) (lf 1812045835) (lf 1812045835)) (node (lf 7583703085) (lf 9372080992216517935150) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 1157559255793827878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 9224119716864478986262) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14228553880) (lf 9371927857734559154200) (lf 14228553880) (lf 14228553880)) (node (lf 105015642841255) (lf 9150548940839411433544) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327403610195) (lf 1157562559697469558) (lf 64327403610195) (lf 64327403610195)) (node (lf 69277286588470) (lf 9076707896060143026202) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 1302559) (lf 7600896314765679738910) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 1157532865769537548) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278219) (lf 8560199054298754662412) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138711704186634747966) (lf 8781451911086266007590) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 97318121824421) (lf 6862972516317008347180) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295834821) (lf 1157515274522755098) (lf 14295834821) (lf 14295834821)) (node (lf 14967038159) (lf 8560090969007209201678) (lf 14967038159) (lf 14967038159)) (node (lf 3473729) (lf 9002956971651933814852) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2804103272981491433476) (lf 6862999522521609830416) (lf 2804103272981491433476) (lf 2804103272981491433476)) (node (lf 32439284441139) (lf 8855274924974350483510) (lf 32439284441139) (lf 32439284441139)) (node (lf 7449862223) (lf 945863684692525124) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 7748542320551616135190) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782161559) (lf 6862972507520915324956) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 9150666036628746534988) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 7231799293808627335180) (lf 16443416773) (lf 16443416773)) (node (lf 66528440295481) (lf 7453286336677250744356) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 122606218076311) (lf 8043744273325080887326) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228309039) (lf 738678859104550926) (lf 4228309039) (lf 4228309039)) (node (lf 121510733373595) (lf 9076870017950147264524) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 9002920926362240368678) (lf 1056889) (lf 1056889))) (node (node (lf 3892674570) (lf 7527172396562072010796) (lf 3892674570) (lf 3892674570)) (node (lf 1044953874766045380) (lf 1157554856941944858) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1810641) (lf 8707773007988211138574) (lf 1810641) (lf 1810641)) (node (lf 3440993) (lf 9224480030123436720196) (lf 3440993) (lf 3440993)))) (node (node (node (lf 207182076607324170) (lf 7600977371862391160848) (lf 207182076607324170) (lf 207182076607324170)) (node (lf 11363716799950966136868) (lf 8043681238323460374586) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1071978770998050958) (lf 1157554860163170378) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107185) (lf 7231862351899992031258) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 32437539397643) (lf 9371783744745506291740) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094124083) (lf 9298239993616737894484) (lf 4094124083) (lf 4094124083)) (node (lf 135804250415255) (lf 7748371178268217606156) (lf 135804250415255) (lf 135804250415255)) (node (lf 69277555056730) (lf 7748542328248197529636) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 1319057) (lf 8855220874082240544808) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 1044923633766301710) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 7231817309306648477710) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 9224480013630762303526) (lf 3490065) (lf 3490065))) (node (node (lf 846773498580074636) (lf 9371909854331165917228) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860593524939) (lf 1157532867380150308) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007237) (lf 8781713106670514438158) (lf 2007237) (lf 2007237)) (node (lf 3506553) (lf 8707908153360427843666) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 2751602693) (lf 6346382602065745772560) (lf 2751602693) (lf 2751602693)) (node (lf 855780697969049742) (lf 9371846805035894243374) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130305886871749) (lf 1157532867514368038) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 8781388851895389683734) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 7895981166252251250712) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 8855355999663247949896) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 1071986464491683948) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 7748434236359582302234) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164982626875817996) (lf 6862972508620426952734) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1126004373065261234) (lf 725157614727577612) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384981) (lf 8707664920497642422284) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792886373586534460) (lf 9076861023945032040484) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11745435815) (lf 9150512894450206359592) (lf 11745435815) (lf 11745435815)) (node (lf 9445588753034933305504) (lf 882794047717539862) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 7231871352502177021966) (lf 6376087639) (lf 6376087639)) (node (lf 3391797) (lf 9003056040948131495986) (lf 3391797) (lf 3391797)))) (node (node (node (lf 122891) (lf 6420241635954756255760) (lf 122891) (lf 122891)) (node (lf 11879702701) (lf 9371783757939645825076) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 882803394304573490) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 8560090973405255712790) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238650343447) (lf 6346391615862070296604) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 9372026963314640552008) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262711230546) (lf 6124958620587021942796) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672215) (lf 9003056027753991962650) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 34636696870927) (lf 9150422816960100646942) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107373) (lf 1044923633632083980) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 8707809035685718540300) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578889967) (lf 7453367402570055188518) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 828759099802173604) (lf 9297942734051098345516) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5772001352) (lf 1157522971104264218) (lf 5772001352) (lf 5772001352)) (node (lf 14966972575) (lf 9076599803072016171022) (lf 14966972575) (lf 14966972575)) (node (lf 3391821) (lf 8781695121958818873412) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112711552966797) (lf 7527109330774125920272) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816619602099) (lf 9298059833138968330294) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465358) (lf 1062957275004371012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957436039342) (lf 9224281846451064619030) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14429905047) (lf 8043591149838238384156) (lf 14429905047) (lf 14429905047)) (node (lf 8120639513) (lf 9372062994310682837068) (lf 8120639513) (lf 8120639513)) (node (lf 65426915254355) (lf 9002686724887965515788) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554793) (lf 8781451909986754379812) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191075032088930599054) (lf 9371927861033094037534) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 747686058359308302) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 6567716508253387145230) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105593) (lf 9002956955159259398182) (lf 2105593) (lf 2105593))) (node (node (lf 7315267629) (lf 8043699245025388494892) (lf 7315267629) (lf 7315267629)) (node (lf 127557846040777) (lf 1157559254988521498) (lf 127557846040777) (lf 127557846040777)) (node (lf 2105561) (lf 9224281842053018107918) (lf 2105561) (lf 2105561)) (node (lf 3539297) (lf 9002956974950468698186) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11745239183) (lf 7896134284241535614992) (lf 11745239183) (lf 11745239183)) (node (lf 12685058227) (lf 9371846811632964010042) (lf 12685058227) (lf 12685058227)) (node (lf 5436448841) (lf 1107996567665557578) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107209818288) (lf 8707601877799440515098) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50029859659787) (lf 9371864809538799108124) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341787) (lf 9150666042126304673878) (lf 4228341787) (lf 4228341787)) (node (lf 1108007568621101266) (lf 9002749775282748817420) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139105067032763) (lf 9002920925262728740900) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 29140078338053) (lf 8043618178033072422952) (lf 29140078338053) (lf 29140078338053)) (node (lf 96718788214909369626001440) (lf 1071945231530573838) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 8707556835206096961550) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 8707746006181656166450) (lf 3522841) (lf 3522841))) (node (node (lf 1062952877763625100) (lf 9372062976718496792620) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14631420107) (lf 1157540563961659428) (lf 14631420107) (lf 14631420107)) (node (lf 1908841) (lf 9076870019049658892302) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 8781713144053909782610) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 106501) (lf 3383707) (lf 9076861061328427384936) (lf 106501)) (node (lf 4228243495) (lf 9150404811357684154414) (lf 4228243495) (lf 4228243495)) (node (lf 59928551710789) (lf 1071946878649925665) (lf 59928551710789) (lf 59928551710789)) (node (lf 65978214719560) (lf 7231817313704694988822) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 13892968591) (lf 9372080975723843518480) (lf 13892968591) (lf 13892968591)) (node (lf 16443187381) (lf 8043735281518988918842) (lf 16443187381) (lf 16443187381)) (node (lf 7583965201) (lf 1157555960211685458) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 6567788572444494970906) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008792731) (lf 9298140883638609985564) (lf 102815008792731) (lf 102815008792731)) (node (lf 67623924949019) (lf 9298276025712291807322) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108007568553951382) (lf 7453232280287582666764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 138555311210682) (lf 8781596025174830497828) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 99517413531813) (lf 7822320299542938452008) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105535) (lf 1157562552718147598) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 6567779558648170446862) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 7748542335944778924082) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751668241) (lf 8043483056850111528976) (lf 2751668241) (lf 2751668241)) (node (lf 1071961176664227982) (lf 9150548926545760272430) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 1157540564095877158) (lf 114912724033677) (lf 114912724033677)) (node (lf 68177238007884) (lf 7231871356900223533078) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 936845490254913676) (lf 9297996766251510611992) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 93696104730989123407855654) (lf 9371873840927309676616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410953392339) (lf 1157562559026380908) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982617780) (lf 8707745992987516633114) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12684861595) (lf 8043591150937750011934) (lf 12684861595) (lf 12684861595)) (node (lf 4094124085) (lf 1157509776025010188) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 8560172032700990390284) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513899808129212) (lf 9076897052742051069988) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2751782949) (lf 9150548923247225389096) (lf 2751782949) (lf 2751782949)) (node (lf 46734412128261) (lf 1157554856673509398) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054815) (lf 8781397854696597929998) (lf 6376054815) (lf 6376054815)) (node (lf 3391803) (lf 8781560013969997512772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155085) (lf 8043555114444149587984) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 7822347327737772490804) (lf 11879686289) (lf 11879686289)) (node (lf 5436465167) (lf 1157555958064201778) (lf 5436465167) (lf 5436465167)) (node (lf 62129856700463) (lf 7748515298953851863062) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47282624069655) (lf 9297870667660967264284) (lf 47282624069655) (lf 47282624069655)) (node (lf 9076653869361651925142) (lf 9150512914241415659596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330785989) (lf 8707502790911056789516) (lf 121510330785989) (lf 121510330785989)) (node (lf 139654621749430) (lf 8560036937906308562980) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 52231030431767) (lf 9371846796239801221150) (lf 52231030431767) (lf 52231030431767)) (node (lf 16980091061) (lf 1157559254048997388) (lf 16980091061) (lf 16980091061)) (node (lf 104575551798932480008470554) (lf 9003056020057410568204) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140204310388959) (lf 9002893904764476096550) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1044936280432255140) (lf 7600896322462261133356) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1646665) (lf 945840589646340122) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 8707745986390446866446) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424597) (lf 9003074065242245660740) (lf 3424597) (lf 3424597)))) (node (node (node (lf 918828892453732493) (lf 9150422809263519252496) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12483739827) (lf 8855401025763917086774) (lf 12483739827) (lf 12483739827)) (node (lf 122609439694991) (lf 1098986072023400516) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722695761) (lf 9224416954439885979670) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416393367) (lf 7527109337371195686940) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 9298239990318203011150) (lf 12416622761) (lf 12416622761)) (node (lf 5839151127) (lf 8559982881516640485388) (lf 5839151127) (lf 5839151127)) (node (lf 9445854497302006923448) (lf 7748515306650433257508) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270367) (lf 9372080983420424912926) (lf 270367) (lf 270367)) (node (lf 17114325179) (lf 882794047180668942) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 8707538820807587446798) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 9224416963235979001894) (lf 3514795) (lf 3514795))) (node (node (lf 59926403915789) (lf 9298086849239174463532) (lf 59926403915789) (lf 59926403915789)) (node (lf 50032947060747) (lf 747687700647411745) (lf 50032947060747) (lf 50032947060747)) (node (lf 1941737) (lf 9076743918260092289038) (lf 1941737) (lf 1941737)) (node (lf 3506545) (lf 9003056054142271029322) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 8043618181331607306286) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 1125990077601628196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712016041) (lf 6125057705276382412822) (lf 16712016041) (lf 16712016041))) (node (node (lf 26939175854093) (lf 6715326495137909162008) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 9298140900131284402234) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 1157554862176436328) (lf 14027448465) (lf 14027448465)) (node (lf 68177774944308) (lf 8560036932408750424090) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 102265185861787) (lf 7379454321087469649950) (lf 102265185861787) (lf 102265185861787)) (node (lf 138001394393267) (lf 9372081028500401651824) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401625) (lf 9002758782482003574796) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084829) (lf 8707908128071660404772) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 98967590600869) (lf 9371846801737359360040) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105533) (lf 738678859641421846) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 8560027918612425900046) (lf 14832853149) (lf 14832853149)) (node (lf 3440927) (lf 9076707909254282559538) (lf 3440927) (lf 3440927)))) (node (node (node (lf 39585103085572) (lf 7526983229984559317008) (lf 39585103085572) (lf 39585103085572)) (node (lf 7583703087) (lf 9150666020136072118318) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629901) (lf 1157554857747251238) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980517101) (lf 8707610882799672016918) (lf 16980517101) (lf 16980517101))) (node (node (lf 14295670941) (lf 9371864807339775852568) (lf 14295670941) (lf 14295670941)) (node (lf 101717107957911) (lf 9298113886230101524552) (lf 101717107957911) (lf 101717107957911)) (node (lf 14631485651) (lf 1157560360539963508) (lf 14631485651) (lf 14631485651)) (node (lf 66528440148023) (lf 8560199061995336056858) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12684861581) (lf 9297978755151535980574) (lf 12684861581) (lf 12684861581)) (node (lf 4094074925) (lf 801729253753634828) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 9076680866765797359628) (lf 16711884953) (lf 16711884953)) (node (lf 69827243663455) (lf 7748434242956652068902) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 7046766631) (lf 9298275998224501112872) (lf 7046766631) (lf 7046766631)) (node (lf 46184589205508) (lf 1157560354231730198) (lf 46184589205508) (lf 46184589205508)) (node (lf 14967070927) (lf 7231925395697705566222) (lf 14967070927) (lf 14967070927)) (node (lf 3375425) (lf 8560235113882099269700) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217707533) (lf 7527055287578597376016) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 9372062981116543303732) (lf 16174686353) (lf 16174686353)) (node (lf 61029271330891) (lf 1157562555134066738) (lf 61029271330891) (lf 61029271330891)) (node (lf 61580100878382) (lf 9002893895968383074326) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 118208171548823) (lf 6862963500321660567580) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 9298113888429124780108) (lf 3825655833) (lf 3825655833)) (node (lf 14564368581) (lf 9224011624975863758860) (lf 14564368581) (lf 14564368581)) (node (lf 2039929) (lf 9076545771971115532324) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 8043708244528061857822) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341807) (lf 725164211931660302) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 9076861010750892507148) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 8560199068592405823526) (lf 2105473) (lf 2105473))) (node (node (lf 3959808011) (lf 9150422824656682041388) (lf 3959808011) (lf 3959808011)) (node (lf 860233) (lf 1044923634571608090) (lf 860233) (lf 860233)) (node (lf 2105567) (lf 9224254820455253835790) (lf 2105567) (lf 2105567)) (node (lf 3539291) (lf 9224444001326417690692) (lf 3539291) (lf 3539291)))) (node (node (node (lf 43433863553039) (lf 7896107262643771342864) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299827) (lf 9372062982216054931510) (lf 64325524299827) (lf 64325524299827)) (node (lf 999913480378728590) (lf 1157562556342026308) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 111225898279994892218925104) (lf 9224470997635414523926) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 17044376608779) (lf 8855274910680699322396) (lf 17044376608779) (lf 17044376608779)) (node (lf 16711622825) (lf 9298122900026426048596) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151126) (lf 6567779557548658819084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979451) (lf 9002893903664964468772) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319071) (lf 6715398561528040243240) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 945833992576573454) (lf 17114325167) (lf 17114325167)) (node (lf 8191345281055680184474) (lf 6051225688587089690638) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3408145) (lf 9003083055948826001446) (lf 3408145) (lf 3408145))) (node (node (lf 103915460010125) (lf 8855401020266358947884) (lf 103915460010125) (lf 103915460010125)) (node (lf 49483124137994) (lf 801730902282879012) (lf 49483124137994) (lf 49483124137994)) (node (lf 2007277) (lf 9003056021156922195982) (lf 2007277) (lf 2007277)) (node (lf 3424633) (lf 9224434997425697816650) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1368215) (lf 7379382255796850196496) (lf 1368215) (lf 1368215)) (node (lf 131404458746023) (lf 9371783754641110941742) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 882796790993436705) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789159081) (lf 7748371183765775745046) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5436219409) (lf 9297870665461944008728) (lf 5436219409) (lf 5436219409)) (node (lf 65424767508503) (lf 9298276008120105762874) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948553) (lf 1157560359734657128) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 9224119719063502241818) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119859250970779) (lf 7527046288075924013086) (lf 119859250970779) (lf 119859250970779)) (node (lf 138001528610971) (lf 141302814277665) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 7453286323483111211020) (lf 8120901705) (lf 8120901705)) (node (lf 68727329235005) (lf 9224416962136467374116) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3624206375) (lf 9298077839840896450600) (lf 3624206375) (lf 3624206375)) (node (lf 1450145) (lf 801729254424723478) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 9076536752677232869390) (lf 16980353229) (lf 16980353229)) (node (lf 3359023) (lf 8781596032871411892274) (lf 3359023) (lf 3359023)))) (node (node (node (lf 106507) (lf 6715371526736136437776) (lf 106507) (lf 106507)) (node (lf 3288670225) (lf 7896026217641687826484) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132620) (lf 1107976778603741222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 7231925400095752077334) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14228553884) (lf 9372026936926361485336) (lf 14228553884) (lf 14228553884)) (node (lf 135802505322675) (lf 9371909869724328706120) (lf 135802505322675) (lf 135802505322675)) (node (lf 51132995625029) (lf 5534662810227242549260) (lf 51132995625029) (lf 51132995625029)) (node (lf 567519531733008438) (lf 8560235090792355086362) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 17044242358287) (lf 7896044219945569435678) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107757) (lf 909815644810723340) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 8707773006888699510796) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186634616894) (lf 9002812839971183280166) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101716168335525) (lf 7600842279266732589100) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295867589) (lf 747682203089248282) (lf 14295867589) (lf 14295867589)) (node (lf 17114587351) (lf 8707664921597154050062) (lf 17114587351) (lf 17114587351)) (node (lf 3506497) (lf 9076743947946906239044) (lf 3506497) (lf 3506497)))) (node (node (node (lf 95118293082253) (lf 7379517363785671557136) (lf 95118293082253) (lf 95118293082253)) (node (lf 3624304691) (lf 9150422830154240180278) (lf 3624304691) (lf 3624304691)) (node (lf 6375989263) (lf 1157540566109143108) (lf 6375989263) (lf 6375989263)) (node (lf 132507191861423) (lf 8560199059796312801302) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12282224791) (lf 7600842270470639566876) (lf 12282224791) (lf 12282224791)) (node (lf 8120639541) (lf 9298239989218691383372) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 7453160222693544607756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445950812216) (lf 7748434241857140441124) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 105014032031887) (lf 8855419026968287068190) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 738668412871671822) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139035) (lf 9224470992137856385036) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056881) (lf 9224281855247157641254) (lf 1056881) (lf 1056881))) (node (node (lf 3892690954) (lf 7896107278036934131756) (lf 3892690954) (lf 3892690954)) (node (lf 118761216090308) (lf 1071945232335880218) (lf 118761216090308) (lf 118761216090308)) (node (lf 2105565) (lf 8781559984283183562766) (lf 2105565) (lf 2105565)) (node (lf 3473761) (lf 8560235117180634153034) (lf 3473761) (lf 3473761)))) (node (node (node (lf 351306060776202250) (lf 7896125277042280857616) (lf 351306060776202250) (lf 351306060776202250)) (node (lf 101716973740197) (lf 8855337977568157040698) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 1157555959674814538) (lf 5436465229) (lf 5436465229)) (node (lf 132507192074449) (lf 7453223280784909303834) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50029725442059) (lf 8043681221830785957916) (lf 50029725442059) (lf 50029725442059)) (node (lf 8254890043) (lf 9372026969911710318676) (lf 8254890043) (lf 8254890043)) (node (lf 135804653068499) (lf 8560027917512914272268) (lf 135804653068499) (lf 135804653068499)) (node (lf 69277555056698) (lf 8560199067492894195748) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 1351717) (lf 6862999535715749363752) (lf 1351717) (lf 1351717)) (node (lf 516145) (lf 1157552657113350158) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 7453178238191565750286) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 7453367409167124955186) (lf 3408153) (lf 3408153))) (node (node (lf 1062952877965025444) (lf 9150666019036560490540) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 119860593524939) (lf 909817295487451172) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007205) (lf 9003074035555431710734) (lf 2007205) (lf 2007205)) (node (lf 3539321) (lf 8781695129655400267858) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 4899086341) (lf 6420169578360718196752) (lf 4899086341) (lf 4899086341)) (node (lf 1071961176731410598) (lf 8855355985369596788782) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 112713566560397) (lf 909818389160312865) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 9002749780780306956310) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114910844559503) (lf 6715398552731947221016) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633258023) (lf 9298077857433082495048) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 1157555961956515948) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549845) (lf 8707664928194223816730) (lf 16980549845) (lf 16980549845))) (node (node (lf 10478164998020239958042) (lf 7379481342685233922078) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9224227824150620029082) (lf 1157503178955145228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384969) (lf 9002812825677532119052) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245805) (lf 9224434976534976888868) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282306727) (lf 8043735271623384268840) (lf 12282306727) (lf 12282306727)) (node (lf 1613893) (lf 909815645481811990) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 7453232281387094294542) (lf 6376087631) (lf 6376087631)) (node (lf 3424565) (lf 9076843017243103920178) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033287691) (lf 6862963493724590800912) (lf 5033287691) (lf 5033287691)) (node (lf 11879702697) (lf 9371846808334429126708) (lf 11879702697) (lf 11879702697)) (node (lf 5436465227) (lf 909824992068845618) (lf 5436465227) (lf 5436465227)) (node (lf 1135039063399170220) (lf 8707664925995200561174) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 47830836387863) (lf 6862900449926877265948) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 9298276015816687157320) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262711230532) (lf 6567680478356856487948) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204444672183) (lf 6567788577942053109796) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52228882915343) (lf 9297996769550045495326) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107357) (lf 1157552656979132428) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 8781596011980690964492) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889951) (lf 7748515307749944885286) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 8560118009301034123428) (lf 9371729710346070769708) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5772001352) (lf 882794047985975322) (lf 5772001352) (lf 5772001352)) (node (lf 17114587295) (lf 9224173755661961019406) (lf 17114587295) (lf 17114587295)) (node (lf 3457357) (lf 9003056050843736145988) (lf 3457357) (lf 3457357)))) (node (node (node (lf 94568470151309) (lf 7822257235954015617040) (lf 94568470151309) (lf 94568470151309)) (node (lf 102266796671155) (lf 9371846809433940754486) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405666967755) (lf 1157554859760517188) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788145326) (lf 8781596017478249103382) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 963870386419859607) (lf 6863008536317934354460) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639157) (lf 9372081008709192351820) (lf 12416639157) (lf 12416639157)) (node (lf 7986683991) (lf 6051225687487578062860) (lf 7986683991) (lf 7986683991)) (node (lf 136905775554777) (lf 9002812838871671652388) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8191210140627843104918) (lf 9298239963929923944478) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 747675612126429198) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 7231799294908138962958) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 9224317884044176670758) (lf 2105585) (lf 2105585))) (node (node (lf 3020201997) (lf 9150503889449974857772) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874766045380) (lf 1107974029354909722) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1777825) (lf 8560235084195285319694) (lf 1777825) (lf 1777825)) (node (lf 3408241) (lf 9076743951245441122378) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13892722831) (lf 9298140877041540218896) (lf 13892722831) (lf 13892722831)) (node (lf 12148170917) (lf 8043699252721969889338) (lf 12148170917) (lf 12148170917)) (node (lf 7583965261) (lf 1157560357721391178) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464106941382832) (lf 8781388854094412939290) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738740763) (lf 8043708243428550230044) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254906427) (lf 9372026971011221946454) (lf 8254906427) (lf 8254906427)) (node (lf 999917878962176150) (lf 9076536751577721241612) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204578660539) (lf 9076707901557701165092) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 28590255439909) (lf 9297996775047603634216) (lf 28590255439909) (lf 28590255439909)) (node (lf 1564861) (lf 1157555955648282638) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 8781343811501069385742) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 8781532982476628590642) (lf 3375389) (lf 3375389))) (node (node (lf 8707709976289488437388) (lf 9372080991117006307372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 1044925284308811812) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 9224443971639603740686) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473789) (lf 9076861049233799479378) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 303109) (lf 3408255) (lf 9076897090125446414440) (lf 303109)) (node (lf 3154436111) (lf 9371765740242601426990) (lf 3154436111) (lf 3154436111)) (node (lf 42336231399437) (lf 1157555957124677668) (lf 42336231399437) (lf 42336231399437)) (node (lf 65978214719528) (lf 7453178242589612261398) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 927837191354318991) (lf 5829873772398985314328) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058213) (lf 8043744288718243676218) (lf 12685058213) (lf 12685058213)) (node (lf 14027448525) (lf 1157559258746617938) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 7231871359099246788634) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407194837147) (lf 9371927859933582409756) (lf 120407194837147) (lf 120407194837147)) (node (lf 8254873627) (lf 9372063002007264231514) (lf 8254873627) (lf 8254873627)) (node (lf 5973401685) (lf 7748380185467472363532) (lf 5973401685) (lf 5973401685)) (node (lf 139654822838458) (lf 9002956954059747770404) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 11611218085) (lf 7896107275837910876200) (lf 11611218085) (lf 11611218085)) (node (lf 1548473) (lf 725164212468531222) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 7231862345302922264590) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 8560199075189475590194) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4899151889) (lf 6346391609265000529936) (lf 4899151889) (lf 4899151889)) (node (lf 3288719405) (lf 9371909855430677545006) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 1044926379994693665) (lf 130306155323533) (lf 130306155323533)) (node (lf 68177238007852) (lf 7453232285785140805654) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 12147990681) (lf 9371783742546483036184) (lf 12147990681) (lf 12147990681)) (node (lf 93696104730989123407855638) (lf 7896161336625625464904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119861130461395) (lf 1157559260625666158) (lf 119861130461395) (lf 119861130461395)) (node (lf 2023543) (lf 8781532969282489057306) (lf 2023543) (lf 2023543))) (node (node (lf 14832345243) (lf 6863008537417445982238) (lf 14832345243) (lf 14832345243)) (node (lf 4094124077) (lf 738678858970333196) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 8707745985290935238668) (lf 14564368537) (lf 14564368537)) (node (lf 9445872510601273245884) (lf 9224471005331995918372) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 57727112241189) (lf 9371927866530652176424) (lf 57727112241189) (lf 57727112241189)) (node (lf 46184589230149) (lf 1157555956185153558) (lf 46184589230149) (lf 46184589230149)) (node (lf 6375989279) (lf 9002758783581515202574) (lf 6375989279) (lf 6375989279)) (node (lf 3440955) (lf 9002920942854914785348) (lf 3440955) (lf 3440955)))) (node (node (node (lf 15944059559941) (lf 9297933711458680799248) (lf 15944059559941) (lf 15944059559941)) (node (lf 16174686381) (lf 8855364995867386429492) (lf 16174686381) (lf 16174686381)) (node (lf 6375989323) (lf 1157559256599134258) (lf 6375989323) (lf 6375989323)) (node (lf 69826438094895) (lf 8560172038198548529174) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47282624118807) (lf 9371657643955939688476) (lf 47282624118807) (lf 47282624118807)) (node (lf 9076653869361651826838) (lf 9298086866831360507980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804051) (lf 8781289767206029213708) (lf 14832804051) (lf 14832804051)) (node (lf 1144050661371592886) (lf 8707610890496253411364) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664234464075638292494) (lf 8043699237328807100446) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091053) (lf 1157560353560641548) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961242) (lf 9076842996352382992396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310388927) (lf 9076680881059448520742) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3959808045) (lf 7896044227642150830124) (lf 3959808045) (lf 3959808045)) (node (lf 7047028805) (lf 945844442769276954) (lf 7047028805) (lf 7047028805)) (node (lf 1827037) (lf 8781532962685419290638) (lf 1827037) (lf 1827037)) (node (lf 3359063) (lf 9076861041537218084932) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1171471) (lf 9297996761853464100880) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9298140897932261146678) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 1157559257807093828) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695729) (lf 8781713111068560949270) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14563877015) (lf 7600896313666168111132) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 9372026966613175435342) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003799) (lf 8707556834106585333772) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854496202495295672) (lf 8560172045895129923620) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270365) (lf 8043555127638289121320) (lf 270365) (lf 270365)) (node (lf 12819292335) (lf 1157532865903755278) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 8781325797102559870990) (lf 138003407855771) (lf 138003407855771)) (node (lf 3547567) (lf 8781713119864653971494) (lf 3547567) (lf 3547567))) (node (node (lf 90673421238059478307602444) (lf 9371873825534146887724) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033081278475) (lf 747687708901818404) (lf 50033081278475) (lf 50033081278475)) (node (lf 2007273) (lf 9224317870850037137422) (lf 2007273) (lf 2007273)) (node (lf 3539313) (lf 9076843030437243453514) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 4630814725) (lf 6346364587667236257808) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 8855274920576303972398) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 1157562554194542628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638012073) (lf 6567779563046216957974) (lf 15638012073) (lf 15638012073))) (node (node (lf 3288473615) (lf 6862900447727854010392) (lf 3288473615) (lf 3288473615)) (node (lf 31339772796967) (lf 9371927876426256826426) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 1071984265468428392) (lf 14027432137) (lf 14027432137)) (node (lf 65978550091828) (lf 8707610884998695272474) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 119857371906203) (lf 8043537107742221467678) (lf 119857371906203) (lf 119857371906203)) (node (lf 138001394393243) (lf 9372081032898448162936) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 9076545758776975998988) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084797) (lf 8781695104366632828964) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1368103) (lf 7600977385056530694184) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 738672810918182934) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 8707601871202370748430) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 9224281861844227407922) (lf 3490079) (lf 3490079)))) (node (node (node (lf 39585103151108) (lf 7895918111459421437968) (lf 39585103151108) (lf 39585103151108)) (node (lf 3288703017) (lf 9298239972726016966702) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132676) (lf 1071947978161569825) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 8781397859094644441110) (lf 16175177933) (lf 16175177933))) (node (node (lf 12080873624) (lf 7896134288639582126104) (lf 12080873624) (lf 12080873624)) (node (lf 135802102669491) (lf 9371900862525073948744) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 1157562559563251828) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 8707773014585280905242) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14832345229) (lf 9371765731446508404766) (lf 14832345229) (lf 14832345229)) (node (lf 4094074909) (lf 882782497342234636) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 9224254819355742208012) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827243663423) (lf 8560090982201348735014) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 57727649128485) (lf 9372062974519473537064) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747322053) (lf 1125988427595989014) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 7453286324582622838798) (lf 17114587355) (lf 17114587355)) (node (lf 3408193) (lf 8707809066472044118084) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42334217805837) (lf 7895990169053459496976) (lf 42334217805837) (lf 42334217805837)) (node (lf 8855234388183685070992) (lf 7896044233139708969014) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232104534031) (lf 909834887673495620) (lf 52232104534031) (lf 52232104534031)) (node (lf 69276682272814) (lf 9076680872263355498518) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 12282175639) (lf 7527046286976412385308) (lf 12282175639) (lf 12282175639)) (node (lf 8120639543) (lf 9371900864724097204300) (lf 8120639543) (lf 8120639543)) (node (lf 16443449557) (lf 6051207673089068548108) (lf 16443449557) (lf 16443449557)) (node (lf 66528440393833) (lf 9224119724561060380708) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 87421577519247) (lf 9298086841542593069086) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 1157509776159227918) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 9224434963340837355532) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056895) (lf 8707773021182350671910) (lf 1056895) (lf 1056895))) (node (node (lf 3892690988) (lf 9297996777246626889772) (lf 3892690988) (lf 3892690988)) (node (lf 7047028805) (lf 1157552657918656538) (lf 7047028805) (lf 7047028805)) (node (lf 1826977) (lf 7748542316153569624078) (lf 1826977) (lf 1826977)) (node (lf 3375457) (lf 9076897070334237114436) (lf 3375457) (lf 3375457)))) (node (node (node (lf 43432789794827) (lf 8043681215233716191248) (lf 43432789794827) (lf 43432789794827)) (node (lf 64324987412517) (lf 9372080996614564446262) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071971074416656526) (lf 1044946175029739594) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192107241) (lf 6125057707475405668378) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 32437673631771) (lf 9150422815860589019164) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 9298140914424935563348) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415315) (lf 7231862344203410636812) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727731871803) (lf 9076680879959936892964) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319069) (lf 7379481348182792060968) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 945844441963970574) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675162) (lf 6125012664882062114830) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440913) (lf 9076897053841562697766) (lf 3440913) (lf 3440913))) (node (node (lf 130303739076749) (lf 9150548925446248644652) (lf 130303739076749) (lf 130303739076749)) (node (lf 49483258355722) (lf 1157522971775352868) (lf 49483258355722) (lf 49483258355722)) (node (lf 1941701) (lf 9076842997451894620174) (lf 1941701) (lf 1941701)) (node (lf 3449251) (lf 9076897073632771997770) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 11141300366) (lf 7895891089861657165840) (lf 11141300366) (lf 11141300366)) (node (lf 131403384938639) (lf 7600959373956556062766) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 882796797234806822) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835670185) (lf 8560027923010472411158) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849072140) (lf 7600815246673852039192) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 34638307680295) (lf 9372062984415078187066) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027399313) (lf 1126027460996972648) (lf 14027399313) (lf 14027399313)) (node (lf 16712114389) (lf 7231925402294775332890) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286173) (lf 8043555122140730982430) (lf 1286173) (lf 1286173)) (node (lf 138001260109979) (lf 141303082745889) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973286937) (lf 7748434228663000907788) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658288700) (lf 8781713118765142343716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3624255527) (lf 9371864816135868874792) (lf 3624255527) (lf 3624255527)) (node (lf 2105521) (lf 1157522970835828758) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 9224110705267177717774) (lf 14832738461) (lf 14832738461)) (node (lf 3457327) (lf 8707908135768241799218) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033271307) (lf 7379454313390888255504) (lf 5033271307) (lf 5033271307)) (node (lf 7583703081) (lf 9371765743541136310324) (lf 7583703081) (lf 7583703081)) (node (lf 8707854107422429315212) (lf 1157560355305472038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 7453286328980669349910) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 116560313417880) (lf 9372062965723380514840) (lf 116560313417880) (lf 116560313417880)) (node (lf 100617327796375) (lf 9150666034429723279432) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045651) (lf 5682236762817187397644) (lf 64327672045651) (lf 64327672045651)) (node (lf 65978684325942) (lf 8707809043382299934746) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 34636696870935) (lf 8043618172535514284062) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107741) (lf 945844441829752844) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905995) (lf 9002920912068589207564) (lf 52232909905995) (lf 52232909905995)) (node (lf 115457138711704186097745982) (lf 9076599816266155704358) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128104447402149) (lf 7895990184446622285868) (lf 128104447402149) (lf 128104447402149)) (node (lf 116561924391109) (lf 747686059164614682) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038111) (lf 8781451897892126474254) (lf 14967038111) (lf 14967038111)) (node (lf 3522881) (lf 9224317900536851087428) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112710479126669) (lf 9371765723749927010320) (lf 112710479126669) (lf 112710479126669)) (node (lf 3892740147) (lf 9297996782744185028662) (lf 3892740147) (lf 3892740147)) (node (lf 7449731087) (lf 1044942876494856260) (lf 7449731087) (lf 7449731087)) (node (lf 139654084813006) (lf 8781559988681230073878) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 14429708439) (lf 7895990175650529263644) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 9372026965513663807564) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 8559964867118130970636) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 8560090981101837107236) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 122606218076303) (lf 9150566932148176764958) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341879) (lf 1157515273717448718) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 6051207674188580175886) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 8707809049979369701414) (lf 2105599) (lf 2105599))) (node (node (lf 1417261) (lf 7600977387255553949740) (lf 1417261) (lf 1417261)) (node (lf 127557309112516) (lf 1157555956453589018) (lf 127557309112516) (lf 127557309112516)) (node (lf 1810593) (lf 9002920913168100835342) (lf 1810593) (lf 1810593)) (node (lf 3490145) (lf 8707809069770579001418) (lf 3490145) (lf 3490145)))) (node (node (node (lf 351306061715726346) (lf 9298077826646756917264) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 12416622771) (lf 9150485882748046737466) (lf 12416622771) (lf 12416622771)) (node (lf 7583965263) (lf 1157559258209747018) (lf 7583965263) (lf 7583965263)) (node (lf 132507191877809) (lf 7748371185964799000602) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738724379) (lf 9371846795140289593372) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232283) (lf 9298276022413756923988) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976631447) (lf 8707601870102859120652) (lf 122609976631447) (lf 122609976631447)) (node (lf 68177976049722) (lf 8707773020082839044132) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 29140078370853) (lf 9371765736944066543656) (lf 29140078370853) (lf 29140078370853)) (node (lf 1056831) (lf 1062938032275816462) (lf 1056831) (lf 1056831)) (node (lf 8389369947) (lf 7748326143371455447054) (lf 8389369947) (lf 8389369947)) (node (lf 3424537) (lf 7748515314347014651954) (lf 3424537) (lf 3424537))) (node (node (lf 1062946280693858444) (lf 9372026947921477763116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13826097355) (lf 1157536165915082788) (lf 13826097355) (lf 13826097355)) (node (lf 1613989) (lf 9076861011850404134926) (lf 1613989) (lf 1613989)) (node (lf 3375485) (lf 9076843034835289964626) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 2751668229) (lf 6862891436130552741904) (lf 2751668229) (lf 2751668229)) (node (lf 1071953480082833550) (lf 9298086850338686091310) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130306960629963) (lf 909818394999078950) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930605) (lf 9076536757075279380502) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114910844559501) (lf 6862972505321892069400) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424633258007) (lf 8855365006862502707272) (lf 65424633258007) (lf 65424633258007)) (node (lf 5772050515) (lf 1157559260491448428) (lf 5772050515) (lf 5772050515)) (node (lf 16980549813) (lf 7453367395972985421850) (lf 16980549813) (lf 16980549813))) (node (node (lf 85837127663781805736280076) (lf 8043564129339985739806) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126004373065261210) (lf 725162012774154252) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 9224173754562449391628) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131228) (lf 9003083054849314373668) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282355879) (lf 9150539916047970631720) (lf 12282355879) (lf 12282355879)) (node (lf 46734412161093) (lf 1157536164975558678) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 7748380186566983991310) (lf 8523604059) (lf 8523604059)) (node (lf 3359031) (lf 7748542345840383574084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 221195) (lf 7527046280379342618640) (lf 221195) (lf 221195)) (node (lf 11879702673) (lf 8855355988668131672116) (lf 11879702673) (lf 11879702673)) (node (lf 61028331806795) (lf 945853789087875122) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 9002812831175090257942) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 7526983236581629083676) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 9372062992111659581512) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 7231763265011608305676) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775308983) (lf 7231871364596804927524) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52231030431771) (lf 9371783745845017919518) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091067) (lf 1157554856002420748) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 9002956940865608237068) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889919) (lf 8560172046994641551398) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1044931881915957412) (lf 6862999537914772619308) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 639048) (lf 1157532866709061658) (lf 639048) (lf 639048)) (node (lf 778333) (lf 7453367389375915655182) (lf 778333) (lf 778333)) (node (lf 3490125) (lf 9076843027138708570180) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112160656195725) (lf 7896044212248988041232) (lf 112160656195725) (lf 112160656195725)) (node (lf 102266796671155) (lf 9371864823832450269238) (lf 102266796671155) (lf 102266796671155)) (node (lf 114912858300559) (lf 1071964470836232225) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654017433774) (lf 8707908120375079010326) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1253401) (lf 8043600157037493141532) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 8855392031758801862734) (lf 12416639145) (lf 12416639145)) (node (lf 6376054867) (lf 6125012663782550487052) (lf 6376054867) (lf 6376054867)) (node (lf 136905775456473) (lf 9076599815166644076580) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8191210140627843104910) (lf 9372026940224896368670) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 801729253887852558) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 7453160223793056235534) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 8707908129171172032550) (lf 3416479) (lf 3416479))) (node (node (lf 7315234853) (lf 9298077842039919706156) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 1157560354500165658) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 8707809036785230168078) (lf 2105553) (lf 2105553)) (node (lf 3441009) (lf 9224317903835385970762) (lf 3441009) (lf 3441009)))) (node (node (node (lf 113811198713999) (lf 9371927853336512643088) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702322573477) (lf 8043708259921224646714) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448785) (lf 1157562556744679498) (lf 5436448785) (lf 5436448785)) (node (lf 9445818463007429755056) (lf 9002749782979330211866) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50031738707979) (lf 8043735265026314502172) (lf 50031738707979) (lf 50031738707979)) (node (lf 67624193450011) (lf 9372062999808240975958) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798002144061571222) (lf 9224110704167666089996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139654890217690) (lf 9224281854147646013476) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 24191940468740) (lf 9371783751342576058408) (lf 24191940468740) (lf 24191940468740)) (node (lf 1564857) (lf 1157559254183215118) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 9002704740385986658318) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 9002893911361545863218) (lf 3391773) (lf 3391773))) (node (node (lf 1433647) (lf 6863008546213539004462) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 1157552658589745188) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 9224470993237368012814) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506557) (lf 9224435001823744327762) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p36182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe641cb80a300f601f45038a610cba191464e51118bb6177c1ea510d8bb642fc3ab875d14d61d6c536910d12ee17fc16c875914de1d342ef85db14c61a0c288857d0db21fac3af87c3097a0e741ea510d8bbe176c88685fb221f0ec41ee510da21a43d43078c8ca21b177c2ed910d07a91dbe3ac875714de0cdc2c2875d14d6121411c816b0eb629b43a683990edd24be3ac875714de0cdc2c2875d14d6121411c816b0eb629b43a683990d0614443b7c6d90fd61fb43af87610efe1dbc3e9811f012e1714075813d00ce435c497510d8eae1d64537910d0eb629b43a6839d075e298c34185110afa43e42fd86d90fd61d7c3e184bc828b02e43ac875714de1d342e68399070a161419b85c5023e0dec0a280eb02ba24ba886c7570eba29ac3ac8a6f0c3e27043ad8a6d0bb60e4c87dc2d905b60b544bb88a1146e437400a906ca1eb1d5c3ac8a6f0eb629b42f290fb0bda324c3418a630d0a28dc2f785db015622842f885df072e0e4c87a510b814a215a884c3370b0a1b6438d91078fd644163fd87f8a207177c1cc839700b20292880c6830a2215f436c909f8976427c3f550ff801e0eb287ec53109ae12b287dc7570eba29ac3ad8a6d0bfa29742fd90f98bbe176c1ed477b8ece1dea87bc01120d943d61ee81c514ba00ac4bb50f38b0a0482878c00f075143be59f81dd180543b618b8264a1d700f41f550e9993a082461650e7862e0432872c6c51941438e14d8196a1c30e5c1c280150022086a86fc7570b72178a86ec243030a06ea86dd0a30f6142fe24790bea143428409050d98bea0702855c5cd0eae42aa86bc3850b9a057a86ac19f002d43462e290d10e69434e2e2873921a3426c3e750bd82de163485e50cd8f3609ca1b3c3672199433e3ab875d0cb1433611e81990435432e2fa81c4a19305bc19e835f0735431e21a85ef086143161ed85e907a9430e1d780b4a18308ec0fc50bf875e0f5285ec5ad0bc519fe3ae84950cfd42ee0cd81baa1732cc4599839aa16f1d7433f50b58f5e0dea859c28d04a942c6331864ca15f0fc4236494187e210d248ec94100da01ac48e4941928201a450b509da13a0dea856c185038942ae32c8470a153098c16050a7a1361df2852c7670fb5428e3b087eca14317143bf87fb0fa1427e3fd87c28faf1d943eb85c48f7f150c82b41e7866a079a3c9c5c908d9079e2c0862303ce10443c987d90f7d42763d6909b900a200a84ccf0b0a7e3bfa84bcbf317e20e6a84ac5f103f1424e269828aa123185c373508f96522c9c1cd508d84860d040c281f2a1173034607839aa11305c483685db0735421e09082730f0242163f7879ca1070614840c341051541fe2f8907d8bee10ba83dc3af07b941e63a18658a0ef0d7c18c5073815e41cc05a507584fa098a839c52720d941c613e80aea0df05c429580e8a0db05c4074506b86c20c7a0acc16d06c60562175c2eb01d1418e19b9062a0d309f413050678e761b2a832c8050f451ce63a78738a0c71d442c2837b02421ebc830c7fb0efd417e3aa866b20bb0dec3f087e30f65416e3a887550c4d416626484aaa0af000408147c7900a1f1a82ac2070325414e3ae87590eae2bac3218ae492d3063c3ae8757072e0e144b486570cb2021410d5051807640c610381d4a04b180c1e0501f88760fba511c75d0eb6288a80dc43b201b135c1e14bcf826a040a5d9c44b07dd28b61e283be944718043018afa92e7138c1e149698eb21d5c4b486fe92d7003c0c149698eb21d5c298896b12e61c04178896917ae3214631803f144632748278ca70bea4092511cc8518c617b450ed04f194d25a60c782f112d22f2c01f900d03a925a60c78385072e087417885d50b9a15b43ae85db12d2135450e85eb0be208248088bdb17a62efc5e784b90cc6288a50eca1d145a40445d94a2d84121d743ac81cf03ae077431e842320222c9250ed01f2022406c5d989bb83be073a4b4c2f10bce17b42fa9011071a0e5c0fa8393031e06f43ae8bd3176625a45e749738eb21d5c38082f10bd225cc8188c9092e70bc42f7901f05e217dc1c685ef072e07d40c78385043a25cc5eb803f204925ce2f48393072e063c2fb81bd0eba1d6c3318209145a25cc4dd8603143a0ec450c4969834e077c3318968a09f12e4250501fa03e2f4a826c4e3094519963328604a097013459f5049860240f2823c20903a1411618c8700a08732b425c8c6892d71d643ab856312d61c02820c1a7032940fe14d8baca07b0a7412c503b84de095a81cc1d703a540de1fe8a2e97871abc5184a2f80860fb24ddc75d0eb228bc4dd496b85e22f0c4b55035808240ce20283ec9787082480881d500862f0a818d011179d25ae298875d0eb231d4021896b0bde17c42f28c63180e324400781a702fe0fb40eb83fd0c7925ae63a80430a621d6c3ab8c9d12d61b0c25283ed0bbe176c1fe840518c617a4817c3db076d25ae64e8043031e1d6c1cb8393071a32a41f6840518c617dc2f985e903ea301c0de8ca71922077c36781a712d540b6020902b88920fba814c265051a065a813c30104b128be3ae87590c42188c51749bb937618744dc5025a022408e0e9902183be301a80fd011193940760f181d2a03708245eb50198086075280bc03f03a9405636182bb09f9404e22483c2a02300fc807c20903a9403664282091849) (ReplayFast.packedGroup 6 0x1ec03e85ff07aa28cc32e8aeb0c32191464848578eb21d5c3ae8b0d0bbe0e641cb838d014a07f444289fd009a188459f46a38be61a040a0875d0eb61d5c2ef85db07320e5c1c9838d070a1a8c05880b510ae0a2484481bb0022034406783d5014605142f3805f115a1dbc5858abf140e2be2351c5f302821a8c4a580ae8e2b1d743ab87149297215c2ef8399072e0e4c1c683852112004406880cf014605142f385db0bbe0f54340875b0eae0e4c86c88ad157e26bc0148882915b176c2ef83d50eba1d5c16788ad0fda26ac0148880915b1d743ab874d1576263447b8ab50c3a17fc285910890af0e5c1c9838d070a005484447ed8bfa0f2462c47df8eb6176c2ef83d50eae2afc45b802b135d1f763ae8757116a26ac0158aba8f37312481f8c368e2b187431189f68823177c1cc83970726215c0dd43318d0a0cc413886d90f361fec3f54273824615ba0a0c7570eb22b7413987dd0eba2b5c0a0861f0a2a27820a1c393071a424a0a0c143002a004c0a041438fba09cc6018757072e0e4c4cb4141882217ec3ae875715ae177c1cb8399014621e411c874d090a19b43f087630faa1ecc3ef87610fda1f745bc8b170eb62b6c3ac8add0b9a0e4c1c68385174a42240b088ad1296146416d814302821b642e2871506f5265e0dd8c2d034a265a4e0c29b028925de1cb82730eae1f743ac8add0eba2b5c1c681fd13c2187c877441184e610443ee8514882309cc3ee87570eb62b6c3ac8add0eba2b5c1cb839313c2187c64685ff038a265a139c7dd0eae1d6c56d875915ba1d7456b8273132e17fc20889e10c3e17ac64644118316104247dc397070a228610e8013044110463ad875715b61d7456b8273132e17fc3ac8add14861a142fa85eb192509ce20887570eb62b6c3ac8add04e61a143418a43159e06143b6c0ad00c509ce208804502ea1d6c3ab8adb0eb22b7413988790eda23ec0318585066e061452182d50f3b059c843476d88221f743ab875915ba1d7456b8055114109ce3ee87570eb22b743ae8ad704e606144f0861f0512327a139c75d0eae2b5c242823902d6104402281750eb62b6c3ac8add0e9a290c19882d512ee22b4139879b0f3a1d7c3b0876d0f5e1e0404b837b138243cc47d49c180ce1d6c3ac87570732048c05490d70d4a252c09d8bda92ef1d6c3ab8adb0a320b543ac8add06621d7456b8485047205ac208804502ea1d342e68399070a09cc3cd875f0eda1dd43d7809701c60dec03380b9028205844a544118fba0e5c1c681f908221d5c3ae8ad70fba1d6456e88a193c2187c2fa8c9e88231d5c3ad8adb0eba2b5c4bb85ff132e270443c87dd0eb22b74342868314862b3c0c289e1082222824e0c5df07320e5c05249778bd60e343ee83970eae1d7456b875915ba323430f81f913c11f763ee85f10edf1d643ae876f0c79228605688fa8fbb1d6c3ab8adb0eb22b743ae8ad712ee1a1452188a10fba17fc4cb49778eb21d7431e81ef0eb61d5c56d8ad7072e0e4c2f281c5132e17fc2f68c9291c31d8c3f047dd8eb21d74022861b0eae1d6c56d8add15ae1d342ef8399072e1a0c56780ad015623ec45681670b0a0cdc090877f0ebe1f744508997046e0094336887908ee028c03e8ac891431d5c3ac8add0eb62b6c3418acf07261d7431e80ad0bbe0e641cb90dd00be215e00980a28edf0e5c1c681f28a2b0e5c1c681f48823045c0eb861f0092019459f42d9872e0e4c0e14145828a01143ab876f1142104452e85df07320e5c013910a828b1d5c3ae8a6b08222974240875b14da17f43ac8a6f10ae270430f874d046619b43f087630faa1ecc3ef87610eee1f743af877f12ee43d464f8685146e1dbc45082db02d20b6428a80ad01c6051447048578eae1d6c53690f50eb229bc1cb838d10ae1a1451b818b03e9215e3ab89770eba29ac87a875914de327c30e8a5f0eae1dbc450841114ba009c88188568edf0b643ab875d14d61d6c536841114ba17f428a90f50eb229bc3a68397071a298c53080ab015228dc470833105aa1b643b787eb03fa1d7c0ba90cc94c30b643ab875b14da1d645308a6e94c725dc16c87570eba29ac3ad8a6d21ea1d6453789c10c3e327c530c68514c125de2f389768edf01143ab875d14d61d6c536841114ba17f428a875914de1d34884876f0c3a215c02c8a5e92ef1a0416c87570eba29ac3ad8a6d082229742fe851521ea1d6453785df0baa323430f861d1382297c4bb8439008a016402d885711c21dbc16d82d5114229860558a3692ef134c16cc7570eba29ac3ad8a6d082229742fe875914de298c34182d9125f17a42f98c9285b31d643ab8a6f0eb629b453186830eba29ac2088a5d0bfa43d42ef85db0baa0e4c5038a5f0872011416c85e7193e187c4e0805900b6215c47090fb125d0b662ea85df21ea1d5c3ac8a6f0eba29ac2088a5d140e297c21c80450eb629b42fe83970726323430f89c100b2016c42b88e1125e0b6416a8977215a28da503c61d073e3172208d0f50eae1d6c536875d14d61d6453785df0bb6443452f861d0822298c3418c9f0be60f52208c7570eba29ac8868a5f08fa1d64537861d0b0243d43ad8a6d0e9a177c2ed9111073a0f6c2fd8a0710ae08e433687dd0ebe1eec208804b11c202b42698a370d0a327a503c7570eba29ac3ac8a6f221a297c30e90f50bbe)) (q (ReplayFast.packedGroup 6 0x48c5ed813516fd22de3ab875d0eb22c34053c61b014d1eee2ef85d50d4617b42f9842e82771d5c3ad875d1616251445a82db0a3205a40228759161a1d342ea85cd173e038c4a587750d021d7c3bf87f90fbe1c5c48486e9024615c45c485431605016e3ab875d0b9a10341c2839902c2257c3ad8b0b128a22d416d851902d21d64586874d12c610743dd8afd017a2d2c071894b0eea1ddc340875f0ec222dc3d889090246016c02b8b8913ee220409d823106f51eee3ab875d0b9a1d6c5858945116a0b6c28c874d0bb613f4281849b0d4e1eec34084cb0daa427c57a47bb8b9a1d5c3ae8945116a0e141cc816112be177c4a580bb028a1eec1fd90d52155258e3ab875d0b9a0e141cc816112be251445a86a3129602f457e87bb07f1252e3ab875b0eba2c2c4a288b505b614640b480450eb22c345d580e30d061a143ba8af514961d7c056877f0fbe24223ddc7570eba17341c2839902c2257c3ac8b0d0eb62c2c2ed84fd094a159457a868317b62dfc09a8baa827b1d5c3ae85cd070a0e640b0895f0eb22c343ad8b0b0bbe176c2d085a70b4a2c0c5738afd09fa11b4252856507e22bd4351868317b604f45bf440d8eae1d6c3ae8b0b128a22d416d851902d201143ac8b0d0e9a177c2ed85cd07320e5c1c980b9002a004407187750eee1d7c3b0877f0f761f4c3ef89090246435c4af894b0b8a16842d38b0315ce11b41f883df028210341ce83d515761f743b185eb0375252e3ab875d0bbe0e5c1cc80a31102176c2e68479090611fc5738abb028211b420e83d4928b01143ac87570eba2c343ad8b0b0e9a177c1cc839712161f3406780d1002202a44af814515fa028c4848165059e0d5428585a51102161419b9063012a428247bc7590eae1d74586875b16161a0c3428af50156292a3cfc8050f3d02a63ac87570eba2c343ad8b0b0152252c57a868311ed242e1cb8393071a0e1484448f78eae1d6c3ae8b0b019e03440a286c715fa1ab465648b78e9a177c2ea877f0ff21f7c38d8045115b186c21c48ab8fb21de2438c3c718d2138c62a40a78bca029a11bc3c918c6082460d40a78bb6177c2f783d50bda029c3ae875b0eae0e641cb876315762afc55788b7162a324c3428a3d015a02ac47b88ab05b622b44c68237004a21c405280a3008a418c03c807b128a0d6450d48ad872e0e4c45648b78bde176c3ab85df07aa1d8c3ad8abf072e0e4c23b88ad8be207123f6cc71089232423f0c01304391f7e19b81208f0f1d743ab847d08ea2b9a3b1c3c914bd08ce6238c3307260e145d582c11381029e11980a70d0617bc3ae87570bbe176c2e68399072e0e4c1c283d5014617942f68c9316fe319c1e7847710e2070c0cd80152156058448e44778eba1d5c23b85fd115911de3ae8757132e2aea16cc397072642b2119c0a70d0617bc1cb8393071a0e1400880132112176c2ef83d50eae0e5c1c985e5038617b42f887dd186630243f681a51319029e2f78a430afa12bc3ae875b0eae2c2c53180a7116e144c05884770ec60114211805b00ae048c4fd888304660b643ad87570e9a177c2e6839921ae11b44b18ae90b4e01ac2e280970a8a1f523b1c4770eb61d5c3a685df0baa0e641cb838d086204c407582d90ec602841fd8ae91106041c0848963152e169c035834f0ee317140a587890f9d1d8e3ab875b0eba2c2c3a685df0b9a0e641c283f1160e1dc4441823908e218fc33487e10ec61f542e2859b0b422bfc4b180d702c10b6600987df0bca0b623b8c5df07320e5c3b844778eae1d6c3ae8b0b0bbe0e641cb8477090a2974574888308461dc603e80a08a1f1ddc3f787d2814f298c3ad87570bde290c2be80a712160cdc2878a4c8a8b1d8c3b8450f8eb61d5c485875d16161d342ef85db072e0e4c1c683850f9a258c1ea9089157e0344287848115fe169485080450f0e15123e6c5db072629823c3c5df0baa10c43ad8757026629b408783f115d115162ef85d508620f7c3ad875714d6258c5368ae907e22c1c07885a1177e047425c87870a8a1d9e3b387cc94db1d6c3ab85df0bb60e5c1c9838d070a0f548448abf01a20ee457f4a6b8b9a0e641c280c902b929362f785ed14d5029e3ad87571296029c526868914d7319c2ef85db07aa1d6c3ab83c9157d298e3ad875702ce05a448588b71296029c58c868914991e26402878894c303248364a5d8eae1d6c3ae8b0b0bbe173423b848515d2220c03e846c948717bc52e86a302821d5c2ef85db072e0e4c2f885e507a6290c3418c6719260e7c2ff81c51319290e2ef85db07a61d6c3ab8a43157e297e1e68c5894bb1a8c0a0875d0eb61d5c2ef85db16161a0c2f78c67073e0f5455d4a438eb61d5c2ef85db073a0e7c1e98abe946f0c1412c4a078e0232924fecba518860e4c1c282c519420a7c0a2476f9906138c65047158eba1d643ab87150ede2c324f0c30304ad26be0528880915b180c4d546a38be6179c351894b115a05041cb83930bda432c2ef85db07ba1d5c3ee87df0c3a1fb464689978bfe26324a5c75b0eb202a405386a49157177c2ed83dd0eba1d6c3ab88b5116e1fb445548ad8eb21d5c3ad8b0f0eba2c342ef85db07aa179c3f68ac090af13f4361476f8c4227f2351c6a30be617d40a088ad00be1dbc42b48ad8eb21d5c3ad8b0f0eba2c342ef85db07320e5c20880a31362) (q (ReplayFast.packedGroup 6 0x4f458185650bb6173427e813b15fa02f44af413d8a6204f209dc5cd01720e141cc81610eba1d6c3ab85db0f9a004c45a84fd0d8604ea09ec5cd011a02e41c28399008e045c087816101060fea049c1670125034e0b386e9012715243e587690efa0472023c08d017201543ae87570b9a0e641c2815d12be011c58180f10b422c9406988b50eae1d6c3ae8b0b0a321d6458683370b0a059c02a874d0bbe0e641cb811d0efe1d7c3e885c5012626ba069c7570eba0e142e6808d01720e640ae895f01e21d6458683370b0a059c02a874d0bbe175406940cb8be610e2023c7590eae1d7458683370b0a059c02a874d0bbe175402380cb116a034e47b811d17b61e1435187650ffe1c6c2f988ac8197011c3ab875d070a173404680b9073205744af8759161a1d6c58585d5017a02ec57e814501a6032c57a84a50e0215ba065c2db0a320cdc2c281670eb61d643a68393070a12bc3418bdb023a1a94140877f01960b12069c08d0eae1d741c285cd01720e640ae895f017a1d6c5858519008e14c43ac8b0d066e16140b380d315ea1a0c08e87810ec2128c3e284ba81a71d5c3ae83850b9a023405c839902ba257c3ac8b0d0eb62c2c3a685db0baa146416d80bd01762bf40a284a509fe15bc35386e901a61a0434284d5149617dc12d814281a70cdc2c28717220e1b52065c75f0d4e1fac36a40478eae1d741c285cd011a02e41cc815d12be032c04680d30eba1d5c04680ed0bbe0e5c1cc80550142220409a8b1d008e000a069c0b9072e0e4c1c68385002642242f5813c81971d5c3ae83850b9a023405c839902ba257c076813500aa177c1cb8393071a032c00980a5211206ec44082cf1169032e02a8b1d16ae002c001408d8eae1d7402a8397071a032c04681f313ed02363ac87570eba2c342c28167011a1d7c3bf87df00aa177c1cc8397009226ba065c08d0ebe1dfc3ac87570eba2c342c2816700aa1d6c58585df07320e5c052888101962bd4069868514961f7c02489f7030a0b6405587dc85b301543ab875d0bbe0e5c1cc80a511021d64586858502ce02343af877f0fbe012c4bb80cb15ea176c2f5907a81a71d743ab808d0ebe032c57a87f90efe1d6458683370b0a1d3438b871b0c36034a167c0251355034e37487570eba177c1cb839900aa02944408759161a0cdc2c281670baa17343ef811d009603ac4bb843909a613242b78c870a822c0a065c7570eba177c1cb839900aa029444087f90f861dfc3ac8b0d066e16140b3875b16161d342ea86830a221c6c30d87df097a012c1ce843912ed024619b8585011f059c090408d8eae1d740b3875b16161dd404688b50a320b6c071408d872e0e4c1c68385211201543ab875d0bbe0e641cb89af0eae1d6c3ae8b0b01a62bf428587d10f161d64586858502ce1d340468373059e0514065895f0b4a1714048814c811b1fac3ab875d011a292c3ad8b0b01a62bf4285808f0fa21ebc3c58759161a0cdc2c281670e9a0e341c2837b11ee1b5435681450196257c2d2834f0b8a2a4c12d831901d602440a3408f8eba1d5c1bc8235046226ac4fb87570eb61d74585874d11ee023c36c40d38eae1d740468a4b0fd61ebc3ac8b0d066e059c02a875b16161d342ef8399072e0334069895f028a0b3c1aa837b11ee02ac0528af51102144411a82310db226ac4fb808f8bf60b62046c7af0f161dd43ac87570eba2c3419b816700aa1d6c585874d0bbe0e641cb82d50f6222d423b85c10a162bf448580cd01a6257c0a2835506f6053403380a11102023c3ae87570bb60e4c1ba808d029a257c066906c811f1d5c3ae875b161611dc2858afd0b821dd43d888b505aa1ebc3c58759161a0cdc0b380550e9a2c8406680d312be05141aa837b011e053223bc7570eb61d7458582d50eb22c34342874d0fd61b643ce87590eae1d74586875b16161a1413380550bbe175423b8bab0d4a1a8c26985ed087111de2fd87570eb61d745858267022e01542ef8399072e0e4c0528881009625dc3dd8477002a070a3ddc5df0bb6430c1ee479d8bf61d5c3ad875d16160b543ac8b0d0d0a0cdc2c2839707261e740ba81c5036226aa3d8c2d502ce146407147798eb61d5c15c86c48eef1fbc3bb460f8bbe0e641cb807f014516063d8837a881b436c1bd43358eba1d5c2ef90ab0cb9016e3ae8757072e0e4c2f590bb0cb101563ab875d128a22d43ac8b0d00b60cdc19a890913ee01544408027004a2aec4d583318c1e43e202dc7570eba25143ac8b0d00b616142be858112122bd40a0805711020b063ab875d116a176c85f80271575016e3ab875b0eba2c2c4a288b505b614643a6840d00b6004c09e85fb05821b5c36c86a70d0204ec4a542c18eae1d6c3ae8b0b128a22d416d851902d201143ac8b0d0e9a176c2e6839907260e143f587f30ebe1d943bf87790fbe038c484812302ba257c05e80bb15fa051427e82c10936094488083310f0f2bd40568a4a827b177c2ed83970726070c1ed87dc82771d743ab85db0b9a0e4c1c28503058e2bf405f814480b710343ab875b0eba2c2c4a288b50a3205a4022874d0bbe176c2ea85cd07320e140b0895f027a016c09d80bd15fa11b427e8ae70f7622dc4b184a509922c0c217814107c21e1c6398b6b21421c54035890900aa22024b1c9450eb21d5c3ae8b0d0eb62c2c57a80b10d06) (ReplayFast.packedGroup 6 0x1e6614e8ef3207a1b4e1788a4a89b71ae425187290a621c1a237c46f09b63e5c76c81a70326081c6da8195054615ee0088e3c89b7010c26d8f911daa077c0e89041040e0a8c6d880111c71136e02186d309b613860ef81d089b7010c5f58bed03a207540ed81e1032e0a84149837b0f5a1edc40287b90f461f6c184853f0946128451784e109b615ec20085c48da7010c10282070da6077c0e98a5f05260a8c0c8817d0f3236cc0088e3a8f330c9427184a30a6e14fc18487ab0f461ee4402880d0f3209c436786070d621d5439b4a5f834a0652369c207040a080476b8d8509c6128c36982a314bd1b4e5f68beb0d721adc3698a5c94bf00447074a5d8e52010c29885370e0e1cdc178880303a620140f08a578f5a0dea52ac37b0f721eda237c29d10e611ba527c133022929360088e1a9497413429887070e52138c35c4a438cc21962237c29d08de3c0414e846f207a0bc41808e7904aa010c1338003000a33d451ec123016a044c25784738a621282237c04302f3065412a81790005089623985cb08dd087e10f838104491a8601c86a0944f00f45d9485789ae128a15fc6c5057e215a511c75b0eae1b141468a22940b1d6c3ab85db0b9a2812512cb8309d62d2a511c2590f86128a510c7590eae1c0250fc70b192526be3ac8757135d285e3ae875b0bbe176c1cb839303760f5430c43b38bbe176c1d983d2940b40543624a038bbe176c88749fb870a0e4c161875b0bb617343cd8503028a293c3548a5493ef0a34178826493af1b3c35b484d8eba21344eb86030bfe2a7a4ebc75d0eb62b8c3008aa0938315941fd49b98eb21d5c2b186fe92d315a44b4495f92be32a2417c06d00e220ba4dac643195121363ae875b109926be2b486fe9347268c65949ab88760f0a4d4cc9509c632024cdc207032d1f763ad87dd133526960ef81d29347138c645495f89c632123eec75b12be288c3ee499b92be2acc2ff898693331d743ac804716021bb454449978a62128a4c6c70b0ded25de3ae87570e29258e1e281a30c31252e4b1894a92cf1d743ad8afb0d5629924b1c4e309d62e824afc75d12bd220602183ee8f3722045c9879b053e304a3e6c75d0eb61d643e6495f9346288c558494b991213945d6494589ca0f0a485c4eb078524260a78114920f1aac12c48f78412065a466c2591889231e3b2875d0eae2a043218a82916f150425148b5851a0962456c4e5094522063cd829d05462e5a439c1ad032921ae02187590eae288450f86eb07dd21364cc899b0bfa260a3fcc3030fd70a6c12c47df8e56193a335c75b0eae19ac3ef86ab0d52280a3efc7570eb619ac0a286ad144d1f762fe89a48f9b2c244d4860315711f1652886eb14ad1f0e37886ef00511eee021853107dd1ec62248c9c8f5f0c1c80b479d835a064a3c8c70b0d9e2a523c3c1a712cd1e1601f81d28f03010c0e9477f80860faa3bac9b90c8226d23b9c9c30ed32334025883c8ecf2d0c0f18c9c8ecb191c32280468ec32f5c1838caa8ebf2134439807110591d36035806d123d1c6e0a0875d0eb22b0c32089d70c3e2b1a38aca17154a190c54f46a3923a21aa350c13500ed19ae5028bc31449126614e819687b3126412680a287af0f5c2ec83d88a1f121c857450b8eaa19aa066c171019a0582269c6a10b221c8a25ec75905d21a5437144bb866e1c6223bc5c70b9610d21ccc51d0b6612242f143798ea614442e242d98292151c3b38790824305ac0258583024108de0b3833300920482074c4cb0955016e16d85190b8a143c071402981d200a43ac87570bbe176c1cb838500260f54560876300b6087411b8a3281d317a401487590eae0e642ef85db072e0e4c009801107b6070c0748ac1136200ac45c413b82760eda167cb7f16ea1b3c5c14223883a017a014c0290eae1d642ef83970732028c44282d90eba1d6c2e683850c32016c23882cf0336088a167c7590eae2bac0238a330c8a0b3a014c7570eb2177c1cb83990146221416c8ac1005217dc3b1405b8eba1d6c02d861885b3177c2ed90c4859f1d643ab8aeb0eba28cc32e806d16f90b063f282338fb21dca0fec239090a025a014c7590eae177c2ed8397072607141ed89b100522b020a1c1df17fd04f60ef8bfa8197077c5f740a98fb21e12046c08d120e23cc07e88c6811b023449f80f1151d029e053830706023132053cbe306062eea052d05d0cd9023607b80ef12b5015618381d2808f04f402a808d008e2d12046c75d0eae01542ea808d0eb22c342ef80a70195011e3ab875d0bbe0e5c1cc8055014a220409e808b16fe1d5c3ae85df072e0e6402a80a5110204f402388b5004a26ac046839300260b040088233037609f405940478eae1d7402389090bb60e4c054408d8eae1d742ef8397073201540528881008e24242ed8393011a26ac01288b5015302a4836413d8eae1d7402389090eb22c343ad8b0b0d061a143c3408d8eae1d742ef8397073201540528881011a1d6458680a700aa0e341cb818703f902360a080550eba1d643ab89f70c7a1c54825404780aa1d643ab875d161a1d6c58585df07320e5c1c9838d070a023405c80a52112220445a80470282012c01289ab0d462d143428a4b211a18f438a8b3e808f177c02a80470baa431a09dc5ef0869011e3ab875d072e0e141c68393011a02e484488b5008e)))) (q (q (ReplayFast.packedGroup 6 0x2d2e0d381df208205f40e9828d04ce0bc412f4b458a620fb25a1c1df03052cfe10381d096330f1c1e04b178d6e1ac43a78357065a1cda58ac3cd07812c3622583ea961700240014afd895e127a57dc30d04c52bd61878af495f3124c0514af5862a0e6a575c52d01652b9e242905e95bb0bc40e94adb84ce063255fc36902c12a7e2028009075110062008013153e2a945218d909567112c4854a9f9bd6290e27188048c0f099c12b440180862a7c5528013002a138c3ec8ac91486078c30381ff033e075487682f1156610044028d8488030a7c2518401199d181e5218aa509c6010c56b84e30fb22b2414690ed0342068c55f860695af1ae439489ab0cbd290e55284e30fb22b2402181d303a20bc40ff8a42959320146b64a4389c6136c14690ed0342068c5218abf8d9e2afc2f98ac91da22b3e1e483c095930a7c0018ac18012384255fc8051b25290e52186b0956b0a0436946078d62181c39486610c4229bc32b4ab385e2136a557c7290cbd2a960ef8aa09487181c3948a42954306c43d14a9f94d6138c00983c308963632535c0430ff7001c00147a783a6060c3cbc2f10ff51e560e883eb0c5207fc3ca46d183a218a435ac1ff0cc2196a333c4af076d0146045800500a110f6137825485e70b9c1cd4203801605fa0d7c1af04063b1c271849f05e617d47b442f3897217dc7a0420f91c219a2101c6b5041e080a14cc4b9093d083e10784e30fb2127c2fa8e9309720a462fb8e86841f03ac271820f05223ccc53586d3051a09fc35b86cf1ed90a4610784e3052238bc14f86b70d9e17d47b6429180862a041f5844b00223692107c4e301d6010c374820f05220bcc51783eb0a6e14cc21e849f0bea0a6436784b30d6e1ac4146874f06ae1cdc3d3832d8fae202a179c2f309450a661388f348523010c374849f094614dc29982f307d60a4436784b30d6e1ac414f82990e9e1cdc5c8880b087a1f5a148c043094614c417983eb087617d4718829f05210bce20283e10bee242c712429184b21ae417887290e06195c38486610c49083e2718043041e2a041f5844b0022366414890ed0d9e0a3435b42919b32369c13f86d2841f138c0218a8107d60bcc12c825703a6075414c8291065a076c008844b16ba2d6410787970f650bce02183eb094614c417882f305f2242425185330a6e14c4225843d16ba2d64382870709b61c2439482910c4a1ac433386d108812a0e09180629503128c1f083c29497078c204862a840706bc24d86e90406292c5368e6e94970c5c876828d149529be21d83ea8d6b06bc76286b51e5e09f43698e8d14db138c3ec46d3862e098a35ac4e30d6a1f6474646b59ebe06bc76286b50086138c24f84a30a6e30ac61386e904b20a6414881d304ae076c0f086d314aa1ac440687368d6b06bc76284e3094614c424f82f10d6a0a7c7158909100a3682532c68904ad1e6620483ea8d6b0bc412a86d30d6a1ca438346d38d0e17d47b141af8f3206bc79884e30fb23a3c138c31721da08b614684da835f1e6402186e903be1b4c14681d103a6416c27187d914ca1e9c0d7817d09460f0c1e083e10c0218a20d7c35305920c9413883090d9e419452b81af045a181a535cf3321da3a423d3cc1121da2ed2138c32506121e9c842827094cb3cbc8768e8c8da7077c02186d303a5298e140826292cf197c298901e8ff7099c13147d98a7e128a3ccc7d90f320a7c716804309c6127c25184af0a6214fc74787fb05e224246d1880588960f0a3fdc1d304ae07741338d0b0fdf048c05a47e38cd223842e247d98f32077c02181d304a61f56003818285b3059416c405b82d2016a3e9c967008d12ee3a884ba8db31d6c84846d78ea61b620b3c7530dad047e0b3811e823b059c08e411b82ce046a39ac74f0e691cde3a787368e671d3c39946d58ea61b5204bc16b012d19b63aa866c81c705a407147178ea21c5a38cc7510e3119a63aa86688f1f1f643c747c18fc61f023dec7e30f791e5e3f187968f931fbc3e447a18fde1e823d2c7fb0f491f2e40287ca8b8b1f542e247d18fa617123e7c7d10b891ed63e785c486f71ed41bd47b38f660dea401c75d0eae195a0a3c165028d05260b28148829705940a5414d82ca0532066c5b70199143e2d6850e89a71d6426941fd82d607f23edc523217d1ee617290dc8f6f0b9484147ad8eca414a051c173014502860b980a0826305bc098416182da05820aec16d02b919f63ae867c8cf71d7433d46798eba19e2393c7590e4d1b9e3ad86e68dcb1d6c37246e38eb61b8a0adc16d02b5057e0b6815e8e971d5c3a547498eae1d22392c7590e491c8e3ac87228e431d64390471f8eb21c7a1ecc17307b11eae38487048f2b198421d865a88830dec2e290a50f6d080e0218ec51d863af4763820303aa0744178830103c639bc67584e30946100629883798246044a101cbe517d2010c3cc82990522080c0ed81e106f61eb43db88050f72200c3ca87db041e138c24f84a30ae614dc39b86b106f2110420083ea84070a7c706829105322f945f4804303a60bc417983011cde1eac6c1820306f61eb43db88050f72200c3ed880109c6127c25185730a6e1cdc35886cf06f21c5c200862a8f57138c4cb89088f331b4c12c446f88de1e647c38ed31f12069c0ef87a3800e05fa3ccc4990f320a7481e81cd02f1) (ReplayFast.packedGroup 6 0x26f62f789bca19f1bb40ea4a1b98e20f1c62849bd8bb6177c1e990cf0b9a26f42358a1b2205441e63683c71931440e8678c91220617c46035103a19e318c1e3800f0bda329c1d584af09723214879cba1095142e63808caa937b433c3ae8759072e0e342f785e521e617c487e81f30c7a0ff4881838d072e07cc2ed85df07a61d743ab897713ce2cf40ee877593c61dd44de4b3d872e0e4c1c6838517fe0f1c84b49e7872e0e4c1c68385167a0f1c85c49e38eca1d743ab89e30c86279a881cc631922301c880c00f21e943f621183f694371d8c4bbc75d0eae25dc3b28a190c82286a101c1dd040543ce2f790f2a1f700d40e850f9801a43d61e383a8a1e710ec3b183be986332440d68c30a1bb1a1465350db872e0e4c0e250d982620d0c05950d78b260cf409850d58b0e15c2866c6630c51431e228820b1d212d9e5b28b670bc5430e2b384aa9d23010c74850bf8346063285dc20903253a4674881d0a15f10141d683ed215b12bc29884aaa14b0a740ca50a18546065284fc4af0951424e2b384aca123028c030508d868208ec1cd4b398e0e1c042c58c1a966f2ce459b839a97972f2c5e3839aa0f3085483c5087879a182a842c6cf0c15420e25c8690a0f70a7412a468d8d9e1a32832c491216d418e20484051a25416e20484051a05414e13c8afaa097091c33d503f879235ca813c3c91b5940961468194a02b138c1e04f33a13a1cda71cc3cf153d38a60eb8adc9787045c0294ac98412082c75f80131b0d05a67148ac902d2010c608804317863b0c104819703aa0a3414e82f11c713a461f586210c9938e61328ed49c532b240b4804303be0744104820b182238a40098015189a3582714cd9f002211244858e28989b11244854c49899212a2608c44907de14c42568bad89ae404a564ca6b18222eb402186a7002600545648b0d186f2f946c34ac9899212ac5a28ac898670a7c8134c2f880a0eb2615c1ff03a9309e38386ff067e1c9a60dc3450e4d304e17186e2959312ac25483b70ab22b225a2c3fd168930465d6816914d62f0a5f2c3c9153d2f0e00980151b162acc70a4bbf87fa0eda5d6c043175a2efc5e14be389ae2b3a5e1cbad14d605a41e48bc2975b2eb45358be317ca3bac5868d8715af004470882a309d62b5a5f2cbad14d62f945868d910022386c1518195035a2fa62f48f0e97cb010c2f985e9161a2fa41518be50022385c70e8bef8d9e2fba5f2cd8d17ca2fbe1e681ad0c152fa60cb8ad703fe135c27584ad0a620fbc21d865f0e521acc5f280111c2e1b3c70e4be59b1a1b3c6c94ad795ae065a5f1ca6b02d23b945e183cd17b717a47804bc387820efc275844b1c2a00446c54bad94d605a40218ec3175a3afc5dfc40507da14c42558bbb895e2ed600483ac975b05a47618b0d1b0600445d5ce0d09d60f041e685e91d892e8626b83c085b3168416c4b9f898e12aa368c43b0da12e462989058961b112c51390fd07852b2628e8502950315342ac85e282d3010c58581688803026402e42f382460de408780b1016a0c3c18a816d05e505a6540840114d605a40218013161a361a52ec043000514ce13382548803113c200444d862e0de221fc2670d4910060b485e908010ef63318608869b0bc41bc42d1821e05bc09585e2852b1b8c30c42298a7e0fba102c29f087906be25784a082d308a40d7820502d22e7c5644229835e05a41028ac909c62972102c1df09b606be1de816900861ba40d78ec917ca2fa475f840504e2113421f820507da383429984e7093e12c425c87d10fae428c3ff82290cc6190435c86b1052a1b5a114c6290c4a078438b41af877a05a422781df0c36010c0d78c2f1e8617ec20282d104520742168c1df0f0108a61a6800f030605fc1d48629064a0b44114848120bd0ef60b483bd1722138c52e8b9f80862e5e22483ea97270b6c2204a5d8412010c0e8862114ba19325c8c7951593138c1e1844b1b220f040088e1b05461e8e062802b03291e560ef84db834a1e8a227c4e320250ef627190130c3617a40d7422d84160742102c04307d611440088d8282d711241de41698dd218fc1168ac9089e136c0ed81e109c605ac1518197040e08140b4416b82d61e545678e108f2b00445678d8682d7010c103816b20a1136e227804303a607443ca82f1040e10146c384e30022136c7084a8189c62a02564c22d0c360f7c22784e31d7e1f647378ac903ae078c675812300ba018c249842f0b8e15542c78113021e02c418a807901920582564c4050f291ea61518196845b17a4116453780860742227c4e3159105ae3ec8537032e113c14e82a105260c243d487a50f1e201c0a4873700e61ac40b58753216905a606280c70d721adc3ec816905b616a40a5874f17131e3c1bd4ad783fe2b5a29bc077032e0fbc1aa829d054614dc18481490f1e1ea25b5c43b0779136e15184da8f2b010c3ca47c18f8217125a5c49f00060e8c1e04ac98086077c1e1843b0da229761f084a288df09bc0c14271880a0faa116c63f0936186c1ef86e9035e11bc11680431696138c3ec827114ba0a348768ac90022380252ec4e3032a409435b42718c7e1ba415180c7018a29740cb422d89c6010c3ec822d04e239e2116c1df03a60bc4116826494bb1ae435b84a302ca0d7416d82010e9e29725aec1a503252d6635b86030329)) (q (ReplayFast.packedGroup 6 0x17cc0fa8c07194e077c4bb40a18142200c4638927137226f41cb838d211e274405381f50c82119c5eb876112f1029e40188c7124e26e42fb80a708ce32ac5eb83070f35029e2f585f513720e144638927071a0c7c19a89bd0eb61d645bc8b85014e2dfc167870b15290cd60508803118e249c4dc89bd0eb61d5c2ef85db072e0e341c28067063e0cd4847864103ea17dc2f5818b07a6098c0cf86c50ec6241a320c5df072e424219ac0670eba177c85540a785e2200c46389270c8226e43ae85df07260e1405389b304ca0b1c0cf90aa8143273429888c7124e19044dc838d070a1e44033831f0ece0cd484780a1014e067c13240a1872e0e344de81f90bbe019c05085d5026226fc4668bd30ee62c924dfc397071a26f40fc8ba516421dce0f18772919b00e45e74767872e0e344de81f9070a0c7c2e6815d174e2f5c3b381350ec224423c8c8c7124e200c32089b9137a176c2e68397071a0e1418f81f9119a1e442338b4f16f22e1458e8503060e28940f189c68f230e341c2831f19562f5c65487610f2123361cb838d137a07e44dc8385118e249c18f875d0eb21d5c4d988cd211e196464e8767137d23363ad87570d8a0a344dc88c7124e26cc3ae877913a2196446649d18eb61d5c4f349cd918e0fe2493c56507f1231e40183f1118e12ac49380830bbe17544de83b5139710e4091810e924f177c40183f1095a19043ae875b0eae176c2e6850321561b140cf908e918f200c4dc875d0bbe231c4d9892700ce42ac4e2c1ff136b00ec0ea49b38eba1d5c0538779211e19643b04927918e26e41c2838d063e26f43ac8397124e3274655879b0bee17cc20e81f5194e1d9c4bbc70b139d249e3ad87570d8a0a344018467066a423c3bc825916c11e6e1c2838d063e1e6a463c6410b9a200c1f885db0a0612b205fc935124e02fc44748a18dd624fa401c9b9071a0e144e0831f0c820e141c68397072617544e0880313fe04c426490890161200e45089c11372029c13289b91382200c3b08397070a4444463876312ee067c10e48c78eba1d6c2f58a17033a1862450c38510060e5c4d988a1118d26ce4e0880313721e6e655879b17ad1e464bc89bd193a1d6c3ac85f50bd6329c3c88c9092f326f464e8c0703be1e123cdc9bd193a00fc8118c63137a32743ac85df0bb617d42f58ca707a644c43858a788c8326e41cb838d070a26d440189c1063e19044bc879b014e004411088c718c626f464e85df0bb60f541e4800922960ea2463c8c7221d1e6e4da879a92f319044dc89b513821e6c1c2838d063e029c00885df0bb626f41ea88030b9a0e5c1c6838502be088405189b303ea061c2f58763002a25dc6188978936724443ba89b3107a01a45be49bf9396273c30e89c28c8326e44da89c1100626f42fb85f313fe2ca4320879b80221e6a320c38d072e26f40fa8385063e1d743ad87590eae0e4c053828b138a27444e589cd139e26fc32090dc93ff10741fb49b593fe13e44da4a47937a0f2462e4907814e0e341c2831b137a1d743ad87590eae29d453c8a7b14ee29c430e8ca1120e310a4ffc75b0eae1b0c4da49fb899612a24dac75d0bbe051400a908f21551e6e4dc8385071a270418f826504c626f42ef85d5072e036c1fb80a309520ed421c80ad04fa07d402e414593721d743ab85db0b9a0e4c1c683850026004484782c70a0619642568565063e09943cd80a713f6051452989b513fd0ece224863f07be177c2e6846b0cc617ec4de86810eba1d6c3ac8397071a2b9457186830d0a2b7c52383b3109a42c40c481ff03ea17e43ba83b50c462b0a8a9c44b077d43ae22590eaa2a310ec1df514f8086447c1f6514b8eba1d648a5514d937a28143b7514b8c42188c55c4a9d8eba1d6454d861f15394526271849ea28f10141d35145879a0efa1ddc6a9077543be14f86b6a11726f41cb8393071a0e1465281df21152ca687781df03c62ca28a1c3b9093d29be1fe8a6ea2830ff41f6513f830a07d289dc7590eae44ea89ec1a7032544ee38082f120312aae1e2875b0eb21f3430085fd135926163ae875b155626142ff8aa8a24b066436249e7833e1b124dec9e7137a177c2e6912510060216042846ca2730a3489bc26704c144d658286ed151544ce00783aaa2630f1c648508f8eba1d5c1cb8385043a086c233865697e7075c0e74a21871a0e145104b33993226e46409115093e1d6c3ab84d70d8626a2510ca21135e0c624f3c5f1166617bc2f289bd03fe1d743ac8bf30c7a0ff4211908f0752279c8978b3c97e72ccc2f289bd072e0e340f990fd0876075c0ff81d1007602148938b74966717bc4de81ff0eba1d642ef85db0baa17341cb838d0be22ccc31e81d703e643f40e8803b010a2d9a599c5f10bde2fcc4de81ff08462ccc897c1dd21f544b636786b0a257108c0f951298eb61d643ab83ad030612e4343868919122c3a847c39707260e341c2800f001a423a893c3c7077d449647d89bca247176c2ea84a509a9448601c8002a19f010c867511f8f86075288ed1050f9d28ee145826f1475446e29e84a2a23328343768a28a22f0fc42b55115990212e4649510f94121d743ab910f1429444e007817e80a300c40284c8999121cac645510f8c82283a886c30304b1442e25c83ac937b17944de51098606074a3bac75d0eae1dd2881c0050005) (q (ReplayFast.packedGroup 6 0x13ec4f8895f0d52195c233808f811e2e0a065c0a10eb2177c2ed85d50196050c2fb85f50bd631641e984d5222a0f245564143808e26f43ae8757027a17a42f381430cb2408464e41438baa176c05084d5014e26f43ac85cd211e050c62e8c9f097209cc27d876f15d909ce3ad87570bb6173415f414383fe17542ed80a109aa029c023875d0eb21d5c1cb8393071a0e140ef8c071812425c32b846709722d5c579803b0c422b341f886ff15de447c845413d937a050c64640cb937a1d743ab85fb019609cc32b86590876423c21f8b29027a10743078060827b17ec4de85df0bb60f4c09e83c7167a077c62e413d805226f43ad87590eae2af42ff898b03321b1409e8a5a887f423c2fd80a70142177c2ed85d50bee17d426a83d3087e17ec3b1443f80521d6c3ac8757157a2ab41dd85ff208644944c54273814e011c05089bd0eb2177c2ed85d5193a077c60385f70bea318c26a83d3194e44c425c8aac8197011c4de875d0eae09cc32c8c9d03be032c6034273a11e032c0cf8272866b00ec03a42738eb21d6c3ae8b09005226f43ab86c514d204f6355866b1941032e2fd875d0eb2177c2ed85f707a61d8c55c40a78142011c64287570eba195c2338b71137a320c32c81ff0876023c0ef8bfb0bee17ac62a91271901023e01d81d0808f0284053808f066a011c09e870b0196321a09ec047066a029c05082730cc632042f5813c84e7023c02380a10dd20cd40eb80a70baa17341cb8393071a0e1431283fd03c62cdc1fc827300c5032e2fa813c808f0cd404780a70196198c023862507fa0fe41fb843b0a6219340e386f6808f023c05380cb0cc6011c39583350e1610fc65685f50cd7077c605443f8cc6011c37586b88197023c19a80a7087e179c2f580cb0e16077c60440cb811e00a439585d5087e179c2ed80a10bd213542f58335014e1d743ac80cb195a31a460584b9001e2bcc31083ac819710fc2f5808f066a029c050875b0eae1b0c26b8a23140a032a21fc08f014e02843ad87570cd61a0421f872b192a1b0c26b8a23140a3102335c335014e324c2fa8142866b023c05387670d6219ac04780a1014e1d9c023866300521c2c3bc87570eb60cd436184d70bce288c5028c468ef332042f38c868ecf0284053808f0ece1de464086630c4e1c2c64385f515422fea3bcc0a1014e023c3b386e90bb617542e6839707260e341c285e90bce17ac26a8c55190e2fec385800f0c560ff420583f9166e060c2b7877384ce1fba3b3c335011e029c3b386b90dd618aa35cc7570eb61ae23b3c3fd07f214c43ab875b066a1ae642b86c2866b023c05380a10dd20cd43588c890e5626f43ac85db0baa0e5c1c686b9195a1c2c3b385e90bd631a426a84b903ea27aa3b3cc950ec3198c31346b98bce17d464a8aa118151ac6023861d00510cd63ae875b066a1cac014870b0cd617a42f385eb18ce3024007911312c60ea2335c0470cc61d6c3ac843f0be617d462c8bff001e060c1d68267095e1a92320c00f221510fe02380290cc6287a19ad0cd192a18ac2f3870b1959023e05380a10eb21d5c04786ff07f219041fe8cb3066a303c845843e8c831d5c3ad86c309ae1d6404786ff0142029c1fc83fd0c82422c33585e90d6119ae3ab8759011e1bfc05080a70eb61b0c26b83f907fa19048458c0f0cd6179c358d0cd193119ae636800f1916442c65746418eae1d6437f8c8b0bee17d46368299195d10fe8668c990bd2179c6368caf001e44a2047c43f011d0cd6645875d0eb6176c2ea85f70bea17ac63684d5195e326425c86630d9e2bc2047c3350a62029c05087590eae17542e6839707260e341c2856f0e0225a40478c2517960bc405090170416004c5b8408f85e241345ef803f0c8232b404785e9209e31a2047c03f192a198c0238103020212840e9835d0b5212dc0f081e30e6a429c04746418bea2694605443f866a14c405089af1916268c25143358a6202843ad87570d86135c0a284a3191505163ad87570d8602842ed85cd09fa0cd451040a7937a029c6528145174a1d5c3ac86ff137a32944b480151859029e4de80a11906029c6218641087e288c650443f937a1d6c3ac872b00521ac4251849f0d061f0c2578c9f087e095a320c9bd0eb61d5c26b86c30edd029e050914d137a05145d280a7066b1d6c3ab82bb0d89029e2e685db014226f40a28ba50dd2328439584fb137a328431f8397070a1ae414680110442029c105866a828b26f40508c830eb61d5c2ed85cd017219040a28bd30ec213fc6508335188626bc652872b00522bfc35c849f051a1a0c1308281193d0cd64de8ca101721d643ab8251066a27f4178872b140d1d864de814517a6028464186410eb61d5c36289af051a32943b08a2318851d8631f89bd0ef230b48748196866b0cd412c4641937a1d6c3ab84d709ce1b0c6504335937a1d6c3ab828d053e43920a2c0eb137a028464187590eae0e341c28145194a1bfc38089690a620c64616877919420b3e27384a2828b00fc07587570baa17341c683850dd21504183856f063e2a3c4cc864303a90286401843b0eb61d5c050900d0d85028605085cd0bbe200c31f814508e1029e4de8b79170a2e0c39580470052198c3858b750bce2dfa050c8c7124e26e44de875d0eb21d5c1cb838d070a0c7c0508659193a32ac3b0879b0bee) (ReplayFast.packedGroup 6 0x301c631840503be277c0a289dc827b02840a085e900521d642ef85cd027a11ac5238aa2828326f43d8413d805226f464e8047034602842f585df0baa17a421785e7193e317409e81871806050402285fb028626f464e816b07fe003c02381a32226076433687e5046605dc3ad8757072e0e145188ae90442019c03f81fd110505ae4de8643219e05aa0c3c047034626f405085e90bd6300c2f38c9f18ba003c3ae875b02ee291c55b41778d0a06020a0c75d0eb61d640a0817715aa05145694177937a190c8a7816ba27632920a2c00f0d060eb209ec9bd18062ca488940a1808e0e5c1c990cb0141029e0078180814326f409e85f70142029c64640a1808e04f40c485df0052175483f81870bee26f40a2816b193a318c202817704e617f405042738eb61d6456c861f13b905ae0a28047027a17dc0d189bd04e631741e389bd0eb61d5c30586cf19421b0c26b816a84e70ecc0a241778eba1d6c3ac8ad515a61a1451f41458bbe00a42ea813d20fe17dc65389bd0eba327c6338663080a0f3c54d413da1b6011a047d0a30fa1011e0a2808f0052011c3ac875702ee1c04178813d0eca26ec2248bf6827b023c1c68397137a07d401485df0b9a11ac0a280470eba1d642ea827313ca2b943318621158e10bc2f4813c84e7023c1c68397137a07d401485df0b9a11ac0a280470baa09cc311871b085e0ec42f4884d027909ce047838d072e26f40fa80290bbe17342358273008d05de047838d072e26f40fa80290bbe17342358145008e05dc5fb81df04e723ec3ba4177808e1124047838d072e26f40fa80290bbe17342358145008e17540bb89e30f5a422c311870b0e3610bc1d8884d125d05de0a28e91008d05164de8029008e177c2e68c7308d61ec40a2913b194a23ec4354145937a050e10590e900262de2065c4b90755023e01485f70bd6023c4de8c8d18e6177c2ed85cd08d60f4c3d8884c811f00a42f585f7008e023c6388663019631c42ef85db07a61f32065c0290bee31442ef85d520fe17d463b85eb18e2198c06587590eae188c3858c7f0dfe050c1e78604828700a42f58c710bea31dc2fb875d0eb61d5c36786850d0631f436191231492062c4f440cb8eba1d6c0658ad313221a0c30183a6811f17ac2fb8047011e029e62c8405005217ac3f6877e811f17d42fb808f080a0ecc633408f8cc6177c01485d520fe17ac2fb875d0eb6176c56989910c060f4c54d4047805226f43ad87590eae177c2ea8c75193a023c648804719521b0c05385f70bea41fc6318ca7080a032c3858cab0dfe1c0489182f10286187c3c041438eba1d6c56986831595032e3ae875b0eb22b544ca85ff15b1029e0478c07192226f45528c9c808f023c64889bd193a1d743ad8397071a029c2fb85f3194e1b3c02380cb0c4618740fa89f48197029c4de808f192217dc60385f3194e1b3c3ad8759135a1a340bb851513f1011e0478c91137a327405385f70be6329c367875b0eb2011c1d880cb19561c2c5558abc819726f464e802902d231d2023c08f1922029c2f98ca70d9e17dc4de8c9d0eba1d6c3ac8397071a2b640238ad2814f023c64889bd193a00a463a875d0eb61d642ef85d518c610bc20280a70bea329c3678ad913262b4c30f860113ba0e9c0c586891481029e0148c75137a327463184050bbe1754217808f19221d743ad8759180e17e40078c2f075212bc55586a504ce060c0c0861f0c062b4a050ca9d13a5023e2f48c630eba1d6c30c83c50bd6301c007802918ea26f464e84050751011e30f81f513b900a601480a7008e02844de87590eae176c2ea8397071a07d42fb85f50bd6061c26a808f01961bfc0a285310286287463141438eba1d5c2ef85db0b9a19641e984fb02861f74870894a82872ccc62c408f808e029c014838d072e26f40fa85f70bea17ac0c385d50bb6028426a81430eba1d5c04786570cb210ec847827321c2252c1e14143937a177c2ed8c5d193e323425c83d3078e2612065c5df0bb631b46578c9909720f4c8838984811f1d743ad875918c6329c64884b90e162bcc57b85ff134100a6053804701421d743ad8757011e196401486c3140a288426b8c45144632aa014c9bd008e1d743ab808f0cb232740508029014e176c2e684fb12be032c4f6861d13b2050c60382bf0bd2179c6318641194d0afe3ad89ef0eba27b46488a030bfa27520a1c5df0bb617dc2f583d318c644c44ea40cb937a32743ae85df0bb6077c30f8c070bee17ac1e98c6322622ac2047c029014e02844de875d0bbe176c2ea908f04e6023c065876f09c6077c30f8c0b0bee17d42f583d309aa410c4d488711551032e02389bd0eba1d5c0a180cb1939050e04785cd0bb60284847827309f600a4053875d0bbe17540f181df0c3e188c5688143168e302c20e85f50bd60f4c63484d5208632541e38aa6828700a4047861f0b9a176c050908f04e613ec0cf87d2811f17342ed80a1211e09cc27d81ff0052011c3ac8757011e257c4f981cf05e21bb485c408f8142423c13981ff014e1d743ab865708ce050c271808e82871d5c3ae80cb9356195a014c04701421d743ab80cb028600a432c41438eb20e341c28143140a2884622831b19560c0c4e741438eb2176c2e684fb12be27c2014c7590eba032c3ad89f90052011c05087570bb617340ff908f04e6))))) (q (q (q (ReplayFast.packedGroup 6 0x17841ca8613216d190e2eb838b0dd21c940b6816f011a288c50f88eb151a0cdc49b85a906ba05cc430874f0bc20e5431f867b1512190c11c839702e2228c0b9886102da24dc0b18395070608741108067029a29440cc8a25804a25ea154ca570f3e0aa20a6c0bb059a2e240a64a2382da05bc37886ed07c9287e0b6816f0dd60ece1d9893c943b2f04591840917a1097e15c826105721cec12f86c520ce0ba450f82c50dfe0c4c51186991439288e2d582e90a3e068400a821109fa0c8c510c4a50f99287e39d82b920ce0b14189825f0d8a147c34a86e7143a068410885e50646175c60d4a1d85721cec36290670a3e183437342c58572099212fc30d058a0d1412f4a1b85ba0b1a50bc53107f5285673d81351b1d284e1858262940f00ec59f4a058b5613f2341c20b0c99144628886830da9280e08389fd8b1a04c24fcc2e90d361b9a4fac52709a927ce20d83f893e300fc0014229808208a24f7c3f9090e0fea4f6c71d0e0927ae2c4843493d300d480e49e7801222424eec4af016916f62de874893a7098c16e82648f5b121c38d84ad0f5a12aa4c3c4c309e2129a436c313056a09922eac5310baa21b44c38043002222b45ce49bd8bc2175c21789d0930f274c436c17302de21b41f8805f137a21b41f8816f02e6017c008886d087617541e184e513d121b64f685dd0baa27740b98011072a279c1c88013038617841ed816f10da088c4f548a98e76195a436c5dd0936173c27e89e909ca0f340b9817110da22a4012898693d717742ea849b13ba173c00884fd072a279c1c88013038617841ed89eb182e2e6c27283cd035a261a4f5c3f707fa27aa4f6c17302da277404381ff13ce05bc01f8035179a2cec08689d505e22fca4eec03b07ee0ff40b9816f137a088c4ee89e716e627ae00090f48fc305cc0b6839507061f8404349e9806a2c7a27dc4fb01b926f601a89bc93cf0fdc4f2c9bf0bd617944f1c38b072a07d44ea49dd8bba173c2f085d700762d9a4ecc16f02da0e2c1c187d2937f17842eb85e90bca10e22eac9bf02e605b40b7803f006a276411189d503ae017c1fe89dd178e043417885d493bb00fc000856511222ef24ecc39107160e541c18b370aca2c8a4eac17302de01724dfc9bf13a7010c01d8b6893a305cc0b7805e937f26fc0b9816f00be27324e7c043007e2f024dfc9bf139b010c01a8b34937f004c4df816f02e601741c585e10bae0e540218c4f085641fc0fa49c78e1618aa4dfc17302de17842eb839d085e10c402e81d703de010c60f84db17e917561c8838b072a0e0c01a803b0aca2cdc5b785d502e605b40b7808707e2017a3bbc11d02921e243be458181c61ddc2c049bd80762c6a4ddc4af016d0b16186870083b3161c2d581d883f70c8c18582c483ef07dc1c481fa93730e3c1c382dd212a06324d9c457224d141611c84850a15140628285c90a0126be16f823d0332070a0afc5bd02c105664d9826502b20d8c0af84f7135d26ce1b480d902be26be2d884ac935b150425049a983d207b419149a38e3a1c024ccc46707ed2656272849e932712bc0584991892e028a4c5c1230219261625780b292f3162c39249778dc218624b4c5af0dfa1d224b1c6570483197c12090b692bf447438b494b802224be25684ab0a36140a483c70b0de923ee24a867c91f30f247bc4437850e1d72219c4370ba610ca463c6c50d96147c37348af8b721d2a448c3c90751220e29e83ee90e313d4256486b8b5a16cc2564857878e0eaa426c5630959205e17185ed0dcd200e158832281b30da406c85b702c11fb60b7817120e11f7601d80028fa70c6c08647cd82de05c405847c382e605b40b888af102e01ac44847b18b6e056a3d6c51b0f3716cc1cd47918e761b0a3c1c4050efd1de61b185b102160572356c3c10d5a06523bac6bf18251dbe28f86e48db313e425442ed85da1b62164c34b059242d23b3c585220a418438c8307023d1a1616a86850da91d9620d83f68ec7179c393475d825a02ba3adc52d0dcd1d662b183f88eaf174c2e885c7002613f438d86b90b1a164c255471b8b12163c25546b980c6017c12280a28d63174409786ab898e1a3605a80b105ce41b2336c42107ed00a6014908c85e700a417942d180520b42335c029150119060148af4873300a41cc460f805242f22f1c02921910e6e01485e2864700a41cd432186420df41914603841212622efc083021d176e1e686048bab07fc0e745cd87fa145621d83f6887f14c44c64411a0da02ba1f2c08512b10ece07888f0806300c40014397872e284a1d8c30303a90e5e50a86eb14190e4e0f190fa871b16a41ae90d0870b23e44a380ef14f90cc62b3810e857f270c46780ef122909ce45d891701ee24420ecc4a50ad9066e035877e830f0f94001416b823e07f42a28782828b074c31186f682870a6c12a414183be05fa09ec30320a1021654680ef1209011e2a1888080531d743ab80470cb2195c01485df0b9a0212050c54307d9011e0508331008d028601489bd014231cc63a8047034604f42fb85eb18e2198c50d8608827b011c1cb8393038a26f401480a118e62fdc0ef8047034617a48898c508143011c01489bd0bbe17542e68397071a0e1405085e90bce17ac217813d03ea0504208806108d62ca43ba819b043905061c68397137a07d43ad8759194e) (ReplayFast.packedGroup 6 0x2143b190b6846b02fc0b888a302e6218451280bf09da0ecc11a817310c2023c51882f7090a2a22276c16d126e05bc1ae8355011a0dd452843b382de02fc475816d126e0e2c2eb832f066e28e41d9808485ef05c4451816f11d605cc430816d126e17740b1837b216a22ac882802714e60bb42768a850afe144c17b844089db1a0434980850b0a1c5a11ac17310c208d411c897b14622a2225ec5dd02da0b5c169890f124a1a6c17640f38bba0e440b6880d10021cd435386e30d021a4c07943bb8bba0e4435d86e50bce1b8a1d9c6950e4d0dde0b6816f01de0dd404681731062121419485dd0722058c25e86e51826142c4ac87030bf61a0465887170ffa1ffc47087d70e6214121bac5dd07221af437285e718250cb62f083950ca619ea079c71712b102fe05f816d01de120c0b9883101e6006600c8002865705bc0b889ba817f05bc1c585d702e202fc482872706561a5434980b68657175c1c5816f017e2414393816d11860d3c0b98825090617841ca890302ce42dc480832b064e0c9446888db065a0094465432d87160e5489f432b82de05cc41282390a320b6c3a9868102c629543fa86d70bfa23d417fc5dd0bc20f6a0b3c5d707161d8a05fc16d02de230c1a78483065602fc48182db0a321eac0b342f78272038a0b3c75102de05cc412816d1186023c2e781630bc20e541c18ca302ce1d2404685a905ee17ec85b89010472198c79942f782da05bc46185a90ea205cc412816305ee240411c848514aa11043fa87130dad0bde0b6816f118616a43a88173104a058c2f083950cf618fc39b8809101620348518a550dae08ac38988d90fae195423c88fc82cf1d440b78173104a023c0b681630bc21a9c17b85fb02ce1fa43fa909b14aa08c4115823911a22364480904b0ca618fc399808c85ef1a9c0478ca30ea205bc0b988250bba05b40b185e10bae0e5485b8c971202198c11c85fd0bfe187430f8a5511ea232c1c288d1101a1fd439986d50a221a14046868111fe236c3db83af09aa0a9e13286c1095902fe19587510e1205b40b788c3069e05cc4128483011e17741c881630bc20e5405f8703011a328c15390b70dca1b9c64b89010d4e1a0433182390e66201c406910514aa1c5c169857d11b61a6c47f42a782de05cc4128027004a23d430b88ca817f1c242e78383017e1c143a440bf86561d440b6816f11860d3c0b988250906023c0b185e1072a05c435386bd0d76237c06e80bb059a2ebc39d867b120208e4180809594ae1e7c153408f8b9e0e0c374832d0e92023c35e86bb012a0c1c0b6817101ba175c1c586e90e4a05cc0b1816f0bc20e5449b8861151a23ac4518a8714a21d442c28337018214342d282cd06aa2e8c3858ba90db642dc5448239090a110204ac6e90b9e0e0c3a486a70e96175c1c5872502da058c0b885350a8214ec17b837307661d4404a80f106ea02fc49a850d0fa21f2427640958ea205b40b880dd02e6058c0b788bd103e237447480bb059a0d5428684ed17461f1c3888a57012a1ed217bc16d02de0bfa047c32d0bae0e2c374872502da05bc17b808f05ff03f407b86ef1189023e37485cf07061d24353874b02e605bc1dd82ff011e0dd4078881f090a11e4476865111cd023e1b9851905b6175c1c586e90e4a0ecc3a8853b0a6a05cc0b1816f0bc20e5404787d70bf61fcc85b86d50e1e11041bb80f1103e08e4476437782e605b4414823912710bfe2eb838b0dd21c941d983730b9e0e0c3a5863f0e921a9c1bb82fe877705b40b7893b01e223ba1d9c16d02de0eca1bbc17302de0dd40788359103e234c242865311d90dd60b9816d1052121423c89390ca224ca1b9c16d02de05c444480f1111d0bfe1ba837306ee14ec29a816d02c605bc2f083950a32023c3eb85fb0fe61f9485b86d50e1619a449c80f111d90bde37485cf07060cb43a5863f0e921a9c2eb838b0e4a05cc0b681630bc20e540b883bb216e224c17b893710c22a344518a8b15121d4419b82db0a3208e424287e70ef6295409b80e285ef05cc0b6816305ee0bfc24180ef12ae256441887f112a9224e0b9816302de05c4475890512062094445890105ee0bfc3f8c75105b6146411c848514aa1f9e3fa87e70daa1c2c33443bb8dd2173c1c1832d0e921a9c3a585d707161c942fd83070775190e48180ef12ad142e077858512b1120e0b6816f02e2224c077888a811f1d4c16d8519011e059a1ddc63f02e605b40b1816f02e224dc4308a8d11d6228c54587510b0a0b6c28c81670fe21fcc47085051512194453f85a708f21f5a196c5d707161ba4392817302da05bc2f0839502e202345118a1f10c2228c321832d047208d4544897b216e18540138a72865b05bc47585d707161ba43928a8d0b0a0cdc0b689370b520d740b888a302e621843a781630bc20e54196837b14aa203439c86a70a162a2485b83bb1516184453984830a2e11021ddc16f11d6175c1c586e90e4a2a342c2816d126e16a40b888a302e621843a781630a321f5c24184790775142e0b18a550fce05c4451817310c217741c884850a0a11042fd85190dca2a2a196c16d126e16a41ae8171114605cc430874f0bba0e440b182d7059a0b6c169897b14a22a2c51c8a311512121428586e513f21a9c35f8a850e722a1c283832c8a1717ec30b850b14e61f9428b87d69463)) (q (ReplayFast.packedGroup 6 0x207c42e85a10c7618d42bc851300da218c23e82890f9e07cc83080450235034e1c585d702da05bc0888be102e602fc05e82810e4502fe0b6816f02222f840b9838b0bae218443f83030dda2ee443e8a630e45024e0eb816d02de04445f0805b072205cc1c585d7072a0e0c05e872301262ec40ee8b2300ca108c5e0853d01d22f2a049c38b0bae05b40b7811117c205cc05e85f50e4501b642d86f110f1016e0b7809302e6016c0eb805c80b70e2c1ca806d03ea02fc02d40bd817a1bbc3758868817b219c378888480b7016c0b6816f02222f842eb838b0e4a034c02d816d02de04445e881730bea2f643858867060602f205fc06d07160e540fa838b0bae17d405f40bd8fda2ee2036c093008a034c02d816d02de044403685dd0b9e05cc0b88065101e20f4422881b07fa0d3c2d080e10af20ca408f86e90efa1e243e5814b029215242a382ff017202f424d8bd510861c1c39d84fe8127034c02d816d02de04445e88173071617842eb8395164607e40f18093086a287441f409382da05bc088805b01a60e541c581f917a22c8c0f18173107a211407086e910360ca42bc806d0b420f7c04940e182e60e2c2eb872517c21bbc42340d380b605b40b7811101a603845e0811d87fa0fe2070c3fd02e605bc1ef805f1439034e0b6816f0222016c5e881730666016c0b6816f022201b45e885e10bae034c08e8bc1086a0114517819b1626168431586290aee058c0b78171090a07f43b585450f1217140a3814b01c20dc41a7816b1111047602d816d02de04440b98395071604740fc822313ce2ef208ec16d02de044402d806d13aa2c8c08e80e321f504765a6806921f5038e0b9816d03fe021c233801317aa08245db40d380b605b40b7811100da0e2c1ca89d103f2233c4ed89c30af216841a7832901c6034c1c585d70e4a2f8437789de81c7066c047c14b023a1e2a036c05b02da05bc088808f00da04dc11a82d701c604e42eb838b0e4e2f440b9816f02ce0ccc2ee873b07221b942fa8bcd02e605b41c58395176207d441389190bfa244c17b8b23009617cc8788bbc8273175c1c5872717a22f5433185e71799038e16b808f01c60ca4036816d02de044402d8bd1066e04e450e832c8273175c1c58727072a04e40228bd117820cdc0b9816d02de245c41380650af205ac1fe90ea866f05cc0b7833383ae078c02e8b22865b05b41c585e10bae0e5421a81f912290bfe228877e85ef17740b9816f0bc2088c1e940e3826e08d4071873b00da05b40b7811100b617741c882d702ce2f34372893b0bfa0bfc49842d78e0a04da071c16d026e01b40b7811100b62f445ea8663179a0e2c2eb80e2846b1c1c09b4233841608245a68013176d04fe09f86ef0dda256a09fc8a1126d04de0b6816f0222016c5f08bd1026e1c2c5ec806d0c3e0e2c1ca813f0dde04e448b413f82da05bc088805b17c22f4409b870b17b201b430f838b072a244409cc5f503e904de0b6816f0222016c5e88be10bae0e2c392806d011e2c4c4ac893d0af21bc41948965026e0bf40b68173106608e40b1837b0152047c024804b0c5504de0b8816d112a0b3416d892d06ea258207fc1ff02e605b421d813880db016c0b6816f022205cc1c585e10bae0e54036872517c203fc33d813712b224f441986f112ca0cb4328813f0272248209bc3950bc205b42eb838b00da1c9402d816f02222f8407f90b717a21c2c2f38bd881ff24e44aa86ef12b901b6383806d02da05bc1c585d702e204dc3d5813f12ba03fc393413f82da17841ca90b70ca2059c4a741378e0e01b402d816d02de04445ea87290c9101b602d816d02de04443d58707087605cc0b685e1072a04dc85b832d010e2d340b3883300da248209cc087027d04de2eb838b02da04dc4ae411da0c20472047c16f02da023c09c88c4827f01b45a641398bae0e2c09bc72702de05c407fc69f026d023e0b6816f118622f4088805b0e121bbc3828be080b7016c04780f781fa03dc07f816f02e605b440c81710032221a09bc69d016d023e0b6808f00b60dcc0b788bd01ea03ee0b980191051038e2f380bf8e4e1c12047c17302de016c0788085903e03ec00c837280b705b40b780bf126e016c544808506ba0d64046832d141902160b780bf11d605b449b85e1072a016c544867b216e059c04283370b0a18fc0b888a3046a2a2c28c82db05ee05cc430808f02c6038c04685a90e6e202c40687d714aa11e41158a7f0caa2832071c5e1072a19ec0b9886102da24dc0b1832d0ca2283453f822b0b4e11e4220405b82e202fc45182351516146416d82f702de23ac0b9886102da24dc0b1838b0bae0e5402d80850e4e04dc071832f066628e44e48025227e25ea09bc171114605cc430816d126e0d641aa8a0d14a2179c01289af12f5038e09b8485047211041bd8119046622ac0fe813501c504de11c813680b708e428c82db066e016c09bc13f0272160202dc3370b0a121411c851905b6110409b805a846b0bdc05f8171114605bc475817310c205b449b808f0bba0e440b1838b0bae0ecc11a82d7059a0b4c4bd8a51147228c41ba8a89011a12142d484ed0e4e1b8c17680850d4e29cc2c28517071913b60b888a302de23ac0b6893702c61a0434d8695150a02142bf851312bd0bde05f816d126e05bc1c585e10bae0e543aa87511512) (q (ReplayFast.packedGroup 6 0x2ee416285f1176e06f45d886310f0d046e0b6816302e224dc4518a8d151e2a2c1ae85a90e1e1ce416d909c81c705b40b781110e52038c5dc83030df1038e0b6816f02222f6402d85dd07220e2c2eb839507060b1415385f10bca2edc5e58bb1179a06f42f781a7177a135425c899c81c305b40b7811100b60e441ca8a0d06062ee416285f10bca2edc5d88bcd037a069c4b840d38716175c09b872302da05bc0888be100b6024c04785cf02e60e0c069806d0e92046c0708bb9060617c45dc8bd9072205cc1c58bb1051609bc42940e182da05bc08882c501c603845db411b90921bbc42840d38126023c0b6816f02222f8402d85cf0706034c3a4811b023e038c5a6411f8be22ec4589861b0bba0e442f28bcd0dce047c1818bb9058a44f45db411f8c7e05b40b1816f02e2246c44f88d30b4201ac2bc8a090ca2047a08dc16d02de04445ec805b07220e2c2f88bb101c62d341038069176e0b145dc828b060609bc49140e382da05bc088805b072205cc1c583950706021c2338bc10a7a2f2c1538bb906060522070c2071699034e31f80d302da05bc0888bd900b62c4c2ee839101c2038c37380ff8cde1962071c22b02da058c0b880ff05fa0bd437788b912ca2c3c2d0806901c6052a07fc22b02da058c0b8893f114e2a6454b85a100d20d640a5870f01c70b6c5c440d382da05bc0888bd90bba0e4439486f10b3e1bac1cb893d06b601a40a5878f10161ce435386e30235024e047816d02de04445f085cf0716175c1c1874b00da04dc391809301a60e5c37880e1872e1bbc51940d384662f52049c16d02de04445ea809317ba1cac5158a8f01fe073410583ef169a038c5e0409382da05bc0888bd917aa024c5dc830304660e5a049c16d02de04445ea80d3012628aa069c16d02de04445ea80d304164462069c16d02de04445ea872d0e5e2c4c0b1817101a60e5c49b88a3151a08ac104870f029a2edc15c8a5081a705b40b7811117aa1bb4514809384120b145db408f82da05bc0888be10716175c1ca8383028e01b409b872301a6024c07086f102ce2f54110872b00ce023a0b3c38b0bae051c09b8723012605b40b7811117c201b406980e10de21bb402d85dd0722059c58285e50dcd059e31f838b0bae051c09b8723012605b40b7811117c201b406980e10de205c437688b105ea0bf4589805b0c36058c16d8167160208e4242905d0271059e0b6838b0bae051c09b8723012605bc0888be100da034c07086f10dda25645ec805b0caa19bc5708bcd00d61b3c047c08f17b9038617a82fd02da05bc0888bd900b617741c8816302e203845ee86e302ce1bbc386813f11662c1c367851905b62f340bb863f0cde2c0c11c8ae682ef07fc5898163072a0e0c5ea82210fbe019c2d384790ee1059e0b6816f02222f7402d8b0f0d9e17945e640e180b605b40b7811102ce0b141c88395176e17942f88bcd037a03845d8416780b605b40b7811107220e54377826505722edc2f285f1179a06f45d881a7134d024e0b6816f0222051c03681ff00b6024c0b6816f02222f840ff816717ba1cac5ea89c5169a07544e7816b88ce0fea08dc16d02de04445ea8b1300b6186c0b18171151a23c44528a950af21b3c28c8bcd023619bc548416782da05bc0888be101a604dc1c585d70e46016c0b386eb07220e542f285f1058a2f340de8bb1176e069c4be416781a60e541c1808f00ce0b1410d40d38716175c0a381370e4601b40b6816f02222f84069816d02de04445dc830303fe016c0b38093812623ca0b3c16d02de04445ee8bb906060e441c1872b17aa27145a68217176e0b0c14e87c481a705b40b7811117c22ee41818147026e0e2c2eb872300da07fc02d83950706059c110821d00ce05ac06986eb012623c2069cbd9162617740b6816302de0e540b8893f11e6229c54c85a10af21c3c0bb8025004e25fc53d8199036e23ec1768a5915262a5c1aa80d282ef2ee45ec8391071628ec5d84093839e07540498049139e108c591416b828e023c547416782da05bc0888bb9072a0e0c0b38bb70436096414d8011170d059e0ff8217136a2d320a3c1ff02da05bc0888be10b9e0e541c18749028e2d3410d803b058a0ec45dc414997b22ee42f8903b1761051e2e783830e920e2c2eb813702921c8c0a3414982da05bc08885cf07061d2c10b8bb917c20c0c02d813717b22ee45db839107160e542f285f1179a2ec414581bd04de069c4ba41478b9e0e0c3a5816d02de044410b8bb700b617741c8838b0bae0e5409b82a717b22f2c2f285f1179a1b9c2f78bb1037a2ef426a81a70972003c4d08177133d023e353816d02de04445f0838b0bae0e541c18171026e1c8c04782fd06061bb45dc88b112b216a40a5878d0f1e1e8440587390c7e08740c782b914ce0b34152408f82da05bc0888bd9126e23ac546835d0b521614387808e827308e433441378bda016a08fca0f1422146408dc239090a1f8a070c1a71361034e11c84850a322e4a05fc03503a502f621183f88127075c0b9816f00ca2c8c026804911c901b60b6816f02222f8405f806d0126098c5dc409382e605b40b78171060620a4409881f10d2214c2d0857906ba0cbc3bb80bb04b101b61c585d702da05bc0888be102e602fc05e872301262c4c02d8163072a05c426980d317720c0c414883d1026) (ReplayFast.packedGroup 6 0x3c52e84b9042d0b364f88d7482cf36246c683c7077e0e9c1f084a081b30b1425c82c9001e297400784b91ba6077c06c90ff012611bc0b342c99b1208c46c742c59bae364c160c043054b003c001423989ca2c6211bc28d09ae419a118c405075a0e9c000827107722d2a10bc22b1ba106fe1fe8a8282cf36bc2028db481b3003c1d5914321fe0f0c2728d5f080a359205bc21701b20a9405b873b02ce058c6f18d8b1b6215a46bb8177860240ea05bc0b71b72364c6ff817703be37d42f290fd046237b20bbc3032226073c0c8910c816f08dc00780b70846179487e843b02ee09bc0df84af04de06041e181a709ae12a46ee41bf801e06fa115c3c7226506fe21d86910d1e060c1e187090d9a075c26b86c30ca218f20bbd1271b6502de11b800f073a17e4115826f030605dc25780b7037e12a426b84f509de0f0c21d83f70cda105c1cd4177801e05dc11c83f6845736c46de8db50456077c25789c7073e43ca11bcd851b16365c18182331b1e1c2c37b90ad0dee08dc50b42a59b06369c6cc8d9f02ce36ac139c303207502de0b8816f016d08e621d868f03020f0c1df86cd0346135c1e286c30ca21862115cdb916be36c46de8db50e1643fc1fe868b04560fda11bcb530d1608ae366843b08ba0f0c26b84ad09521b0c2a584c321bd085e10b873b02c615a411584b91b2635fc11ac00f13e108ae39d81390455058e05e8162845708ac119c5e521fa3634118c43b224d08ae2398162842f036410b84af0972364c007821d93e21fbc6bf421782720e746c28b531b2e443424f84a1051a135c29886cb0d920fe41fd80bd13de10842fc86df21bd058e0b183f883fb0a3439486ca83f70f2489941c183fe197a0a5c421073504fe2b7801881b3052c06c813e837f077c6ef41bd93e235da0cdc4af0fdd0366130828d14be03620ccc03f1aed05de1fe90fe81b3362c06c815e82cf1cec2b18759017a058e2108c2682bf35b40a6c03f1615052e0498261051a052c25784b91ad2139405980df0189052e09c81499aae364c0a3c4e5053104fe6c1800f027e367c13080d913e235ba06cc565138227bc256846301b213bc168413f9b4e360c25c8139894243fc09bc531023904861d685cd0785047e1af81fa82370c9416440978472025a08cc2df1371044600a875681ff07041c781be81f705c4175406d86ca01b207cc52513f103de1b785bc81eb0dbc0af40f385de1d6a077c51f0ee903b61b2896881c70f1c070c6ad0c1502a60048856812f121404b82c10271029627583c081270aec130408d8476086a042cdeb08923742036c6fd0b5e1d2a00cc06d003203dc00c806d010a03c407a837302da03ea042c01900da05b40b788bd02e6021202dc00d000500660b8816f00b6222c0b9882511d601b40b688c301f2006202dc06d01da024c02d82fb0119016e0b9816d00da03b4077883100b605bc3aa875101fe25643198635128e01940258b10812705cc0b6806d01da03bc418805b0b9e05bc1c18231045608e4139891f01fe18d404986530e0a1d2a049c17302da01b407680ef106208e407f805b02de08c41398637128e18d428580e10652186c09f84bb0ffe02a4090408d82da01b407680ef0652120c0b1816f0716175c05285c10b86143428985190a2e254c4a8809312860eec25e808d14aa03cc3748a230d261c8a052c16d00da03b4077848300b6186c0b780a5059a0b6c169892b012624941ba808d022203842858a2309761ffc3fb909b0232168c4a986bf01c60ddc07f411982e605b403680ed01de20c40b187d7090a1cd407f86a701c504461c585d70d2a1c1c39140a582e605b403680ed01de20c4194848300b6186c2ee816302de17843d98a55216a23844009061004e250c08c80250222046c220850b0b0615fc1c289510c660ebc07f83dd0bf6029208dc06d01da03bc0b6890f128605cc418832900b6186c2f083950b7e046c33480ff0c2a19f408f80e10e3204fc32886530e9a253208fc17302da01b407680ef1062016c0b78635046e09ca08dc06702da01b407680ef0b9e178431f845908e22532088c16301da0ca485a811914aa20043d988e10a8a05cc0b6806d01de20c402d861b0b9e05bc1c18111012e16fc024804b04e60e1431d863701c203fc38c81390dd204fc31f874a823305cc0b6806d01da03bc418832900b6186c0b7847f090a0e1407f86330c6e038413980490ecd04463d984410a8a046404b40ed80da05b449b80ed02e621840b880191145029611c8485014903fe0b6816f120203bc4aa40e380da17741c886e5090605cc309861101c60094015886e81c705b40b788cb01de243a049c06d01262a2a070c06d02da05bc1f2409382da05bc321406d82da05bc08880931646016c036817300ba017c31d8704812701b402d816d02de04440708bc113da2f642f885ef17622ef4005840701260eb2070c16d02de044402d806d13da2f6407089f317790386006809301a70fe41fe83ac81270e441c58395070612bc25c84ab1795023e0ff808680db04dc0b6816f0222023c069809317c2016c2ee85cf07220e2c2eb83830e462f640368bdd0e921b8c07f8bcd0d9e44d4583406d81261a9c0b6816f02222f641c585d70e46034c5f0808f00b618fc58985dd07220e5407080e300da1964115866f179a1b9c08d8303038e)))) (q (q (ReplayFast.packedGroup 6 0x4e46ef82db1bc503ee6ef82d31b9d03361648d8a816f02dc06680fb0bca0cac25787ef016a02cc097812d01e6050c10284a90956135c2d580150a4215c41cd85030a1a0cb2102c385028703ec2f284af016603cc05a90fd017a005421d85ad028612a42908503040a183a0a1c143097208864a28d688287449c6ee40fb865612bc3f78143095212ac05a80b30a1604b439385210b560e6c1ce85f9002a03ec281906d037a15241bf838f056208840d0443d807e0c040e941438aee10d400784af0fde0e742fc843d028612e46e78405112110f625780b3001e00542c185190b3e12e41378501051a10f2280cd610b4a14046f2829f09d628d22d2c4510dbe1b84836459f9bc635a427283c90b3e16861fe83a88b3f265c1fc4583802a12bc05980b50aee098413182ab033a178c836906f0b0614b430c8661048e093403083fd0c51050e6f18dd71afe10140a145858306160e0ef85779bbe12e46fa45199b6212e46dc44dd8bb2140a241c42f0d7111f6031849300b911e61af83228297105c0a543298d9e43ba08fc6fb067e1c8a066c483016e005408f85e5019a0ca4208cd8907bb010c58540cd823e033425685650466003c1ce83ab06bb27c481f411f819a12b429883dd0b02003c16b811f08fa0a56137903b0006072c0c1411f819a12b429883dd0b0211e4007839d0bf212a4261850504c606f413082ab01da104414a835d09d6137428c9093023d13762bb84dc8b03363c6c4857d880a28ba1eec4a9098612b4282850b0aae0e6c20b81fb1b260f746c7432d8afa15e2066c32d094a033405e85e509ae0ca42bc457f833e197a196c0cd0bca135c282850b093602cc25580f30a4216ac281839b040a0cb42bccb191b191436338873b20f2196436282111005081687e856306ee41b41bf82b1115e1b12066c4d70a0a142c28684c3094a145c06682050af215f60078519878627c428c45799b1e35b46c48d91008214462028b96819b048c089810f015e0d8c06642058a22140c2da85b30cbe15dc2bc847d06ba11e410282d68af336146ab8d6d186636522bbc19f04c114460de8577001e11f416b826f0a2235ec1aa8dd28aef35b46c480411615145e1fd89ef0f3514361ce85f90a0a142c3f780b5016612ac09685210a6216ac3938503073606f42a48577044a15e423e82d704de143428b8a448af3363c6b690351b1115de290841707ee03ec1cc848b12ee41b22a4c3770cea15c439d90792089151e39d86fe8a8b195c31686fe82b716c40ad453b8bca17243a286cb102e1b0a28ccd75089235f228bc5110a2711246e9451185a60b6c6eb450d9be60b6c6fc450b898e04bc05a450582e205bc05744118372178c20844ff847e028a276c4ef07350a5638d842f0bb2123c2488294823f0d7c08f8389063e0424274c063048a017a26ec65f0cb219d425e44d38b161c7a08fc11f0bc60c8c19d80650146174c2e58570897b21ac23644bb83e207ac19144858e521bd2241c0b7029307ec0a4447f802a35a223ecdaf05a636d223ccd5f05a6359222cc73b0d89114636486c50a4216d427e42cd802a355a0a4cd8b002a05220b1c73b02c506f615c8260816f02dc1e981bd08a20b3422c447384121ea2166c4af08e612a426b800f20260b32239c4af1baa12a43f784ab09ae35f429883c100820e7c1f6445988a206f42578d911b121fbc2558d6d0a6240b2228c1bd070b12bc21a800f070910d66c984b91b1506f60de832b095e10d2201c9ab21f90876104913c837b100c00784af043a003c25784b90fde06f221ac4a9016602d425584d70a4204bc2ab839b082e26ac1fb4403865612bc6c984b91b16427c3f780b3016a135c25580df0a4204bc06885570736355c20b80c307ba08cc50a43ff9b22362422483bf078e36342f28d8f185e000413843e5860e40421eec3f9124e1d642988d6d1b2e2634178830504c636121e9c00906b5061e2f28187042d0eee0c38dd287730a6c47b43b39b16128429883f9075f0ff44f343978b0e163c1fc4385870a375c3f7838d86aa35fa1c2c4af001e12e46e787ef1aee0d560208002866f13c426184a8816f0d5405b81fb066e12bc00780b301be0f240d2802e86f7158c255437788ba105c1fb437587860dce21d899707f50cde2578da70972367c19b84a886e30f8c001435d9bb20b4c6fb435b87920eaa1aac0b71b260d542f28d8d078e038c25c8d8b041f2e8484f40e39b2a17946c686cf078e186c6c18b5116aa18fc1198d89074e0ffc20183c7163213a426e80e30c0a17140d5820e86b30f1c80a43559b2a363c1998d8b024212bc84f8337816612ac29085ab01a2140a090c12117ca3622090c337001204821a7c5630eb21eb41fd433789ae21342568d970a621c2c34586a90de50cce25c9148830f003c87f818709410bfe0e4817e85af375c1698df4828714fc02083ec81b309bc0a140b785ae179405b80d905fe0ca4257832d85820cb2197c26f03010cb66e882ed1b9d0ca6160821685ff17946c58d8d1632135c84f85e505f702a46c642f7895e0bb625482eb89ae2c6216bc0b701b20b1417582d6859b02d409182cc85d7003c52e87951ba50b6e00790ff0d22188c0c142d79b3a367c6d1840505ae12bc2558531145d0b5e6d18d9d05a7003c61742c59b122f946c740d981b2179416284b902ce) (ReplayFast.packedGroup 6 0x20964f785970871207e09180fa8c2f003430b481b85ce0a2a409c2f1149d203e09180ae901b15a41bc480b81be2612404c44b1289200e0098d8890030cec18c471d8e3a1bfa3ffc30104ad1ff63e889f08fcf0a6c27284a30fce1faa3fbc3c9069d1fd683685d102611fce08b826701691fc622483be8fd30a6c0018259039a065a3f3c0fd018d1f9610481930c0219323f1c3c10746127a3ebc51b0d911f46272849f07460d3a3e7c4e520251ed629f804109421ed41f647cb8492028a3e4c2071bc11f1e18087ea8f8b0a744cd47b5874a000a3d9c56d00311ea601a8cc08f43082c0ea431d8a7a413a09fc3830bae0e2c18e813e8dab14fc7aa440d881a1b523cfc30720a11d2e2da874a8f37099c0c1478f801a18423c6c4b5096211023c5c3031d291e2609a90568f0f165421c477d9cb217d470946238c4617942f58e188ef73b2c2f38ec48eef00346794775801243d23b8c3010b7d0cb6213832c8ed734fc2f68d3a8ecf082c35047638ec637a42f38df48ec717b42f28dec8eb715a405e4757870207d23aac20722791d462b483f8868f0d1c380474d841a42c239bc30120211cd636784e721dd1cce36687290d851cc600787dc8e5f0b8c373472d86c605721f3c4e5000625141f384a28a031404772472589ae201233fc7250bee17bc77b462d9152090433b867e886b10d42f5862c8e4b3e8c2f88ee28b0b16142f985e90bde400a38cc5c902c11c5e27287d88e271c4c2f885f51fd51c4e77b85ed1df51b8637085f10bda179478847118e2217ac2fa8e628e23385c2f38e1c8e1f010c20283ed16961274118470d8e1e17ac386470f9cf2179c73f470d8bea3aea081c0c102051bb637685ed0bca3d8a381c1830dd7072c12b46e18dd61b82376cf5f0bce3da2375c5eb0bea400a370cf190bce3c3236fc6e10be21b7a370cfe10bd63bda36fc5e51de91b5e39d81c08d771aec2f885f71a4d1aee67785ef19ed19a635d85f10cd11af62fa85f31ce51aee73985ef1cf51a7e34f85ed0bde3bb234fcee90be63c622fcc1350bf11a5634a8f070bee3eca34ac5f50be63b92349c00b0c911a162f985ed1a4d19f639d87068cf7333c2fb8cd28ceb1064613466f834e080a334c5f71d49195676c85f71ef5194e7bc85f71dad19460068649806a000a321c40b075918ee2a08635860a2632319c5f50bda33da318c247216d18b621a85f10bee3ee2311ce5f0be2385a310cd8d0bee370a2a4c5491e21187e68485e51a15185e20590f48c2b12e442b46118066000a307d0bf0329181610390e28bfb070c0c645f989d6031a2e1c6630b8306b430444f38dbe13ca2dfc20b136916f62b483fa8a2b0ff428a83be8b53115c1e145a78a621eac34845a5860e1e122cfc1df087916162c28fc50bca3ef22c2c5e70bda3ee22c1cea906023e0a2c0c457041642c22bcc4af08f90dce1b989448aef115c4a245498bee3ef228cc73b0cb113ce27987908a1b3b5c0d68ebc8a0317bc781447d945a0eda21ac4350bd217bc78644359dce1794774442d860a40ea1cfc3fd073d100e1fe838c87ff0f2406543bb87920efa1d9c5ed0bce090639d824111510e7e0eb808900c10e361e283b6870b13944d589fe86bb0f1c88991010c4218221a7c4e507810d0e2e385d109f90cb6216839a812f025c304432b824602c217dc1a503010b160b782c485b713543e642d78ba6163c35c42c5825e0e6a0afc247049a018207dc05d15f2018a066c34103e902de05b80fb019905261458343016103ee0af85e501f6052425784a909ae00542bc82330162048c26b82c485a7048c2b842c985d21b9a0afc0fb029212bc2548015046602c409184ab0a62135c0af82c50b0108ce173823282bf15940af82c5873a003c1ae83c0846714848364149829217940fd82fa829305240fd82c4840b0ce4132416786860d0423e8166829307ec0a4416787120d0c1a080a300b9052607d82671b262d4c0b38d8e81f7099c0a4843501f617941028ddd0443003c10bc1b1030108162f2800f097237b41028dd70306075c88083fd15060e32102d0fd002a10ec11040fb81f605220c3c2b90341038e00a89951ad1033605b80cd01c6061c10285e5095e12ac29884a909ae2c646e883c1073e28ba102c4af040a003c25585310952135c133818307820e7c0ef8a2f1ba5081625784ab0a6212a426b8b191b1a17942c04187895e12a426b84ab0a6215942b18187080612bc13384ab0aca003c0c181df13e235ea0c3cd931ada365c0908d8f0bca15e2090c70b060e1bda071c0cd016e099c0c380e3024217941158217001e43fc1fe818303ae003c0318355024635e2090c26705ae0b6c6e9800f21fe0ff40c181d7001e018c1aa81231af5038e05b82671b260ffc09080e30bca36341e38b5304ce2c6426b83a70d1e12a4256853b07fa1b3436186c90f221d1c16e90d509762a0a090cd931b1e04846ca85810d2214c4384870b0a8e365a0c3c0cd016e099c0fd81870466363a0c3cb531b26059e1a78d9702871c2c34840cd816e099c0668435001e03ec2f281670972367c0a18ddc82cf003c6d381431bd903ee21a8267001e1612066c0fb0199050e0d3818081f7050c2f28167030e03ea0b3c5e502ce362a0a1c1fb046503ee1158ddc819b02dc0a180cd01f60b5c13382db0775050e05b82670766)) (q (ReplayFast.packedGroup 6 0xf5609f801500e200940b688610ac615941c1838b063e098c26b82c307aa30d2161c4a9095e15941c1838b0ac60c7c132828d13361fb41618b5303f62d921eac38307160c7c2e7874902e605bc5ad8bb718720c1c1ea8b2b044620ac60b43d58bba0e440b9808b10d21aa414086e310c9009609f801502da05c401284d701ba0aec1ea8c2309c630d21eac17102da04fc01284d701ba0aec14683d5097a138c5c044bd82e205b426b80dd07e30a344cd43d593362dba16dc1dd09b5009609f801500e205c42ee85cf02da009414684fb01260e541c1821b07e20f541e183c10876115c16d83cd097a17a464743d587821c541e485e916c900961ca8383027e005410d80710baa0f5415d809304ca0bc41f8802516b60f0c21d84bd201e2dea25ec5e1072a0fdc32d89bf0c5e42da012c5dd0bc24314012402b8bd20f6a012c3950706086c1c884bd05b617a40e184bd02e200ac2b6889d004a25b2015c17302e2204401588348adb05b40b88069004e223216dc2db11b512f60b9816d10aa2804034892885b717742eb85e705b50fc60b785e10d7227540c588c487ab0e541c18015043601c42ee85cf02e605b40b785e102e213ec25e822300be20ac1f880db182e2d941ea87c3040e1a8c013884e897b0e5409f838b097a1fb40f944bd82e217742e7816d09f60e541c18015043601c40b9816f0ada2d6c59584bd07e2036c04588231086013c43a44bd82e605b406d84bd011620bc43d456d82e217742e7816d09f6036c0b9899b163620f42b68842907b05c42b6889b004a06522b6c1dd03c62d4c2f88b76897b05cc0b788d7109e01244db4071827e173c0b6816f0bae01c42b690e70ad501c600888c3107a178425e83950706005410d8b690bc2275446e8b3500e217944f5483d802220f42ea8531176520f6461853105862d9442c883d163521660b9816f206e019209fc8590fa604fa40ec5650ad2207242cc859027f14c409f8c3f035f05bc0b881af016121661c58383063204fc29888cb165a21641618c3d165a20f461d4859827e2ee42ee817302de17842b18c4b060e0b0c61d83d50792216447180490b49232e161813f187620ae41589d09083088c3d9c8c313a914ce1c583830ac600643e98318827f1ecc09f816d02de05c4420828d0a661412460c8c300c9210646580dc8f6709442e1c38b070600644698318858705bc0b884c9016104fe09f825105850ece25c81fa85870e441c58505104217dc145413f84a217742e7816d02e20b0c09f85cf02da05bc2f0839507060054008810d021e1ecc37e85690436179c23685e10be617b41d988db0b851ece128881c827f17cc09f4715879a2dca09fc2510bba173c0b68171027e0b0e16184fa827f179c00a801104a204fc2e785e10bae0e541c185f50bda42dc3d989e3043610e41fb851908e1170e38a8c5718c2305c2e18c5a85870e441c18015058520ee298810e904317742eb82da903b276409fc5cf027d1d7e20483ec80e305cc0b6807101161d7a038c17302da2084420881d009e209c038883a903b05cc0b6816f103a01c440c484182da05bc026806b009622ea410c82100962302410c17302de2104027882091bf15ac08748dd98de17742e785e1079a11b41ed86a291b70f241e68c5691b305b40b7810c91ab0e2c1c1884a91a705b40b7810e918305b40b788d500d22302467c5cf0716175c1c188ce91a30bc43c047b38b9e0e2c2eb83830f651f4e0b6816f07160e0c19887d2919f0c7c2b880189187230c1c583950be207e42fb89bc9187230c1ca838b13a207ca465c4a50161230e1d78395071607d40f9842b17e2001c46148c587160e5489581f491870ebc1c5839503ea07cc2158a5d189d1ece18c87b2917b06c40d68be68d4705cc0b686a290971fb418c482b87fa05bc0b88bbb01611c5641583c9072a178485b839d0bba0f5445e884b0e2a115c5b9484b8bc20e742ee83d5078e198c38a8a190c8e2aea415c5e10b9e11c41ce85dd07aa05cc0b68b7b07921a8e48e86a3109601c441546a382e605b435148bd8bc2173c238839d0bba0f545bb8c9b0792115c38a48b9879243c2459c0e7099e02c2268c4cd09a20e6a458c365063d09d613a8260915f174c1ed48538a4a2baa3b7c36310a5081615c820503791c8639087270a9a1644255419d833a0632372c6e50ede22ae29284a8914f115c32748a58a42149c25448a38d8a2174164c51f0591228618383031ce11c8e1a28722913f148427e423f847e197244ac35f058d16662cc872691270914124818c911f096c25580ad022511e60d690a085bb0b7423c488b89c60a745ac901491130abc13b8260901700bc40583aa910f00143ee4593815e02cc2c98130910b001c17d41b9842206e40d0487f90fe221429f85411f5522167db85431f3d21fe7548ea10a7a3a7a43ec87d1d0639dc29e8e7490fb42642a185411de51b5636a8f5d1d16150c7a546d58daa150429e8e888dab1b5474a4845872e211243cc27d012521be13a8867855e0982431c2bb0d95218636c84f90576024c05580dc90bb0ae4365485b84ca286c1314857821a214e1b4826490a33d243858f409093017c246807d0d71211e3c8906705c617a437348458a36145a41fc5870a3616ac1cd483d806e101c1f6483386360d8c08748318fa21fa2414c0830229) (q (ReplayFast.packedGroup 6 0x1a2437b46a3816a02c400a82328cd706041d582671309190625f81ae8c5f078c52586ef03a5184610490188bc30a8c27580c48baf1be40ea81c18e520702286c50d034a06c479745d5879a23e22e7c3011d0515462a883f888b711d41f0845a8b87077468545339ef6101c7c445178ace43b444786d28217218427c8049021612b2282c10f067a0c6a27dc043006a3412276c5b10b6e12b2268c6630c9503c62f980f0897709c4781449595fa02c21d3c3c7074d10c601e83d58896220a1cdc489092a22a21ccc3770aa206ba00cc01909a10e5600c88448723006428b438d803220fa16ec01905b90cb600c832c829700640a5438b803212ea1c1c01913510c8e00c87ac8053006401442c3803219aa15fc0190c8107ce00c8398835f00641cd417380320c8a0b8c70b0d161ccc379416f80320fec4f784ad08c613b2025c00907fd012615d82648033012c2ea88d3003205bc0b98171044601220b8c7b30093012c01f804882db0e341e040f18bde1c9a05dc449008d012e001801902de05cc42080050096001c5934065879a0d3a025c5f7003100962578994803300640048019004a0ff40254049806a2c8a00cc0250bc2175c05d806500060124298801907160e0c0b68b310a0a03c20b6c0250846278c0b687ed187505b6024853100320e2c1c1825101e313ec18c4065807e01945de40bb8f6610c2032c5c30091013e1fd901b09590126012804916622754461842318b6075c0d78c5307fa05bc0b880b1099631944e38c6b0a661fb44f14049809206bc62985d70bc200940228431009b158c42684d713560fea024c5d70bc200940228431035e314c16183d50c5e03c2012c04d0d5202ec027875100920e2c1ca8383008a00942988019109607ca012c04d00ca30ec02680250176013c3a88bbd060203c2032c04d004a2d9405d804f0ea22ef401c86a2804b013402780bb00ca0092024c04d0176013c3a88bbd004a012409a8b6500cb26643f0875908762514629404f809e01340b9816f118601945988505189e05b41aa8bbc809301340b9816f00ca0124598416d8176013c0b6816f21cd013e461804d07222cc461d8c4f02e605b40b7838b0706013c2e78bbd06320c043b482be8b9f013462783911662013c01b861118ca173c001461181761a04410856715ba0062027c04d03c6316c2f6804f0fa62082027c03718760e2c1c18bbd06320c0400c853107da013c080404d801201321c8c17302de2302026c0bb009a1d44012839107160e541c1861107f21d6429888ad1795184630887148f33404410482f120511c5605d804d13a21d444f88b22809b05cc0b788c300ca2734001404b82de05c44c983ac8093012c0b9816d02de013445f8049105901360b9816d02de013c02688188dc714f41f6413f8a86233205dc13f01761aa64e88b30817704fc05d80350d47141400142cf8a7a0b3a025c17302da05bc48a88bb0096209a282c00b0a0918be01a817302da004c60b81d503fe0824043846718c104fe328813e8adb00d40ea413f827e02ec0b6816f0ada1f744158b1b0c5e1a8c0ea85d5007e043c59146a382e605b40ff808708ce004c5a08209165518be0b9816d119e2cd44e688d30a6207540ff901f010d17760ff90188adb05cc0b7800f00be15b22e1c16d02de20ea2b6c7ed164d14163f68bf0827f02ec178816d02de04344e887ed027e0f5400785050c922c8a282c3070d262d221eacbbd060e31aa09fcc0d060e2ec205dc38b07060c6c0b6816f021a0e2c1c1831b0b860f541c580bb07060c6c00c85310ada31945de8c6b027e263462d85050be22fc22b6c38b07060c6c2b643d587160e0c18d80190baa30ec02d83d481770e2c1c1831b02da05bc08680ba8b9f003400585f517e102ee1c58383063602ec2e1c17302de15b402f8b308adb00642ea8b0a87ab30ec4158b2c81770e2c1c1831b0032175405d805b187502ee09f80bb177a00642ea903907aa17b45e840bb827e01141c583950bda17d40fc80bb07aa3004282c1dd08790f5620581e3138502ee012816d02e2316c0f18259122202ec44c413f86020c0c5f04025804a0f5458f802502e605bc41589d5027e2e6a25ec00b03ba060a1eac02507aa009425e8b870a0a099c3f687ff172912f6012850511b20bc425e8607172912f601288d30baa1fb425e8b8c89f705b40b7881d021d0f565c6800b0a0a099c1ea8182897b05b40b7810d05e2036a018c00b00610f5601281dd17190b0e2b288d2827f088c46140f1804a2ef45b288cd1735023e01b879880e310ec0474069834e05f2012c01500e201a4461802500320bc44ea8b2b20a2004458d4071802201a402289cd00e2009400c82f101e2036c5a940f180e200540348045139a009400c82f101b641445f340db83ba074a038c02502da05bc087802511aa0062034c0710fda17742f08011004a0e0c0b6816f021e0fe44f283db072200541ca81c3043604fc4f988db00d2036c45e8c2880d305b40b7890d1192262403480f1169901a60b9816d12de24340348836827f178401283f90bae23144ea8439076a1f3206dc1a5035a2ff2038c5c3004b0044038813f07160e0c01285650ac60c7c13283d501b60b0a1eac3d5004a005403885630aca0e0c1c5831f072a086c5ad8bb718720c1c510817302da282c49a806910bd) (ReplayFast.packedGroup 6 0x3c42f281cb04de085a3b5c0f10bca072c2f885ed0d7633ec1e380cb119e33ca352c4a90b2b135c58a40f181e2001c1b843499a8617a469340f1869203c452e8d3486930d2481d837086931a1407f8d4a81e30bc4180830319ce353c3a8856913de1c1408983490b2a03c421c43718dc20dc435d43cf81fe352c3528d3b09720f3a352c3cf095e2f8c25443cf86e207ec370437181fe352c00488cf0d490cfe103879c81ff1a040e485ed067e179c2fa80ff079e18cc0d8800f073a0f5c893876b1a6a10cc1b889808ed718cc34081c9079e003c413433f8bda0cfc00a8cd8867f1a040e4833f0e4312bc054433f8d02072458a823909ae1c82171c4ab0bda179c131833f05c51a163428d4b0bde34aa390c4a90ed50d16390834515f5255e33e8547061a1c8245bd05113ee266a454c4e3116d223e13d8a128ec7099444782628ddb15d416c41cb83921b8413782571a8617bc692800f12d6072c00146eb801e000c375896a8dcb15a408a4671802a335a2a2c0ef0e7622a427785450ce20b0a370c6e11a8617c467a46e18bd6179467b46bf9a72179469d46a587fe34ea2c2cd1b0bca34620e4c6e10b0a003c35286ed09b606940c981c900051a9635280130ec5029e053913903291a9637087310b090b8e25482610d4a0b8c35f86e492ab024c15d893e920710941db45218a42240a4a9c49312050b96173802885bf0b7c172826092a300e43fd494f884626624a6c0090fb9251e17082e704c1250e10590188e5b021c008872d020a017a4a0c5f30bd209042ec88468d671b3c359493f8e76419c48f86c4927b11940d746b78d0e1ada028c40900a124ee0d690ba927310744cc493788c606ba49ac209216110a621483b68b4f169c250459986921662499ceeb0be23f0a31ec32d0c791a7e34f85f50be23f1247ac1e311e924c617885310cf91fb649887ed1b3524c6103820b1e851ffe3ff80b4925b152c0d7492b88160ea2494c26f124103861e681ad01c124962c484770ae1248e66181dd1b15083e1e3820f074d24860d880070301247e34c82c886d70e041b548a38572228a050c04101410e662ae839890af0c4442b48ed91da007a38ac56520b108b601d822c8df7162438a433f867e1bea00fc589003d123e291848e823f162c08f438d91c20e323d1c7a30781247636586c5068623842db851f035d031601080c4923700dc371405780ae10e248cc301202d23e647c81dd03be331248bc5b30b6a197a289c5131be5245618081d49227122c32f49118e76231a3f6c2091b8d125e28e8497035d167628d87ec88b7167422d490f88ce16f2486c1a52175225e0ef8cf28f8320dc839411b8696046a22dc45b0aea1f0241cc00f0fd1009e4c18839004e225a482c3610051240e2c485ab035d096e12d833920ed01460f180509203156c0d748ff8576012427c806d0d9523f639d88b091f716ac28185d10ae10496092830b02191ffe3ff84a891f332e40f18d8e91eb102486648f38076082c1d848f18cc61892477c3c70a2a43d2474c3c90fe11bc62e588e88cd7048c02e44e180761382017c009005e037c335464f8de2193a029c053075a045c4ee48ed8b92174488b474f8b461d3a475c2150cbd1d3e3a790d291d3118c4b148e79dce06b475f48e58e9e3cca471cebf078e3b1237dc6fb12f123862e585d909f9237601b83ec9157104c0d740ef8f2217b40779066902f155c02740ef8bca03bc455881691b71b2436283650e95236613d8afa911b1c2c44648d7857243b246ac37f070e09dc18d4643801a190a384c7090e76151c380853105e2299425048d3837a0ae412f826500da228a467c3c710762c62466c45f07ed232e25784a68eb316dc3ac448d872212b203fc48d00fd23261408092918b0a0413048c38502230613182f120a122fe3a382bd118d22f614081bc91771edc0d0489d82ce0a2a3dfc1350f7d226e180901891330a7c2fc445181e611423d2c27d0f49223609a893c8aff1cec2bf906690f70c0c4c64815a16606821b4c35f06d204321b5c6ef06d604323d2c27520ea09841af819d870606723c9c1b505620682192c19f20d109d61558274861317643c9411b864a094c08d87a506110b762f390b680470ce416e401f8b5a121c0d7401b803e006c01188148faf14943eb487589ca031210dc37d0712086a434c40b03c618aa432c3f707f641942c4865701da1d1437e856e90bf12ac254854b09de06ba42cc4e5116d21562dd89c080ff01fc27f484fa1fa108c3f0484b841243ea422c2b1057a0e0a421c73b1152258c33b90649083106c4cc4149829202ca41fc10f0eb2044a41ec1230ffe1fba41dc4d7213e0eaa41bc389071e0a2a41ac40521e920be20290ea905b102c878482b834e029a413c3bf0b9a0ea2411c43b0b7919d62b487510e7619d21cac565072a12b2410c09b00bd207626490c29033132c8614811a1b202c23ffc23301610e562b2839509551fb629080b086bb06c41ae47e1824621223e9c41d07f1143e2d6850f076e122423687cd8952152c0f947c38ba615aa0b7c3f90e3605ba0acc10b02b221823d9c409138d1eb612582df02e51da603081308a5b0044177436d86da1d2211fc24d047d0bbe177852d20d91d661b181608e67032407a448f8b1e123c0d74715890e2502377c33906c205ca354c2570942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26d62d786c29363132482c84a909ae13d41e08571078a1c6c1db49a9879a1fc24d3c20913431124748499f91b609924cec29b14bd046e26586d880d3069c0ef8193032a0804034811b03a5265e00381df00861e9a4c9c2670125218e366868a85ef024c15d82f710c51eee3dd84ac90c313e443049899cde261653582169307139488d4981879a421247dc4c920b212a447d84f109ee15c42e9871b205d25f647d84aa92f306940038a5f227206024bbc00b006e000a4bac7951d4925c6271911a8c9f1124104804303aa193c1f748a1914207521adc00f008642ba10bc9710bee3a7c10b835b12ee3ac40a3897492ef179c756821706b608e44ba497186b6085c4b88ead002a019470349718bd23a7c73a821700261cc46ba432f85e2012210bc9710bee39d47448007065e381c4bb8ead0fd23a640d28195051a085a4bbc5e912e10cbe73a89771d3225c40038e89034a17cc1978eb092ef39d44bc809304ce25da4bcc97d12f125fe2718b1492fb17dc4b849799cea3a240d28eb312f2429474c49799cea3a240d290251cea44dc4bbc00705f63a224b8ce9f12e23ac4025835a92e317d41ad8e9f1cea25c41d98eb092e339d474489711d3e25e44bb8eac92f306944bc819492f70e1c83949798db60a345f186c892e33a7c1ad8eb311ff138c56747218e4212a21adc8ff0bee0d6a47fce9f0792002447f896d895e0eaa47fceab12e212a2434c4ad0952099436585af00da1cec86a4861895a12a447f82bb10c2419c434435b9cea3aac4b884a912da001c7558971095212bc1ad497192e21654756497786ba17b47574975802a381a4b8cbe30bd23a7a4b7c28d118925b62648e9e92cb2c542728e01079a0efc225896492d3138c4eb49418bde2502386c3cd22a217061e685c08d7b1af400489691cea1a04477870c92d317b473d86810e1a38e435e44c18982217a4b2c0111ad9258e21d85c092c3081c1c9495f8e761e4429286c28f0f0fe44f78786810b021422b844b1fc5247e2d786ca8a0b141408a484b87020e2418d475386720c6a1a4c3491e7510360ee884a84d71d4c137826b08191e2e180878a8c1b183448f495d83ba281a347c4b90d1d21a627690d48e5f27847ba46c38d861cbc36545ff8bfe21a242fc85f0aae12aa4adc3f3126f117449b4959860a095a49ecc49099207cc1db42e3876e1224171445f88be24f2496c54b173d24761fb83f908ba1ab2473cf8f0e163e22320c58f0c811dbe04380110ede057227fc49309fd234e25f86ac9157229440844a78992129a44bc8971a760774781489783c6225a435c343083a27fc1fc81f3071a0eda1cbc1af072e217a434cfe91fc21c2c7f2402b835e00ac214c4c508511ff60ef8a068833106445547cd883e0fda2a6c54d173d1dde0d782c309ee12b23b5c457077d03d607a891c8e97077c3d3463391ce18cc0d88f3e8e9338940d68e4685ff0bfc0c946438972190a37fc26506720982370c00f0eed1ad62d786f08b831e7435a85c08d7f078c21e46bb8e1621a2356c5571259107e20f8415035d1a1634289628b07160c18383031d2d1a161b687490cb60e048324671892210e2330c005000e33ba322c03b007e35ca0ccc03b033118f601d803f1ad918ce0d288e68c3f36b41038f2a8c13078c0ef8cee8b0b43040fc82470cb506ce0d981b502e511ae2ec85cb0c7905ee0bd825686e339d477987fd1c250d267a4853d1e790b8e435846b05c61f3425542e3872e148c0d740ff89960b8a078c5431319029e07880a706e103c607880a70d7617c40e48cf3097203fa17bc2c90d890bb600881588393072405386e105da1aea0e4c4af01ff029c35d80a90dc103c605386331a9617c467d40a785ee029c35f81c900960d242f285ef1a49029e053864501e2187c3b582b91a9a17bc69640f185ee029c07f85850c8a0bdc05380f10c12345c6a082b9042d18261e385fb09720d3c00a86088c8b198432286848cc30bdc05380ff0c8a161669f80150472336a17bc6610b0a19c46a685e505ee351a338c6ad0bca198405386ff05ee19c237fc6a30cc11ab633080a7002a3364351c4eb159d19862c286850cc2349c6a685e90c8a350a330c5e50bde349469686458d9e06c48434585814e161430f81bd04ce191469385e91242350a322c2670bca17bc4908d248c3f03c468d85ef1a2518261158cd68b0b07ec053801501e212bc25585851a360ae410282650ffe04244fe4585895212ac07f80a70bca18242c282b9037a081413288a306ca1d2c47e81090d45161625484d701e21612304c4a909ae12ac07f80f111a6161658c8584814f029c3228608814f182405390408c13029c52f861e879f0d1437f40a78c12187c0538d430bd20f3c69340a781e2161433085e50bde3494146826505e21ab4672803f03aa064405346ad851a09941788395014e34cc0c890188cc317942f78d2503920ecc35f46098c12191668585ed0bde34346818b190456135c25784b912b10bde17b822a8c13256c14681a7032607fc1e38b19077e182c30484d708761b3435686610c8a1b2432d8d5292b70a343b5c0f10ed617bc10b8d1a8ed703c4689821784c2072e133892081e303c400480f1000e1aea078c0f1042e1a12078c21701e217b42f281cb0ed60f1c0018827077e44041f18d3692b312a468342178ed6) (ReplayFast.packedGroup 6 0xc40968ed506b220a473b4031825a00c424c8069043a15a43a88011083a16f419183fd13ce2674722421d80d215a42de8751064600c421d890f025a136c206821d13e613cc69e8d39126a34ea279c12d00d215a42de875106461034018890f09b608744f98897006a002c2de87510ad20ff40418bc3021d08767d8821d1f59103626d80690ad216f43a883230062243c09685e91a4610347d844db93fa01a224cc031025a01a42de87510ad2243c41483231f2a08244fe8f77083a44bc68b4069809a00c4491812d0a2a3a840348ce3127217a475c893b1d6901a65e28bc90dd200d42068eb908ce17a43b28eb500d23ada018c04d0062248c09684991aee1d441fe841d13ce370224cc12d1246204c3988ea10bde1ff475b4031825a12642de87510ad20c8c26d812d09e612642b485bd0ea20c8c10380311a46106c2708d3a902716f42b4843b0076204a279c9fd0933248c096804d1aee2574671412d93da04b43a883fd083a282424c890f105200444f38ed11dd60ee47084499941227b40968751082e108420e85bd0ad21d6c06a8a1d1b0e3b44103849921c63bbc708879d1dce13cc2f385b988e216e46134a1d825a27f61d7875088fb43c487f83c5095e14ba096c9ed025a11f44fe8a1d1ce627fc21d8011128a380250ec12d08fa012c35ec6bd1cfd27f623e812d1ada27f42f4833f1cf1284e73f896f032d27f623e812d0a2a39ca4bac28d072111f64f68975083a27fc21d89fd08fa11924fec9750bd204b42f781a520aa35ec5528d7892eb04b44f689fd0a2a069485d8ea7129e25d24fec00713fa191400149fd825a1f7481f882693db28244fe8a130b7a1d4448788291446106c00889ed143a00145124a1d99da3b6c1048a1c93db10ec4f68649144b33e41dc8cce9447288c330c0090cc1288e50489fd14261d444148a230c9233bc4188011199d288e1fe8ced1da2003487a8ed70bce442c76e4a13825a282466e8005141204b43248cdc93fb28240968a13144232e466e82070b7a1d4406a843b083633b467b849919fa17a467a90b113fa33e2510c035220528761c98ed8942728245098cb9129a33ba509c035000600343304813840e075440987e6905315a42de8317105128263fd8001034a0bfa4fec5f30ce903562b485bd01aa0c5c4fe85b90e0d27f68768317157e04523f3c03b040e01da06ac56921da0c5c06a81148ed300d465b412d8fce126c2a88a0908ca17242ec85d106b20944075841d13fe17cc2f78019109201f41db812d13fa1da23f3c49b06b2248c50987e70a2a3842509c49b00221542504c49b06b2154449189f10602004400287eb199d15461ac89231426154450e85e913fe10ec5048a1a943b15444918a1d143f001465c4a1d86b21f142a889231416284c2f48551124617bc0028cf519ee06b43a689bb19f1154650989230aa217a44ff843b2242286e8a28d8c8aa3248c2a8800294270d6449189f10f3228261808a088723419c22c851f07320fe421083909413000481847998012361a279c5e709e51546019803919710d6649183590aa23b543cc85151da227fc21d801113db25147074799924615445048cec8aa3248c2a883590a2a3b943cc8f05133217a420d8f0113da06b478490a10dc115461ac8515142611942a88a1a88fb133423e4a1b9246286600883731c21285e0b58a158a6222b21b9c4e506e5284e28a835913e2004450989230cc21e640028cf519f2333c4cc8479083627b467e437589c60dd2509c9f10bd21982505c00519f91b860088e1486b3248c1ac8a0b0dc236146c585151b0e27fc21d8973007e27dc4a28d951b2225546ab46e194160d6449186e11daa3b5c28a8ed1083a27fc2f783f9087617cc76c89730e9a0f0c76f8edb09ae257c1cc87910a520eda505c9230bd2282c0a68d86941717a44918a0b141f22dc7684a0b80722c2a1acc3591246282c6c28ced1da22584506c5ef1db1282e49186e11972282600289f093ef082450446e1807e081c4fb899a86b328341ac86e1124623bc7804359941a248c507892314161e3c67a89b319f20d6411c8cfd12aa333a508c08b00e928365068923142217a46c34a11924617ec2f484350c12281a00ec01d00e928364918a0d141f1e3c6764a0d916e282e3c78cb8941323dc4fbc9f703a9154620e89ff099a10ec23e4515879214544f3446588ca0fdc1fd855d02951196232845f02961542500c5e71ad127f629581f5071e05220bdc03f02f500be0d283c9005d27e61bb90fd048113ce0b184f3073127b64cc8467108527ae1e4882693cb158c82c417b860205ea3a6c4570e99278e00589f0924700fc3fd44db9246136a262c3b5098a256a04bc00703620f34552802d0fe2080c8a9809693bf12bc35247e588921f943f849dd8b2a12b24edc407041d27665d689fa93ab07743d347bb8892404c26b87ba93a313ac4eb49cf860605ea4e6c1a3030d259610b8a6b12c927262648bad0951261637e905892cb085c4c289c91cee17a44b249c98bd226e473c49c583be001c3d34985938a2614739417b800605ec0e949c587ba085a4e1c31f06fe0e041b081c5030d03fe14080fe8f2f010c0ee81d30f2e25aa4dfc449110526f613787d493771cec0ca8193051a07fc833901b0cbd18b631683b692cb259473c49b989921a924dbc2f10909)) (q (ReplayFast.packedGroup 6 0x99c14086cd0d1e3b2a0e0c39303823b321c9c5f30bde3b1c1c983731c190e4e3cf8eca83833b142718973087627fc3b285f319d63b1c7658393038244b23cfc9551d9e1c2c17b45c18b9a1e7c45b85c10a2a3b9a2e0c9630b82361a3cfc8b700621e7c27183c3087617cc2f789ff104e2664008837307fa22ac54e482781c236323cfc39d00621e7c2f985ef104e266449c801106e60ff433d88ab9c4238745478e18904f17bc2f980311b2e29346c7870b05ee0dcc6ab479f9b2a00441b98e1e8c833ca41838e8085ef01244db82f68b9b173475e8ed50c823b5c76883c7149e209a320c79f1b0a05ac4cc89390aca152c2ab841308321904455479f80623b8438a879f1ce113061bb804f09821ab22e6c5cd1e023b140188f15116e36340b5853108ce0e5473c83070f5e070437c45cd8e1a3b0c4dc88e31d7e17341df4acd8d5a2afe261885e8b9b17341074963879a258c89345c188ce170255cc799000529362f98d928f9b2ae43e68abe92df004470947cd957200c44b78acd15721f34526893b15712b2e1068d8e92df2ae43e68acf15963c3c1048ad11dce00241e483ab0972065c4b78f1095ab0ff44e34ad39b1a15dc70b4ad19e1e08240cb828d04ca0824178900f039e00d40eb8cf5083a1f4c0848062959724ec526c3cd0f3a081c6c8834f14992a8e0088e108f9b2ae455f87cd15722a8c5654acf9dae24ec76d4aa38aca12ac257871515460f4c7734aa38e2a159425684d716322a8a565cf0512763c023e6cab90f9a2afe77c893b1de90b8e20e84c905c627fa3e6cab90f9a2afc772814d1ced2afe7828f01079a06b42f783bd1e051f3655f8ab888bf117c3e64abf957e2b2c4dc8f0e959700c449d8acb1cf10836106879c957f00c455f8acd9cf23c3c565c3e51e292afe49d8eeb14b6233a55ecec31d8a00440328e0c95733b1455c80111c1a0f3455e834f1d852af676289b91d8a0f3475f89d7107720ec1e04ab995723b2255dc3cd0ed52ae66c184571d8a2aec2f78ab89577115c76291271d7d2ae610590b11d8d06fe0eb81be956f081c1d84ab1801a2972556c25b14123c02555c7eb1c892aa6007800d19d52a9e4398fbe954718cc85d8eea953b335c6678aa519b12a6e0d68cf49533078c3d94a97860e27a254ac2711d8d2a4e0ef85a495233bac2398e10951f078c4e34a8d880e00341d690ad11b92a2e0b48ed895130c0c1808e0a950f0c0410b4a859cd239844948e1a9503010c01f821694ff29fc3ef8fbf21623f1a53fcfc121623f2253ec28302e529ee00487e894ef0bc483a4a759de2003467f4a7380761d2a538c8b71d8129a62b280e894cf36745048d8894cb384c5048e2694c33bf43e28ec094bf150c0904a35801228d252dc0091dd5296675f800b1a05295e0038ac094ab001c7784a53800a3382528c009000a340a527c009000e3b424ebc00713ad29260048dac948f00240028cbe948b360c0078d9a8f33001c3cc4a1f800e287a520c0091c4928fe004800519a528ee0048f80947300247954a35800a344a518c005001234ba516c005001234b2515c0091ddd275e0048ebe92bf001467f48e58c02189245fc10920e50b1e13e907504c20d7c1638387128e0c7c4078118913f101405048619c2e0ee478748299b2a05a46c7480b8876175a376c95f0951011e21d804685f30be416c807688b711d422d41278ba2049a262c4bf09890dae1bf836a85ff000417f40578b2e015a085c10b10c1072630d81c8871b12941c646e18a56298206ac82901a9014e00680528d67002440546ab86fe22fa093c1270d550db632d836d0cad04fe183813e8907172c241412b8b8e04ac2a7883e8b47405470f4351800a33ca0d5c29d04aa09644eb86b3032a09b413483510b4606ac472425b9412096c1ee8ee4861b05cc10986730a31096e504825b1daa0c3478282090086112450486e90772245470a80110dda362a186ca0904b63b543708f0914120c343e28d8a8dc306b44dd45018e4a136a186ca0908f21b8212dca0904b624ec782425b873a282412d8f0902d2140212dca090bf617cc39d89550bde04b4178831706260c348288d8b111205cc463821304b6197c2348461003202cc079889f0f2128a68588e1885ff069c17f4a25802238d2511c0111c6d287629f896493db00040c14179853605e24cec98b12cf01e4335495d89ca1e8a4a0c821035d24d625781fa9227215c487c38b080205ca44dc56102ae043a3b9c4af0ee51dde0088e528a9b15343bb47e78022399a3acc4e309ca393a376c99b052e22043f386ed0efd035e091856721260cc41bc80d70eb1225e42b82c690c7158455f48478e76259c33e48438fde203c21589f48b4f12e42d343478e760d1c20648139be605a46fd47fd9686374a39bcbe313f51c064ec8dc68b17210c1db45518e76244c28c44f3889208a226dc5f3108e0c244a04499840e226a206c73b0cfa0d66380858b0e4d0c8e68a8d3701b2335210ec8630f2104b659c826280d3099c0c04031809a00c4096821d06460d6478080691cee16f4487875b08763c1449a8f0280d308741918069006204b428a8ee512721cdc7824359806204b42f485151dc90c8e10e8031025a0c8c78085511cee16f43a8843b083a449c7724323806204b42f48ee50aa227f473b421d825a00c45108cf280d3) (q (ReplayFast.packedGroup 6 0x15dc708407580ea06a477280091c2a0f240098ec308e63c245108cf30246223c44483a910ae05cc1fe809900bd06a603a81a90fee2b041e48a21199e048c2d1888920e60a040658e1c835301d406a825100263afc0e08a910bf63bbc5108cef086a3bc4444888f024641cc42b828102e63bb404c84011092017a03ac075002606a476a84891d8506a64fe8495024606a47078ebd0382012c4ca847304123b7425781971dbe02c43f7828d0db608cc36441a987920d3c7068e2104120c0c0cb828f052e0eec1048b8f17160f24004843b08a6110c87e8e1921760eac0d481cf03c21e3224ac3c9092a0d3c7074495869e383466784951c4101d67088ed10772004c75f40499de2361c22b820b00ea184402444998932007400885950776115c6c58799079240541d58d950972024c1408d928b2b361c00a88b71d7d126600e8011002a165424c80311d7e360c2dbc3c90ed5126624c843b0775165600e85bd09320eec22b856d8f3227aa24cc01d089d125610483030ad9113e7688ef111e6361a03ac7df1ddd007603a801d099217a425485951e1d1136264883d189102fe52e8ef880eb0074782844f003a02fc77c80751cfa14fc24c853f0022289c6c84075803a02fc77c80751c3613942268ec913063c8c876828d0f4511360218a5d000a33e409180131b22112c4418f2321da113443190e680eb007405f8ef900860054764849500223644225820700ea01dc04481330cd638a44c54495803a02fc77c80151d92010c67c80111b22112c1038a10889f007476d801d1e0a02fc77c844f1cfa14fc24a8499915a386a24ac0111b22126400a8ec8889f007478280bf1df2113c70d84e5092a3b2414d87a2892b3c1470d84e5008616dc1f785310026242c79085ef1e2e023c67c8123107e043c2e480f5056241b424a45b78896004c6c8444f803a005476480111b22081c3ce8be8841b13e4256401d841a007405f89c90b9a132425484d70b52200a1e5c38d0a0616dc087420d841a00741e58ed5089e1c82424c1d715a9113e00a80430026362c22782b904ca184617887a0889f38546268f088797083400e83cb089e184449d87cf0bd2385a308c7cf1c19113e4248011089e218402482f10c22250c6c148619d9a08244d085ef1e35212675e8209134228321e5c20d003a0f2c00a8013089e212415c826505e21f3c4a18d5690931124333c9451c3d0f2e00a87cf1c1d083605f8ef3017e007410683cb0076362400985cc8797384c76983cb13ee3b021e5c5771005083600a801d0b9904760208964803b00744e4801d017e04747608667017e007408e8ec10022362410683ca904f04f477f411d823a09440098d890076082c3b88a1112ca33c43cfc5f309921fbc19582e7113912261dc8e14803b122400e87219d8624ec5ed468f806e440a244c01d09121f3c34787211c1a24ec2f28e168d1f007424485ef0d1d1c8670689a71c311a3e1ce80110d1e431c7638acb08691a3e6c189a71b1d122605f84891d81199e1dc8e12891302fc1ce867f0912384c2e0c29b12b912260088d890e9a0f2e2f48ef4803b17bc00e411d88ae200a00ec0bf023a02fc00e80bf1dee00543e78e18803b0074863801500261f3c6ab401d8026362422b803b0416000c00e876a823b3bcc78190c70026362a08bc0111b1102fe05f811d07963b6c2e081170912279479144898606045c2f988a91e3d045e2f98f05144233e44ff843b0bd200544a28a84817f17bc2f9879f023a02fc5108cf7083a122478e875113fe0fe473d8531007e0c0408081171091122647980131b1d02fe2f488ab0f3e047405f8827083a27fc1fc85310aba0054009872108e21a3c24486670941209e05f8013104e363467a81e30459209e331868311f2433421e83fd0ea235b205fc0bf104e004c4308303131a1f4e29887d2817f004c430830311e632e447c80be904f004c41348ab8f3e04744f280130bd222ac78e88f31b1d22ae4f2882710c20c0c454cb911319218678a85811b2d209e79388f31b251f3601a81e322111e7e08e83cb1db217a476b86630d06004c6c246278e16189a08ec5f30bd20f7c0e0811d1d9200c479183030fd6414470d87658022364208ec7651d9604742f78ec6823b0f7c0e08ec50cc61a0c6c1811d1d9e279455e411d860626343858531023a23c23b2c0310eca24ec78a476587be070449d8861002223cc6c641218a820482366c3e51e151a861ef85cd8bd207021e5c5e9079517062f78f16879709441ef81c10b82004c36685cd07963c047878d8d0f3e3c4a1e5c6cd0be6004c2f786a10eca301473e8f1f1e421b3c27188a92292405425184b709660f2c29c8b168ecb1a844bf87648f3f115c4b947659b2a160478d46a19e0a39dc6c5845704161a8400a8e148d9b004c2f780150dfa1b34390cf0115a63c3a366c68f0d9a36444438cf88dfb10743f089fe8d9b1b3422b820b128a28a2366ca2119711a0e22b86828d1f3c1455d8d8a8b9b0ae42e6826104ca004c2f988a30dfa1cf41fd89ef08e1173615c86ff138609922e0c2e30e2a132400a892d102222944a3906c883f2294261827701650aee20f891c83831f340e082ba87272c6426b872085773b043868ef48383070476b870d1d7907062e08ec50b9a07044718ebf0472383480a83c11d9a135c04982bb0d92) (ReplayFast.packedGroup 6 0x16f421d81630b1b25cc77741638ad2058c2a385e50f0d14a68908301003a19841ba8a2b116a0e420a0c14101c600e43ee80091dce3b8c1e6915284530c0408087f304ad050601c80e30076000c0048ee506e600545604039802a14a40a0879f01c600e4114814112ca2c344d888488a5317bc0a082290072038c586850f9dfe33c43e68ef6873333fc77f80511e3908a60a080e3003a08a412dc41d06ee27fc1fc88d30a1d08a60a08715028204ae264892d1022132482c850f114a155c2ca4039802a038c0a0801d098a17cc2f48229025625945868039003a3bd418091451092075421d86d68453038c00e84c5161a221c678414181c6096c3ee822907323c2c3b48303002a038c70a814101c6259443e87888733005407182290732096c3ee80010a52112c40488831c4115de29e88808a53038c77f8e1310b225940a0c1230bde05021ccc22904b6038c00e841d06ee27fc1fc86b908c6163437e856e8453096c11483990bde038c779801d1e061d042bb439981c6007420e83990bd2133478083b7002a0f3428e85291c2a02943c88f08845300542f780e3003a17cc12d87dd06a21d04435844b000208a41f789650a62048c1bc87c1061e2182435cefb1dfa384c390c29f0e41212677e88991c251da607189ff0bd210ec8a28f0086a3038c00e841d06ee0e644ff85c90876006400a8973076e21ac29487910ccd096e07187dd06a221243b4825b000a10c467f48498fba1da42f780e304b600743a08a4314151da60718005002a0dcc667439987320fe41fd84630295108601f876881c7001c07141418be62122071ca5d01c61f746d7814101c61f744708715084236b2470c0e30fba36c4493902711c1249e07187dd1b6223841e685e91b6523861a780151ab51e8604b8f788ed70ff4385876a81c7297407187a102821f7453485f3051e36fa3d0c7dd02821e844708dbf0792249a4a1c0151abd249e00191330dd61dcc3d448e191c227ac6e048e186e627ac3fec0151ab91e862f980e28b73377c5528ddc88df0f347d042f98416112c01d83eb20561e842ba82f88337066c0fd40e38fba038c52e846e8b23151c2c88c2688df375c13789211ba217943fe40e3828211bc071804d0fba238421085b891c33724210c3c921e20ff449343b3824620fa071c46f02821f7421080e30b720ecc1398de68b7309cc6e640e39bc637fc31e8cc911c2099c3f784af01c510864a1826f0dd615a44f787510b7a37043498cbf0eb610842dc83751b95250e3a883fd13ce37222dcc1630b7123864f08dfe88df1f740a0846f11c209bc34989e10dfa3332470cdff0c7a1bf4664446f8ad21d444f9841d11f211bc3248cc88283001c0a048ab89921c942544295959a013a0a0c14113e21f746b84141800e05020d8c50f07f105063ee89f1052a35fc2f38d79036205042f68d7a913b2a04001407f883a018403f89fe848317bc120481b8a6205ba1b1c3630c21201e195881b0fdd024640386f720c20242431c4cb0ffd21860fa881e90ab15941198123021e215441f48498f82207c412c1f5019a25ea3e0c38f0f8114ae29583da8f53010c3d447418be6090639d85e9002a136c1a188e1184e09041848a048257424c2b390c3025617bc28d8c270e821cec28144c58ac613141bd48038fde149c407441b88361d423efc5690ea22094089478d8ad216f408785bb107d011e0208543008d1dc654081d28ed7077c31547679ffa40042888fb48ecb3e9c7d089691f511d8e0ee8d428e43138c8a486b704a91b3618f85d7867a41ca023c0470bad18f618180da8c230c6c19c897a83fb0c1412c81fd0df1036e01a80da8b4700d44ea459588320fda2bbc1691e11126667881e31ded125614d8872891327a4763447395523afa229c0091de105c62988170889f07fc871425b800a33c20d4caad1de502fe7798f0104b63b0a024c5d10b9215aa00ec1a9003a01246c88a5b0fb9012600e81a914b6012405f8eeb08a6113c01f80351cfa33e42b283c9095a21c426b84ef02962dac1fa44539dd63c8400883c9014a386a227ca5b000506a60d487bb0091110e004828e835306a40048049051e06a21f2c565095612b428d85030b6627021dcc4ad09ae13dc278814b13560fd2147c3c9107508ce2b28123130e043c42a814b124d06a6024801d1dc606a47718e1104660a3c6c3804d00263bc475f83e5072a39ca147c4570ece39cc2b285bf05e21d8a119ced1009a0ee475f8013089d06a6024801d0352000402680111de22b2400a8d871d7e0ec450741a9803a000c01d80111b0d01d601d80351971012600e80491e0a01d477587f71c3501d6024801d14b6000c01d876480930074024807511d2112477289451c21045e5418e2906f101d602488e9003a012400a8ebf127608244d084348093007403a8049022e06a477987f71c2506a60d48e7707921dac6c580131d8600c436641a9846606a4009800913e239bc0258209142506a6009814d1c0239c44188e6e822f3b8c7398117051e3afa08bcee5002606a2024c075003a012477183c90ed6045a024c0110092002431e8002809318f46c38e730ee23b440248031002a3afa147c03107ca3bc203ac01d00ea3b8c77983c90ed63624008834f1c2501d600e849900ea0a3c77285b71b150a3e0d482338fee16dc6ab41a99b0e)))) (q (q (ReplayFast.packedGroup 6 0x1a40368f0900d203d207cc0691e1617cc78385ef1e0627a44c687d319e503d600a85e91c2a3c04078c4eb162902e622580150ccd01b60368069002a17a470f80651e2501b603483750bd2290c036407f802a290c709406da02a0f3477a4069807201fc05c81bd040a0ae4132806900da0c4407c80b900fe00e40de815900da13d415c80f504c901b61c28039017201a412f807f08c60ae413281bd04ce081436d831f0f3208540c381a3030101a601c807f01720ae4132815900da01a437e822080d300e403f80b900da0ae413281bd070a03c446d82c90f320ae41028265037a41ac0c381a300d103c601c807f017201b40268a81007202e415c826505e206f4133838504b61e64078425b807201fc05c82b904ca06f416489850d8902e601c807f070a02e412d8443072e36fc02189c51b8a179404b8dc287cb1eec6e34397802a0f9212dc38501721e6403f89f1088635ca05cc07f0bde02e41ca838504b6010c2f4839684b700e403f85b9002a0e1412d874b089a287a12dc44d198902e6398807f05de00e403f80b90bde0e1412d87208e6300e403f8517009a2a043fd40b980fe0e1405c8731128600540218c111acd02e62f783850e6202e401c807f0e8217a447d85f30b721da40218c11089a331a3b4cdd31baa376c6e88dd703be198c3134741807201fc1c287310a2e2a043a08c1110251d064e28dd28e630e1401c807f009a0b8c38a85ef0e4323e42dc8cb70b4a333207ac0f50dfb0e3408487fe8db7099447e886905921b121d9c4bf076a247207cc4a90d920ba41d980f881eb03d425546b5895203e4364460d895a245c49742c98be617a4164406d85720994256806d10b9011e18380468b73002c2d144638572099412f8205037a0e5418f88fd042a2174362860d030d0d762e5850286a3048c41e859d07950bbe2f488fa844312ac0de887101eb02b441f407f88c601fc07a8dcf0086088203fc07f001e2974231807f01ea00e41778dd9009622f46eb42ef91fe01fa07ac07f001e00e41ae80f508c60bbc6f282b904ca1bfc130826712421bf46ee8311037222240b942ef879202941a84221854a01fa07ac46306ba00e435a8de5002a0ae407a807f001e0e74130826707921bf446b899f05de08846ee85e50db6377c2dc882d19851bf615c826505e20984133819901e11ad61ae846306a21a8c03f435d80fe118c1b9835d0d0212e411580151ac6179405b8d65079220b465a435d802a35a450085ed1ac60d746b245b98656048c3eb810f0aa61352231c73100ff00e403f84630b7237047cf86b5057206f4132826705e2001c01e80f08d6b1b5c35a8fb48daf005472246b595663e7a2dcc46300fe0e146df8799002a0f9c6ae45778b523e92231c07f08c60e146e0446380fe0e141b987fc876706e40b94385800e1f720a0c3cd1a4901fe003807f02810d4600a8d60828317bc2f487dd0b7101fe1c2807f0bde17a43ee83b280ff00e41a882b904c2099c0a08183007217bc0eb88f900fe10741bb81870f9601820a0c03905720984133814104c910461fd83f70d6a104c3424385870a1f742f480150822357c6b389a91ac5104627282408767000c02183979ba22a946e943858fba17a42f7801506e6358c5528d6482830bc40a0435186a21f7400a8d6b128a1fec21d803513fe332a1a8c7dd0bd200541b9897f1ac509061e18b15010906c62d88160828300ec078c1d5030207fc4e640e3883a0ddc1fc81090d7100e601c800901e100e607180391b0a05040d88b0d1da506c607180391da205046c2803b000600142648ced13fe10740d841418072038c0a08ed1129a36120a0c0e30072361476a81411da6112c12085771dc1090607180391b0a05047698ed5003a17cc52182411dbd050601c80e31daa050477080f1002a383c0028ced0dfa2164738414181c600e476a80f106a2001467640f181c600e43ee8d84807303c4071803902821042078c0e3007205046c48d87070a0e5c1d98d97060617cc50f8d930f3e17bc6c780f112c90ece1cb8385000200e40718d870282362400e85f30bde363c0b48d9509b6164425284ef0a620b0c1f6839b177d0e5e01c80e3028236246c580151aae0e5c4c18d96872f00e407180151aae361c2f780e3007205046c5801d0be61d046c987211b290e1601c80e3028205be52e8d88828300e40b781410f3105be0718039002a355c0a08d8702de362c1ca89f11ad905be025823902c7364c2f38d8c8283038c01c801d0bde363c0a084c51b2e0c0c4f48cb913fe17a421d8a1a828300e407185ef1b1e00546ab8d8b0282365c18189e9070a32e20a0c0e31b16363c00e835119720dd44f488ad1262365201cc0e3007205040b1816f0fba000400a8ac1001229543308ee306061efc4b2812310c61f0481c80fa82df058c01c80e3003a05bc2b289c108c61f7400a83b30cc105be071801d02c600e43ee87690dae05bc330855706ee217c26183968ed3002473946d7802a2b0444c8a2a8a53449c7894163929a038c0a080391de23b940b184311dc5058e071803906e614a20a0c94d02c6038c0a080390b29164639d8591095516565868ee282c701340a0c0e300721654772800901c600e40a081630b2a29747794595929a038c01c814102c63b8c4048529802a38420b1c94d0bce007477285291ce6) (ReplayFast.packedGroup 6 0x3b02077c0ef01eb00ec55b8eff040e281c22590eb073e0cd2077c03b156e17bc1cc409580ee00b404a80ef017233aa077cecf0606038e2f78488812b025405cc41d13fe0fe421d85310af2128204ac0770076000c01d8ab712bd023e3a286f080ef00e401680770d4e02e404780e307be07040778ebd1da22fb45f58edd1dc2081c01d819303aa281c17a82fd045e051c4cd82cb012903be2f280ef116e3afc7678ec7028e1c2c7068993210503be45b8eca81c7038c7708ed30a7a3b448278edc817300b405c86a101c63b842188ed281c729c4225803d110622dc76740b9807200b4047c0fd1d8501de01c802d01c6023c05c80ef06ea01da077c3df038217ec00e863f1d863b945fc8f071e163c24781870b1336281c1dd82930542076c0f0843b088a417c1fb83fd0c4902e6016808f00d30f7c034407780ee3bba047c0e3007203bc04780b902ca058a05cc0f51dca3bcc22585e5224e02e20b2c4e314860a6477141639dca3bcc4178f0281eb179407a40e3805a00e40b18ec301c63b320b1c02d0d4200b401c80ef01fa038e2f480e281fb22dc76a40ef9e123bf42188f28811f023c77d40e39486070205cca431e01023e5218f06807300e404789e5003a023c01c85f301720ecc42f85d90826247205cc0b9005a038c04780390e2a03047638ecf1d961e2c45440e38bde00e205cc08f07be00e401685cc811f007401c802d0172038c2f7808f09b617cc26b84f909de164416188050aa23b042278e1281c722ac530408f811e2c3441340b9805a023c586807f916e3b4a03bca2b13d501a62f281c080730074016807f00ee00e403680690076023c1038b0d1da6075417883010cfa159c4b2408f961a3b02036c56306f6164434e854680d300b401c88b700ee01fc12880691d8207042b185e712ad01a603f8ec7105e3afa01cc02d007600e4034806d040e023c1d88eff072a2454741408f9dc23b4c1ca88a080d300b445b803904a207042fd807f00ee3b3c7638ec1072a1dec73783071036263201cc07f0076112c0348039040e023c1d88ef104e23c72047c44b007603e2034c44b00fe00ec034407f80ee01fc077901b0a8901fe03b85e5007601fc1038b0d03820ec477f8605032e388414684f90db214ec3eb82ba80ff3afc4718ec51076449c5868473087643f4760407780fe01dc05c808f00622c340718ed2811f3b347638169011d02e603b807f017203047688ed9105e3b4c52789ea81f33b441388ed8817301dc75f8ec7105e3b044eb89ea80ef01dc2f280b900622c340e080e38f8a3bf205ccebf1d8a449c58c844b09ae213476040778bca01dc0e080b9018300ec10387c507623ca205ccebf11c63b041df843b21fa2aa441d407780fe1794225803b093620141f583ef0b3615d48a988e308f614241038193140e41440cb8077059608bc193834b02ca03f4060844105b204f45f6408f809a3b0203fc8b700db110c75f4069916e00e654a8ebe805b01b40168069007200742f78d8f00fe0ae40de825f04ca17cc6cb82f11b2617a43858485114501fe034806d002a355c6ca84eb005a0f041e685e91b1901b6034801d005a01fc036803902c600e4016807f00da0ae413282f100d217bc00a839d011e038c05c8e1913d219ea05cc039005a01b415c826505e2097c1b980f8811f0ae4132831105e21bfc0de85ef04be17a44628889114605cc3948211030e0924121866b011e3bdc4f48cf0811f00ec22580b9011e33cc67f853d0df102e678188831e3901fe034801d002a00b42f7806900fe02e470c8e01161a384c26285f31c42387418389e9131a1f4c66740b9807200b403f80b9057206f410284630db502e603f802d00d22c3405c85e9098a3bd40788efc817300542f782ef0be605bc7948e810c823c6c79287af017226320b7c5e90bde242c21d841080ff0054034839500fe2c34709407f805a00e42f780690a2e0e5403f82b9037a09942f982f10bd2228c394816f1dee3bfc4838efa82df00e4034802d00fe06f415c85e90e4a1ad203fc5ef0a2e0e5400a85f3161a3bfc77e8efb09d60f041e28ef7099231241db835107fa12644e3402d80d200b403f8d8b0117110c6c3402d805a01fc0348039129a3b9400e80151c223bbc0b78e7303023b8c026808a830338445598eee82df0e542ca40b983fe14c4306408b921617e421d828d04ca1bfc45888eb063d00b603f8069005a362c3cc806900720074231816e805b00e415c801500fe01a400e80b91c2a3844132846300762b041788e13079240640e981ff03ae061c0d1802d0112022c66785a100c102e601c8069003a097c03f894d1dca3bc42318ee3017204fc73940b985720994188801d08c63b8c2258205057222240b981b9228a3b9a03fc069007201fc05c8d87009622f46c940b9803a097c05c894d1de200ec1b983d51dc5058e15c86ff04ca097c00a88b1063e1b1442e837f0702085428f818709fa07142d986130cb902e612f80151c22388456083c90862384c47780cb0e2101fe034807f1b0e365405c84e700d208e414c8162817301a4166807f80d201fc00a8e1f01720dcc77e407f86ea01a403f818114863b8a0c0c7d10fb903d652190151dc60f1c77a406d80d201b46c580f51b1206046cb89830599060603485ef105103d6034806d1b1601a41b982cc80db)) (q (ReplayFast.packedGroup 6 0x4ba05ac2050e2a04aa058c2050be6132405880b501b2004416a8387100e26c44be8c4881b317bc10280b1016a132462485e9027600440938131040a02c405a85e900220b541c380d91892135c26484ef20b21ffc501816d0a62063c1fe89530df6021c0ff81930a1a2a6c46e850e8277312426489b1027613dc2789059124a15c445783b682773124264897c826304c428e835d07b504c61db813b08ee137206cc20509920bd410280b10022416429880b50bd20ff42f980d8816b132449680110e2a0b5405a812f883a24f44ff40b5870e204409882e7016902c62f78039040a17a40a480b10ba6172c10e879f0ae24162058c149040a17a401c84c9031e0b64058821d0f3e04bc00b84a920b213dc2b840d9945e0364135866f0645052610285e90992052420982f5876e0bbe62483c51741052638a892d0be6132416c8149016620441c780cd083a424216cc4c90a5631241db852120b10b562f984c902920b36452906c8597106446642c9922e140a162c6590cbe124423642bb9a7a34e469d874d19850a860088e5c81b33fc47c780d91cb50a4e82a8cc6840b17dc102426b9fca09cc7c342059412081212dc261112a098a10ec795043a06941018cc4843b281c3aa8762840b00e410e82050bde3c0c0088e19142e0072117c011007108762fb85f300720814008822f043a00e2117c0391e0e3c2c00e8939133233cc1fe8a8e843b087400e893913320ff41b98e1d151e333a10ec3731c4108162f48039031e08741178205038108be2f4821d045e00743868f00845f00e40088983044300743868e16843b17a478a870d0039081618187eb12dd07660d68d48838b17dc01c4037806e1d7a0dcc41b0ce906060168a4482df00245294165955229620b1c03b0f51015e2498056825b02dc76140b98bd600b205bc0130059022e16a826a80eb00d43174039807201d46c580b9016e00e403a8d8b0bde022a05bc02d0072360c05b803114ce010c03a8d8b003a363c0b48d950b2214c409690331b0d04b601c80751b1602dc00e802d1b0600c45338d8f02d236542c8856709b6076427782c30aa20e6c10d8903081a32e408bc2f113d102de01c80751b1602dc05cc5f3011502de01c8d97016e362401c80b90bde361c3cc85e511de363205bc03900ea362c6cb81171b0e02e42f28d8d13b602dc65c41178bde02e601c8d93022e362405c80391b1200e46c780751b161c546b683071151045e01c8d8f186e010c01c80751b161324254905909ae14c407ac3c108060fb203ac03901ea00b46c180750062299c0218ab881eb00e403a8d8701ea15b46c440f58072365c07a8117003a14f4021880b1105045e01c82f10606298c6c240f5807201d46c38d93063a362405cc0390ada361a03ac5f30bde00e405c8d851b2600b46c180750062299c021801d1b1e20a426d8709137617a426b80771b1a0f041e183e111c902e603a88d90bde00e40168d8300ea00c4533801d1052136c20684d7062e1f646b640758be600e407a8d89017201d401c8a1f000503d601c8d930072365c021853d09361b8c1fe80f50bde363a07ac04307be00e46cb898d0ebe0bc41838cb91ada045c091898b0d7216c43e140ef895e08a2060c5c70905025618186a880ff094407c407787de0fb4250843b07fa12bc316403d862e04b201cc039005a01dc03f8ec3012a00c4779844b007a2ab42f48164812b3b0c07788c31da901fe016807f00ee17cc0b1407f80ee01fc04a844b0be605bc1e184e308963bbc89385e51e25025603b807f012a112c00e80c1144e17cc39d83df0a6214fc38e867d12ca0c5c76887831db1030603b807f012a007451385310cfa0bc4402823704b1025604a843111863b8204ac3df0be603d203fc07f00ee00c42f9894d1dc501fe03b802d00fe030407c407f80fe01dc016809501f3179c0e0409581ea1f7400e85ed012a0ddc2f3808f01f206043f184d707e21b220c0c6970d321b7416280b481f3000455b8ef0812b00ec0018ab714e901fe2f98077807200b403b809500fe3b0c77280311de6112c01e80f882cb3b9407cc4bb00623bcc071c5e5155901fe03f802d012a058a03fc09500ee01fc07180f902ca05be01e844b0372290c1388eee81f3007439d803d089600c407c85e5003a00c4225803d0e7603e4507861b089600744a291270302255431140f981f204b41f783171439038e03f803d08960254071858d04e205bc0b2c5e502c9038e03f8077012a00f4225801d07de000c40283eb093a038c8a983a11dd906e65218f1a83033b747688ed709720f1c52783aa82df25cc78d41658896290c2948eee80ff01dc018807f00ee00c404a8efb1dc612e40b291491df905960188efb09720074071c49f0e12135c10e409580ee00e401680951d8600c477985e91559025600e8077005a02540718ebd0bd207042258a43128a3b344aa8e0c81c700b404a80e31d9a0dd45218ec081c70254016801d00ee038c2808ec081c717bc33a8e6f0602038c12c897519d502560b2809500ed059603b8207006217a43ce8ef4812b00c400e88051486135c2f4915309b60f347894077812a00b403b8163807603f64eb800281eb00ec55b800301ea29d203bc077012a00ec55b84530fb9025603b8039005a025476180ef827a3c2a04ac077005a02540778ecf0862) (q (ReplayFast.packedGroup 6 0xfc01a8db11d36345c2de85690246177a138c021024e01dc7bb8f850be217ac7c98e391f2109ae16a8770824f049c83a82f104fa1b4c135827d04c20a340ca81a3031a075c0e98771000227aa093c5f1024d081e0aa898a824f081c1358077024e01dc13585eb0e1e3e5c11c857a824f17ac0218271089636d40938db284e3449c1388f96840f17c4103826b0a2a01dc2fa8f8b028e288a103c26b00ee17d42f58021040e36cc6dc8a490c29081e1038a07133641440c981d7051a0bc40d1818d16720b4c49f833f11fe3e72169c729040e0cfc4538f9884d709ac169827d20ea0bc4130828d0086074c16ac1d70c1d0b4e13585f1004201dc7bd85eb1ef20b2e4d382ad8e1a3df2149c0210bd60a82135c26b00ee0a4c01085f50bd60b2c13e8261051a00843b28375154d09ae03b85eb00420a8483a831304fa09841468021031e06540d1818d04d60e0c156801685270a4c01082cb20d209f446c8879111221b414686d302e641cc0ca81a3031a07a43fa859285973dd415dc01106e638d2149c293004217ac150906904fa2224436828d032a0e0c85f42a1831e187c3ce8f7885270084135c1cd04ab000c52388b71469094e2028407014d06b60c7819321c61d2205ac1ad016908c601d8d5e83a3390c24a8fa0839b00ec01a8cbe824f0f1c41a8b190002094a075c367122101de2f885f500ed02d61e386b280ef17ac075807703a2145409380670bd603ac03b81d10c7e02d40e680e11fe62f947ea41cd9fba2f947fe40b5839a02d489383c716321364118804304a6402c82784b907c20e9a129d147093a40ca118cc7918f63fbc25c904f08b60e9a05ad005200e02d47f341278bd603ac03b81d1024e08c412a87c5209237741298d7684ab379419f8ff684630734386894d1bdd049e2f580eb00ee074431f86e9046209543e2812684ab37947ee882f1ff908c60e6870d1bde40144178fe6843b1d6425141d1804207447d68fb317de3ed20e8c17502620a7444584e320f6452435b8548826300843868fbe823b0a0c072880e80ef17ac07580770262145401081d1043a0f1c1188fdd023a4002118c29d014a23dc150421d9fee180c7fa41d1802208c20e6c29d207a40548a48197039a0e8c0014131804204c47df893b1f9504c614e88f71f76222c7d840778bd6008407581d10a2a00842f580eb03a225340989127078e144c03b879c83a3063c3f68197053a3efc7e38dcb0e9a3f2a075c0eb0bd600840e889bb032200440cb828d127e116483384510166214c1a184d483a30874008851503a1094e411912683a300840e88fb106e6392a10ec21d002208c41dd82531fb22f947fd425391ee112414d8e52846308c441887e717ca395a118c8f7053623a449d8e54843b008400881d11f76081624a8e4a83a3063c47b90bb05361d2207ac67f1f721f947e140f38e76154432f830908da16cc36140eb83a217ac12880eb0e7626ec0d18191032e0a3449f8459118e0634079837f068e203c40040eb8bd600840ba80eb01ea145411040eb8bd6074437480eb129a04c458c9127078e135c2898077032e0a34365872909a237541028de080ef082403b8dd5040b37e425c9146826304c46e840eb804205d40c787ed0442065c146829b01d637146df89a11b8d03ae075802120a20bc40d48fb105f23e7a0e8c0210bd607440ba81f901ea088432882bb040a08740cb8231202e414465b423185e2094c18085a719d108860c787ed0c8a07541808ea71d4619a43a68d7283a307440fcc73b1376068c0c88197051a24fc463818d071e0e1c0fc4191834607fc0c885190aa209543188ada83a3058c00181d1001a0aec102821d032e075417882530b4e35146a889b3199108760c8899b11ee331a0e8c16302ea063c3f6813b034607440ea81d705e2063459c8729043a370c6e28dbf1b8e23d465f421d914e24cc4b08d28840b42ec14941f386b21c1a0d4c98b06f214c425084a3095e135c19580f30e661b1a09dc18f032626ec3f6411d8086180c3b340f58ad21d442de89ef08e216ec2e389ca816b12e411840b189de0b0c230839b0b1500860588a09004217dc82c853113ca20744b284c90952135c2f4818f016a070402080f4816b02c401089e50bee20744b290590a621324540822880ef08243e44021816a00440588a090bee04ec0c785cd035217cc2f48aad1412007403b85e904420d3c38683e700421784789407780621cec2f7803d023a01da0d4c18f141217340d48edf0bde2a2a0d4ca09003a063c2f4850d137501de018873b007a01dc4b2416d93d20bc420488dd149614c43d5413b816228242fb8031016a00442f4813b035105262128820827728242f485c1044101de2f785e90a7e01da098cde9134e37aa097c1e907060afc0a8898a8257171c2ae873d184d049e6ee8de316da06aa05aca09038902c62fb8205099212ac25485ab016a049c05880110d620b4c3ff40b1824e081405885ef016a17a426484ab0276223c00887ff0212280c1328263051a099c255854f095216ac2988251031e22140e08043025607cc24b808703fe065a095d141076d049e10284c9095612a405a8127025616ac26483b7120610a4290832b0ae104ae1778204824f17a42f7821d007102d610284c9095212ac2d5892d0e2a036440880b5114a0b2c35640d9925a) (ReplayFast.packedGroup 6 0x1f443840d3842608fc0434071856a01c2050c3070a86051405040b580c60184094809902e501de15a8747118d01c6188826480a702d483a827d04c20d7c2f58077031e014c0f381f280a701dc02980b520ea09f4130835f031e17ac08c813d063e05cc449828d01a641cc0848105002e12b426b819700e20f0a069c01101a600840e680b504a2095209ec389067617f2093c377052902d605a802102ea034c2f586530f3a0824156407580ea00da05ac0b500ee00842f580d3002206b40938209027a160c3f58e470e1a392a09ec0530d6202d40c785eb03ce008403b83950276048c0e885310ab61ffc02183ed09860ff44a040f5808600d469040b58bd6014c01080b508860a8205ac0f5016a014c01085eb02ea110c6e1870d044103d605a80770042034c2c1905081a7110c02940b58bd617c42fa805300ee00840c78395016a079c09d853101a6110c6e28dcd10f63722069c443161a04f47d540b580a60e54010816301a6014c1ca80770bd600840c8816300b6415409e81d8812b03d42c9407d8b9216ac4da4053816a025413e805300ee00840fc88c11b820044722807d1f6a11e42f58fac83f308040298095016a07e42f580210eb208140c7825321420384723425386e61d22102cb151f7d080604a8011016a09f40ba85eb04c20a3446088730c4107e603b8021031e21e403e801683e706ac18f407d84fa098c444807d117e06a613e826320d2222415a86cc80fb004413e826320d222242f882b520e60fec4f783f9067a178c03e859708720c7c0f4866a81a7291c0014095812a02d40108f7700ee3edc18180d300222aaa069c0211eee01dc7db813d1b8102d628a8052812b17d405a8053012a008415d8292812b034c05a80770042049c04a8e51053621cc2f58fc0812b01dc0108303221a095c14d82671c9a02542a081f91c09049e093829b0fd2443451841279442334a069c02100ee02d400880d3032217c40d48dcd1b8a0c0c31d8257024e35ca0d4c077004204f43e2899b20a23f4c2f5828d05e206a42c14191839a000c518813d148d034e7e8813d1b9102d605a80d300961fdc71f40d38042004406985eb032200242ea80ca83230cfc7cd40d394920ffc6dc40b580a606440298831016a034c03b8021029a39b470483030c0e07e205ac0110bd602d40c8c4b9209e14c40c883f8816b01dc05a9009067e37fa05ac303027a095c6f682670169034e4188077004217ac100801103e612e48278531040a04f452380d2840b28c43ee80a91be107ce4a681f2840328fc001803507fe336a0f9c6511991079e1c48387050e079a093c26703f1014e2fa8077031e014c2f5812704fa0984131835f03560c7c1c4838703cf07b42fe41ab84fa033e1308123101e033c4a39072824f01dc02985eb0be2049c0f3804302ea00840d581f307ba3ebc34a887f0b0626320f9cfb71ffe38e47fc41e79f0a3f7c1818259027a0a6c3bb8dce824f049c1ee8127008601dc029804502ea00840d5887f0b061dc444083ed03aa11d410081e70dee07cc7c141ab83f20a1c0c581aa83e721fc75480ef81de1282093c07702ea049c7f88f8b027a44346eb829b00221df2093c0770be2014c09385eb004212e40f989ad042e07e413382870d2204ec4738531012907e63f7880f0a4e13542c3858f027607b454141f3897202a47f441278bd617c403b80211f463dd47d38fab060604f431d910d207a36fc10b828d1f5200440938451101d06ae09d8b45150506461fe8bb48277048c4198378824f099c13e872e80a701dc2f5812700a6094c55880a7027638e469c413b80861b8c6aa8d4909720f1c8a340538bd6014c6988d371a6604c625c80a880a717c403b80531fbe3f6c35d8fd680a701dc2f88131006a05d409d871303c6102c3e6805304fa3e2a09dc00d02ea190c06583c70dbd04c67f886431fd9049e01080770be205d4093804302623edc34a8d2315323eba098c077004204c469580a71a5e14f44c683ed05e20c0c83a9062826317ac2f88077004204c429e85f102ea008448d8883081210ec34f80950caa09f413182f103aa403c37c81ff155e24ca098cfc91f82078c20488f50efe1b447e6412780ee05d40108d211f5619fc4f482f1060641d47ba40f58fea41ca03bc077009a01dc07a851704fa09aa07ac1270bd617c40ba802103e603d432a82cb0ca503d60f985f10bd601dc0ba81f901ea010c03b8b0d0276004438680210bd606b40ff8e470fd60a6c17887a3108e13ac098413b8c7e17ac2fa85f100ee1ba40ba802101ae18845b18dc91ae606ac1808dcb03aa064409d40f580422c3407a89a71b8e3eec008820483f300842f8807703e617ac2fa86e9008630441388d25165e34ac69481f9035634b2138c68f03e700842f580771eea288469081f31b7e00440e841f380ce414406b8a86832b1d0c0f94127888601de03b907504fa098436985eb04e2049c17882d3051a0b6446c85eb05e2065416a81a31d6a063401f903885b300844398fac85ab17ac2f88195224e068c21d818d0b0a07a443242d384fa098414681950346065c0c6820903ae1e1475c427180ee09f4369826ba0ea0bc4130828d04d501de03b81270bd63e442fa85f11f2609c416982d50e1a3e5216ac6630412411c80790bb0c96075c17881a30e522ce40c642d38076))))) (q (q (q (ReplayFast.packedGroup 6 0xbc01c4221907200f2104c4431b91061e19283650366061a0cac1950bd213243528da0833b371c5f28df2806f0824221819d005a17dc01b83e4841301340ce802d040b17dc2218dbe836f00b40db8dd10346080e1e683bc840317cc3804037806e08040ce802d0bd601341ee8dd084030e4c01bc19d005a17dc2fa85eb0be201346df8dc31b92080429885671ae601044ef8dc51b7e00dc1f68cbf0406372c12f80ea84071b3c345861d0bb5080601685f70bd627746e1419d821606740ca800703890676001810b009a010c6ce41118be202da04ac27520d209f40ce809481d700b42f585f501e608440758015022103ae01681b501d504462f582010bea1cec10183870562103483386c50632044428f87270a8e159c50242038e7624441c1818d00462ce2100c381042a41e4355855105b907e6029803083ef00846e641d984ae3cc20ddc1d703ee0d340e9419b85fe273c01e40678bea1642012c02500ce001c00887dd1b45019e0128067000e00440cd87dd1b49066e0ef8aa5045a051e2f48da080cf001c0a38066831f077c001804303063cec133819a828f051c7b38f410b6e00446d1414783be1f740c1826700221fbc49a8d9a80cf1f7403389231d1d019e0ef843d002235ba012c06702ea009406c9059099214c43ff8123150208a44b24025800e00940018147008610ec4ff8f4e804b05d40ef859f031e17cc0c1826704de1fbc7ad80251c61063e7458e0306e62592033c18f00ce06540dd80e102461ffc257800700061c0c13781fb1e8906ee003800313e22a0428a8e86832b110c6cd418f80ce063c0ca8f591c5e3d0c11c804b1ec2179c7b64195832a06ec0ec8f3d1eae2f947a541d9800e07647a788e91e8107660ef818304ce1fbc51e84af05e226540e980431c4d06ee0ca81bb1e7a06fe1e486eb0ee644ca0ddc007000606ec13387028377048c3f7880f20e628f4293837f08ca18420cac007032a06964f88e8a832b001c4f88e870fee380a0c7cd9b1ab21fdc6cf406780ce005a0afc417157e052c3568870826f12e409b41479c5a25147ab40f99a12449c68140e381b2334203ac4670426196a01ec075005e01d428a8053007a01d41ee8ed281c3048c008886280ef130403b403d807a145403a403d941200f202dc07901362404087403d807a17b403a844300b6014c0a38ef280b701d401e844301c2014c01c801d0232010c0c780e30f6a016c4b280f90da643b4008812304ee225a071c05301c5046646c888910da0c32070c44300a60464070815f1e4a0c74794415f866625c479340e180a63c2402980e10bca3c0208cc01d00722ac408c815f12ca1ed40238f0a82bf048c42b81f8823333ec679831d19fd03e667d8cfd066633ca01ec05300ea063c01e80ff01f2014c5f28f030f6a25945318ab505e23c74021805b03a61b8c0df8cf6807b014c03a8119007a3bcc029814780723bec0a3896e807b014c00e8be51e063c643da8333063a259478d803d1e390466221807580ea042e0298a09007101d6504807500a600847684075941201d203fc1f5019a0cec1314075804201d403f801100a63b947778e110546138c3d1407f8042014c03a8ee5003a063c085811907be00c44a7816b1de23ba403f85311dda0dcc4c6832f1c210466029801d1dc600440298ee51c22010c02989831de221b439d88d9111205cc10985190cbe29bc0af410b80420464029818f07be01fc085411980a633bc3478ee2807b1cec01e407782d6119c4cc85e7129e0ddc2ab868480eb01d4029807700423e0476881a52142289203bc075004225e40298eef15ae007203ac07700ea0084029803102323b4407489fb0aae152c2b284ef1d2e160c22f803f134a3dea08cc0ff00ef01d4010805300ee049c00e8979121a3df204ec8890aca01c44478123095a0de44388173021e13bc04c80810106052c396407780ea0084085807705b6344a03bc07711120bb440b8053031e05ac2338999072a0a542a585d9082a124c836811903ee1dbc0dd8219013a2042085c05300620f7c0c78ef103823bb400e85fb133210d41fe8609138d01d602980751412008476880531412042c00e8ee310da0654358888911b205cc10985190aa219cc217815e832b014c021910319dd01d603a8021032a014c4bc801c832b3dd47c1864f1ef901de03b80530cc2168c00e407780a634a44868cee80eb01d40ca85e50bde076403b87a11ee901de00885ed0bca01f444486b100ee0e2c0fc8571095a13bc19681af013601820fcc889111e048c487419580ea00840ca805301fe07e20cac053040206544b28a8112f2014c7718ee901423bc2100c05303f33dec3ca8ed0832b00444bc819483e701e402f419580a63bb47748ef11112048c83987ff04ce065203ac0750bde186c05385e500a6063c319820303b3014c07ac70d1dcd01d607a80211eea344c7bd80751f0503d607f802101e9074638f84d3173d03d602980f50cc207440ec8ef10e963f220ecc5a300a63b8c7768a991dd107460298cef0e96349a04ec4c3098e06bc04e817304f6223c13190d720e502761098677013a093a0d6c3031cc9065e81f8d73153e35ea0cac4af0285064601d8420828b0c4c0ca413d8e7e231a09bc3ad026e1282094d0a904b904660b5899908ce084c2c486710cb5041623080d280fb) (ReplayFast.packedGroup 6 0xec68689390049097e0ba8f6904aa097412f8f5b1e8a0994749826b1c623d141e48995125612bc68687ef100e0d0419c899d02cd09ae0d88f6d079224ac686812306ee00441d786b884cb097479a859f1ed1097e12e8f3504aa3da40ef8395087a3a4a12ecf6904ba17a45528f6284bb06c47b682551ed23d14007874b007600944cc83fd1171095611c8f6f0196010c7b481df03623db44d282f10a6e07fc4238f710606271479a42399ed205d411c8f5b04aa032c0b48a431ee2009416780111c61095611c83751eb508e67b481df03623db411c8f35087a3a4c12a80cb009a15947b8816b0c7a215468642559ed205d40218169134a0c0c7b842399ed208e47498395049f265c06542399ed2077c0ba803f0b4a26947b882f102d20d1438285630195085e2b3859083972c3401241b18362072a0fbc2c11e8906c60fb81b10397032c02181cb18223d6a0e5c1cb0f9e38c20d8c1cb1c6206c41b98f5a840b00440df41cb802200940e583851d95080602680ca8397072c06585f703ef14547a241cb8bee23a47a241b193ca17bc06c87151ee23da46868a971d25065e2f78f56831f077c2e140cb832e3cec1e48009073a308460e84431e96032c585913307760ea425a84b108ea0f0426f84fb0b8a00d454087bd031e103a065cec108863d2c1e485f51ea6002406541978362065a0e2c00714e600920dfc7dd0049062e0c58867070506d601d8024836317dc76085e9154a3d320cbc5ef1e9d043608981b10219065622b844b1ea102a6054802d0bd617dc0ca8dc3162a13943fe4195805a17d4098c04b041102a601685eb0bee04c46ef8dc11bba185c6618009015212bc00187ef0331061e13c827f0bd6228c0c382648303064400141479b86358c3518dee827317dc01641318be200b208bc2b50715009608b81310be206040128a5d1b3904c66d181171b3600945f28d9c822f17cc01281bf041100960ca8d9f0272366c0128dab0262368c0da8147022e32ec0cb82090972050c13381b782461fbc407852709aa171c2e9855305a2032441f4117832a367c3218209022e298a0a3c1391b3606546cf80251b5635bc2a0904f039504c60a380390272366c2f28130828f06546cf81391b36003c0cb85e5041218546d04139804a36ac2f98209028e36a42f785f70bd2368c01c8da10e1604e42578921041206546cf826704de02cc6cc80df05ee09846ac828d10e904e6104870b032a367c4ca81431ab209bc17b8d98804b00940ca8d9f0bee366c0da81c506ea36a2012c039004a1a4c65d40258272366401c81b51b3617bc2f981b70412009413790b3072104e60e28039032a367c0db8d9b027212e40e5c197041107160ca8d9f03ee00e40e283731ab107160e285e91b42024e0e5809283ef17dc0e2c1951b3e03546b78d9b007e065c104829909ca000c6ac8879030106fe2f486811b3a06546cf8da1162a26a426b84e509c636946ac8da909b636ac2f78da30e160bdc6cc8929038906de6d48147832a367c2718b15028d04c66d081951b3e17d40988208832f06546cf81b5032e36a42f38da1047223246ac41b5836a06dc2fa8038836f0a946cc803f006a35bc0df8cba836b08240ca804b1b3d065e0ca88ff1b3d0406080819701722f946d641978bee00b412e410183ee040401b81971bb62f940db41978202065c30d85f70606263429881b50f9a33045f28cbe836b014c0ca80150246030441f41978122186c10b85f7032d04060488101036a1c543e680d9196d06d60488515072a35ca080c0371b02270438a843b07763732048c03704aa0244127810104aa046c04885f5041218fc182870b146e263437a85310a6a0d5c1fd83f908760ff41e183bf0c4a142435784810e9e17dc1e48b628123095404882048203024405c8daf007a0654016810113d617dc6d641018172001452480d91979024601b80b9012236f4050c041014102460da8543060a02442fa898d041102460da83050a86010408d863f005a00e40ca89e3207a28dc1f786f9052e111c39c8091020107de2fa8208836b01040fb8037036a14c481981b683ef00dc016803903ee06520dac0370bd617dc2568df105d6373208dc037036a046c020820104be37f428881b684bf06d408d82010bea082412f85430c6908060da811b006e09ac4ec8201113e37f2135c02d032a00e40da811b008200dc104825f085a07de15281f684bf02e401b8dbd017636da0dac1b5041217d412a41b5836a09560168039032a167c01e41b5836a17dc28a8dc6836b00dc0da824f8a2a06de2fb8dcc836b02e40da81b71b6617a428a8dac836f1c2c2fb8dad078e0c1c3d786f50c8e0efa0dac70b0d02014c0ca8305146e25644c686f5051a099c29887290e5617ac2fb85a503ae06340da84ad118e135c6f78b191b95046e05c80371b5e376c6ea83050236082481d870b0072014c4ac819504ce06dc0c685eb03ae1d846e8411b817236bc2fa802d032a1fac81e8d5f0236376205cc0b904a6065205cc0b9049e095412ec0210329095601685f7049f094c0ca802d20d2094c0ca824f04120a3415b82b90886370c6ae89d11b95094e128803c849f0944127803d0329093e2fa802c847f0f241e68dc2841308242fb802e841300bc05b80211b4d00be6e482091bc600bc6d383c9069e11fa017cdc900a6)) (q (ReplayFast.packedGroup 6 0x15a42f8842e823b048c06f85d90d720ff42e885f700a6018c073832b101e12bc133801520fe203417882571e5628e41d640df81ae048c04f811d025e2a0c07081af0b1e16241958265021d027e2fb801b02461a3441f8587013d035e2fb801b0246171c2e48561021e054c061c68d013f17d426a405b9e62263479c401f8ba2163c346401b80c6048c00d804d0aca08cc1bc8363021d006e0318123013e12bc26484c70986132c00d80130022016c02e805f03ae0ff400f813302aa055c19680d706f20cec09d80c12126252c029838300ce135c2f58283101e037c0a183ad018629020a1cf3f1e8643347a04129949e1fac52b40d78246027c26384c30036016c02f801f02ae0cb41fe805d00260044265853100c6048c0608053019d03063e08824803f048c04f84c70986006c02d805f0022018c4c58331021e007c04383610c2102161bc83390275006e00d809f0986131c2648123002e021406081af01c2075c06b805303d207b40da812515ba262a092c0c902a229f440740d7813e130c26384c90246006c04280c1035e03840eb801701ae049440782670faa00e2092c0630192262c19d87570635021600b80d70996130c26484af00c6048c04281d703de07c40f580390276156c196805f0fc20f644c8812502a2262c17883650cae07ec3f681ce824b07bc01c81eb03e2075c031817301ca203c13387b705d203ee30c80d592d618cc0be408581ae018c541881f065a0e042ad81530a09006e01685f10035009e1c0881e8037005401680d7013e132c26184c7099212bc031812301821c7c41f81af0a6203840eb81e903da035404e85eb06fe19e483690730dce099c3db801b01f60214440802707a63e82042c085004e0f8c2258c110339009e1c9802681f7089407d8ac7158a0fa456185ff131d006e1eb83fd0926089400d80fb810a1dd451780279b7e08b47d2401b87d2009c00d83ad1f463eac0a18fa681c319ac2498a8281ab00b4031812303da02741bf8369042a22ec839409f8fde0cac17390c300c6048c04f866b150609941fe84931316043c2908753067214c44fd8381100e03ec02980d18026033e51780ca813f1fbc19582e700c6075c04f801301c2014c065838302aa23444c5409f8246027c00a87fe813f018c3f7834103ae0cac00b80c901a2262c4fd82f1100e014c11d409d86360432031c2510402027c12e80630aca0274255406380c6213c12f40638402033c031837d070e09ec092830b0eba032409440cf813e0804128825d04a200f410081ab0306262c09282f10622035401c8025019e06dc0d8827702e609141fe81bb13ae077c7a0910b1ead033e14080ce81ab048c087855301aa0044121880f20e6070417088c48487262c1888123021e049413b8173048a100404c88ed120a021a0e0c7ef13ea203a0c1c0cf01aa08040d58267050206c40e0832b095e060c3358a8300f20ff401c90ff10a21a420c1c1c106560804140827b04ce027c0d5825103ae07d412a82450486091c2a985b109aa123c2928182838308040d5827b04ee099c04f825102460324370826503ae07d412a83810486091c3bc810d0a5a060e4eb861903060702132c0c9024619ac03c80fb20da0e0438c425f813e080412980ca84bb00f4065425586f20c2c0d581f5071e075c0318123021e080412a814f02d6275c839879b003909561bc81d705e2080411dc025037700ec0e94063813e08040d581230042032c20e8062813f033c091827704f6215c0b9824507020ff411d809f07be048c12a85c901ce09740b0840103d60b9412380830cb606ea12ec5c90ba2439c46f41bb8356075c133801d037614c44f683ec8377099c0d581d7030600040dd4255813e02ac12a8123021e0324091868c832b009401d819507d509561fe8531013e02ac100825302461a340088249804a00ec1f6423b813e02ac09184a901a21ffa04fc27b04ee048c195823b0986215c0b98245013e0cb4276855b021d027e13d8277024608ec42b8173048a0cac26384c9095e0804129826707be06ac217809f00ba075c4eb81831d7e30bc763423b865608ec13d82770356048c2c78a83048a215c1c581f484770cac13d827707be048c124823b1226097211dc27b04ee048c2668149035e226c0ab8255021e0c442d681730132100411d808684bb0a0413d82770246135442b85d902e60936217824484930cac140827b0356048c12484d50bde0934031c063048a07d2126c3b5065509261008253035600e41ef832b04f609dc13381230bb2133429285230d720ff42178857071605cc3358249049a186412e89211e7d097619585250a3606ac23e8038848b048c02f8245150509560918379131616c42b585d10b0e0cac064868c840306ac05b409d8986048c2b28855046612b404e83ca81c31fbc19582e701c2201c84081f7867226720f3c13b0bd6079a0dac011036906e61aa8200836305340fb8a5c829b032c0d88f6d029a3d6c0dc8f450012000c01d8025002205ac50a8e3083ef06e40048f44829b06e47a281f7029a3a4a0fbc1b91e8a0f741ca80ca837306e42fb8eca8373001c0dc8f4503ee27ac06541f783ee06e60d88f6d000e06e41c28025108208e652e80ca8373001c12e8f3504aa08e47b78f6904be06e42cf8e928373077c0d88f6d03723dc418181d301b6) (q (ReplayFast.packedGroup 6 0x18c00f866b01c2006400d8027101e01644c5884b014600a41bf90f68053009c00f866b0246016407080630032262c42580a300221842013c01f00362a0c01480e10b1206bc2d8898b0046157c178853104ce0ff405b8a2f00e5006e00f802300c6200c00d80270656133c41b881e804f009c4c5801f00b6200a013c01b0032007c4018063004e1d4a00dc019003e200c014802300c6006c4ce832b11aa0ce4267828a8053006403180848037200c055801b0046018c008801f04ce0064541866b11da0124211841d133a01ec17883390ea6201c1b2865f0bce0174014812905f60072014c0b7003a077c0ec40198046006c00f80e1150600a42c48569003210bc29883fd00be12bc05b85e501062824067405f8046018c00f80e1150600a42c48561035e15a400c842f0bda017c40181f7100d006602f80290ac2007c070802300c600644ce85f3061e201a02fc01f15060ff401180b7005215a408580cb0a620922014c123021e016400f802900be007c1da8a8280b3007c0708a830cd61fbc40788030b1e06bc0ab815301460e3c83640298246043c00f802900b2017e195805b85ce099202cc379061e048c087801f01c22a0c01180630b1e016414584cf0bda06bc21785bb0b79016600f838f103d00a6091810f12ce007e031801f06fa00a41bc8315027500a6014802303ae02dc02d85b113160bc4044805f0046075c014805b0b62262c178807507fa007c1b085ad00b2021c1be838103ea10ac3f784af00721e0400390ff0fba36fa03ac01f00b616c44c582f10b92172c014802302460dfc03a880f21ee1ae203ac1d704ce02dc3c080738196095c01e405b80b617442e985870b12048c34680110d71017e303803c80b700a4011801f06fa0e040fa805f062a262c1b785ef13460dfc1be80230036018c14581c08053008c00f837d0702213c0fa401f80c6048c00f805b021a0cec18d878d00b6048c00f8023016e075c08682f10051016e00f805b00ea059c03940758046007c01c81d7003602dc091807504ce1ee403c838f01ca0ba414281f5065617bc16b84d50bb2148c35c863701f501e601180b700ea016c00f808d00c6048c14581731166091412381530296048c03c81af05ae0324195407987fa008c05b84870216196c0ca80ca80bf006c031805e80eb016c039c0c9101d017e2b5813a80b7008c05b801f03ae018c091898b021e0bc419d831b0ad200a60858088803f004402d83410046018c091801f1316184444d8029029217cc00c88068053048c00f810f00c6262c30885550036016c13381d700521f5403940298bb2026c346805f09aa121c1428029010d01ce091801f021e018c4c586110aaa15a4298801b0046016c1a080790bda201c25785e50105007e0918073003e07ca039c1570036008c05b805b0f72075c09180730d1a06bc25781490136135402f82850d360ff421384870fb6124401486190cb6007450490ff028501ce03a807300b6048c2ec80790c7207ca041c0b7094202fa02ec0b700b901e601180630246030406685f3049901d60ab801b004602dc031805b0682099c0eb8123027615ac03c8083044643f406080cd048e179c03a805d81aa007202dc0230246016c0089073071e0e1c2f681f480b70044011801b00c6048c06081f100b6007c421405b8fde018c091805f0136016c00c807911360c6c4c5405b8246017c3f7801b100613542c38079021d008e00d80630246008c02d8379021e05540a786110bee01740f4838305e60a0c40185f509aa01e42c7805e80bb016c1bc81230046043c0aa8063029e184418785f700362a0c20085f5003e05cc14181c080b7016c01180530a62017454183fd01a1017602e85b113160bc402d802300a6075c00980898f02032a02ec023024601742e8858700221a3202ec09d1506008c02e80990112016c00d856b035e200c14182bf040e0e0a04ec08900b6162483f405d8112016c091805d00be07bc2c4907c8113008c00d81230ba617640a480110185016e01181230112157c02d84171041016e02d80898046004c0318123021e079c039c0830b79016e011801300c617c402981230a6215a42a981af1006099c14481b100e6016c02f40738046004c0298803051206c42b480630036099c29885f111da01cc02dc07913160bc402d4073824601740118283070605541b580868047006c031812301ae01cc02e805f03da04ec01185890b96105c2b54023824601cc02f806301ae01740f6813b0b1207a40f785f7085e157c0a5859d0112039c092880f1316008c06e4089824601cc02e806301ae07b400b809d06fe0da4839818506d60682039c073013e035c031808903ce1624249907e8113027c24980d700c6048c05183810712005404e4073813e17d424980d70bee006c0318123036e0a1c0398015013a0e040514073813e018c06b85f50bee006c0db82870276157c0a588ed0a62124c0448053004a005c07380a309fe0f641958381095e1d4c4c5865b0266037c105803b00e5027e06b80530036018c541824503ae07b409d85310146174c2e585d90ad6027c1ef801506ee0494012898b05e204bc14487ef095e0472097c06301ae07b409d853103de17dc029801b03820534133805b84ae016a08ec22d01bf12847ac40d78bee048c06b80df0ba2176435c811d107e) (ReplayFast.packedGroup 6 0x1faa074c0530aca05e407140dd81b601dc00080dc81c700e40b5801c81b7028c071812301d2186c2f781650296054c18180db014d052e2f78ebf0bca23bc76240e987be03a46758ec70f9a056a074c153031e0c0c06d8273036203a42b2843d19bd048e2f880e3014617dc0a98303024600d4328901d1e81048e2218d02813302647a040e38146036435880e313ae00644f8828f1d0d038e026825100320c8406c80410be217d40d8871f0606038c0048f410e1617ac79f83d7079a29e2071c0d90032145406ac9f11d0d028e06880a30086000c03b80a301aa17dc002800900a606c40468e8701c60c0402985f10bd63d0479f8a5f003e2c5412c8041046e3d1a071c04300a630447a140d581aa29ac02180e31d8a2c5400184d71892275a071ca5d0bd2275a06ac0dd0fd60c0406680210299028e03b80c9019629ec010814e80ef028c03b80d5014601dc05b80e30bd63952071c0770146004c1188b151616135c6248e4280ef14540718077002d038e05b80e30bee013472840e384a202dc3748303015617ac1eb8e47079a038c51f85f10d6217d4724871f1c9a1c2c53c80190641038e03b814a815717dc05b4077802602ac0298077009a038c4cc83fd08ce27044f38a890246393481d8e1082470084055c04d01c626641fe89e71c4a17bc49c80aa81c7145402681231c6638942f78e2d0f9a038a091c04d00a60074091890d1cd5048e03b83032076036c72680d919b501de2f980770e6e016471240778be601342f3899900ee0ff40b381230eea3942091c5f3041e3894029819b0245059e7158cd7035a014c06d8e1682b7032c0a9c04d0081052e3ee8d5c8147010c585814b0146014c2fb8e248297052c0a981579c8e0f348a980131ab9054e2f580a2829717dc051c0431616028c5048122814702dc0518e250bd2025c71540d18bea03440a9814a82ab00f47954153808617cc0a8c003029b0064330414b8be617d4068814b019600f40a6829b221a053c40c82211dfd053e5048ee2829b03540a5c5f5016d05167ba81439a423e8c3e68faa81a317d42f9896501a200e40168143007a27c400780ff1e55050e0bd803881a3004c4b285f301a2275c092c355019503464b289f101a2049209ec251007a027209dc2531d7d04de128803d0f2e0d6c685413389da0572097c01919a504a605c8dac824b014c0108a5682470084708408b853a022a090c87109ea247a08ece371f0e03c47c6411b80fa06bc26188a509de214c29741198f62056c2564115820236d2089cd0317ca342a087c01919a1043668480191d1901e603c8d0281f717a479740f988863caa07bc3370d5a123207ac72b0de902466f480911af1039e7d68abb1f61039609b81b10bce23bc79740c19d16024e00c8d068083024c06583dd1e9217cc0d880c11d2a01040728ecf000e05dc2f78f390e963daa072c09301960f7407a40c18126032c1ee8f49003234442f78f6b0bee3b3c0f280c081c30f7406540c18bee17a47678aa11ec9024e0498f5d01820384061c92d20b2132438a85571022229420c893d07ed03060728f5d0127038424d80e70be606c47ae80c31c66024c06040f58bee3d22073c5151e9217dc76740e581b2038628a8f4881bf21e40d440dd8fd200f2024c37f0091035e1be814481ab032453240d18f8e00f2066c05312c9032602980ca81273d744bf89291ee6024c79c40c381863444272849b128a10ec25189ff00321b52061c5f71d9e25dc1b980ca818317a47b240bf80323a3a058c03d1c4502ae7198e2d0f9a3342051c0b71c19027e7238759162902067a386e91e8218fc395809f0bea06c438586f50de60bc418381c70a623a1c08a811301ee16645198081043d027e7a3872b1e8217d40d8870b045a16940128e870dea1bcc1788531022a24240aa885a811b0064681408580320592019cebf011a00cc0428f4121fa10ec8a285e51e7d00ce79581651a063afc0ee80330f4d02760428f40811b3cac75f808d12a20092046c0cb011a13cc7a1408d811a3d2475f80851e8229b408c8f46811b010402389bf1e85008e01185f50119008e011808d811a0592011c09d1d0e008c528409d81123cf40d8809d02423d2204ec27d04c60bc404c81b1011209f41308f3d0bd63cfc146809d12d23d1a04ec26104c617ac79f831320a60abc0c58173031a068c3d6823d0a32080c7a1408d9d7e021403c408993ae022483a82f1011a02664f48d02811b41d4834835f0bd63cfc13e82ed03160634046804d11b2032c3d689af079a14643f88f42811b008c0d4408993ae06c47a3800104fa41d42f582f11e7e074c0eb818d03462602042c03f0b3e3cac3a5817513ad018e3a58035007e340c0318e86810717c48a48f41182a306424f84e500323a1c1808257087a405c12c826904da076c1a982a880f3006474340759ae6046c6e24073807e00d466f405f8bd602da02cc05314120072018c5e5022217bc01880590b7a10ec02f91451e7d017e018811100b21d6c2f7805f0ca2342202fc75107fa16f421d90f901f100c62f7803100a6282407a801c8063014c504801d0e1a014c50480311dea2ac400c8cf480bb39147da8fb3003e3eb202cc0190bde13ec02c405b8022389202cca510005012615e813c805317b40d84027894a02c200fc4eb0651006e58680ca8033)))) (q (q (ReplayFast.packedGroup 6 0x5402d8001087617dc2ea83be80b7003c02383f700b31a14248836c809f031400a80d50556013c05b819f059a003c83a827d015e02cc08484c3059212b2027c0b701aa0aac159801504fa098c2eb8094806f0364061400f801e01d401e8059009e003c03a80370bd23caa02cc037009e003c03a804700b23cc428a8be5019501660078075007900de129844300b200dc00e804f000e011c0318f4080b317a4007404f816e00de2f5800e8037011c5868114801f006c027802d0bee003c0278059006e115c2218b0d0b52135c1df884d08dd016600d804f005a003c22180470bee17d40388059025208246e28dcd00b6372a038c015000203140238dad1ef616047bc40598416115c53f404f8026006e0078443009e016400d8077011602ec79f8f2b00e226a40ad4071808e3d04331868101120204385862710de23c40eb81e307fa340c4f88e8700e202d205dc5f70035022e00d80590886003c01284570416011c2d4864d09ae022c6248f408117198c2fb8f3e80ef006c02c8443001e017c01285a90b7e23cc26b83010082424c148401b80b2110c007801b00be011c02c801d00ee032c04581df012e3d7a045c059008e00740458aa11ebd022e007805900ee032c221804f003a022c02080bb12ca036c221800f003a011c4e4813c81b72a9479740bb8a2e159c82c8f2a81171ecc05d86270cc6043203bc443008e016400e83df02b601dc0c785a515423cfc38a8e8c80ef110c02c83df02b60074022808b03be2a4c03b408b808e0b8c7a040779542043200dc01d004a082c023822d09c2063c7a082e30035013e027801d00a617d40d8404f8886011c50481b10be63cfc5528f40801f003c02785f70039013e023800f009e01dc0108aa51ec101de0108f66809f02ac007c443008e3eec7e1800f154a0072007c00f009e3df403b87a51a5101de0238fc314ee27a2007cc5f1e86014c01e801d00be003a034c03d1a320314684405b8e160c0c07a4047808e03fc04540478116016c0628253008e032c03480bd0a96036c03b8395017243f42f28295024e176424586e708d6045c4cf40478116094c02d85ef01ba05d406283df008e25940428a5c808f016c0458253018a03a403b8047008103a6045825300b6031406e817507be01a42f7801913121eec11a8f4281bb17bc221805b0116094c06285f11d7d01a6045825300b6031403480cb0be207242f780dd156204ea06ec0dd011501a6045805b018a09442f8806901bb16e40e440d584c209f405b40b986fe0e1c18f89d280b717bc06a84430116094c07480b901f203742f28f3f01e2016a06ec0d5011603a406e40f98116094c0888f4681d3022c1298b0d0222032a06ac443011617bc1ca82530be204444eb80d481bb004c05c40db811601dc391811f04c5031615c81bd030e02da045c0c50002022c2f8822e81a3032c4eb8a5c818f145406540c5807a04442f780f881172824062400f834e41040c982970fda003c1e3822b163220ac0bf860b0a0e089c04540c582ea02dc2f780c51e56003c11c85ef02ea02dc06285151e55031603b8041060640ec01440778bde01da00fc01f023901de2f88076812311742a640778122282405b803100ee275c4f84091812202dc01c8ebf0147017c01e4091816e00c4374804d12ca0244051803d13ae0d540ad4091845e02dc504800f006206e403bc04d12c901d602c807500120004027820480eb000400885eb003a013c03a80210fda2d7203ac04f00ea17a40128f4311e6054a03ac04f0bd60074033ca6b0195017e0088000809f0054000c0a3016e17ac027800901d2017c05180b70002004c00f804f003202442fb80771d460c0409a85bf1f76049c7d09057027e14c40338fc080bf007c000805f024e000400f805f00de03a412880a3016e1aac027801301d601d4133818905060a1c0b98211102901d605b85f7003201f4009850b001215c425684d707820f0c11f844b08dd01be26080d080bf028c05b85f7009e03a400f80010026002402f8b0d228a2aec21d8fa502be0fda02fc01900e9013e3ee804f0146004c06d8003008619141ca8dbe809f1f7402780e9014602dc00988cf1bd204046e8404f81d2028c00987dd119e0e54048401f814602dc027801300ee17dc2f5801f0fba37bc4678dca803f02dc2f585f70bea13ac14f80031216031c037802f003e051a027c0a3016e17c403b804f0146002405b805f079a17ac2fb8fbe80bf028c05b85eb014602dc2fa80a30012004c02f804d006e036c8a98fa880bf028c00480b70bee000412883d71f8e3f3c7e9830300321ac438583210e3e29e2027c4eb053e03140524001814602dc06e805f000201dc00485f7000b28b405280050281000605180b70bee028c05b85f501ba028c004805f01d2000412880b7020628c41818123028a0a542ec910d03aa278414681ff04ce1e4c83686e701661b241c6804e824703740518b0d0026291a081c0dd01460024074800100ee048c0b78301009a052c26b84ad0a62040c12c414b81ba028c00480e900be048c0b783010002052c0098c2b01e5052e009824082470e540099093042e00dc26b8b0d0aed017e02f80a281d3044405140dd800600d400180a30076004c0b181910e2a145465f40db8bee02dc051c0770146036c06e80e903f2014c0bc87f90b9e) (q (ReplayFast.packedGroup 6 0x43498d06802f000401d8199009600ba007c0310fbd00360008f3d006601e2003c03900223832000c01b02160004003800d003606fa000c01b0072014c0068001001e00dc065400f801a006c00f80388003014c0068001004e032a000c00d0036005c1ca800d00a6013402080250002099c00783b913c200aa007c00d00a6009400785f5036210fc016400f86060c1c7424001801e00041bb850b01ed00060068053009a01042fa81b100020094016805700560c044c685eb0a622e7c25684f109ee0162012c001001a09f413090750bd60d7c178800f072a014c00d8025007607540e981ff03ae063416f825b066e070c1c4824b063e024432d402d801a014c0238f41001a006c029894d0049000600680530002003c01680cb024e0e54027401f80a6072a000c00f00a600342fa81b10036000483a90690bd60bc41af801f0196016c02f805500c601042ee80f280c7014c00685f514be06c202fc2f113d215f4046405b80a6003400785f50362006c000815920ea17ac834835f003e032c03e816104fa21bc012803b008e14c42c8804103a21c2c2a180550032223c82d843302e62524449887700d60faa02ac00d003600944178e86803f0bc4007800d0036011c0368395052a010418f845d0712086c4c6865b0a6241941f94001801e00340298047003e000427c820d0a6200b4065812700da0e5402b81fd008100b6029800d004f006c0e5401f80a60034007801b004a00ac7958127105e032a00dc0a300360034023802d003e342c76380350016063c02f87a71e61007e006805b005a006c00f805500c601040b485e9004e3b32031c00d19d617cc54c81b080ab006c016800d003e33ac0f1805b0be606c400780cb02b62b544cc401f801a016c2f981b1001e007c065815b0ed6266200fc047001a006c0c7802d07be010c00f896500c60154020406380b617a4006802d02d2006c013816d1a1d007e02d802d0036018c008801e80c700342f981b10a2e01043858a4b012e01862f48d0880b7003400d805f005600b4030813b00b600d44eb874a80c3194402dc01b00be00ac006802d13ae011c6818ceb026e032c1ca80730e95015e0068cdf0ca23a1a027c00d008e342c7a0878f1d1d00ae006802b1e5500b62fb801b001a003c023802d0196056c0b58565009e3d046818a971d0d013e007800d005a032c4cc8047003605ac2a5843909220ff42b2846702b629442f5865b03fe003487a87af1d1900b600d800d008e00b46858a8d1e8100b600685f50362006c0168d0303c61ecc0b68040805b00340238651022500ae00686511a01006e006801b009e00b40298011000202c42fb802a805b013c016800d0146032c02f8a6b1d79013e008804f0bee003402b801b009e016c5d58ecc80b700b4006806700af0084027c04f001e03fc00d800d008e015c276846900b612b42da80d300c201fc1e782c680c3003c030807b0cbd016e007846909da006400d800d008e16ac2d785590952034c05c82c704b601fc3b640578d620064016800f01fe006c0068047125e15c406b88d902ba216c07680570952135c281841f02e626ac0694057803624bc006802d001e03fc02386b1003215c406b885b01da0bc40ae804f09860b0c04d810500c2075c03f87810191013e016801b001a011c1fe871b085e172c497853104a6033a016c01b001a003c023816b1332119c1bb89390aae15943568011098600b420f87ff04b6015c3b7821904261bbc42d402d80220004007893900360034058803d0057003479b86a31e55006e0078127003617dc016801b001a032400785f50022014c00c86b10056037c43785eb04fa04cc39d905307ae046c0828172805b006c00680c9001e17d40088053008e006401580d701bd00ae000800d14720d54742401b803600342f980110042032c00f802b0bd201f2015c04f005a00aa027c4ef097e12a2016c00f008e118404d8149084a018403f8213048e021c3b7872d0cba041c15340278be6003c0238591004e1bb200fc00d00023af404b80fa8037006400680110036007c12989d6803f00440008965001a00f4092401b8002293c44e400d8026006c006800f024e0054037802d003e21142f5807d05620af402d804f008e0b34358843720ee06cc0b9840d031a08442b884ad09561b0405682c509d1007e00d80150002003c006806f008e013c01685f70d62049c090805b023217ac07585d5064207442b8801f095600244b6405b80320036009804f005a003c00685f70036005400080470bea085c51a8180801b0054000804f008e04e400681291ef6344c58689e91eea0e542c1400d827200540008047009e016c68d878f001a3a741ca85331121016e01685f500360054000804f0ca2347468f805b0bd601a202dc01b119e2c6410784d7074a05c4256401b816e17ac00d401f8002011c71a8e970b0604a47c18f7b111a3dfa00dc04f00b6013405b8013002a000400d801e80b7005402d4059801e011c4ad893700b1016e009804f016e17d4000805b00c601c47ce803b162a135c2538a3b000501c6000807500e203c471f4075800238ec05285f70ba901c602380010d9e03c471e8e41162a1c2c26b88cb0d15018e6ad8dbb01e236ca00dc04f0035016e02780b7008e14c402d8013002a000400f8a270229016e0278557016e) (ReplayFast.packedGroup 5 0x1743ac849f043a15cc0118e471c922e647268e4f1aba1b3c00e84b312e611542228b16804700041b9805c803f00047cf8fa11f523e9c39a8e42800b00042f5801f000a004c011830104ae099c01280a90b7e392a002c019002607340018005147d007e2f5801f004e009401180190026050c01483031f82373455d8fcc8053000412b826701520dcc07340278bd6007c0128023003200a40138fa31a42078c11680131b7d00a67d280278256004c3a885bd090e11c2012c0010bd60c0412b801304ce02a407385bf06e63e92011cea31d4a3a9c33180130d0635ca00fc5eb1c92390c7268e4b003a39440958049002635740b085bf05e20c043728e04803b0004722863b0f9a04bc702401b80323812008c5f10019003e00685f10022003400d80c900a63d0400f80231e56007468187cd01321afc7a482f1001d007e029801f0c92340a00fc053008a27c403c401d8002014c0228f411832305479e85f50362020c25784b3096e0234743803f060210f448c822904b2095c2f581db03c20d4c29c82690d0e3cfc22083d10cc9006e008800d00a63d0400d81550046297200dc00107be004400680531e82006c681905b145e05b41a4401b8002014c79e804300323a1c29f80ee8023003428a805301c1003600680b71d7e1454068400d8002003477280010a2a0f74779400d802200347718a190071004628a800d0022194400c8cf08023000401c800d003600740088370803b000400e803d007207e40718467133216242b785af0cbe07fc48c401b819a038c298904f0d7900361ef8039001a033429f83dd115a2a8a006c04302a1002e00d8067001a009400580bd0a62007c8278028801b009400585ef008a09440ba800c80171fec0058025007e02fa012c00b0b72029a00fc001003e032c01285151e790096000800b032d007e000800b1eae007c2f78f3c803f010c1ce817501f9002e0ba800b0c36009c01580850049002e00f800b00220712005c00b049e007a005c00b0be606c2005c00b005a1a4c08789231c0500b60ef8945132a13941a7843b094627fc29883f507fa18ac3148689097a05f430080608017000400f802f1a0e002c016402f800200644918e8a804f006c0ba839d13ae009c3a5402d806a1d2a015c09d1d0d009e02180c68037006c53580cb003e14540ba89d7004d003e0078e86804f05ec7438025800600d4046401b803e05540ba89d714d6006c07280ca803f007c2f78f3103be2a8407d401f803e17bc0c78a211542018200fc17b003217bc74781df0be626f40d8401b80023cb400d8045003e17bc7ab859f0181007e000804502ea275c04981a48037))) (q (ReplayFast.packedGroup 3 0x3a8c88180191a490076000801f003a3dda00fc001018a00547da85eb1c8a03c47d6401d8002004c0028faf1b82014469180191d42431c7d8825107be17ac2fa80a1002a3edc075805c800b17ac002801d1f4203147d4801501e2390a00ec5eb000a0074062801506e6027a00ec0010bd600140628fad1f6a03c436b40058bea00142f580151c6a3de400080651eed001600a85eb000a390c0008f9f08de0d3a002c001003e00142f5808f003a0dcc7d6800106e6288458a91451a46135c21d866d003215fc2b783fa803b004c7238e491c9a357400e803b0006394451f9145087627e200fc001000a18fc2f5801f0026) (q (ReplayFast.packedGroup 2 0xe001800b0001000e05b81750003000c2fb80030042000c05580070002000c05580051d8a019409640058bd2000e007800d000a17d4001801300121f7409840038bea004c0048003000200d401d80170032330a002c00f001a00442f58015003a001400d871702ad006e0218003003e019400d8a3e803f) (ReplayFast.packedGroup 0 0x18a090001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36182 : (runProg 6 (evenMask 217) (s36182,get4 s36182 0) p36182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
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
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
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
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h35 h50 h51 h53 h57 h67 h74 h85 h99 h114
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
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
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s36182 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,Z7828,(R u1 Z4 1)⟩,⟨(R u21 Z1149 21),Z5522,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1927,Z6382,Z1927,Z1927⟩,⟨Z2647,Z7293,Z2647,Z2647⟩⟩,⟨⟨(R u67 Z343 67),Z4900,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u74 Z1343 74),Z5728,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2047 48),Z6632,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z7409,Z2946,Z2946⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5183,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨(R u21 Z1483 21),Z5864,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2239 u99 99),Z6960,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7546,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5373,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1645 96),Z6162,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z7081,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,Z7695,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4760,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1198 u85 85),Z5565,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1959,Z6419,Z1959,Z1959⟩,⟨Z2750,Z7319,Z2750,Z2750⟩⟩,⟨⟨Z403,Z5001,Z403,Z403⟩,⟨Z1378,Z5765,Z1378,Z1378⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6684,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2991,Z7446,Z2991,Z2991⟩⟩,⟨⟨(R Z697 u10 10),Z5233,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1517 u85 85),Z6040,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2275 112),Z6993,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3206,Z7562,Z3206,Z3206⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5401,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1725,Z6268,Z1725,Z1725⟩,⟨(R u48 Z2405 48),Z7101,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3575,Z7742,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4805,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1236 96),Z5622,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1981,Z6512,Z1981,Z1981⟩,⟨Z2795,Z7352,Z2795,Z2795⟩⟩,⟨⟨Z531,Z5065,Z531,Z531⟩,⟨Z1407,Z5788,Z1407,Z1407⟩,⟨Z2165,Z6893,Z2165,Z2165⟩,⟨Z3044,Z7493,Z3044,Z3044⟩⟩,⟨⟨Z741,Z5269,Z741,Z741⟩,⟨(R u96 Z1556 96),Z6086,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,Z7020,Z2314,Z2314⟩,⟨Z3251,Z7592,Z3251,Z3251⟩⟩,⟨⟨(R Z1039 u68 68),Z5453,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z6318,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2457 48),Z7130,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3684,Z7758,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4854,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5686,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2013,Z6554,Z2013,Z2013⟩,⟨Z2840,Z7384,Z2840,Z2840⟩⟩,⟨⟨(R u4 Z574 4),Z5137,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u96 Z1445 96),Z5830,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2201,Z6936,Z2201,Z2201⟩,⟨Z3087,Z7521,Z3087,Z3087⟩⟩,⟨⟨Z775,Z5310,Z775,Z775⟩,⟨(R u96 Z1600 96),Z6128,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2337,Z7061,Z2337,Z2337⟩,⟨Z3333,Z7619,Z3333,Z3333⟩⟩,⟨⟨(R u21 Z1104 21),Z5480,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1873,Z6346,Z1873,Z1873⟩,⟨(R u112 Z2485 112),Z7154,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3829,Z7803,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,Z7841,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u21 Z1161 21),Z5534,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1934,Z6392,Z1934,Z1934⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7304,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z353,Z4910,Z353,Z353⟩,⟨(R u74 Z1353 74),Z5743,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2061 112),Z6648,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,Z7415,Z2965,Z2965⟩⟩,⟨⟨Z654,Z5189,Z654,Z654⟩,⟨Z1489,Z5869,Z1489,Z1489⟩,⟨(R u48 Z2247 48),Z6965,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,Z7550,Z3158,Z3158⟩⟩,⟨⟨(R u114 Z924 114),Z5377,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u96 Z1649 96),Z6236,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z7087,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3460,Z7707,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4773,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u32 Z1206 32),Z5579,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1968,Z6426,Z1968,Z1968⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7325,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 Z498 74),Z5015,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1385,Z5770,Z1385,Z1385⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6696,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3005,Z7452,Z3005,Z3005⟩⟩,⟨⟨Z705,Z5248,Z705,Z705⟩,⟨(R u32 Z1522 32),Z6048,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6997,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,Z7566,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z995 4),Z5413,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z6282,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2411 48),Z7105,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3595,Z7746,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z261,Z4815,Z261,Z261⟩,⟨(R u96 Z1244 96),Z5634,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u35 Z1989 35),Z6528,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7357,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u67 Z543 67),Z5078,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1414 32),Z5795,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2171 74),Z6898,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7497,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z747,Z5283,Z747,Z747⟩,⟨(R u96 Z1561 96),Z6098,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2319,Z7026,Z2319,Z2319⟩,⟨Z3260,Z7596,Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1045 21),Z5459,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u35 (R u4 Z1822 4) 35),Z6323,(R u35 (R u4 Z1822 4) 35),(R u35 (R u4 Z1822 4) 35)⟩,⟨(R u112 Z2473 112),Z7134,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3719,Z7762,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z308,Z4858,Z308,Z308⟩,⟨Z1311,Z5703,Z1311,Z1311⟩,⟨Z2023,Z6564,Z2023,Z2023⟩,⟨Z2864,Z7392,Z2864,Z2864⟩⟩,⟨⟨(R Z616 u68 68),Z5142,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1452 96),Z5836,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u35 Z2206 35),Z6943,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3105,Z7526,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5323,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),Z6138,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,Z7065,Z2341,Z2341⟩,⟨Z3341,Z7624,Z3341,Z3341⟩⟩,⟨⟨Z1133,Z5490,Z1133,Z1133⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6351,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u114 (R u113 Z2551 113) 114),Z7158,(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,⟨Z3858,Z7807,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4739,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1181,Z5539,Z1181,Z1181⟩,⟨Z1950,Z6405,Z1950,Z1950⟩,⟨Z2671,Z7310,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z360 4),Z4931,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1364,Z5748,Z1364,Z1364⟩,⟨(R u112 Z2070 112),Z6660,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7419,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z668 u69 69),Z5211,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1504,Z5879,Z1504,Z1504⟩,⟨(R u48 Z2254 48),Z6970,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3167,Z7554,Z3167,Z3167⟩⟩,⟨⟨Z941,Z5386,Z941,Z941⟩,⟨(R u96 Z1653 96),Z6241,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z7091,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3467,Z7712,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4779,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1215 32),Z5585,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1972,Z6436,Z1972,Z1972⟩,⟨(R u114 Z2773 114),Z7329,(R u114 Z2773 114),(R u114 Z2773 114)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5049,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1395,Z5775,Z1395,Z1395⟩,⟨Z2138,Z6710,Z2138,Z2138⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7465,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z721,Z5258,Z721,Z721⟩,⟨(R u32 Z1532 32),Z6062,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z7009,Z2295,Z2295⟩,⟨Z3228,Z7583,Z3228,Z3228⟩⟩,⟨⟨(R u4 Z1005 4),Z5417,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u114 Z1750 114),Z6294,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u112 Z2431 112),Z7121,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3616,Z7750,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z270 u134 134),Z4824,(R Z270 u134 134),(R Z270 u134 134)⟩,⟨Z1254,Z5658,Z1254,Z1254⟩,⟨Z1993,Z6540,Z1993,Z1993⟩,⟨Z2821,Z7361,Z2821,Z2821⟩⟩,⟨⟨(R u67 Z547 67),Z5097,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1424 32),Z5803,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2180 74),Z6919,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3060,Z7512,Z3060,Z3060⟩⟩,⟨⟨Z762,Z5293,Z762,Z762⟩,⟨(R u32 Z1576 32),Z6113,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,Z7031,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7608,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5463,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨(R u4 Z1837 4),Z6330,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u112 Z2477 112),Z7146,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3759,Z7767,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z320,Z4867,Z320,Z320⟩,⟨(R Z1330 u10 10),Z5708,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2028 u99 99),Z6608,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2869,Z7400,Z2869,Z2869⟩⟩,⟨⟨Z622,Z5146,Z622,Z622⟩,⟨Z1466,Z5847,Z1466,Z1466⟩,⟨Z2219,Z6951,Z2219,Z2219⟩,⟨Z3121,Z7530,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5335,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1627 32),Z6144,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2345,Z7071,Z2345,Z2345⟩,⟨Z3395,Z7631,Z3395,Z3395⟩⟩,⟨⟨Z1141,Z5497,Z1141,Z1141⟩,⟨Z1899,Z6362,Z1899,Z1899⟩,⟨(R u114 (R u113 Z2555 113) 114),Z7162,(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3862,Z7816,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z4751,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1194,Z5547,Z1194,Z1194⟩,⟨Z1955,Z6411,Z1955,Z1955⟩,⟨(R Z2679 u115 115),Z7315,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z382,Z4955,Z382,Z382⟩,⟨Z1373,Z5752,Z1373,Z1373⟩,⟨(R u112 Z2076 112),Z6672,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u114 Z2987 114),Z7436,(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨Z680,Z5219,Z680,Z680⟩,⟨(R Z1513 u85 85),Z5942,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2261 48),Z6986,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,Z7558,Z3182,Z3182⟩⟩,⟨⟨Z967,Z5393,Z967,Z967⟩,⟨(R u96 Z1657 96),Z6253,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),Z7096,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3563,Z7719,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4791,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z5603,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1976,Z6446,Z1976,Z1976⟩,⟨(R u114 Z2779 114),Z7346,(R u114 Z2779 114),(R u114 Z2779 114)⟩⟩,⟨⟨Z512,Z5056,Z512,Z512⟩,⟨Z1401,Z5784,Z1401,Z1401⟩,⟨Z2144,Z6887,Z2144,Z2144⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7470,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z737,Z5264,Z737,Z737⟩,⟨(R u96 Z1546 96),Z6076,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,Z7016,Z2308,Z2308⟩,⟨Z3236,Z7587,Z3236,Z3236⟩⟩,⟨⟨Z1022,Z5427,Z1022,Z1022⟩,⟨(R u35 Z1770 35),Z6306,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2435 112),Z7125,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3620,Z7754,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z289,Z4849,Z289,Z289⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5662,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1997,Z6548,Z1997,Z1997⟩,⟨(R (R Z2835 u115 115) u117 117),Z7374,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z557,Z5110,Z557,Z557⟩,⟨(R u32 Z1431 32),Z5814,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u35 Z2191 35),Z6927,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3078,Z7517,Z3078,Z3078⟩⟩,⟨⟨Z771,Z5305,Z771,Z771⟩,⟨(R u32 Z1580 32),Z6117,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,Z7055,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7614,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u21 Z1096 21),Z5475,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1868 u68 68) u99 99),Z6338,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u112 Z2481 112),Z7150,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3763,Z7799,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4875,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1338,Z5715,Z1338,Z1338⟩,⟨(R u48 Z2039 48),Z6621,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2888,Z7405,Z2888,Z2888⟩⟩,⟨⟨Z632,Z5160,Z632,Z632⟩,⟨(R u21 Z1477 21),Z5851,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2231,Z6955,Z2231,Z2231⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7542,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z897,Z5363,Z897,Z897⟩,⟨(R u32 Z1636 32),Z6152,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2352 48),Z7076,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3437,Z7691,Z3437,Z3437⟩⟩,⟨⟨(R Z1145 u85 85),Z5506,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6373,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u114 Z2574 114),Z7167,(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3874,Z7822,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z3880,Z7834,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R u21 Z1151 21),Z5526,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1929,Z6384,Z1929,Z1929⟩,⟨Z2648,Z7294,Z2648,Z2648⟩⟩,⟨⟨(R u67 Z344 67),Z4902,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u74 Z1347 74),Z5731,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2048 48),Z6636,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,Z7410,Z2958,Z2958⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5184,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨(R u21 Z1484 21),Z5865,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2240 u99 99),Z6961,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3155 u117 117),Z7547,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5374,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1646 96),Z6164,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z7082,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,Z7696,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4762,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1199,Z5568,Z1199,Z1199⟩,⟨Z1960,Z6422,Z1960,Z1960⟩,⟨Z2754,Z7321,Z2754,Z2754⟩⟩,⟨⟨(R Z404 u68 68),Z5007,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1380,Z5766,Z1380,Z1380⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6686,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u114 Z2992 114),Z7447,(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨(R u74 Z702 74),Z5236,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1518 u85 85),Z6042,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2279 112),Z6994,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3207,Z7563,Z3207,Z3207⟩⟩,⟨⟨Z989,Z5404,Z989,Z989⟩,⟨Z1727,Z6274,Z1727,Z1727⟩,⟨(R u48 Z2407 48),Z7102,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3589,Z7743,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4807,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1238 96),Z5624,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u35 Z1983 35),Z6516,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2796,Z7354,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5068,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1408,Z5792,Z1408,Z1408⟩,⟨(R u74 Z2166 74),Z6894,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3046 u115 115) u121 121),Z7494,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z742,Z5272,Z742,Z742⟩,⟨(R u96 Z1557 96),Z6088,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,Z7022,Z2315,Z2315⟩,⟨Z3252,Z7593,Z3252,Z3252⟩⟩,⟨⟨(R Z1040 u68 68),Z5455,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z6320,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2461 48),Z7131,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3708,Z7759,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4855,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5692,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2017,Z6556,Z2017,Z2017⟩,⟨Z2841,Z7385,Z2841,Z2841⟩⟩,⟨⟨(R Z588 u10 10),Z5138,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1446 96),Z5832,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u35 Z2203 35),Z6939,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3101,Z7523,Z3101,Z3101⟩⟩,⟨⟨Z777,Z5311,Z777,Z777⟩,⟨(R u96 Z1601 96),Z6129,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z7062,Z2338,Z2338⟩,⟨Z3335,Z7620,Z3335,Z3335⟩⟩,⟨⟨(R u21 Z1105 21),Z5484,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1875,Z6348,Z1875,Z1875⟩,⟨(R u112 Z2487 112),Z7155,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3830,Z7804,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3885,Z7846,(R u1 Z41 1)⟩,⟨(R u21 Z1164 21),Z5536,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1943,Z6396,Z1943,Z1943⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7306,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u4 Z354 4),Z4916,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1355,Z5744,Z1355,Z1355⟩,⟨(R u112 Z2064 112),Z6652,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7416,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z660,Z5191,Z660,Z660⟩,⟨Z1498,Z5870,Z1498,Z1498⟩,⟨(R u48 Z2248 48),Z6966,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3163,Z7551,Z3163,Z3163⟩⟩,⟨⟨(R u114 Z927 114),Z5380,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u96 Z1650 96),Z6237,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),Z7088,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3462,Z7709,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4774,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u32 Z1209 32),Z5580,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1969,Z6427,Z1969,Z1969⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7326,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 Z501 74),Z5020,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1388,Z5771,Z1388,Z1388⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6700,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3006,Z7461,Z3006,Z3006⟩⟩,⟨⟨Z706,Z5253,Z706,Z706⟩,⟨(R u32 Z1523 32),Z6050,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z6998,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,Z7578,Z3222,Z3222⟩⟩,⟨⟨Z996,Z5414,Z996,Z996⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z6284,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2428 112),Z7106,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3596,Z7747,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z262,Z4816,Z262,Z262⟩,⟨(R u96 Z1245 96),Z5649,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u35 Z1990 35),Z6530,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7358,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z544,Z5083,Z544,Z544⟩,⟨(R u32 Z1418 32),Z5798,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2172 74),Z6899,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7498,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z748,Z5284,Z748,Z748⟩,⟨(R u32 Z1573 32),Z6108,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,Z7028,Z2326,Z2326⟩,⟨Z3261,Z7605,Z3261,Z3261⟩⟩,⟨⟨(R u21 Z1050 21),Z5460,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u35 Z1824 35),Z6324,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u112 Z2474 112),Z7135,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3733,Z7764,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z309,Z4860,Z309,Z309⟩,⟨Z1312,Z5704,Z1312,Z1312⟩,⟨(R Z2024 u99 99),Z6566,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2865,Z7394,Z2865,Z2865⟩⟩,⟨⟨Z618,Z5143,Z618,Z618⟩,⟨(R u96 Z1456 96),Z5837,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u35 Z2209 35),Z6946,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3108,Z7527,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5324,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z6140,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,Z7066,Z2342,Z2342⟩,⟨Z3392,Z7626,Z3392,Z3392⟩⟩,⟨⟨Z1137,Z5492,Z1137,Z1137⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z6357,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨(R u114 (R u113 Z2552 113) 114),Z7159,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3859,Z7809,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4740,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1184,Z5540,Z1184,Z1184⟩,⟨Z1951,Z6408,Z1951,Z1951⟩,⟨Z2672,Z7312,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z366 4),Z4932,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1369,Z5749,Z1369,Z1369⟩,⟨(R u112 Z2071 112),Z6664,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,Z7420,Z2984,Z2984⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5212,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1505,Z5895,Z1505,Z1505⟩,⟨(R u48 Z2255 48),Z6982,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3175,Z7555,Z3175,Z3175⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5387,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1654 96),Z6244,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z7092,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3533,Z7713,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4782,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1216 32),Z5586,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1973,Z6440,Z1973,Z1973⟩,⟨Z2774,Z7331,Z2774,Z2774⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5050,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1397,Z5776,Z1397,Z1397⟩,⟨Z2139,Z6712,Z2139,Z2139⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7466,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z724,Z5260,Z724,Z724⟩,⟨(R u32 Z1533 32),Z6064,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2300,Z7010,Z2300,Z2300⟩,⟨Z3233,Z7584,Z3233,Z3233⟩⟩,⟨⟨Z1016,Z5420,Z1016,Z1016⟩,⟨(R u114 Z1752 114),Z6296,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u112 Z2432 112),Z7122,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3617,Z7751,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z272 u134 134),Z4827,(R Z272 u134 134),(R Z272 u134 134)⟩,⟨Z1255,Z5659,Z1255,Z1255⟩,⟨(R u35 Z1994 35),Z6542,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨Z2822,Z7370,Z2822,Z2822⟩⟩,⟨⟨Z548,Z5104,Z548,Z548⟩,⟨(R u32 Z1425 32),Z5811,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2182 74),Z6922,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3061,Z7514,Z3061,Z3061⟩⟩,⟨⟨Z763,Z5298,Z763,Z763⟩,⟨(R u32 Z1577 32),Z6114,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2330,Z7032,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7609,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5464,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1865 u99 99),Z6332,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2478 112),Z7147,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3760,Z7768,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u135 135),Z4868,(R (R Z321 u3 3) u135 135),(R (R Z321 u3 3) u135 135)⟩,⟨(R Z1333 u10 10),Z5712,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2029 u99 99),Z6612,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2870,Z7401,Z2870,Z2870⟩⟩,⟨⟨Z626,Z5147,Z626,Z626⟩,⟨(R u21 Z1471 21),Z5848,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2225,Z6952,Z2225,Z2225⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7539,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5336,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),Z6146,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),Z7072,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,Z7632,Z3397,Z3397⟩⟩,⟨⟨(R Z1142 u85 85),Z5498,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6364,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u114 (R u113 Z2556 113) 114),Z7163,(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,⟨Z3863,Z7818,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z4753,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1195 u85 85),Z5550,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1956,Z6412,Z1956,Z1956⟩,⟨Z2734,Z7316,Z2734,Z2734⟩⟩,⟨⟨Z383,Z4960,Z383,Z383⟩,⟨Z1374,Z5757,Z1374,Z1374⟩,⟨Z2083,Z6674,Z2083,Z2083⟩,⟨Z2988,Z7437,Z2988,Z2988⟩⟩,⟨⟨(R Z693 u10 10),Z5224,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1514 u85 85),Z6030,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2269 112),Z6987,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3184,Z7559,Z3184,Z3184⟩⟩,⟨⟨(R u67 Z968 67),Z5394,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1658 96),Z6254,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),Z7097,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3564,Z7720,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4799,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1229 96),Z5607,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,Z6494,Z1977,Z1977⟩,⟨Z2780,Z7347,Z2780,Z2780⟩⟩,⟨⟨Z518,Z5058,Z518,Z518⟩,⟨Z1402,Z5785,Z1402,Z1402⟩,⟨(R Z2159 u10 10),Z6888,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3031,Z7476,Z3031,Z3031⟩⟩,⟨⟨Z738,Z5265,Z738,Z738⟩,⟨(R u96 Z1547 96),Z6078,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,Z7017,Z2311,Z2311⟩,⟨Z3248,Z7589,Z3248,Z3248⟩⟩,⟨⟨(R Z1036 u68 68),Z5429,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z6308,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),Z7126,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3672,Z7755,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z293,Z4850,Z293,Z293⟩,⟨Z1281,Z5670,Z1281,Z1281⟩,⟨Z2001,Z6550,Z2001,Z2001⟩,⟨(R (R Z2836 u115 115) u117 117),Z7376,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R u67 Z558 67),Z5122,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1432 32),Z5815,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2192,Z6929,Z2192,Z2192⟩,⟨Z3080,Z7518,Z3080,Z3080⟩⟩,⟨⟨Z772,Z5306,Z772,Z772⟩,⟨(R u32 Z1581 32),Z6118,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2334,Z7057,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7615,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u21 Z1099 21),Z5476,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1869 u68 68) u99 99),Z6340,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u112 Z2482 112),Z7151,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3764,Z7800,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4877,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u74 Z1339 74),Z5716,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2041 48),Z6623,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2890,Z7406,Z2890,Z2890⟩⟩,⟨⟨Z633,Z5164,Z633,Z633⟩,⟨(R u21 Z1480 21),Z5857,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2236 u99 99),Z6956,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3141,Z7543,Z3141,Z3141⟩⟩,⟨⟨Z900,Z5368,Z900,Z900⟩,⟨(R u32 Z1642 32),Z6154,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z7077,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3439,Z7692,Z3439,Z3439⟩⟩,⟨⟨(R Z1146 u85 85),Z5507,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6376,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2628,Z7168,Z2628,Z2628⟩,⟨Z3875,Z7823,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,Z7835,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u21 Z1159 21),Z5529,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1930,Z6385,Z1930,Z1930⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7297,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u67 Z345 67),Z4903,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u74 Z1349 74),Z5733,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2050 48),Z6640,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,Z7412,Z2959,Z2959⟩⟩,⟨⟨Z647,Z5185,Z647,Z647⟩,⟨Z1485,Z5866,Z1485,Z1485⟩,⟨(R Z2241 u99 99),Z6963,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7548,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z920,Z5375,Z920,Z920⟩,⟨(R u96 Z1647 96),Z6168,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z7084,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,Z7705,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4763,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1200 u85 85),Z5574,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1963,Z6424,Z1963,Z1963⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7322,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z405 u68 68),Z5010,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1382,Z5767,Z1382,Z1382⟩,⟨Z2110,Z6688,Z2110,Z2110⟩,⟨(R Z2995 u121 121),Z7448,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 Z703 74),Z5242,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1520 32),Z6044,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),Z6995,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3208,Z7564,Z3208,Z3208⟩⟩,⟨⟨(R u4 Z992 4),Z5405,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1730,Z6276,Z1730,Z1730⟩,⟨(R u48 Z2408 48),Z7103,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3591,Z7744,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z247,Z4808,Z247,Z247⟩,⟨(R u96 Z1241 96),Z5625,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u35 Z1984 35),Z6520,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2797,Z7355,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5071,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1409,Z5793,Z1409,Z1409⟩,⟨Z2167,Z6896,Z2167,Z2167⟩,⟨(R (R Z3047 u115 115) u121 121),Z7495,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z743,Z5276,Z743,Z743⟩,⟨(R u96 Z1558 96),Z6092,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2317,Z7024,Z2317,Z2317⟩,⟨Z3254,Z7594,Z3254,Z3254⟩⟩,⟨⟨(R Z1041 u68 68),Z5456,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1818,Z6321,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z7132,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3710,Z7760,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4856,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5694,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2018,Z6558,Z2018,Z2018⟩,⟨Z2852,Z7387,Z2852,Z2852⟩⟩,⟨⟨(R u74 Z594 74),Z5139,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1450 96),Z5833,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u35 Z2204 35),Z6940,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3103,Z7524,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5312,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),Z6130,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,Z7063,Z2339,Z2339⟩,⟨Z3337,Z7622,Z3337,Z3337⟩⟩,⟨⟨Z1114,Z5486,Z1114,Z1114⟩,⟨Z1880,Z6349,Z1880,Z1880⟩,⟨(R u114 (R u113 Z2549 113) 114),Z7156,(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3831,Z7805,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z5537,Z1167,Z1167⟩,⟨Z1946,Z6398,Z1946,Z1946⟩,⟨(R u114 Z2669 114),Z7307,(R u114 Z2669 114),(R u114 Z2669 114)⟩⟩,⟨⟨Z356,Z4925,Z356,Z356⟩,⟨Z1360,Z5745,Z1360,Z1360⟩,⟨(R u112 Z2065 112),Z6656,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7417,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5198,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1499,Z5871,Z1499,Z1499⟩,⟨(R u48 Z2249 48),Z6968,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3164,Z7552,Z3164,Z3164⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5381,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1651 96),Z6238,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),Z7089,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3463,Z7710,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u132 132),Z4775,(R (R u4 (R Z164 u3 3) 4) u132 132),(R (R u4 (R Z164 u3 3) 4) u132 132)⟩,⟨(R u32 Z1210 32),Z5581,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1970,Z6432,Z1970,Z1970⟩,⟨(R u114 Z2771 114),Z7327,(R u114 Z2771 114),(R u114 Z2771 114)⟩⟩,⟨⟨(R u74 Z504 74),Z5028,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1389,Z5772,Z1389,Z1389⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6704,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3009,Z7462,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z714 74),Z5256,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1530 32),Z6058,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z6999,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3225,Z7581,Z3225,Z3225⟩⟩,⟨⟨(R u4 Z999 4),Z5415,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z6288,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2429 112),Z7118,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3614,Z7748,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z263,Z4817,Z263,Z263⟩,⟨(R u96 Z1247 96),Z5651,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1991,Z6532,Z1991,Z1991⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7359,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z545,Z5091,Z545,Z545⟩,⟨(R u32 Z1419 32),Z5800,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2177 74),Z6900,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3052,Z7499,Z3052,Z3052⟩⟩,⟨⟨Z749,Z5287,Z749,Z749⟩,⟨(R u32 Z1574 32),Z6110,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,Z7029,Z2327,Z2327⟩,⟨Z3264,Z7606,Z3264,Z3264⟩⟩,⟨⟨(R u21 Z1056 21),Z5461,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u35 (R u4 Z1828 4) 35),Z6326,(R u35 (R u4 Z1828 4) 35),(R u35 (R u4 Z1828 4) 35)⟩,⟨(R u112 Z2475 112),Z7136,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3741,Z7765,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z310,Z4862,Z310,Z310⟩,⟨Z1314,Z5706,Z1314,Z1314⟩,⟨(R Z2025 u99 99),Z6568,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2866,Z7396,Z2866,Z2866⟩⟩,⟨⟨Z620,Z5144,Z620,Z620⟩,⟨(R u96 Z1457 96),Z5841,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2212,Z6948,Z2212,Z2212⟩,⟨Z3109,Z7528,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5328,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z6141,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2343,Z7068,Z2343,Z2343⟩,⟨Z3393,Z7627,Z3393,Z3393⟩⟩,⟨⟨Z1138,Z5495,Z1138,Z1138⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z6359,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R u114 (R u113 Z2553 113) 114),Z7160,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3860,Z7811,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4741,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1192,Z5541,Z1192,Z1192⟩,⟨Z1953,Z6409,Z1953,Z1953⟩,⟨Z2673,Z7313,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z372 4),Z4935,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1370,Z5750,Z1370,Z1370⟩,⟨(R u112 Z2073 112),Z6668,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,Z7422,Z2985,Z2985⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5213,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1508,Z5930,Z1508,Z1508⟩,⟨(R u48 Z2259 48),Z6984,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3177,Z7556,Z3177,Z3177⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5388,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1655 96),Z6250,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z7093,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3536,Z7714,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4787,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1218 32),Z5592,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1974,Z6442,Z1974,Z1974⟩,⟨Z2775,Z7343,Z2775,Z2775⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5053,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1399,Z5778,Z1399,Z1399⟩,⟨Z2141,Z6885,Z2141,Z2141⟩,⟨(R (R Z3022 u57 57) u187 187),Z7468,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z735,Z5262,Z735,Z735⟩,⟨(R u32 Z1534 32),Z6070,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,Z7011,Z2305,Z2305⟩,⟨Z3234,Z7585,Z3234,Z3234⟩⟩,⟨⟨Z1017,Z5423,Z1017,Z1017⟩,⟨(R u114 Z1755 114),Z6297,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u112 Z2433 112),Z7123,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3618,Z7752,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z287,Z4839,Z287,Z287⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5660,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1995 35),Z6544,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2823,Z7371,Z2823,Z2823⟩⟩,⟨⟨(R u67 Z555 67),Z5107,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1426 32),Z5812,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,Z6924,Z2183,Z2183⟩,⟨Z3075,Z7515,Z3075,Z3075⟩⟩,⟨⟨Z764,Z5303,Z764,Z764⟩,⟨(R u32 Z1578 32),Z6115,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2331,Z7035,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7611,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5467,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1866 u68 68) u99 99),Z6334,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u112 Z2479 112),Z7148,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3761,Z7797,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z4870,(R (R Z323 u3 3) u135 135),(R (R Z323 u3 3) u135 135)⟩,⟨Z1335,Z5713,Z1335,Z1335⟩,⟨(R u48 Z2032 48),Z6616,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2872,Z7403,Z2872,Z2872⟩⟩,⟨⟨Z627,Z5152,Z627,Z627⟩,⟨(R u21 Z1475 21),Z5849,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2227,Z6953,Z2227,Z2227⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7540,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z883,Z5341,Z883,Z883⟩,⟨(R u32 Z1629 32),Z6148,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),Z7074,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3433,Z7689,Z3433,Z3433⟩⟩,⟨⟨(R Z1143 u85 85),Z5503,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6370,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u114 (R u113 Z2557 113) 114),Z7164,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3864,Z7819,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z4754,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1196 u85 85),Z5555,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1957,Z6417,Z1957,Z1957⟩,⟨Z2748,Z7317,Z2748,Z2748⟩⟩,⟨⟨Z389,Z4967,Z389,Z389⟩,⟨Z1375,Z5759,Z1375,Z1375⟩,⟨Z2084,Z6676,Z2084,Z2084⟩,⟨(R u114 Z2989 114),Z7439,(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨(R Z694 u10 10),Z5225,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1515,Z6032,Z1515,Z1515⟩,⟨(R u112 Z2273 112),Z6989,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3189,Z7560,Z3189,Z3189⟩⟩,⟨⟨(R u67 Z970 67),Z5398,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1712,Z6262,Z1712,Z1712⟩,⟨(R u48 Z2403 48),Z7099,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3566,Z7721,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4802,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1232 96),Z5616,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u35 Z1978 35),Z6502,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R Z2784 u117 117),Z7348,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z519,Z5062,Z519,Z519⟩,⟨Z1404,Z5786,Z1404,Z1404⟩,⟨(R Z2162 u10 10),Z6890,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3032,Z7490,Z3032,Z3032⟩⟩,⟨⟨Z739,Z5266,Z739,Z739⟩,⟨(R u96 Z1548 96),Z6080,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z7018,Z2312,Z2312⟩,⟨Z3249,Z7590,Z3249,Z3249⟩⟩,⟨⟨Z1037,Z5430,Z1037,Z1037⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z6310,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u112 Z2437 112),Z7127,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3675,Z7756,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4852,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5671,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2006,Z6552,Z2006,Z2006⟩,⟨(R Z2838 u115 115),Z7379,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z561 u73 73),Z5127,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1440 96),Z5816,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u35 Z2197 35),Z6932,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3081,Z7519,Z3081,Z3081⟩⟩,⟨⟨Z773,Z5308,Z773,Z773⟩,⟨(R u32 Z1582 32),Z6119,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,Z7058,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7617,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u21 Z1101 21),Z5478,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1870 u68 68),Z6342,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2483 112),Z7152,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3827,Z7801,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4896,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u74 Z1341 74),Z5720,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2044 48),Z6624,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2891,Z7407,Z2891,Z2891⟩⟩,⟨⟨Z634,Z5167,Z634,Z634⟩,⟨(R u21 Z1481 21),Z5859,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R Z2237 u99 99),Z6957,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3147,Z7544,Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5371,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1643 96),Z6156,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z7078,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3451,Z7693,Z3451,Z3451⟩⟩,⟨⟨Z1147,Z5508,Z1147,Z1147⟩,⟨Z1924,Z6378,Z1924,Z1924⟩,⟨Z2645,Z7169,Z2645,Z2645⟩,⟨Z3877,Z7825,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,Z7840,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u21 Z1160 21),Z5531,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1931,Z6388,Z1931,Z1931⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7299,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z350 u69 69),Z4904,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u74 Z1350 74),Z5738,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2058 112),Z6644,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z7413,Z2962,Z2962⟩⟩,⟨⟨Z648,Z5186,Z648,Z648⟩,⟨(R u21 Z1486 21),Z5867,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2243 48),Z6964,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7549,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u114 Z922 114),Z5376,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u96 Z1648 96),Z6234,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z7085,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3458,Z7706,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4769,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u32 Z1203 32),Z5576,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1966,Z6425,Z1966,Z1966⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7324,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 Z497 74),Z5011,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1383,Z5768,Z1383,Z1383⟩,⟨(R (R Z2131 u73 73) u97 97),Z6692,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2999,Z7449,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z704 74),Z5247,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1521 32),Z6046,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),Z6996,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3210,Z7565,Z3210,Z3210⟩⟩,⟨⟨Z993,Z5411,Z993,Z993⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6280,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),Z7104,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3593,Z7745,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z258,Z4811,Z258,Z258⟩,⟨(R u96 Z1242 96),Z5628,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u35 Z1988 35),Z6524,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2807,Z7356,Z2807,Z2807⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5072,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1411,Z5794,Z1411,Z1411⟩,⟨(R u74 Z2169 74),Z6897,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3048 u121 121),Z7496,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z746,Z5280,Z746,Z746⟩,⟨(R u96 Z1560 96),Z6096,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2318,Z7025,Z2318,Z2318⟩,⟨Z3255,Z7595,Z3255,Z3255⟩⟩,⟨⟨(R u21 Z1044 21),Z5458,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u35 Z1821 35),Z6322,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2472 112),Z7133,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3716,Z7761,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z300,Z4857,Z300,Z300⟩,⟨Z1307,Z5700,Z1307,Z1307⟩,⟨Z2019,Z6560,Z2019,Z2019⟩,⟨Z2853,Z7388,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z595 74),Z5140,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1451 96),Z5834,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2205,Z6941,Z2205,Z2205⟩,⟨Z3104,Z7525,Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5322,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),Z6132,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,Z7064,Z2340,Z2340⟩,⟨Z3339,Z7623,Z3339,Z3339⟩⟩,⟨⟨Z1121,Z5487,Z1121,Z1121⟩,⟨Z1886,Z6350,Z1886,Z1886⟩,⟨(R u114 (R u113 Z2550 113) 114),Z7157,(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3832,Z7806,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4736,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1173,Z5538,Z1173,Z1173⟩,⟨Z1948,Z6400,Z1948,Z1948⟩,⟨(R u114 Z2670 114),Z7309,(R u114 Z2670 114),(R u114 Z2670 114)⟩⟩,⟨⟨(R u4 Z359 4),Z4926,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1362,Z5746,Z1362,Z1362⟩,⟨(R u112 Z2067 112),Z6658,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7418,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5203,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1502,Z5872,Z1502,Z1502⟩,⟨(R u48 Z2253 48),Z6969,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3165,Z7553,Z3165,Z3165⟩⟩,⟨⟨Z936,Z5382,Z936,Z936⟩,⟨(R u96 Z1652 96),Z6239,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z7090,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,Z7711,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u132 132),Z4778,(R (R u4 (R Z165 u3 3) 4) u132 132),(R (R u4 (R Z165 u3 3) 4) u132 132)⟩,⟨(R u32 Z1212 32),Z5582,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1971,Z6433,Z1971,Z1971⟩,⟨(R u114 Z2772 114),Z7328,(R u114 Z2772 114),(R u114 Z2772 114)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5030,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1390,Z5773,Z1390,Z1390⟩,⟨Z2136,Z6708,Z2136,Z2136⟩,⟨Z3018,Z7463,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z715 74),Z5257,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1531 32),Z6061,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2292,Z7000,Z2292,Z2292⟩,⟨Z3226,Z7582,Z3226,Z3226⟩⟩,⟨⟨Z1002,Z5416,Z1002,Z1002⟩,⟨Z1749,Z6290,Z1749,Z1749⟩,⟨(R u112 Z2430 112),Z7120,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3615,Z7749,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z267,Z4820,Z267,Z267⟩,⟨Z1250,Z5657,Z1250,Z1250⟩,⟨Z1992,Z6538,Z1992,Z1992⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7360,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u67 Z546 67),Z5093,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1420 32),Z5801,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2178 74),Z6918,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3054,Z7500,Z3054,Z3054⟩⟩,⟨⟨Z761,Z5290,Z761,Z761⟩,⟨(R u32 Z1575 32),Z6112,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,Z7030,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7607,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5462,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u4 Z1834 4),Z6328,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u112 Z2476 112),Z7145,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3758,Z7766,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z315,Z4863,Z315,Z315⟩,⟨Z1316,Z5707,Z1316,Z1316⟩,⟨(R Z2026 u99 99),Z6606,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2867,Z7398,Z2867,Z2867⟩⟩,⟨⟨Z621,Z5145,Z621,Z621⟩,⟨(R u96 Z1458 96),Z5845,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2218,Z6949,Z2218,Z2218⟩,⟨Z3115,Z7529,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5330,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z6142,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2344,Z7069,Z2344,Z2344⟩,⟨Z3394,Z7630,Z3394,Z3394⟩⟩,⟨⟨Z1140,Z5496,Z1140,Z1140⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z6360,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R u114 (R u113 Z2554 113) 114),Z7161,(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,⟨Z3861,Z7815,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),Z4745,(R (R (R u67 Z139 67) u68 68) u99 99),(R (R (R u67 Z139 67) u68 68) u99 99)⟩,⟨Z1193,Z5543,Z1193,Z1193⟩,⟨Z1954,Z6410,Z1954,Z1954⟩,⟨Z2674,Z7314,Z2674,Z2674⟩⟩,⟨⟨Z377,Z4944,Z377,Z377⟩,⟨Z1371,Z5751,Z1371,Z1371⟩,⟨(R u112 Z2074 112),Z6670,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u114 Z2986 114),Z7434,(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨Z671,Z5217,Z671,Z671⟩,⟨Z1511,Z5934,Z1511,Z1511⟩,⟨(R u48 Z2260 48),Z6985,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3181,Z7557,Z3181,Z3181⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5389,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1656 96),Z6252,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),Z7094,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3540,Z7718,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4789,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1219 32),Z5597,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1975,Z6444,Z1975,Z1975⟩,⟨Z2776,Z7345,Z2776,Z2776⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5055,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1400,Z5783,Z1400,Z1400⟩,⟨Z2142,Z6886,Z2142,Z2142⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7469,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z736,Z5263,Z736,Z736⟩,⟨(R u32 Z1535 32),Z6074,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2306,Z7013,Z2306,Z2306⟩,⟨Z3235,Z7586,Z3235,Z3235⟩⟩,⟨⟨Z1019,Z5425,Z1019,Z1019⟩,⟨(R (R Z1760 u66 66) u97 97),Z6298,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2434 112),Z7124,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3619,Z7753,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z288,Z4848,Z288,Z288⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5661,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1996 35),Z6546,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7373,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u67 Z556 67),Z5109,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1430 32),Z5813,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6926,Z2189,Z2189⟩,⟨Z3077,Z7516,Z3077,Z3077⟩⟩,⟨⟨Z765,Z5304,Z765,Z765⟩,⟨(R u32 Z1579 32),Z6116,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,Z7054,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7613,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1095,Z5473,Z1095,Z1095⟩,⟨(R (R Z1867 u68 68) u99 99),Z6336,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u112 Z2480 112),Z7149,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3762,Z7798,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z4874,(R (R Z326 u3 3) u135 135),(R (R Z326 u3 3) u135 135)⟩,⟨(R u74 Z1336 74),Z5714,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2038 48),Z6620,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2876,Z7404,Z2876,Z2876⟩⟩,⟨⟨Z628,Z5156,Z628,Z628⟩,⟨Z1476,Z5850,Z1476,Z1476⟩,⟨Z2228,Z6954,Z2228,Z2228⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7541,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z894,Z5362,Z894,Z894⟩,⟨(R u32 Z1631 32),Z6150,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2351 48),Z7075,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3434,Z7690,Z3434,Z3434⟩⟩,⟨⟨(R Z1144 u85 85),Z5505,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6372,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u114 (R u113 Z2558 113) 114),Z7165,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,⟨Z3873,Z7821,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z4757,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1197 u85 85),Z5564,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1958,Z6418,Z1958,Z1958⟩,⟨Z2749,Z7318,Z2749,Z2749⟩⟩,⟨⟨Z395,Z4968,Z395,Z395⟩,⟨Z1376,Z5764,Z1376,Z1376⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6680,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u114 Z2990 114),Z7445,(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨Z695,Z5230,Z695,Z695⟩,⟨(R Z1516 u85 85),Z6038,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2274 112),Z6991,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3205,Z7561,Z3205,Z3205⟩⟩,⟨⟨(R u67 Z979 67),Z5400,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1723,Z6264,Z1723,Z1723⟩,⟨(R u48 Z2404 48),Z7100,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3572,Z7741,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4804,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1235 96),Z5621,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1980,Z6506,Z1980,Z1980⟩,⟨Z2787,Z7350,Z2787,Z2787⟩⟩,⟨⟨Z522,Z5064,Z522,Z522⟩,⟨Z1406,Z5787,Z1406,Z1406⟩,⟨Z2164,Z6891,Z2164,Z2164⟩,⟨Z3035,Z7491,Z3035,Z3035⟩⟩,⟨⟨Z740,Z5267,Z740,Z740⟩,⟨(R u96 Z1549 96),Z6084,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,Z7019,Z2313,Z2313⟩,⟨Z3250,Z7591,Z3250,Z3250⟩⟩,⟨⟨(R Z1038 u68 68),Z5432,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z6312,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2456 48),Z7129,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3677,Z7757,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4853,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5679,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2007,Z6553,Z2007,Z2007⟩,⟨(R (R Z2839 u115 115) u117 117),Z7383,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z565,Z5133,Z565,Z565⟩,⟨(R u96 Z1444 96),Z5819,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u35 Z2200 35),Z6933,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3086,Z7520,Z3086,Z3086⟩⟩,⟨⟨Z774,Z5309,Z774,Z774⟩,⟨(R u96 Z1599 96),Z6126,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2336,Z7060,Z2336,Z2336⟩,⟨Z3331,Z7618,Z3331,Z3331⟩⟩,⟨⟨(R u21 Z1102 21),Z5479,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1871,Z6344,Z1871,Z1871⟩,⟨(R u112 Z2484 112),Z7153,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3828,Z7802,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z336,Z4897,Z336,Z336⟩,⟨Z1342,Z5727,Z1342,Z1342⟩,⟨(R u48 Z2045 48),Z6628,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2892,Z7408,Z2892,Z2892⟩⟩,⟨⟨Z638,Z5173,Z638,Z638⟩,⟨Z1482,Z5861,Z1482,Z1482⟩,⟨Z2238,Z6958,Z2238,Z2238⟩,⟨(R (R Z3152 u117 117) u121 121),Z7545,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5372,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),Z6160,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z7079,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,Z7694,Z3452,Z3452⟩⟩,⟨⟨Z1148,Z5521,Z1148,Z1148⟩,⟨Z1925,Z6380,Z1925,Z1925⟩,⟨Z2646,Z7171,Z2646,Z2646⟩,⟨Z3878,Z7826,Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36182 ok36182)
