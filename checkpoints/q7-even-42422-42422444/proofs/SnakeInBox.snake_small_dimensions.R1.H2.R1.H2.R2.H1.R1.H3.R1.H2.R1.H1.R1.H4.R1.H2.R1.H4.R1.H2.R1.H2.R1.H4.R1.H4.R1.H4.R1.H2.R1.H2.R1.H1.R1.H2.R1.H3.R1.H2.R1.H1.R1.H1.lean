import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s36329 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3342663) (lf 7305793449980110340134) (lf 1106053)) (node (lf 8560118009301034123428) (lf 9372080982320913285148) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147913) (lf 141302814277652) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 90169483231246) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 3187075) (lf 9076743951245441122378) (lf 95117487743109)) (node (lf 7583703081) (lf 8855364989270316662824) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 1157540566109143108) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523702319) (lf 882790193923571732) (lf 8523702319) (lf 8523702319))) (node (node (lf 5704491029) (lf 6420223621556246741008) (lf 5704491029) (lf 5704491029)) (node (lf 103916399583387) (lf 9372026949020989390894) (lf 103916399583387) (lf 103916399583387)) (node (lf 1098999269854716114) (lf 135249057988616) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445145505848) (lf 127554355527716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270361) (lf 9371909843336049639448) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 9298239993616737894484) (lf 2105535) (lf 2105535)) (node (lf 8389369941) (lf 90169349013516) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 9076545766473557393434) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 9076897053841562697766) (lf 13355786375)) (node (lf 102266125508746) (lf 8043600158137004769310) (lf 102266125508746) (lf 102266125508746)) (node (lf 12175328519692063703115) (lf 17248878696) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1908841) (lf 7748326143371455447054) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 963877533110681628) (lf 25840603766799) (lf 25840603766799)) (node (lf 1491124) (lf 9372080988917983051816) (lf 1491124) (lf 1491124)) (node (lf 5436448785) (lf 1157559258746617938) (lf 5436448785) (lf 5436448785)) (node (lf 66528306159669) (lf 1098969576328445972) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 50029859676187) (lf 8855337954478412857360) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124061) (lf 9298113876334496874550) (lf 4094124061) (lf 4094124061)) (node (lf 1108004270019068102) (lf 9076545756577952743432) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204578660539) (lf 115460130095146) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125906229469349) (lf 7822176177757792567324) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 1157532865501102088) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 8559982881516640485388) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 8560181047596826542106) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110510650499205) (lf 3178857) (lf 9076707904856236048426) (lf 110510650499205)) (node (lf 11879686285) (lf 8855392005370522796062) (lf 11879686285) (lf 11879686285)) (node (lf 12249052440094493458444) (lf 882795697723179044) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803241) (lf 1125993374860787726) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113811198828687) (lf 1080973874818842696) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639143) (lf 9371765740242601426990) (lf 12416639143) (lf 12416639143)) (node (lf 63227757764691) (lf 7748263089678137262088) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982617780) (lf 1107994367903711252) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 981886983952629915) (lf 6420169582758764707864) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9298010295745849426076) (lf 9150512912042392404040) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384921) (lf 8560199052099731406856) (lf 14564384921) (lf 14564384921)) (node (lf 16980549853) (lf 135253218738246) (lf 16980549853) (lf 16980549853))) (node (node (lf 96218610196615) (lf 7896026204447548293148) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834058006599) (lf 945832893064945676) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 7748398199865981878284) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 7231871364596804927524) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13624270987) (lf 3506545) (lf 8560235113882099269700) (lf 13624270987)) (node (lf 96218744414351) (lf 9297942731852075089960) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758931085) (lf 945847189870624806) (lf 13758931085) (lf 13758931085)) (node (lf 16980517037) (lf 1126034056791621646) (lf 16980517037) (lf 16980517037))) (node (node (lf 114908697059469) (lf 9297843639466133225488) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639145) (lf 9150512897748741242926) (lf 12416639145) (lf 12416639145)) (node (lf 51132995624981) (lf 882780298318872584) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204444672215) (lf 91269800181786) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8117414157133615939724) (lf 8855220865286147522584) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 9372026965513663807564) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139035) (lf 7453124193896525578252) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056881) (lf 16779231350) (lf 1056881) (lf 1056881))) (node (node (lf 89464347826477860678582280) (lf 7896134290838605381660) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8486466154191170060422) (lf 1157532865903755278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810641) (lf 9002956940865608237068) (lf 1810641) (lf 1810641)) (node (lf 3408193) (lf 9002893903664964468772) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 9076680881059448520742) (lf 1597575)) (node (lf 32438747504683) (lf 9297915704756752678942) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595131529) (lf 10805788698) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876165) (lf 108861181181966) (lf 1876165) (lf 1876165))) (node (node (lf 112711552868493) (lf 3416479) (lf 9076897073632771997770) (lf 112711552868493)) (node (lf 11879702673) (lf 7896161319033439420456) (lf 11879702673) (lf 11879702673)) (node (lf 8191291231262545068174) (lf 141304022990916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 1098962979258581012) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 7379481334988652527632) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325083) (lf 9371864822732938641460) (lf 12819325083) (lf 12819325083)) (node (lf 1761367) (lf 7231817306008113594376) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 93469628776486) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319065) (lf 9372080980121890029592) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 9298239994716249522262) (lf 2105533) (lf 2105533)) (node (lf 8389369885) (lf 108861046964236) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 7748398207562563272730) (lf 3178765) (lf 3178765)))) (node (node (node (lf 891803995215036551) (lf 3408225) (lf 7748515309948968140842) (lf 891803995215036551)) (node (lf 24741897609229) (lf 9371783745845017919518) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486246157188972619) (lf 2105594) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 66527500509225) (lf 7231862345302922264590) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1215997190170869775) (lf 954870334929666092) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 64324987297813) (lf 7822338316140471222316) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448525) (lf 1157560359734657128) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 909820588183601172) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959676955) (lf 8855364976076177129488) (lf 3959676955) (lf 3959676955)) (node (lf 8389107757) (lf 9372026953419035902006) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 8560054936911655288840) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663316666) (lf 16778608682) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1026919682631073957) (lf 9371702679952213475356) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 178126521434181) (lf 1157559253780561928) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604047) (lf 6272640659568023879692) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 1126010967852400666) (lf 3490077) (lf 3490077)))) (node (node (node (lf 6198790635083801870468) (lf 3342697) (lf 9076743933653255077930) (lf 6198790635083801870468)) (node (lf 12684992653) (lf 9298140884738121613342) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082829) (lf 1157540563961659428) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 8560181040999756775438) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600842271574581174410) (lf 963886881576763476) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16577388711) (lf 7600959373956556062766) (lf 16577388711) (lf 16577388711)) (node (lf 63228026216531) (lf 639585915219591176) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440377431) (lf 1098989367538040852) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 15944730714125) (lf 9297861658262689251352) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 8855392028460266979400) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 8560235080896750436360) (lf 16711885001) (lf 16711885001)) (node (lf 8523800671) (lf 134153975529546) (lf 8523800671) (lf 8523800671))) (node (node (lf 127005875364007) (lf 7600896313666168111132) (lf 127005875364007) (lf 127005875364007)) (node (lf 179226167328839) (lf 1157552656979132428) (lf 179226167328839) (lf 179226167328839)) (node (lf 761945) (lf 7748515293456293724172) (lf 761945) (lf 761945)) (node (lf 3162411) (lf 9002758795676143108132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7453250302387237781643) (lf 3309941) (lf 1126034060415500356) (lf 7453250302387237781643)) (node (lf 855780697969082534) (lf 8855256902879259574312) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 44535523139655) (lf 1157560355305472038) (lf 44535523139655) (lf 44535523139655)) (node (lf 15369609389) (lf 11140382740) (lf 15369609389) (lf 15369609389))) (node (node (lf 97316510998665) (lf 7379400270195359711248) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622745) (lf 8855392014166615818286) (lf 12416622745) (lf 12416622745)) (node (lf 64327135043605) (lf 1044909887320129544) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775308983) (lf 111061009776666) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550798350) (lf 8855256894083166552088) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325167) (lf 8855401038958056620110) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356811) (lf 693631310173995020) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 7305649328194964455450) (lf 2105585) (lf 2105585))) (node (node (lf 128104447402149) (lf 8043735265026314502172) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 1157552657113350158) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105561) (lf 1126027459587538956) (lf 2105561) (lf 2105561)) (node (lf 3522881) (lf 9002920925262728740900) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 11074084997) (lf 3391821) (lf 9076689888258703278118) (lf 11074084997)) (node (lf 1342130966965370923) (lf 7600842271570151194654) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8560226109437932765320) (lf 17248370730) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 134149948997646) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 3539325) (lf 9076843034835289964626) (lf 112711552966797)) (node (lf 16174686381) (lf 8855401018067335692328) (lf 16174686381) (lf 16174686381)) (node (lf 999912930287337614) (lf 1157560357452955718) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16174948529) (lf 891802890870751252) (lf 16174948529) (lf 16174948529))) (node (node (lf 101165808427144) (lf 9371729694952907980816) (lf 101165808427144) (lf 101165808427144)) (node (lf 12550758555) (lf 9150485880549023481910) (lf 12550758555) (lf 12550758555)) (node (lf 135804250415315) (lf 9002704737087451774984) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641107641) (lf 115459861659686) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1315079681447624741) (lf 6862900449926877265948) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1450145) (lf 9372063014101892137072) (lf 1450145) (lf 1450145)) (node (lf 14832853149) (lf 134149814779916) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 1125993375666094106) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 7748524317148222898218) (lf 40134926016521)) (node (lf 11879686315) (lf 8043699237328807100446) (lf 11879686315) (lf 11879686315)) (node (lf 981897982156300482) (lf 1157532866709061658) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1621361843598065704) (lf 7305658328797149446158) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113809185431691) (lf 963877534318641198) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443220149) (lf 9298122878036193493036) (lf 16443220149) (lf 16443220149)) (node (lf 14027432137) (lf 137455463571574) (lf 14027432137) (lf 14027432137)) (node (lf 13724936101522781667380) (lf 1107978974740693012) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 102815008792731) (lf 7896161305839299887120) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 7896161328929044070458) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 7453367386077380771848) (lf 8120901717) (lf 8120901717)) (node (lf 1711438235534524508) (lf 127556503011396) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 1368103) (lf 7822203199355556839452) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 1157509776025010188) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070927) (lf 7748380185467472363532) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 1126015365898977306) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7379454317793767399558) (lf 3285391) (lf 1126034058670669866) (lf 7379454317793767399558)) (node (lf 25841409253391) (lf 6715398561528040243240) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738507) (lf 137449960644644) (lf 14832738507) (lf 14832738507)) (node (lf 9150666052578913616040) (lf 9076707889463073259534) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9346855575561) (lf 5756068777307456864272) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 9371846805035894243374) (lf 8120639543) (lf 8120639543)) (node (lf 12470512453668972429395) (lf 7305550239107557474312) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 69826975260759) (lf 1098993765584617492) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 33537050976269) (lf 8043492068447412797464) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341879) (lf 9150548940839411433544) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 1126034056388968456) (lf 1794139) (lf 1794139)) (node (lf 140204578693311) (lf 134154512400466) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1035923583082487942) (lf 7822320292945868685340) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023060679) (lf 137449759145996) (lf 127008023060679) (lf 127008023060679)) (node (lf 663585) (lf 7453376395475658784780) (lf 663585) (lf 663585)) (node (lf 3326251) (lf 7453250307880231714852) (lf 3326251) (lf 3326251)))) (node (node (node (lf 42334217707533) (lf 3252619) (lf 9076707920249398837318) (lf 42334217707533)) (node (lf 855780147877691534) (lf 7600959370658021179432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5302214671) (lf 1157536166317735978) (lf 5302214671) (lf 5302214671)) (node (lf 131956697825452) (lf 13556596756) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 7674638256168252850316) (lf 8855139796094808195088) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 8855401021365870575662) (lf 16711622809) (lf 16711622809)) (node (lf 134704738771155) (lf 84671522357256) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805189939383) (lf 135250265948186) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 122608365592719) (lf 8855337958876459368472) (lf 122608365592719) (lf 122608365592719)) (node (lf 466993) (lf 9298239990318203011150) (lf 466993) (lf 466993)) (node (lf 138003407855771) (lf 891789696731086860) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 9076536759274302636058) (lf 3318163) (lf 3318163))) (node (node (lf 128104447402121) (lf 9298122869240100470812) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 1318932) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 9529622542) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227973) (lf 1126034058268016676) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 13221798021) (lf 3293523) (lf 1126010968657707046) (lf 13221798021)) (node (lf 102816082649227) (lf 9297942726354516951070) (lf 102816082649227) (lf 102816082649227)) (node (lf 1663051) (lf 14093533217) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 6125012664882062114830) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582794) (lf 3473791) (lf 1126035160866668626) (lf 7527046286980976582794)) (node (lf 8855234388183685070992) (lf 9150666016837537234984) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965263) (lf 1157559258209747018) (lf 7583965263) (lf 7583965263)) (node (lf 7986896979) (lf 765703198936973332) (lf 7986896979) (lf 7986896979))) (node (node (lf 972878685320454280) (lf 7600959357463881646096) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 9224227824150619963546) (lf 8855364996966898057270) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804116164807) (lf 7231871349203642138632) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 16778575910) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 99517413531813) (lf 9371657643955939688476) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 17248092168) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 6125012663782550487052) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 9002893898167406329882) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92918464454791) (lf 3228003) (lf 1126008769902854186) (lf 92918464454791)) (node (lf 12684992683) (lf 8855364983772758523934) (lf 12684992683) (lf 12684992683)) (node (lf 981897982089117834) (lf 1157560354500165658) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835915977) (lf 7231889366900686536718) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113811198697611) (lf 927851487487967304) (lf 113811198697611) (lf 113811198697611)) (node (lf 1098981675520925860) (lf 7600878309163263246382) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027399313) (lf 5682227753418909384712) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461493) (lf 909835981346619412) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 120409073901723) (lf 9298122862643030704144) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091061) (lf 9372026955618059157562) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 7748524298456525225992) (lf 8120901657) (lf 8120901657)) (node (lf 16980599029) (lf 111063962566726) (lf 16980599029) (lf 16980599029))) (node (node (lf 161631296618535) (lf 9371729701549977747484) (lf 161631296618535) (lf 161631296618535)) (node (lf 8412634141899923931268) (lf 1157518572118163468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 1125991175703281676) (lf 17114587351) (lf 17114587351)) (node (lf 3326245) (lf 9076897047244492931098) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11476770955) (lf 3408241) (lf 8560199085085080240196) (lf 11476770955)) (node (lf 97318524510375) (lf 7822203205952626606120) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 1157532867514368038) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980517093) (lf 9076743918260092289038) (lf 16980517093) (lf 16980517093))) (node (node (lf 82209907429036952849072136) (lf 7600743184681767469072) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 7822347324439237607470) (lf 3825541145) (lf 3825541145)) (node (lf 119860996235458) (lf 9126969352) (lf 119860996235458) (lf 119860996235458)) (node (lf 13798732086666477846614) (lf 137454523580436) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 103914386186381) (lf 7895981166252251250712) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 9298276015816687157320) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139091) (lf 5682236762817187397644) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061708849987774) (lf 135255500439656) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 22542605918217) (lf 9371846795140289593372) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044231) (lf 1157515273717448718) (lf 127008023044231) (lf 127008023044231)) (node (lf 1827025) (lf 9076689873965052117004) (lf 1827025) (lf 1827025)) (node (lf 3473723) (lf 1125993376337182756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1207006484530167821) (lf 3375481) (lf 1126015368851767366) (lf 1207006484530167821)) (node (lf 3288719377) (lf 9298059825442386935848) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 1157560355573907498) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584178255) (lf 16509747220) (lf 7584178255) (lf 7584178255))) (node (node (lf 679957) (lf 7379409277394614468624) (lf 679957) (lf 679957)) (node (lf 1414164371881811994) (lf 8855419035764380090414) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 134704738771141) (lf 108860778528776) (lf 134704738771141) (lf 134704738771141)) (node (lf 1117028512710705334) (lf 107763145932836) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 999903581619609742) (lf 7896161310237346398232) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564861) (lf 8855401042256591503444) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029609626) (lf 1098955282677137420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 7305658335394219212826) (lf 3482023) (lf 3482023))) (node (node (lf 128105521160357) (lf 9298140883638609985564) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 93469293232148) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876163) (lf 945833992576466958) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 7748398214159633039398) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 1138821) (lf 3490121) (lf 7453367402570055188518) (lf 1138821)) (node (lf 8560118009301034123400) (lf 7600815249972386922526) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 141303619682324) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 91268994875406) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 3219847) (lf 1126015369120202826) (lf 112709673787525)) (node (lf 7583703057) (lf 9150512894450206359592) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 1157552660737228868) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523472943) (lf 891797393312530452) (lf 8523472943) (lf 8523472943))) (node (node (lf 5704687637) (lf 7379454313390888255504) (lf 5704687637) (lf 5704687637)) (node (lf 138001394393259) (lf 9298276001523035996206) (lf 138001394393259) (lf 138001394393259)) (node (lf 1098997070630109380) (lf 16778330120) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955257345633878072) (lf 134151425392676) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270353) (lf 9298140881439586730008) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 9372026969911710318676) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 91268860657676) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 1125991176642805786) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 1126034058402234406) (lf 11208351879)) (node (lf 102266259726474) (lf 8855256897381701435422) (lf 102266259726474) (lf 102266259726474)) (node (lf 1486237360290627659) (lf 17248977012) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528037642313) (lf 8559982882616152113166) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789811215) (lf 963877533244899358) (lf 43432789811215) (lf 43432789811215)) (node (lf 1523892) (lf 7600842279266732589100) (lf 1523892) (lf 1523892)) (node (lf 7583965257) (lf 1157560358258262098) (lf 7583965257) (lf 7583965257)) (node (lf 64329148440629) (lf 1107976775717404692) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3959660571) (lf 7822338300747308433424) (lf 3959660571) (lf 3959660571)) (node (lf 8389107771) (lf 9371900852629469298742) (lf 8389107771) (lf 8389107771)) (node (lf 1108007568621101254) (lf 7305676339897124077576) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139654890217690) (lf 127554758180906) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 99517413499013) (lf 7895963154052764991516) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 1157533965012746248) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 9002704739286475030540) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 9002902905366661087258) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261111941) (lf 3211625) (lf 1126010968926142506) (lf 110512261111941)) (node (lf 103915460010125) (lf 8043744273325080887326) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052440094493409292) (lf 1157532867380150308) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132506789159081) (lf 7305793436785970806798) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6420178585566483398790) (lf 963882483530252364) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577405111) (lf 7600896323561772761134) (lf 16577405111) (lf 16577405111)) (node (lf 5839167571) (lf 8559919828922833928200) (lf 5839167571) (lf 5839167571)) (node (lf 1117027413064843444) (lf 137452241600532) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 981886983818403978) (lf 7822122132363240767512) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564735) (lf 9298086864632337252424) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 9002920909869565952008) (lf 14564368585) (lf 14564368585)) (node (lf 16980549821) (lf 16778838086) (lf 16980549821) (lf 16980549821))) (node (node (lf 127005338443943) (lf 8855256896282189807644) (lf 127005338443943) (lf 127005338443943)) (node (lf 1468220762757857351) (lf 945844441829752844) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778333) (lf 1125993374726569996) (lf 778333) (lf 778333)) (node (lf 3326247) (lf 7305658340891777351716) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11476885643) (lf 3539313) (lf 9076743947946906239044) (lf 11476885643)) (node (lf 105015105904783) (lf 9371729708147047514152) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832738445) (lf 1157540564095877158) (lf 14832738445) (lf 14832738445)) (node (lf 16174915757) (lf 1126035156303265806) (lf 16174915757) (lf 16174915757))) (node (node (lf 97316511015049) (lf 5829873768000938803216) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639129) (lf 9298086850338686091310) (lf 12416639129) (lf 12416639129)) (node (lf 64327135158341) (lf 891787497707831304) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672183) (lf 93468823470106) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 990895282853224588) (lf 9297942723055982067736) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292319) (lf 9372062994310682837068) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 7748272099076415275020) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 6125057707475405668378) (lf 2105599) (lf 2105599))) (node (node (lf 97318121824421) (lf 8855364982673246896156) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 1157533965415399438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105565) (lf 9076743917160580661260) (lf 2105565) (lf 2105565)) (node (lf 3440961) (lf 9076680879959936892964) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597579) (lf 3244363) (lf 1126007670122774566) (lf 1597579)) (node (lf 10994736881380318609451) (lf 6862963501421172195358) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 128107132035209) (lf 17248239642) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876133) (lf 111060204470286) (lf 1876133) (lf 1876133))) (node (node (lf 95118293049477) (lf 3441021) (lf 1126034060818153546) (lf 95118293049477)) (node (lf 16174686383) (lf 8855392010868080934952) (lf 16174686383) (lf 16174686383)) (node (lf 936862535504150670) (lf 1157536168196784198) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577380161131920359472) (lf 1107970178647539732) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10330573028833030774804) (lf 7822203192758487072784) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16845889723) (lf 9150539922645040398388) (lf 16845889723) (lf 16845889723)) (node (lf 65426781003847) (lf 7305604282303086018568) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456441) (lf 107763280150566) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319057) (lf 6198817663272125448220) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 9372026971011221946454) (lf 1515697) (lf 1515697)) (node (lf 14832853205) (lf 111060070252556) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 8560054946807259938842) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3440993) (lf 9002893906963499352106) (lf 1122313)) (node (lf 11068316686594672508940) (lf 7600959365160463040542) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 120410416455883) (lf 1157515274522755098) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098120) (lf 7453223274187839537166) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1216014783430656015) (lf 900827139535339566) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622757) (lf 8855364991469339918380) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 141304023285864) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 945849385739436052) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107160603) (lf 9150512881256066826256) (lf 6107160603) (lf 6107160603)) (node (lf 8389107741) (lf 9372062982216054931510) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 9002776794681489833992) (lf 5973401673) (lf 5973401673)) (node (lf 138555311210682) (lf 108864805060676) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1026915284316102788) (lf 7822194192156302082076) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 178126521466949) (lf 1157560353292206088) (lf 178126521466949) (lf 178126521466949)) (node (lf 6375989279) (lf 7231871351402665394188) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 8560235090792355086362) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7379382255801213173892) (lf 3162479) (lf 1126015366972719146) (lf 7379382255801213173892)) (node (lf 6936768500368374268044) (lf 9371927861033094037534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 1157552658589745188) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855486620552901755048) (lf 9076689875064563744782) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600842271574581174406) (lf 1135024766928781398) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1107989974287311014) (lf 8855337970971087274030) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6107619411) (lf 78074452492296) (lf 6107619411) (lf 6107619411)) (node (lf 69827109511255) (lf 1107996566926999572) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069845) (lf 9371648634557661675544) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341883) (lf 9150539933640156676168) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 9002956938666584981512) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002893308837950) (lf 135253487173706) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 127005875298439) (lf 8043618171436002656284) (lf 127005875298439) (lf 127005875298439)) (node (lf 118211393167559) (lf 1098955282677243916) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 9002893890470824935436) (lf 761937) (lf 761937)) (node (lf 3195179) (lf 1125991177313894436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1155085) (lf 3342709) (lf 1126035159927144516) (lf 1155085)) (node (lf 792729753094504590) (lf 9150404808059149271080) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 52232104534087) (lf 141304022745126) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980222125) (lf 11408850964) (lf 16980222125) (lf 16980222125))) (node (node (lf 114908697043081) (lf 7600761199080276983824) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622837) (lf 9150539919346505515054) (lf 16711622837) (lf 16711622837)) (node (lf 102762974726248130400632852) (lf 1098953083653881864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310323415) (lf 115459056353306) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960982613844549646) (lf 9371765728147973521432) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325151) (lf 9150548944137946316878) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356763) (lf 747674506507747340) (lf 138003676356763) (lf 138003676356763)) (node (lf 3187075) (lf 7748371185964799000602) (lf 3187075) (lf 3187075))) (node (node (lf 97318121824393) (lf 8855392004271011168284) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 1157559254183215118) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777825) (lf 9076897039547911536652) (lf 1777825) (lf 1777825)) (node (lf 3547567) (lf 9076707901557701165092) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13221568645) (lf 3457357) (lf 7748542329347709157414) (lf 13221568645)) (node (lf 102816082665643) (lf 7822203200455068467230) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262138234951729288) (lf 17248583748) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 135249460641806) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 1126027464285159506) (lf 6346382602072256233604)) (node (lf 11879653521) (lf 9150548923247225389096) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 141304023007302) (lf 1712209) (lf 1712209)) (node (lf 1153054011328954544) (lf 909817289648668692) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 118757994471560) (lf 7896026197850478526480) (lf 118757994471560) (lf 118757994471560)) (node (lf 16845856939) (lf 9298059833138968330294) (lf 16845856939) (lf 16845856939)) (node (lf 135804250415303) (lf 9076491713382424199176) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 127554489745446) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 160531650773029) (lf 7600770212876601507868) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105521) (lf 9372081028500401651824) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 135249326424076) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 7305793443383040573466) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 8560181056392919564330) (lf 40134926082057)) (node (lf 103915460059301) (lf 7822347315643144585246) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 1157540563290570778) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803303) (lf 7453232281387094294542) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 96216999387271) (lf 963877534855512118) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443154597) (lf 9372026947921477763116) (lf 16443154597) (lf 16443154597)) (node (lf 16174948557) (lf 141304023400566) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 137450362322964) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407194837147) (lf 8855391997673941401616) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091067) (lf 9150566947541339553850) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 7748515291257270468616) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025498824769596) (lf 134153572876356) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 30239724216359) (lf 7895990175650529263644) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 738678858970333196) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587355) (lf 8560036924712169029644) (lf 17114587355) (lf 17114587355)) (node (lf 3195173) (lf 9003056027753991962650) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7379454317793767399556) (lf 3309935) (lf 1126035158182314026) (lf 7379454317793767399556)) (node (lf 3154468903) (lf 7379481348182792060968) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849485) (lf 141304022728740) (lf 121509793849485) (lf 121509793849485)) (node (lf 876619) (lf 1126010967047094286) (lf 876619) (lf 876619))) (node (node (lf 44531361898505) (lf 5829855753602429288464) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639465) (lf 7600977388355065577518) (lf 3825639465) (lf 3825639465)) (node (lf 120410953392339) (lf 7453124191697502322696) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975260727) (lf 1108000964973576212) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 85837127663781805736280084) (lf 9297870665461944008728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 9298122893429356281928) (lf 4228243487) (lf 4228243487)) (node (lf 50033349713947) (lf 1126035155900612616) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061709118619838) (lf 135254024044626) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1035927981128999046) (lf 7896107269240841109532) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007083520135) (lf 141304022532108) (lf 127007083520135) (lf 127007083520135)) (node (lf 106390194915959185433296928) (lf 7748524300655548481548) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391789) (lf 7748398213060121411620) (lf 3391789) (lf 3391789)))) (node (node (node (lf 42334217805837) (lf 3277175) (lf 8560235114981610897478) (lf 42334217805837)) (node (lf 1450033) (lf 7822320299542938452008) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 1157540564364312618) (lf 6375989319) (lf 6375989319)) (node (lf 138554572898476) (lf 14093533204) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 7674638256168252850312) (lf 9297861653864642740240) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9150418326558640242840) (lf 9150548926545760272430) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 121510330785989) (lf 91268592222216) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371723990) (lf 16778477594) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 855771900802187406) (lf 9298059816646293913624) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1056825) (lf 9372026966613175435342) (lf 1056825) (lf 1056825)) (node (lf 138003407790235) (lf 909804095509004300) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 1125990077131161626) (lf 3350935) (lf 3350935))) (node (node (lf 97318121808009) (lf 9371909845535072895004) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125765) (lf 2105364) (lf 119310502125765) (lf 119310502125765)) (node (lf 942187) (lf 693632409685622798) (lf 942187) (lf 942187)) (node (lf 3260741) (lf 7231889380094826070054) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 882795696314450053) (lf 3342675) (lf 8560235097389424853030) (lf 882795696314450053)) (node (lf 837765199746654346) (lf 9371729702649489375262) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033081294923) (lf 14094180434) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 7231817309306648477710) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 1126034062831419496) (lf 7527046286980775231620)) (node (lf 12550856885) (lf 9298239969427482083368) (lf 12550856885) (lf 12550856885)) (node (lf 5436465169) (lf 1157560357721391178) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 882796790993436692) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 7822320286348798918672) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 9150512902146787754038) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 7305658325498614562824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 107763548586026) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 95119098552453) (lf 6715371533333206204444) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 1157515273314795528) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 7231817308207136849932) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 9076680874462378754074) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110510650499207) (lf 3260771) (lf 7748542331546732412970) (lf 110510650499207)) (node (lf 11611234445) (lf 9150512888952648220702) (lf 11611234445) (lf 11611234445)) (node (lf 1679437) (lf 141304022646810) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 7305676343195658960910) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 96217938911367) (lf 954873085252239432) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 7896026214343152943150) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 6124949611188743929864) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 945864778902454292) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073868939) (lf 9298239956233342550032) (lf 120409073868939) (lf 120409073868939)) (node (lf 12684992669) (lf 9371864833728054919240) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 9076689871766028861448) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245789) (lf 115462009143366) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 161631833489447) (lf 7379517370382741323804) (lf 161631833489447) (lf 161631833489447)) (node (lf 8412670170696942895236) (lf 882794047046451212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 7231889365801174908940) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 1126034057596928026) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624254603) (lf 3441009) (lf 9002920942854914785348) (lf 13624254603)) (node (lf 97318524510351) (lf 7895990182247599030312) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432077) (lf 1157533967026012198) (lf 14027432077) (lf 14027432077)) (node (lf 16175112397) (lf 1126015365093670926) (lf 16175112397) (lf 16175112397))) (node (node (lf 82209907429036952849055752) (lf 7822104113566684741648) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 7896134300734210031662) (lf 8120639529) (lf 8120639529)) (node (lf 119861130453186) (lf 693629111150739464) (lf 119861130453186) (lf 119861130453186)) (node (lf 13798732086666477846582) (lf 137455328985108) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 121506572230797) (lf 7379481339386699038744) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 9372062992111659581512) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439131) (lf 6272532573176966791180) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 16779116648) (lf 2105473) (lf 2105473))) (node (node (lf 57727112241189) (lf 7822338307344378200092) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489772093634) (lf 1157516373229092878) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105567) (lf 1126008767889588236) (lf 2105567) (lf 2105567)) (node (lf 3506491) (lf 7305793448880598712356) (lf 3506491) (lf 3506491)))) (node (node (node (lf 95117487743115) (lf 3408249) (lf 9076897071433748742214) (lf 95117487743115)) (node (lf 7583703087) (lf 9371846801737359360040) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 141304022777898) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751503) (lf 2048020) (lf 8523751503) (lf 8523751503))) (node (node (lf 679963) (lf 7895918111459421437968) (lf 679963) (lf 679963)) (node (lf 12685107371) (lf 9371927869829187059758) (lf 12685107371) (lf 12685107371)) (node (lf 134705007206597) (lf 111059801817096) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050110474928310) (lf 108862657576996) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1318945) (lf 9371900836136794882072) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 9298122900026426048596) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 1107962482066096140) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 7748380193164053757978) (lf 3514795) (lf 3514795))) (node (node (lf 128104447385737) (lf 9371927859933582409756) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 141298653020180) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892547) (lf 1044913185855012878) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 9002776811174164250662) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1597573) (lf 3539273) (lf 7748515307749944885286) (lf 1597573)) (node (lf 8560118009301034107016) (lf 7895963155152276619294) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 141303753916436) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 93468018163726) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 3375485) (lf 9003056054142271029322) (lf 95118293082253)) (node (lf 11879702701) (lf 9298086847040151207976) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 1157559257807093828) (lf 122609439662223) (lf 122609439662223)) (node (lf 1648379043382935598) (lf 945840589646282772) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 29139004497941) (lf 7895963147455695224848) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393243) (lf 9372062977818008420398) (lf 138001394393243) (lf 138001394393243)) (node (lf 1098999269653364932) (lf 6125012661583527231496) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775554793) (lf 135250937036836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319071) (lf 9298239960631389061144) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 9372062998708729348180) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 93467883945996) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 7231889373497756303386) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 1126035157913878566) (lf 13355835527)) (node (lf 1417261) (lf 7600896314765679738910) (lf 1417261) (lf 1417261)) (node (lf 1486246156383649867) (lf 17248993398) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 66528037642281) (lf 9002704740385986658318) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863553039) (lf 981891931754414110) (lf 43433863553039) (lf 43433863553039)) (node (lf 1523894) (lf 8855220876281263800364) (lf 1523894) (lf 1523894)) (node (lf 5436416017) (lf 141304023105618) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 882798990016725012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144219) (lf 7822347307946563190800) (lf 6107144219) (lf 6107144219)) (node (lf 8389107765) (lf 8855401025763917086774) (lf 8389107765) (lf 8389107765)) (node (lf 1108007568553951430) (lf 7453250292487068925960) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139654890217658) (lf 134151828045866) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 125906229502117) (lf 8043537106642709839900) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459212463857270853) (lf 1157536164036034568) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604055) (lf 9076491715581447454732) (lf 8523604055) (lf 8523604055)) (node (lf 3522841) (lf 9076689881661633511450) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261177481) (lf 3260777) (lf 8560235099588448108586) (lf 110512261177481)) (node (lf 12684992677) (lf 8855419026968287068190) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 1157533966891794468) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 7748515294555805351950) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7600770206283894702214) (lf 954876383787122766) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819292327) (lf 8855274920576303972398) (lf 12819292327) (lf 12819292327)) (node (lf 6107603027) (lf 9076428662987640897544) (lf 6107603027) (lf 6107603027)) (node (lf 1135041811574325428) (lf 945866977925742612) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 981886983952621706) (lf 7895909108658213191704) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341815) (lf 9371873840927309676616) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 9076707886164538376200) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345000124) (lf 115462277578826) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005875314855) (lf 9297978754052024352796) (lf 127005875314855) (lf 127005875314855)) (node (lf 179225630408775) (lf 945832896219463692) (lf 179225630408775) (lf 179225630408775)) (node (lf 778329) (lf 7305793435686459179020) (lf 778329) (lf 778329)) (node (lf 3424553) (lf 7453232293481722200100) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13624369291) (lf 3178869) (lf 1126015368717549636) (lf 13624369291)) (node (lf 105015105872015) (lf 7379517376979811090472) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 1157552658723962918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980418765) (lf 10334978068) (lf 16980418765) (lf 16980418765))) (node (node (lf 114908697059465) (lf 6198808649475800924176) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622839) (lf 9371873826633658515502) (lf 16711622839) (lf 16711622839)) (node (lf 46734814781461) (lf 909801896485748744) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775440087) (lf 107762474844186) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1302559) (lf 7822239225953552613400) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 9372081008709192351820) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356819) (lf 8559928838321111941132) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 6272631660065350516762) (lf 2105597) (lf 2105597))) (node (node (lf 101716168335525) (lf 9298086840443081441308) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 1157536164438687758) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 1126015364959453196) (lf 1810593) (lf 1810593)) (node (lf 3473729) (lf 1126008769500200996) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 106661890015364) (lf 3293515) (lf 7453376409769309945894) (lf 106661890015364)) (node (lf 1342130966160048171) (lf 8043555122140730982430) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8560262142083443769540) (lf 17248321572) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 115458251046926) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 3473789) (lf 1126035160329797706) (lf 112710479093893)) (node (lf 11879686313) (lf 9150539916047970631720) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728590) (lf 1157552660871446598) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16175145169) (lf 747687700647411732) (lf 16175145169) (lf 16175145169))) (node (node (lf 10330573028833030774792) (lf 8855220860888101011472) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 138001528610987) (lf 9372026952319524274228) (lf 138001528610987) (lf 138001528610987)) (node (lf 12618104422856315822162) (lf 7748326140072920563720) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905641238745) (lf 108862791794726) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1351717) (lf 6346391615862070296604) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 9372062999808240975958) (lf 1515681) (lf 1515681)) (node (lf 14832853197) (lf 115458116829196) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 9002776804577094483994) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 1126007670391210026) (lf 22541666230281)) (node (lf 11068316686594672459788) (lf 8043681222930297585694) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 113813212455051) (lf 1157516374034399258) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621361844068098088) (lf 7748371179367729233934) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1216014783430770703) (lf 927848737299611694) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16443187381) (lf 9371873825534146887724) (lf 16443187381) (lf 16443187381)) (node (lf 16174948559) (lf 1157560360539963508) (lf 16174948559) (lf 16174948559)) (node (lf 13724936103172250681396) (lf 1044928579017981972) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 50031738740763) (lf 9298086833846011674640) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 9372080996614564446262) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 9076563770976462258184) (lf 5973401625) (lf 5973401625)) (node (lf 139654822838458) (lf 111063828348996) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1026919682362613892) (lf 7895981168451274506268) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747322053) (lf 137449759113224) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 7305658327697637818380) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 9002956948562189631514) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7379454313395251101828) (lf 3211631) (lf 1126027461600804906) (lf 7379454313395251101828)) (node (lf 1433647) (lf 9298239963929923944478) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 1157559255659610148) (lf 13758980293) (lf 13758980293)) (node (lf 9150634525732254580904) (lf 7748542316153569624078) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600842271574514024582) (lf 1144031966183538774) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825655849) (lf 9150485876150976970798) (lf 3825655849) (lf 3825655849)) (node (lf 7718232147) (lf 6124958618387998687240) (lf 7718232147) (lf 7718232147)) (node (lf 69827109511223) (lf 137452510068756) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 33537051025421) (lf 6420178589958019465240) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309039) (lf 9298113886230101524552) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 9076743914961557405704) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889951) (lf 16778870858) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 819750800968704134) (lf 9371783744745506291740) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127007486189767) (lf 1157559254048997388) (lf 127007486189767) (lf 127007486189767)) (node (lf 729169) (lf 9076680866765797359628) (lf 729169) (lf 729169)) (node (lf 3244331) (lf 7231889378995314442276) (lf 3244331) (lf 3244331)))) (node (node (node (lf 24740957921293) (lf 3162487) (lf 7748542346939895201862) (lf 24740957921293)) (node (lf 855780697969082510) (lf 9297978760649094119464) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5302214727) (lf 1157532867782803498) (lf 5302214727) (lf 5302214727)) (node (lf 138554573095116) (lf 13153894420) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 6493974569610265067656) (lf 7822122127965194256400) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416524441) (lf 9298113871936450363438) (lf 12416524441) (lf 12416524441)) (node (lf 102762974726248130400518164) (lf 1107960283042840584) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310323383) (lf 127553684439066) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 105014032031887) (lf 7822320290746845429784) (lf 105014032031887) (lf 105014032031887)) (node (lf 516153) (lf 9371909873022863589454) (lf 516153) (lf 516153)) (node (lf 138003407855819) (lf 765688905285664780) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 8560027925209495666714) (lf 3219847) (lf 3219847))) (node (node (lf 128104984289447) (lf 9371900838335818137628) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 1157560353694859278) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 1126034056657403916) (lf 2105553) (lf 2105553)) (node (lf 3178821) (lf 8560235096289913225252) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 11074117765) (lf 3490125) (lf 9002920926362240368678) (lf 11074117765)) (node (lf 96218878664843) (lf 8043564129339985739806) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262142083443769480) (lf 17248600134) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 16778379278) (lf 15638257863) (lf 15638257863))) (node (node (lf 7526974222789667537028) (lf 3383707) (lf 9076897078030818508882) (lf 7526974222789667537028)) (node (lf 16174686377) (lf 9298122875837170237480) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 1157540566511796298) (lf 5436465229) (lf 5436465229)) (node (lf 7986913395) (lf 945846087204503572) (lf 7986913395) (lf 7986913395))) (node (node (lf 118759605141657) (lf 9371765723749927010320) (lf 118759605141657) (lf 118759605141657)) (node (lf 16845856923) (lf 9371846809433940754486) (lf 16845856923) (lf 16845856923)) (node (lf 122609976631495) (lf 1125984578364981256) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812360888) (lf 134151559610406) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 160532187643941) (lf 8043492070646436053020) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105505) (lf 88520082333708) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 16778362892) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 7748515301152875118618) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188989886728896521) (lf 3162467) (lf 9002902914162754109482) (lf 1188989886728896521)) (node (lf 95119232770189) (lf 7896134291938117009438) (lf 95119232770189) (lf 95119232770189)) (node (lf 927853687049044106) (lf 1157552657918656538) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132506789404873) (lf 7748380186566983991310) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113809185431687) (lf 1144021519950659638) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702591025317) (lf 7600869301964008489006) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432081) (lf 630578715964833800) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 909834881834975252) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407060603019) (lf 9298113855443775946768) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685058221) (lf 9298140900131284402234) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 1126007668109508616) (lf 8120901705) (lf 8120901705)) (node (lf 1711438235534327868) (lf 135253084520516) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1324087980348211239) (lf 8855220867485170778140) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8412670172896167502018) (lf 1157515273583230988) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070879) (lf 9002758782482003574796) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 9076843004048964386842) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597722763) (lf 3342703) (lf 7748524331441874059332) (lf 9597722763)) (node (lf 3154468879) (lf 7527055300772736909352) (lf 3154468879) (lf 3154468879)) (node (lf 13758980237) (lf 765703206922960934) (lf 13758980237) (lf 13758980237)) (node (lf 876587) (lf 8560235084195285319694) (lf 876587) (lf 876587))) (node (node (lf 82208726765350394861289480) (lf 6420151563962208682000) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639449) (lf 9150503890549486485550) (lf 3825639449) (lf 3825639449)) (node (lf 981902380739748034) (lf 7748272096877392019464) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 65428660084791) (lf 137453047005204) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 85837127663781805736280076) (lf 6420223625954293252120) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 9298239987019668127816) (lf 8523341871) (lf 8523341871)) (node (lf 12765570287955625000986) (lf 639588114242846732) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 9445881521099733975230) (lf 16778936402) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1035927981531652230) (lf 8855337961075482624028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023109831) (lf 17248141326) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827037) (lf 8560181039900245147660) (lf 1827037) (lf 1827037)) (node (lf 3506477) (lf 8560054952304818077732) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1206988891270283277) (lf 3309943) (lf 9002956972751445442630) (lf 1206988891270283277)) (node (lf 3288719405) (lf 7896107275837910876200) (lf 3288719405) (lf 3288719405)) (node (lf 5302181903) (lf 1157552658992398378) (lf 5302181903) (lf 5302181903)) (node (lf 138553767592108) (lf 15570108436) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 7674638256168252833928) (lf 9371648630159615164432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 9298122879135705120814) (lf 1531963) (lf 1531963)) (node (lf 134705007206611) (lf 93467615510536) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371723958) (lf 91270471270436) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 999903581619609754) (lf 7896134288639582126104) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1056817) (lf 9372062995410194464846) (lf 1056817) (lf 1056817)) (node (lf 8191345281055680184474) (lf 945832893064839180) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3416479) (lf 6272640667264605274138) (lf 3416479) (lf 3416479))) (node (node (lf 128104984289445) (lf 8855419025868775440412) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 91270269943828) (lf 128106595147973) (lf 128106595147973)) (node (lf 23757471850) (lf 882783596853755918) (lf 23757471850) (lf 23757471850)) (node (lf 3293509) (lf 7305676356389798494246) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 9597689991) (lf 3391829) (lf 9002956955159259398182) (lf 9597689991)) (node (lf 102266259734699) (lf 8043591150937750011934) (lf 102266259734699) (lf 102266259734699)) (node (lf 58829174317131) (lf 14093918290) (lf 58829174317131) (lf 58829174317131)) (node (lf 15503777959) (lf 7305604285601620901902) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582788) (lf 3539327) (lf 1126035163148370036) (lf 7527046286980976582788)) (node (lf 12483739828) (lf 9372026945722454507560) (lf 12483739828) (lf 12483739828)) (node (lf 5436448841) (lf 141304023040074) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867123) (lf 891803990382395412) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2080612379) (lf 7896107262643771342864) (lf 2080612379) (lf 2080612379)) (node (lf 4094124085) (lf 9298086854736732602422) (lf 4094124085) (lf 4094124085)) (node (lf 999917878962176198) (lf 7453232278088559411208) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204713140411) (lf 108863060230186) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 125905692598437) (lf 7379454319987958022172) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 1157516372826439688) (lf 1663171) (lf 1663171)) (node (lf 16980353181) (lf 7305604284502109274124) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 1126007669317468186) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261111943) (lf 3309923) (lf 8560199070791429079082) (lf 110512261111943)) (node (lf 97318390243469) (lf 9371873817837565493278) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688581) (lf 1157516374705487908) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108608430249) (lf 7453250295785603809294) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955783) (lf 963880284506996808) (lf 113810124955783) (lf 113810124955783)) (node (lf 1396149973103861798) (lf 8855256906177794457646) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 1728595) (lf 6272523563778688778248) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748884) (lf 1044943972181000212) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 837756402579759242) (lf 9372026932528314974224) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091053) (lf 7896134315027861192776) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 1126008767621152776) (lf 14564384969) (lf 14564384969)) (node (lf 16980599005) (lf 127556637229126) (lf 16980599005) (lf 16980599005))) (node (node (lf 161631833538599) (lf 7600878299267658596380) (lf 161631833538599) (lf 161631833538599)) (node (lf 8412670172895966150788) (lf 1157532865769537548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587343) (lf 7305676342096147333132) (lf 17114587343) (lf 17114587343)) (node (lf 3211559) (lf 1126035157108572186) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10403045515) (lf 3457393) (lf 9076707919149887209540) (lf 10403045515)) (node (lf 97318524477583) (lf 8855220874082240544808) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 1157536166049300518) (lf 14832738501) (lf 14832738501)) (node (lf 16175112365) (lf 1126027459721756686) (lf 16175112365) (lf 16175112365))) (node (node (lf 79724190736521) (lf 7895891089861657165840) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 8043708253324154880046) (lf 8120639513) (lf 8120639513)) (node (lf 1744981) (lf 747672307484491784) (lf 1744981) (lf 1744981)) (node (lf 13798705064518622036022) (lf 137455463219220) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 846764701413228684) (lf 7600842268271616311320) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325087) (lf 8855365009061525962828) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139083) (lf 7231763265011608305676) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056895) (lf 135256305746036) (lf 1056895) (lf 1056895))) (node (node (lf 57727112241161) (lf 8043699236229295472668) (lf 57727112241161) (lf 57727112241161)) (node (lf 7896134315035445444742) (lf 1157518572252381198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1826977) (lf 1126010966912876556) (lf 1826977) (lf 1826977)) (node (lf 3350935) (lf 7453367401470543560740) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112709673787531) (lf 3424633) (lf 8560235117180634153034) (lf 112709673787531)) (node (lf 3288702993) (lf 7822347321140702724136) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 1157533969039278148) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751471) (lf 747682203089190932) (lf 8523751471) (lf 8523751471))) (node (node (lf 1946361877) (lf 8043492064049366286352) (lf 1946361877) (lf 1946361877)) (node (lf 12685107355) (lf 9150666020136072118318) (lf 12685107355) (lf 12685107355)) (node (lf 9003002018649834406084) (lf 115457848393736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 111061680865316) (lf 2039929) (lf 2039929))) (node (node (lf 270367) (lf 8855401009271242670104) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 9371909876321398472788) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 137448348876812) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 8560036932408750424090) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289417) (lf 9298239962830412316700) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906183) (lf 141300800765972) (lf 128107668906183) (lf 128107668906183)) (node (lf 15436906690) (lf 137448483094542) (lf 15436906690) (lf 15436906690)) (node (lf 3227975) (lf 9076563787469136674854) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1138823) (lf 3162443) (lf 9002893904764476096550) (lf 1138823)) (node (lf 1400875) (lf 8043537107742221467678) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 17249026068) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007269) (lf 107761669537806) (lf 2007269) (lf 2007269))) (node (node (lf 112710479126669) (lf 3391869) (lf 1126027463748288586) (lf 112710479126669)) (node (lf 11879702697) (lf 9371873823335123632168) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378728646) (lf 1157560357318737988) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1648386739964330030) (lf 1044919782924828692) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 46731190542357) (lf 7822194185559232315408) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325099) (lf 9371765743541136310324) (lf 12819325099) (lf 12819325099)) (node (lf 1098999269854716100) (lf 6272586614173472079880) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775554777) (lf 16778559524) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319069) (lf 9372026936926361485336) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 9150666042126304673878) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 107761535320076) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 7305676349792728727578) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 7453367404769078444074) (lf 13356032135)) (node (lf 33538124898341) (lf 8043618172535514284062) (lf 33538124898341) (lf 33538124898341)) (node (lf 1486246157188956235) (lf 2048161) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129453998121) (lf 9076491716680959082510) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43433863667727) (lf 963877533915988008) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 1157559260223012968) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 891806189405683732) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738724379) (lf 7896134284241535614992) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 9150666024534118629430) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 7748398197666958622728) (lf 1777753) (lf 1777753)) (node (lf 1144052860663316666) (lf 135251339690026) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 810742502202318980) (lf 9297915703657241051164) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 178125984563269) (lf 1157552656710696968) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376054815) (lf 6125057699778824273932) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 1126008768829112346) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261243017) (lf 3309929) (lf 9002956957358282653738) (lf 110512261243017)) (node (lf 11611185293) (lf 9150566932148176764958) (lf 11611185293) (lf 11611185293)) (node (lf 14027432139) (lf 1157536165915082788) (lf 14027432139) (lf 14027432139)) (node (lf 9150666052579048063176) (lf 7748524301755060109326) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600842263877932630150) (lf 981897981551394894) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577454263) (lf 9371783754641110941742) (lf 16577454263) (lf 16577454263)) (node (lf 7718215763) (lf 1125976881783472136) (lf 7718215763) (lf 7718215763)) (node (lf 2023543) (lf 1044946171204288532) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 8043483061248158040088) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 7896161336625625464904) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 1126010966644441096) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 127556905664586) (lf 2089087) (lf 2089087))) (node (node (lf 127004935774343) (lf 9371765730346996776988) (lf 127004935774343) (lf 127004935774343)) (node (lf 179226167279687) (lf 1157540562351046668) (lf 179226167279687) (lf 179226167279687)) (node (lf 778321) (lf 7453367388276404027404) (lf 778321) (lf 778321)) (node (lf 3522857) (lf 7748380198661611896868) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13624500363) (lf 3277173) (lf 9076897070334237114436) (lf 13624500363)) (node (lf 7010555477762724118670) (lf 7822239234749645635624) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 1157559255793827878) (lf 1695823) (lf 1695823)) (node (lf 16980418733) (lf 11006148628) (lf 16980418733) (lf 16980418733))) (node (node (lf 114910844559503) (lf 6420169578360718196752) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622761) (lf 7896161322331974303790) (lf 12416622761) (lf 12416622761)) (node (lf 64327135158293) (lf 945830694041583624) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775440055) (lf 108861986488346) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10551960982613844549658) (lf 7896026202248525037592) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12819226783) (lf 8855392031758801862734) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066907) (lf 9395404812) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105593) (lf 7231862351899992031258) (lf 2105593) (lf 2105593))) (node (node (lf 92919941079177) (lf 7896161312436369653788) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 1157540562485264398) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777873) (lf 9076842996352382992396) (lf 1777873) (lf 1777873)) (node (lf 3506497) (lf 8560199067492894195748) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 9463472261) (lf 3342667) (lf 7748524314949199642662) (lf 9463472261)) (node (lf 1342130966965354539) (lf 7379481342685233922078) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 7969930299079227113608) (lf 17248337958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 127552879132686) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3506557) (lf 9003056058540317540434) (lf 112711552835717)) (node (lf 11879686289) (lf 9371900844932887904296) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378695822) (lf 1157559257941311558) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16175145137) (lf 765702099425329172) (lf 16175145137) (lf 16175145137))) (node (node (lf 84628054252200188107194376) (lf 9297942718657935556624) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001528610971) (lf 8855337975369133785142) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441748167) (lf 8559982879317617229832) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238713) (lf 111061815083046) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1315079681447624741) (lf 6420178592157042720796) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105529) (lf 9372026973210245202010) (lf 2105529) (lf 2105529)) (node (lf 16980353243) (lf 127552744914956) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 9076563780872066908186) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 7453376411968333201450) (lf 40133852274697)) (node (lf 97318390292645) (lf 8855337962174994251806) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221707) (lf 1157518573057687578) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621357445551554600) (lf 7231871352502177021966) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 96216999387275) (lf 954870335063883822) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058213) (lf 7896161321232462676012) (lf 12685058213) (lf 12685058213)) (node (lf 14027448465) (lf 141304023384180) (lf 14027448465) (lf 14027448465)) (node (lf 13724918087124272185396) (lf 1098971775351734292) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 6107389979) (lf 9371873810140984098832) (lf 6107389979) (lf 6107389979)) (node (lf 12685107373) (lf 8043699252721969889338) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 1125993374458134536) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 115461874925636) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682631049348) (lf 7600842270470639566876) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713432342661) (lf 141304022499336) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070935) (lf 7453232280287582666764) (lf 14967070935) (lf 14967070935)) (node (lf 3490079) (lf 9076743924857162055706) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7379454317793297612932) (lf 3244399) (lf 9076897056040585953322) (lf 7379454317793297612932)) (node (lf 3288719399) (lf 9372026940224896368670) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 1157560355171254308) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579047833768) (lf 8560199055398266290190) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1187857) (lf 1144046259834699888) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 9298059828740921819182) (lf 3825655833) (lf 3825655833)) (node (lf 7718264915) (lf 7231763262812585050120) (lf 7718264915) (lf 7718264915)) (node (lf 66528440148023) (lf 1044950569250865172) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51129237069837) (lf 7600770210677578252312) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309023) (lf 8855401035659521736776) (lf 4228309023) (lf 4228309023)) (node (lf 9150562459341049888920) (lf 1126015364691017736) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578889919) (lf 127557442535506) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1035927981531660455) (lf 7600959364060951412764) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 113812943986823) (lf 1157560353560641548) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056849) (lf 1126007668377944076) (lf 1056849) (lf 1056849)) (node (lf 3309867) (lf 7305676355290286866468) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42333143965709) (lf 3211639) (lf 8560199086184591867974) (lf 42333143965709)) (node (lf 855780697969049742) (lf 9371765736944066543656) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 1157533967294447658) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554573095084) (lf 13288128532) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 7674566190327676371080) (lf 7895909104260166680592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 9371900848231422787630) (lf 16711622825) (lf 16711622825)) (node (lf 119311307530437) (lf 137448080441352) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310192311) (lf 134150754304026) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122606218076303) (lf 7896107267041817853976) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 9150666037728258162766) (lf 516145) (lf 516145)) (node (lf 120410684874907) (lf 882782497342128140) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 9002749782979330211866) (lf 3252619) (lf 3252619))) (node (node (lf 101716168335497) (lf 8855401011470265925660) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 141304022548494) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 1126035156169048076) (lf 1712289) (lf 1712289)) (node (lf 3195205) (lf 9076743930354720194596) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 13221601413) (lf 3277139) (lf 9076707902657212792870) (lf 13221601413)) (node (lf 102815948431499) (lf 8855220868584682405918) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443753096) (lf 17248632906) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 6051225688587089690638) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 1126034061355024466) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 9371909852132142661672) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 1157552661139882058) (lf 5436465225) (lf 5436465225)) (node (lf 7852679251) (lf 137449959620628) (lf 7852679251) (lf 7852679251))) (node (node (lf 972878685320454280) (lf 7600896307069098344464) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 138001260044443) (lf 7896134305132256542774) (lf 138001260044443) (lf 138001260044443)) (node (lf 135804653068499) (lf 7453223270889304653832) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812229816) (lf 135251071254566) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 160532187676709) (lf 8855148809891132719132) (lf 160532187676709) (lf 160532187676709)) (node (lf 9445588753034933305504) (lf 141296371138568) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832803997) (lf 6051225687487578062860) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 8560172040397571784730) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989886728962057) (lf 3195235) (lf 9076689890457726533674) (lf 1188989886728962057)) (node (lf 11611234469) (lf 8043708244528061857822) (lf 11611234469) (lf 11611234469)) (node (lf 981896882577490058) (lf 1157559254988521498) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132506789404841) (lf 9076545759876487626766) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113811198713999) (lf 954870335869190202) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859460773) (lf 7822230230848925761582) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948553) (lf 76974940848136) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 1044942872669356052) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073885339) (lf 9371900831738748370960) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 9371927876426256826426) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 7453376393276635529224) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498824769596) (lf 16778821700) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1324087980348211239) (lf 9297942725255005323292) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7822338331541218279556) (lf 1157516373094875148) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038159) (lf 9076545758776975998988) (lf 14967038159) (lf 14967038159)) (node (lf 3309861) (lf 1126027460527063066) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10403029131) (lf 3375473) (lf 7748542345840383574084) (lf 10403029131)) (node (lf 3154436111) (lf 7600842277067709333544) (lf 3154436111) (lf 3154436111)) (node (lf 14027432133) (lf 1157518573862993958) (lf 14027432133) (lf 14027432133)) (node (lf 7181262891) (lf 9002956941965119864846) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907429036952849072140) (lf 7379382255796850196496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 9298077843139431333934) (lf 8120639541) (lf 8120639541)) (node (lf 117661972979906) (lf 1125977981295116296) (lf 117661972979906) (lf 117661972979906)) (node (lf 69826975031351) (lf 1108013059601661972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736230924) (lf 7895963151853741735960) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 9372026963314640552008) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439179) (lf 78074720927756) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118423230) (lf 134155988795496) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1384489) (lf 9298059818845317169180) (lf 1384489) (lf 1384489)) (node (lf 127007486173319) (lf 1157509776159227918) (lf 127007486173319) (lf 127007486173319)) (node (lf 1827033) (lf 9002902897670079692812) (lf 1827033) (lf 1827033)) (node (lf 3359031) (lf 9002776810074652622884) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1207006484530069517) (lf 3342711) (lf 9076743949046417866822) (lf 1207006484530069517)) (node (lf 3288719401) (lf 8855337967672552390696) (lf 3288719401) (lf 3288719401)) (node (lf 6375989263) (lf 1157559256062263338) (lf 6375989263) (lf 6375989263)) (node (lf 8523751531) (lf 16375513108) (lf 8523751531) (lf 8523751531))) (node (node (lf 221205) (lf 6198817656675055681552) (lf 221205) (lf 221205)) (node (lf 34638576050203) (lf 9371909855430677545006) (lf 34638576050203) (lf 34638576050203)) (node (lf 134704470319301) (lf 107761266884616) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050661371592886) (lf 93469494558756) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8191210140627843104910) (lf 8855364980474223640600) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788214909369626001440) (lf 9372081009808703979598) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029675162) (lf 1044912086343385100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 7231871359099246788634) (lf 3449251) (lf 3449251))) (node (node (lf 101716168319113) (lf 9150566931048665137180) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 141298384551956) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 891790796242714638) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 7453250308979743342630) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 11208302727) (lf 3424597) (lf 9076743931454231822374) (lf 11208302727)) (node (lf 95669055742090) (lf 7896026205547059920926) (lf 95669055742090) (lf 95669055742090)) (node (lf 58829979623499) (lf 17248698450) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108013067185733798) (lf 7453178238191565750286) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1171471) (lf 963877532842246168) (lf 1171471) (lf 1171471)) (node (lf 12483739828) (lf 9372062974519473537064) (lf 12483739828) (lf 12483739828)) (node (lf 7583965261) (lf 1157552661676752978) (lf 7583965261) (lf 7583965261)) (node (lf 66528306159701) (lf 945847186716147732) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 32437673631771) (lf 8043681215233716191248) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124077) (lf 8855392018564662329398) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568621101266) (lf 7748380183268449107976) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139105067032763) (lf 111062083518506) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 99517145063557) (lf 7600815248872875294748) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 1157518571849728008) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 7748326142271943819276) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 7748524308352129875994) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92918464454789) (lf 3342691) (lf 9002920928561263624234) (lf 92918464454789)) (node (lf 11879686309) (lf 8043735266125826129950) (lf 11879686309) (lf 11879686309)) (node (lf 42336231399437) (lf 1157518573728776228) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 7748398200965493506062) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113811198697607) (lf 981894683016511560) (lf 113811198697607) (lf 113811198697607)) (node (lf 1396180759832100919) (lf 9150404811357684154414) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 50033618231379) (lf 7305541231908302716936) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748852) (lf 1098987168514752532) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 981871590655615114) (lf 6198808653873847435288) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091037) (lf 8855365006862502707272) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 7748542312855034740744) (lf 16711885015) (lf 16711885015)) (node (lf 16980598973) (lf 134153707094086) (lf 16980598973) (lf 16980598973))) (node (node (lf 100617059377319) (lf 7822239228152575868956) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 1157533965281181708) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 7453250294686092181516) (lf 14966972575) (lf 14966972575)) (node (lf 3227943) (lf 6272640672762163413028) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11476787339) (lf 3482023) (lf 1126010970670972996) (lf 11476787339)) (node (lf 105015105904807) (lf 9150368779262130241576) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793800333) (lf 945847186716147745) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517069) (lf 9076897040647423164430) (lf 16980517069) (lf 16980517069))) (node (node (lf 97316511015053) (lf 8855121781696298680336) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639157) (lf 8855364992568851546158) (lf 12416639157) (lf 12416639157)) (node (lf 48933972369429) (lf 765686706262409224) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204444672231) (lf 90170288537626) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 990895282853224602) (lf 7895990173451506008088) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325179) (lf 9371900864724097204300) (lf 17114325179) (lf 17114325179)) (node (lf 121510733373595) (lf 7305550241306580729868) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056893) (lf 16779214964) (lf 1056893) (lf 1056893))) (node (node (lf 57727112224777) (lf 7822347314543632957468) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 882794047180668942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810649) (lf 8560235083095773691916) (lf 1810649) (lf 1810649)) (node (lf 3375425) (lf 8560172045895129923620) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112711552835723) (lf 3449251) (lf 9002956974950468698186) (lf 112711552835723)) (node (lf 3288670225) (lf 7896134297435675148328) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 1157536168062566468) (lf 122609439695047) (lf 122609439695047)) (node (lf 7583948847) (lf 765696601867108372) (lf 7583948847) (lf 7583948847))) (node (node (lf 5704458261) (lf 8855148803294062952464) (lf 5704458261) (lf 5704458261)) (node (lf 16845873339) (lf 9298239972726016966702) (lf 16845873339) (lf 16845873339)) (node (lf 990910679573217476) (lf 127552476479496) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528440393833) (lf 115459727441956) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270365) (lf 9298122867041077215256) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 9150666041026793046100) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 84671790792716) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 9002758790178584969242) (lf 3383707) (lf 3383707))) (node (node (lf 6789194545579406164104) (lf 9372026939125384740892) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125705) (lf 141301337702420) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908965) (lf 84671925010446) (lf 1908965) (lf 1908965)) (node (lf 3293511) (lf 1125993376471400486) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p36329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x465e1018027082931066218c41072d465630183ba853f0c2c162829ea3270c2c8c8c2c505492ed6322871a97672ed45d98396a31f0a3419a8199049531466288c53072d463630b85fca31717fc2fe4bf7866a0a341cb4111831204425facbf517ee0e5a62acc5518ae0e5a5fccbf917f60e5a8c4c425222b445410741178312045a0b9c18506ba05ca3c6c78d1106202289cc5f5227206e28c3c0ad230b1e3c3fe5183a16e20228c0c0ad22ff1efc3c7c8710f1d45f61ce8438a2f70c4c11143db87360f6a8bcc37710ba217c3f2517780b208d404951758c1e17f28b9d115084d2dde3b487650ec62ddc33e8b70a2e3094c12b8bdca29f17b41ca8393011203c286ad14f07891ffe41287fe8edf1dbc86a516f84a208428b6c1b922d706548b4d1270f7544be02a912e88471da43b28423213f10ec33647d18ed21d9c84f47738ee61f428b3c7d1074e45963b987f6a2c7195c8b0c429222a08428afd0fb078945760de915b8ee61f0a8acc7c30792455e3b98800a2ab220c3c65153802206aa8a8c7690ece191c32483e503ae0f140dc914f8ffe20943e051438026003288ec39f07ce0fac6438c3317552c9e3b487670c4e18a4593509f8c4e18a45c34c3380264382615d11d0be92ec6438880a84171d943b187230eca1d8c3b68c330e4a0c4c10548398ee61ee2105c1b107020e4c13482f5071e082c639909f0caa08443e487cd0ed61dbc3d888390bea181c30585ff1942312464f820103b606543508a9884170bd42f185db0aea181c30585ff2286082c07d8c2a8417195412987690eca082c11282290ce6115407d8bb08417082c3e487cd0ed61dbc3d888390bea1a5c8838192986730cc2f185db0eda15d489fc39d0bf930ce3b6913f1865452e3b48765226d30ce61980f717fd44fe3b287630e4a0c4c2fb85e30bb61db42ba87690ece17a41c98389227e1af488f84ff22964536125866ea2971da43b2844f0cd945260cb9147a24e1f2289fd13f0d2e03ec61b513f85ea44fc63b91458caa431289fc5f70ed21d941c983890cda19bc22a824b031a44fc32a914381f630ba89fc5f70eca1da4336843b0bea20d441c876b0ede1fb43e6913f09c60eaa8a0c7690eca450258cc6830cfa2c6240cc8251031205e4288816a28308dc337513f8ed21d94336866f089a0894621823718da44f6129820ca27717d489cc7bd110620da89bc44d0cd944d60ed8194a267095c0de476d8eca1d8c2b6872506261db2898c46d192144be00b800ca25b0424601512b8bd2178c00c8506a253003410b81aea24f22043d85121a21e109a888d0bf1015442e06e801d172f0154063476d8eda17dc3b487650cda19bc5cb90ad8ca619546384b97844a10ec2a882f5070206c41c9826922421dbc3da87bf0ffa20e45cb8551087642d43e78771101a109c11285f70ece1d948568c9b2216185486e8c990d7e447c1538c4722220642885cc9b04a617dc0d887690ece1d8c645861f221606e40eb865107ca0f1c36791258dae2c12856c2530bee0e7c3b387630bda178c30c86131916442c0dc82bb22221bdc15082470a12134c0d18465078e0f941dd4b9785ea44843b788390ffa1fc43df87b503621d9c3b185ed0bb631c4213880f0ee642b42438c6f08da0f241e2850907ca449485286f705760a6c5cb51258bee06c43b487670ec631e430f865103ae06ec36b91238d9e2dd2856c5f70c2a186463c90dd18ee447c61f90ad032544863e6880b216a109c638511f8ece1d9415986bea23b20f48898428a23720e486e476d85ea0e7c3b685fca233109c88bd0f5074d44563e79113904a2032888cc4703b6325a887c80d0bea1dc441e510d84a643ac85a476d83620e041c982690ece1d8c2f685e90bb60e3c30386090c1617fc100876d0dea43c415d8487081a442c6388c6d215a31d4637846d07ce29c2885c253221342ec85a476d8eda42b432a90b50f9a1dbc41c910721ba313c0ed8ca8a20f31340ed8ca68edb0e3c1c981b104022a643b68c87220e32123b6c38f072606c41008a990ed21d943b68c79195a32a432a8253215e297453087c90c461a943b587ed07511db654c8763220e31dc32a8253215e298c3e586cd0eda1ef40db51078d2a1bfc64b8c75220b194c8624a998ed21d9c3b18a9f153219f452f510380aa4406012800ca1ff11b421490fd879243ee86b8808a1f3109c87bc3ab21eb201c879c8810fd943c63b387630a321bca877c1d7037143b63b687bd057606f2875c7cb0eda1ef40dc50e985720a82873c0f717f543960a48078a1c70154870c01d0019437e02a800ca1bb1a542fa50db8bea0f2486cc83721af220c3fd50d58f9a083a860c5f521820842869c8710f99434634a90cf8ede433641c85f4a1971d9c3b28ab515c21a9c57150c98a3a1bca863c695218b42bc861c5f521831f3485fc871107142f685790bb837a42e63e590b791061ef2608c253182142d612990b38caa0842858c0fb18e542be1298210972f17dc3098b96a157094c0de4b978fa21f0c5cb90ab037a06ec12990ad98ea076c61f50ab8ed21d9462b8655041e42a6112866e972f1f0c60787690eca06f40dd81d7035a004400c866d08762e5c853c25318e92e5e0ee8ba1172e2ea427483aaa14b1d9c3b287630dee1bcc14d85f70d7d428e16490a18c361bd284fc25318c5) (ReplayFast.packedGroup 6 0x47be3b4876323de2d5a413d207104d482e3bc879682d31eac0b4520990ae481e44a87aaa40b019c0065203821e2b040ab486f910621ba900c1e723e147fe02b91b2a3fb01ec00651fb8c1e1afa8f6c96b07da47b28fcc19523ef0a9c35f51f580b60032192c325075147ce3148a9ca3e3183c0d651ef8c4a29ea8f6c3e9191947ae3b487670c9e1d8c5c88987153a2d5c3148033174d47a63b487670bda17a41c9838f03fe103c30b8646a3cb1b3c612512d8d4e44b28f1d197074d478620483b8a3bf0eac8cbc325032945963b487670c2e07c432450e180be4382895c38f040a080400f9111801e0032643d0d90be93146134826d0046437a5b2c7670eca1afa5b1c5ed0bd20e4c1c7803d232d2d862f683950726011407a4b5f8c0a1da43b3861703d2192259dc7650ec62c8e189872496131c946554b078bea444421241918322069630391ba83232c1c15387650ed219cc11287630ece2d8c5b28b610bda17a42f18b090d4a2d7c0d291bb0bee17fc30484fd16461bfc3118b3b081a43c46438191189d2c8e625818f190506963b28b070ed206943394b09960e1d943b486730ec61d9c5b18b61164606960d2866c960f1d943b487630ece2d8c5b28b6116122c1c3538b231747182c3364ba180ba2cae011800c96471d943b48673044a31348dd85ff0c12329c64286230c4a2c561d3832503252c1e3b387650c0e1afa560c7a711121e7a537c7650ed217fc336485d8ef22172328c0b50019193e32885f70c9d271e3b2866e92d72e8c5d083e7174d2456123866e8f8f0e4c1c7820104060044870477d8efa1f1a45ac1fb0355216e032800c8feb01fc0064535878e14c61d48119a1e61fe2021c7630ece2cac3b28b2d0bd2178c8ef80430c1217fc3038ca70d4a141c59140438ec61d9c59587690eca17a42f1866d00860464298853516462c541d684fe85b70a0c253868a8233010c3b487650cda19bc3b185e3072a0e243fa8119138e02440b14119a3be1d8c3b38b2b0ed22ca43b28b2d0eb617a41ca838f0b120cac39b8771110e0dc416d82dd0eea29bc4b5885902321a2c02384a316291fd63b1876716561d9459685e90bc61a6c352850116451dc619585890e061cdc43d85cb9112221a021c7690eca19b433791df0ec61d9c5958b29165a1d6c2f183950712010c53782db05021dc43fa870310f621f43ba8777110e216c34585cb094e1cdc48a832b0112478a3fac7630ece2cac2f48395071e14e408a896a8ee3010c3b487650cde089433691df0ec61d9c5958b2d0bd2178c1c783890d361a9434e86a716462c1c28382b9089a0eb415291410ca20bd463a8c970cae1dae861820e831f063c1d543a58ed61ec40cb4191874a063e3fb8839032d010e3b487650cda10ec337822523be1d8c45a876703ae010c35e86bf0bfa137427b82a70332064430b818f0ee11ee68b481ba8ee30e4c1c78389070230f43b68c50831f063c3d887b70ed61dc43dd87f5075606ec62c43258f6e093e41287f480871d8c02187690eca19bc1c78389049e2c1c0cc82b88323312c64181910f7245941d5424f8ec61d9c5958b150a6a1da459484a30eca19b433791df165a1d6c1c983810d4e0c9416b8ca70e06191c30b887b10fa319c3ba8777110e216c39b868b0b12093c14189c715822454048826904de02cc89540438ec622d4021863d0bf9010e3b188b50ed21d94337866d23c2477c3b38b2b165a329c3538b0700860a928f0c7670eca17b42f486bd0bfa0eb431e91e0a3bf1d8c3b38b2b0ed22ca445a87650bda17a431086250c4629bc58a91e50c0e19bc33686bd23be0eb420651e78c3a17f28f2c7630ed22ca43b38b2b0c462c543128a6f0c4222d41c78389054a0a84021860b0571010e3b4876507260e3c337866d0332081401e8043001a085c03f918e8f4b1df43d251e382c6271a8f0c40d23bf1d9c3b28393071e17f435f861d033208028eec043001930162c4832b02a9300660286ff1801476e0938c3aa3b30e9c3f6c5f50fda475e4408834a3ab182c33751d38bd20e541c78114a2571d8c45a85e3072a0e3c1c491d300c600346018163138e44ac15c829ca3a730dc5e687630bc60e241ca8161138e0524601429d86220a72895c7630bd20e541c7912b00222c8c08c810712d54746031800ca39f0c5415251cd88da324a8e5c60f223d472602e8144a38f0c5409e51c580ae003288cc43f2231470e2f685e9002e003c20b478191021e023b6c7650ec61db439151578f86455c1e351c187260e04013802504cd46fe02e800ca37b0aa40cb51bb8ed21d9433651b98ec616f42f851b7851a06640ff43e387360f8a8d7c4b1235d46d62ed848ea3670e042ed8176a337015c04b44ed8ba6466c27651b189ae15d24a6c0a5014625328d7c3ad081d468e2a18500977b0e6425585b12356468c2f8842b0a860ef25ddcbbb177a0e5a8d6c3ad0b2611928d5c58b0b1a0ef24a7c94f014225723f0c7e106ed468e25591a30be1283e8d580a50146283a8d5ca2b01422b228d4c1ff040a185c0ea51a787320eea8d2c1990409468e1f98488a3430e6c1e7800ca33f015c04948338efa20ca528ca6f06aa29423e9c8890fa546760c3859b012205828cdc829103b222440e482f8ef620bc2e9422d8b0a08b422187d5102b20c440a4893912a224a8ccc42b0ae9)) (q (ReplayFast.packedGroup 6 0x1dc63b487650bee19ba116c6070bf904b611689fb139a04b44cc422d845a28a40908b368eb718946554733849611ca394c39b090210e2381c12d18751c063b287630e51171e3b287630bc6176c392857888e71da43b282d78c0e19ba13ad1790d1508b6093811f1495055e30685fc80f71d8c4dc876315f6476c563403b8ed21d8c2f18395071200ec03d816313fd055602e9100820b004400640d58c220eea03dc07b0eea221c3b287630ed22e4c19585890eb61cd205fc061001901ee3b287630ed22e4c195817f00761d9c5c8875b0bda17a42f1839507261e7c43d807b161a474c4c3853905ba0434085802b020e03d45c1893d005a00bc54e8b5701aa06340cc8ab300da041420b80bf0a0d041613e83a1075a0644250822c81ab1d6c1c9838f07120ae410280bf8d361884381407b8ec61d9c3b48b910f3e01ec8e9898680f70b5c0bf8539020a042a01dc7650ec61da45c98767172201ac8e98987030214e416e807b161a055c2f183950712057c3b1876901aa00ec46791c480f71d8c3b483890bc60e5406a803b119e01ec006805702be27fc02d869b017e293c035815500860a6c605811f167101ee611807b064609d406a87630ed202fc527803b0eca2e4c4678767172217a42f1839507121a945c18501001a015c0af89ff08e6047c0908b39171e0a6c269804323ca2e2a239cc350dfe30e21b7cc0118050c8e3b38763214509d603d838f07122d7c15c869b0c42035401d87630ece1da45c891d3130e0b7429c87651726233c3ad85e3072a0e24006805702be1dc44ff41c18302480a0b4c87f0f4103563b187670ed22e448e98987002a005c06a869b05ba14e43ad8393001e0e3c0e082050c421c0c43e87770fc621e43bf87d70c022d9405f8a4f00f606c413a8043069e0af206ac7650ec61da45c98767172217a42f1838f0712035205fc0bf00761d8c3b488cf001a005c00a91d3130e1d945c98767172217a42f1838f071203540b491cb0d361d8c3b387691722474c4c382dd0a721d6c2ed839507260e3c1c0800f03820814310870310f621f43ba87770f4e1f8c13a82a502ea1d8c3b491d3130e060403587651726046c0988c0513fd09d603d87630ece1da45c891d3130e0b740c0876517261d6c14d81bf16722c04191834706ee09e413a893d01022aca0e0c017001e474c3b487670bda17a48f591c3081e1854300864882d3472c05f803b23a61da43b188cf0ece1d941c9838f0d7e1804006800f238608148f5415793fe162408281571582042a05fc39500aa47fa03dc03b0ed21d8c4678169001a1da43b28763072a0e4c1c0805900aa015c05f826723662c0452780a1127a01f403d867282d31d8c3b491d3130e1d945c98767172217b42f485e307260e3c1c48015001e005c0ff91eb2386103c30a86490c02035628382b9170644b458640bf80aa015c5ed80b384162fba01dc7630ed2233c00380bf0076009401180b3016a2c045b98c15181e30442368c17043e022421a403b8ec61d9c3b48b910bda0e541c980f3007600e48f7864f184102fe3b1876907260e0449e80bf003a007c06a826f160103563b187690bb60e041ca8179149e02845ea40bf8ec61da449e91d3130e02fc5ab802f173102fe06a8bf30ec61da449e87671722474c4c382dd0a7206043b28b930eb6178c1ca838f07122d8c31081c1013e008c05f8b7309361c0458080bb149e16ac239836f04fa2acc8db8b0d0d4e041438189ff10f2057c3bf811b02d111ce3b187670ed22e448e9898705ba14e40c0806b0eb60e3c1c080d70f2a11cc3bb834f0b8d1c063b187670ed22e448e9898705ba14e40c0806b0eb60e3c1c0827901ae1e542398777069a171e43e80430e021b1c16540bf8382008c04f80d516c618843b1876923a6261c49e91a10ece2e4416e8539030201ac3b28b930eb617a405e80bf149e2c041a9827908e6035c2e384a1032205ac8d787ab17061dfc35288790e0511ce3b187670ed22e4416e853903021d945c9875b071e1e543cb87770ef221f43f2870306ee1a9c1948b0d236e2aca0e0c7630ed224f406a91a10bd217b42078733236a03543b18769127a1d9c5c891d3130e14e40c0806b0eca2e4c3ad8b7303822c04052827917c6035c239846d0f2e2f943bc844f105a06442c285d283830e4c1c081c104dd468600380010ed21d8c3b385db072a0e4c1c78381004a009c0bc820303fe293c30a86050c8e46845b980a317a903563b18769127a001c00091d3130e06040358a9d005a09fc90791eb24221ddc3ca80db01aa126c04f8b7323421cca908c02d0ec61d9c3b48b9105ba14e40c09210a41f1d8c3b4893d153a09fc8e98987005a1d9c5c882dd0a720604035801d0042483c06d87950eee48463d0810ca41f1d8c3b485ed0bb6126c2478b728ef71e8443f87948e671d8c3b485ed07260e54079893d0bd2176c24d84a509422dcc5ab81910912113c20741558eca1d8c3b48b93065616240bf875b241e05543d4877b111e1cca907c34f0ec61d9c3b48b9105a21d945c9832b0b121d6c2f185db02422e3c2bc820b0e660af44428895912a1f5a3d1c8310f45429e8f9920d07ce429c632520d98b6094c63751f398da094c62c4b2b80c22caa8f6cc8d08da325a0abc32b02ad25ae8f6896b18fa0fac64151ef8ed21d8c8f7862323e5) (q (ReplayFast.packedGroup 6 0xae252dc7690ece296a566c6250c4e2b32593cafd14ba18a45654af38ece1d8c01d8b8d0c4a2a5a52dcaf314b61894578480d84a62032082c201040600f40824b11857606f4587c7bd11061f2c854820c94d705d40664837906e437241dc83b0be929a63b4876714d22c9c5878625162129a63b4876714d229ac3118a6496d344ec0dd4b0b85ea0a92541c5e90bb60e3c1c085230596104a540c67d15022dbc3148b3e94e32a04541862314e12a7e3b3876323de2a7a209c7670ec6104a564c7690ece2b8456f862315912b763b3876323de2dd255dcb6d0cfa2da2209c41315ba1b343658aba95bb1d8c3b3841300861b3c57b4ac390121a1c426c88310992a968ac81bc9547188c54949178bf617a42ed852309b5203689d81bc8ff720fc2fa4795906e17d23b8c07f0bf617b42f4840d1866105209dc5f70ed21d94336866f0876089409d4191871e0e040c8442f802a06aa216cc7b193a195c1c48381063217dc3b48765072619b4337843b233a089410687cf104a20342128beb161647320c8c2cb054904ee32b918880ff17dc3b487650ec610b4391842f085a04ec10587630eca1c9417a839300fe027c1c0891704da1dc40c887690ece1e5462e82550caa185c30e8211192e322c3e5847511062b7c57087fb0c460f12216c771085a019464e4a178cf624340518a168e072a9433d8aa2885b01fc04f85f70ed21d94381842d0f291c0e5dc8389122e0e0418c839500fe027c8d9839304da178c5f7805b02c22fcc5fc8a1115ba1c0c5614bf980f61da45628af98cf62be25f9c91700fe09540c84bef8ee232725dcc5f70ed21d942f185db0af210be217866c8ee31dc448b807f0322195c2fb87690eca0894336843b17de2ee42124bef88e201fa5dcc80d104a1f3c3e6c25504191c0612a821080ff01fc38087cd00ba01845f68c5d04162ee25f6c5ed0bb618742434bb98f9a018403f870119391f3603f87010bee1da43b2842d17c91c0623385f70ed21d942f685db08321e5402e84870c3a19bc48b81910cae10642fb87690eca0894336843b084a203441287cf041e083417a8701177101fe2fb87690eca01fc5f6866f00c2017402a8917032217dc3b2876307260e24112824b0caa2fbc105872518ba0bd430d820f223e326c3e690d119312fbe0308c9c97db01fc5f285f70ed21d943b1866d085e1c8c5f74b9187ce0e9a03fc5f70ed21d9403f866e8f13079c0d5407f8bee1da43b2878900fe19b23c4c225122e064432b85f70ed21d943b1866d08762e443c487250e460bd42a89173041d1e263b485f70eca0e4c48b866d087608940c8865707021e241268269041a18743e78825101a473421247898bc601742ed8389122e0e0418c839502c21da42fb87650cda10ec1128191000e2fac40388810f1205d406580cf00ee2f4a5f5c4190bc6176c2bc8657084e1094562cac517ab1a0c33f803a958b1da403d867b158a476c4da4bb984a631aa5c8c917083201a409d8bee96bb19f449449178ec61d945918067193a017c48b847117dd245e03385db00be17b424680670bc6018c2ed8579072a017c8d9838900b205841c985ed01e22fbc61d8771042a085c5088b5d122e047c4754b5d942202844d7812115b928463b48763147a28e433e8a10832317dc3b4876503222d74336844d172201a409d8c7a973331cc07c8bfa82771d943b1872502761c8a5c8c39307120e3c1c0805d185e03dc5fc4b8f8bea43641e24b5d832217dc3b4876515a71184336419195a601545ee805b18e2064463a8c6d0ed21d8c2f685e90bb60e4c1c0848d04da11c45ae8c6f081a0f9c5c5cac9168b2d1433e8b3e96bb0e4c1c0838f071218745c58c5495a717dc3b487650bda178c56984650cd92c2e30e826895a706441ca85ed0bc60e4c1c783890702018403280f117ba05845ae8ad308ea31bc30e8b0b18a92d762fb87690eca10b6216866c95a730bc5ee8395236631d463685ed0bd20e4c1c0826d15a6315c30e8c6f081a0f9c507891895a70e548d98389070245c41058a11135e0c6408f8ac2832331b41c9838f07120e0430a861704d231bc62a8b8b177206446388065161506463b485ed0bc6176c20c846d087e121c2328b5d032219f45694b8b80ae2c2e1058c7a80a7178c2f48507071e0e2415c876717fa325c64d8c7f188e326415484e90dfe2c2a028c053000201425c1c17f020e0b640874b738676058a5b2c7610502189c3454b63851e03c2429c6530d0a10948898852957f16cc3ac4413957e449457944118822179c2094b39896216342f84b37897203c2586c6bb0b2a1d12580c76505d61ad438b4163830e058a57dc3970556092a563c32b0e692b062ff85c106d61e5c3ac4ab38026180c8f04a4f85c62732525c609077128a630483bc93f714f42db84ab0be1209e2e9882702d527362a081149333007407181f30099261e1298c64927b455c0dd43bb8c120eea467c26104451c062e38700910f092c232867290fb0164006487b97d62fa437f8bec90f3182c8a048058c3243c23cdc79b0fd620123ebc2250ce51e6641887988f570a0c25380d68f531d9c3b186130de51e9e8e1800c8f4318043cbc6130bf91e562f685db09191dfe1cd801307ee0ee23bcc4dd0d79054e2c4832b0e6e054c44788310f511dde30a84168eeb1da43b386150c91) (ReplayFast.packedGroup 6 0xe4c13786151526095c52f8a34952745ec6354191943e18741c9861500fe17ec1c78b8d0321108e2b9820a832304ec50f861d0322301430c85e90bb6147c09d809f0c3a0e041c9826f0c2a1d943b18a5b18ca2a4c65541918276027c50f861d07020e4c137861500fe17ec2fb838f043e088c0c88201040606640cd802122510646211846700fe04ec04f8a1f0c3a0e041c9826f0c2a17ec57883d117aa11c452f8c970872287c30e8b3b03212bc6211813b013e287c30e8381072609bc3b4876317aa2bc2211c07f143e18741c986150bf60e3c2118b8d8402080c0088aa380420032211c13b013e287c30e8381072609bc30c85e90bb62a8c28f8422954718541e683d50fa228d659d8caa943f287c30d880b0726287c1c0813b013e2a8c13685e90bb6186c28d85ed091e108c51a81c5162f2f5423a8413192128d62ed85fb0bda04ec04f8a1f091e01fc2f4861b0a360e4c1c08aa304da108c5a784350c2e28d43e88415171a2b6e00f800c922324440518a1a91f701fc2fd85db0bda04ec04f848f086a17dc3b48765162e23ea51ac475191923ee09d809f00fe087c56d914f11f628d40508926971b17b42f483af081923ee05280a711f52a8e50f807f171a2cec2ed8a1f0c3617b409d809f091e01fc2fb87690eca178c188857722fa2d3c58b85e90bb6146c551842294bf1d9c52f4a718ed21d9c5384bdd97ba31e25f5c5730e452a8e6498aa319652bde6468ca90a16327a50fc5e90bb6147450f4acd88ea316a50fc13b143e2b34602809f07020e4c13785db0bda123c30987670eca1d8c37b82bb181e06f43de88830f962bdc3928beb180311d46494beb8ed21d9c56f8ae1192632ac3118b2695ef04ec2ed85ed013e123c3b187670dee0bd4852829b15ee0c5465790cb08ea31bc32a916e95ef0e241c0820b06312b362ed85e90a3a04ec50f85db0bda027c247807f0bc62cec1c0839304de088c188857722fa2d3c3b387630dee429414d8acd219632ba566c257181d1d6e3b4876715be2b843ad8a56943f1d943b18a1f18d232cc549cbeb0e49297e5498acd14be188c5294a1f8bd2176c28d813b013e17dc3b4876507260e0450f8267180a104c15d8af717ba300432a8b0f22652bde2ed85ed0276027c2478adb8ed21d8c56d8af195e219ec57b4c0584ae095462b4c0198b6142c6314bdd98e6142c63747d18ece1f445ee4bfd87922fce86b87ca97df17dc3b4876507260e2412584550cd9287e2f485db0a3604ec59d8a1e969f11c423a8c8a943f027c1c0839304de0e3c1658c6b04ae104a489c9130142287a551c50b19491f463b38b4f0fa22a8a5f6c3950bd20e3c08a805097bb2d3c5a8862514e92ee60cb87b18bea475c3d84b8d8446072415241918c32178c2ed81910aed04ee09d8b238eca1d8c5918c28970f0f2434288710ff92dd600c81aa96d71da43b18b8a964f43540de4b2594d61ff2438c871109d06461888190962f084c3374af3a16e1fba56ec3110af12aee3f683aa95271da43b38b269503076c0c94a6b90e2213c343480b982a3004612477196ea2b8433e8b6e88471da43b18abb15b504ee614813b17ba2a4c61790b115261d8c3b28a810c3a31bc30d8c790c2e31d439185510bee15b45f68c710ee229ac329846d0392070c56e842314d2202c36990ce95272a0430d8c790c3a31bc30b8c7500461d8c3b287230e4a01fc2f485db0ae604e42b88bed18e6146c066850b03922bca540c7630eca1c941c9838f07120e045f58c5482771d8c3b28c290e4a04ec30d831504162f6c309861b0c322a043b187650e4a0c541058c2d0c362fca540c7630eca1c9418a820b18b63194391855105ea01fc2fd87690ece17b42ed856d090e31743e3877108da2a7c5409162827730a45dc861d152604ea579c02300fe1d9c06681c315e62c9433d8b17168b1b345b54b258ed21d9c5c386cd16492a4e30e85e90bb62d1428d80230c2e1d9c3b88bef17fa2e340e481c3153e29a436b8a92971b18745c681c5180a300460a4c05953e296c33e8b4e9803142c60f4b4f8ed22d3a5c6c5fb00fe00342fb87670eca17a42f18393071e0e2415081cd033e2e325fec7630eca1c9418a861717f3327c07d8c3497df1d8c3b28725062a30e45a280fb19452d163b187650e4a0c5430e86170e46154417a85ed0bb615b42438771168a1954535824d0392070c5eb8a9f14d21b4c8604be78caa43025ebcc9723da458a535c02314d52d162f685db0ec61d94391856d090e154439282f500fe1da464d8ca92262324488e8b4522c504ee3b187650e4a0c543918be317ae04ec5f2856d01f62f9a09dc7630eca1c9417a813a97731d8c3b28c290e4a0e4c1c08bef04d22fe418a820b185a31a45f987630eca1c9418a820b0c2a319432a87230aa201fc2fd85f70ece15b462e87c717fa119c5dc84290536202c35f88712236319a5fec02514d701fc1ca85db070229aa5dcc7630eca1c8c2a8872505ea1da43b38467079a0f548b18a69153e19f436b8bb897f31d8c3b287250e460bd418a820b185a316c09d8bf918b904ee236813a97f744c464d4bf98ada2fce07d8c6297df1d8c3b28c290e4a2f6c5f5c31504152d6e3ff83c8969f2a443e88b4e953f1d9c3b1803b23de2a7c3138b5a95271b3454987d116a12ee63668b86971b46a400984ff0d7a)))) (q (q (ReplayFast.packedGroup 6 0x6961f3813b89c60ea2082c2bb0a122a9203fd181037900f6412879080770ebc03f85fb0bee1da43b28393071e0e2401d8617038e071400682a1033e0814007803d2299010e6378c7507ce31b201ec38f07120ebc2fd807f0076071c00681c50542067c1c98617040a0ae40078013054a176c2f6813b013e187424781c30c360e542f485e3062206948d984650a4623ec58b8043184900ee1d7807f0bf60e4c1c7803b0c2a2e3201dc13b00762d3c3de8acc807704ec2168c050bb617b404f848f07020e4c137803b075e01fc2fd838f007a10e43668a1f0c42041456446cd8eca1d8c365c3150e4900f63b285f70ed219bc1c4842d070204ec60286cb06320a8c2ed85ed013e123c1d7803d0c42287c0cc8bee8d9700ec3b287630e4a1c8c3b687bd11fd10b641f842d0276027c03f8381072609bc10f8b3b0bb617b424786cb157200f609d809f07020e4c13783af00fe17ec2fb838f0402080c88f81990336432c0068ca7007a2b22365c42d0276027c1c0839304de1b32216cbd5072a04ec04f807f07020e4c1378223062246cc10f85db0bda123c1d785fb0ed21d9c1c7842d122e184c1008203046a066c078800d0d9600f4494825718c924a649580a11232188c494492b9472188c515491784ae31a2216c381071e1b1c165842c922728f4050892e8d9728ec050892a885b01fc09d809f07020e4c137821f0bf6176c2f6848f1676178c11183110d8e10b42bc8435229e0e548d985e90a46010c3b3876312262d145b6442d922e00ea021c7670ec610b48918042885b1b2c36b8b1a875f10b430e85db0bda04ec04f848f0c2e0ebc3b2876314e229a439287230f7a0bd42a88b4f0f8631d412a8bd694d310b45388393075e0e0409d809f04da185c541842d0c2e0ebc09d8a6904aa31d2534c42d14e218742ed85ed0276027c247873397aa1f0a216c733075e0e4c1c0813b013e099c01d85f70ed21d9421686150c3230146328c7519521db432a8b11152510b639983af007604ec04f807f0bf61d943b185ed0bb6123c2168439143e15c43914a1f8276027c1c9838104ce30145a78a1f0c261b346594a1f98163192366c5db0bda04ec04f848f071e0e0436382cb0d9910b609d83af180a176c2f6809f091e0e4c1c08267071210b43de8a1f0632184c15282bb159a29a46594acd980204ea534caf118d62a94649442d82760ebc602803b0eca1d8c5a7842d0e4a1c8c3b688ff85ea154462b916318b910b609d83af180a10b2399c62107260e041d7813b013e099c01d807f0bf617b42f485e3071223fc6028a5f07a60f4400684d723860ec420b80110e66141a47fc62107260e041d7813b013e099c6028a1e8fa30c5c39243af875e18742ed85ed0276027c247861b0c2e29c43e88ca9192211d43e147d196760ebc30b8cab075e29c430e85db0c3617a454f88ff039229a436b85230fa123fe1ca813b013e17ec03f803b075e18742ed85ed091e1f0c5a78439236610d43b4821f14be453c05280a711fe23e431388f694e3187430b807f0bf617b42f4840d082a007c8a143af8276027c1c9838104de0eba51ac6ff0db91f0e3b48a710f8618a43128b3e8f871da43b38b6f0c4e2d021d7c03b0276027c03f85fb0ed21d9c3b18395043e0ebc3e186150c3231a4654825714be0f3433c8471193610d421c914f2366285c51a47c3875e04ec04f85ed0bb61f0c5848c690c26123c566867918c9302e01d876d19552c2601d876d0f860ebc50f8ab98c2632ca50fc5db0bda04ec04f848f107e19e4610483f827611d460a441383ba06ea1d7c03b107e287c30a83af08262a4c1e8876d14be31921d7c6c7075d2a4e30a841307a22a0e52f8caa887315bc21c46cd95721d9c3b18ae50d9a2b8250fc83f0d8e2a0a439c65308511f0e3e18c0e907f1f0c03f8a928f87095c09d47bd80761d6e3b2876307af15b4391419190a221ca01dc13b013e1d943b183930702287c30e861904de064428483d7180a00ec0eb875b082631a463c865503721ef444187cb22de0bd43928cb28eb7287c30c861d075f0e3c1c082ca807704ec50f861d07ae30140c8809f07020e4c13786190c2a01fc2fd875b0f8600ec654867908e2326c21c8423075d00ee50f86150c3a186409d809f07020e4c137819107ae30143ad803b0f871d9c3b18c6518d219e45848a34875f1d6c09d8a1f0c3a0f5c602809f07020e4c13786190c2a01fc2fd85f70ed21d942f685e9071231ac01d8ca914be0f4c33c8471193610d400691c3075e105c008914c8cf31da43b38a5715c2189456f403b8eb604ec50f861d07ae30140c88509013e0e041c9826f0ece1d8c20982bb22661f0c3ee883f15e22c2401d8b050cf21b242fa4b098ed21d9c365867b15f92bc63b3876315ca1b2c5704a3580762c143128a628eb704ec50f861d07ae30140c88509013e0e041c9826f0c3218543b28763079a297c6328ca918ea104c32a82bb037a1ef444187cb22de0bd458443d78276027c50f861d07020e4c137861500fe17ec1c7821f07ae0804101819b15450f5e1eb807f0276027c50f861d07020e4c13782230c2a178c2ed8b3b062215dc8be8c6b04ae1d6c2388c9c87af01fc09d809f143e18741c0839304de088c10f86150bf617dc1c783cd07ae28d41008199033644a251ac07f0276027c50f861d0702) (ReplayFast.packedGroup 6 0x138c35846ad8dfe1ab2877c20d044a43bc0d54ea189c63a82928c2af21f5493e00285fca49b43342fa8bb10ffe1ed2921c6172485492e2378424a4930fa468752478a160f1a922c4ad07bd490e0f481d0a4830b9c101523f85660a8291ec297018d0ad615a91f0828f051c03c50df802a437a91dc60503f61004325523987ca14241f051cba396203a91bc5f707bd48d630a83dea46710a42a884db0a1246728d5c2a91ad5027620491aa813302740018098a463136426b850f242548be395872506ca2afa916c2e50e2d48ae21492298aa213625eec4f509b11ed62378bdc8edf1dbc3da522785761b6a5eecbdd0789489612681bca44710ec5c65221a19a17d45d8824f084e487e2a884d9243b13741d5521b8ae2136290cc60d09ee0ef2608c3e51821485e28484d6a3df14248f752158b72136a909c5590aca17c2908c53d09ad483e00b83b8a41b165426c520389e61362900c5950e5547fe27b84d6a3df154426d51eb898a0eaa8f4c0df012547962fa846f16b547860f681d0a3b718042fe51d781f233828e9c03d0f9d473607c8e9aa3971dcc10651b780260fdc8d351b587e20f7a8d9d0cd21a644f28d7c1d9032546b6643919ca357004c5eb51a189520ee28c0c6152301467623683c8a32b11b41e14afb841e0bd457d47db85f2059c3d787daa31309440de518187ea0f824a7c2f5129d45e664383c6a2ef180c00b8bd7077214ec2c985f0a2e714fc38b5165a28e08328abc3990c0617f28a8d0f50849453e0ee9138a287433412890d3041945060ec9138a2630bd415d82a4a25f0944106512d87d60f1a894c4170bb2147a892c3ed1a15448e0f381a6a23f1bfc35750fd88de43f42124c05980a079c15b81d103a60d841cb511d87ca0f1a87dc2ff05450c1618290faa21f0ad40f291f0981718446055101896a03ca87dc30f072d43c62ce833f02c5437617a820ea1b7078c0e850d988be0ef2868c36302f1433e15386c2a1930fa41e34c1198220f7a85fc1df032542c61078197214f0bd456250a583aa074c12681d7214708348a381928e771cec3954c91a22e1092637c7730326083462bc1d7049a074261dc057002e30e61cc800c82af0e640ab4c358dfe30b63ca886f0db9309607d8f78983f0acc6074c158c2200641de4c1188ce1092607c3150545302e00c81ae97ef0f1c87d842497bb10941f2843b07712ed61fb802100952e0e07d8f7c95f70a8c1538bb8958f0b7c1654ac5854e0a8a560c2a7032d285e23783c8929f1544396494d8aa22b12444c33515f5220e3418a1687770e641dd48819646429a43fc7631581054e0bf815290cf25344a7486580764542021cb23008510e6032843890bf2c8c5ee48518a662e0a421c75f158d20c6591920c904b0b9c5fb48038ece2ed23a5c75d0e95036e0c180da81af060c06b468b8ec21a2a087c181021d042e0c0810a821b060408647378ebe1cda398c75f0e611cd63af87348fbb20c440147af90621eba3c3c7dd0f0d1e2e412878a8f0b20943c2481390be204a410c87f1041207e43f881e90232224408484190a2219a41ec88310851e0e4418782905b2204432482b910221022fac83d0be9174e41685d2905320ac2e947e79052174a1bbc7e706ed1f963f2837696e70e64897416782fa059a06cc18301b105ae0be816a96cb128c5b2408b81162dca55fc763157d2c363b28b0c96c7062c5b14b3783162cda4e6c1891399035600c80d494970e64525499980222662514c39914511eae0c187aa85b71d8416d4c0580224802600c39923552fbe25891ac97d700548bb4bd7873246525bbcbd516ed03d60c580f481df062c07740ed831603b2079c18b01e5057e0c3815e87730e641dc40f1831603c20aec18702b905860c38160886b0e7421a4179830a05e20bac18502e91a4e3b48692876f0e641db43bd87320ef226bc39f09ad13561cf84d4971b195c21343b587320ed21f0c39b07c10f761cd83dc87bf0e6c1ef44d9873e1362218c39d0861044e0c48112822b062408a4433873a10ca21bc39d086d1c6e3b3871a8eb31d8c3ac47198ece1c6238bc7670e2d1c563b387148e271d9c3894177830a05da3abc7630ead1d563b187548ea71d8c3a947458eca1d1250fc059143d2ace1cc8ab2949f06245274b6f867646725b6c06722f92d765918c6e8fc707841bb87e30f8b21fc3e248338e5e1caa3f4c3770ba620cc3f447df8fbe0dda3f5c3770fd61fa25a2c02507c52c6e02a80dd012d213e0ed81ba892317d485f884e8917095c12a8ff484e312442ec848a84d709ac1be8270962f13741d44add873e17a42f185db071e0e2428382b909b22b741514b1181422d72584cb5f00761da43b3864922ca47a2578c2b905452b363b287630e452ae61e28a93a1ae1eca47fc8ff04452a0e64d850b192929c6112822094d31ec40c94835906a17d2467c05f119d28f60318a3b8622088a495d10f0852154449584db873e136a51cc653185528ae0098414943f08ec110492f969e11b45f2492b8a12436a494c119078d0e561ca85db07260e3c1c082610046087c006819d02ea081401f80c2922f098401181d491ff0c442bb48fb87ce14c629883c4907f04641d347bd85760a823c8c39f0bf91b3602f80cc885b00ec2fe43af801e47120e3c7650ec62faa0e2c03b0ece1d8c2f485db2191)) (q (ReplayFast.packedGroup 6 0x31f45f18c45049e449c5a783a914f629a45718ae10d4a32ba4e3c6c90bfe1da401d87670c8e19243d4892f0bda176c24f848722161e1c3298b2307260e3c1c4838118aa2f6c12a8a6918d524be3b487650bda17a41c9838f081e07fc23082470ce51ea63b486c90bfe1d945698b088f0f1d9c3b4803b0d9217fc32481d70c8e0f942f685db093e121c59183930712322c63887a9138e092c4978bd504aa094c5f28c5d2216008c5cb8ba5019e00d41e28787100124be1c48b23093e1b243d48393138e092c1128c710caa322c3b38769007617fc32383e50bda176c243886518ba2c24541892f078a2fcc1064a8380462dca432c7670ed200ec3248393071e06c443281ff221624ba4e3c6c90ed217fc4e347038ed21d8c38147a9964631c432a8c8b0ece1da401d85ff0c92075c32383e50eca17b42f48b5f03f63174207825303721f043df87ff21a60f1c2848b9d0ce60eb43d484d715052e76112820c8d9300ec3648b0587322bf630485fc95e310ec339489990ba2262564c1e70f252aae2f685db093e121c3048b2300761da43b28a690cda19bc0ab8c7708c2463c8654aa78c120e642164a77992629a63b487650cda19bc21d8225173a0832440cbd50ed21d9c3b18afd0cf62c12364c5ed0bb6127c24385e9081a1b244408c9719160f9c63f48818bd217b420685db093e121c36480430caa25ac3b487670eca29a421d8673044a2aac2368881190610fc53b910b0cda2bc4303820d15c62b8465390d30d3a4332440c5e90bda10342ed849f090e1b244b58b230e662b244408aa715e12aae2f485ed081a176c24f84870d9225ac6468c7d15562b2421f847114ee442c5f14a698bd217b420685db093e121c36480430caa25ac3b28763155a29a48858af1173a2ea610882f50e492e763b287630f9e444c5c68b6b8aa21c8a578c5e90bda10342ed849f090e1b2402185e304aa2aac5ef83e717d129a62f685db093e121c3b487650bc611945d18a68955b324c64483e719552aae2f485ed081a176c24f8487191a1ccc364804312d62c8c12a888117c62a9e0f3910b110d1de63bc83a894f71d9c3b291f8910f1da43b285ed0bc60e4c1c48886893f1eac328849f0f8e182c52a8a6987122c8c1c9824b0bd217b420687690ec61b240218a7714f608a4381ca690e062a9a53dc393071e0e241c08c4b18820f9c6224a7787260e3c1c4838117922efc1f38bba94d32f543b48763155619f45564a5580b6115421a47c7873a10b23c9c01f03a11cce3998a5e8d931da43b18b6b17aa2b2c33d8ad08ca31eac591803b0ed21d9c3b285ed0bd20e4c1c485ff0c8e19bc3368649081e11540fd824a893f176c2f6848f08ce1eac59187690eca1d8c1c98389093e19440eb87c70c16181c3c9824b0ce610ac3918c930d9232aa481c22914d11b263648c888f2701841ce87928d930f9c01d87670ec60e9c3f790d7107a0f0c31885090de6295437f86c9120631da52ac3a70fee20e463c8c4f195a240c35081948f8f1eac32885db0bda123c030839d16461da43b28393071219bc33684550496066c3e3800c920719548ec47c780461f1a3d5c6092295194624f8b23007619440e887ab120631d44c38a7b14a9240e2f485ed081a1da452f8a9f110229da41fc3e7107d204608c83c48f572c8c2ed85ed091e17a420686510f56127c01d81d108ce240c53d47ab8ed21d941c983890ce619b4305824b10221eaa53dc7650ec610ac3918caa920717a42f6840d1646297c44091f3106220fe41f83c48ca317a42f6840d0bb6123c1ce8b230076008c00e896b0ca2240c53cc60b0bf919463b487630ca2294c53d8a778cfa29da24fc5db0bda123c030839d16461da43b285e907260e2421d86730cda182c304824b081a127c3c988110f56008c00e865112051eae01d81d112061eac3284903987a312c61f825314bd204601d80dd016a07443288b9b187a077462546518ca22e9c0ed8b9c8ca307640ef8c64893f2c8c3b48765087619cc1c98389073a1064030866d0c16092c3c9849f0102194224fc06b0bd217b4206809f093e25ac00e87ab801e01323c9c3932255127e3b4876514ee29e4481849f0b0a1eac22088110f251e9e653839b031a1da43b2843b0ce600ec1c9838903ae441c0ef8c671752009c0e887a715e202e4130911104952bc601d802703a206343b48765087619cc1c9838f07120e04136821315e11e9e0eb803b031a441c633802703a20e6c3b48765087619cc1c9838107be1e9c9438c9923762f3411d826ca50f1da43b2867307260e0421a821504d91e9e21d87a71932018421a47a7a3762f3402a87a68eeb17fc3ba51bb887610fc642860923754a16172871886e3060c2e98829241605a406c8371021d4a0e003800301e203bc149804ea503177c2eb85470a8246c293fc58b0af149f600c83b8a4f7009c0ea4be18a8614ec1ed4bdf97be2f842f8462d8dfe18b293cc3e50c95442615182a105ea0aec8845277851203d236ec6fd0db949d628583c8a4e7142c8ce527188da1092937c0fb01f237ca936c5cb0fc148a626e9228a4d7029406c52698a12499e26e84d6a4cb0fa46ea52638ae2136a930c4670791497e1cf91c4a4bb0e7c8df525b82ea033292cc335050a0e5a5e3cd7509d237825e1cbc717860e5a92bc6ff0c6149562a88b8ca4a7) (q (ReplayFast.packedGroup 6 0x2ee485f8193054e075c0ed839517561e4c63443958d3617a42f1880509fa1ccc271839507520f9454f47338646318a340c6a7093e01143d5867d18261da43b28393071e0e241c08225045219cc21d845507562f3c2718805178519f621685ff00f601143d5849f0eca1d8c2f685e90bc6176c34a867d18da320c32a86ff0ee212045ef82550ff632243b98ba88cfb1a6c21685ff00f601143d587670eca1d8c2f485e30cfa195463d8c750e4615b437f84fd18e6138c5c2868115d519f634a807b008a127c01d8835107620ac0c887330eda1bfc3b884810fea009c93d81d10576075c36d867d0c591db621685ff00f6011424f803b18ea09544c38be9004e07442408a5512991cce21686950ff61dcc2ff807b0e6631d43b28763175232aa399c6950d4e1fec3b9807b008a1da43b286ff0ee21ccc63d820d044a08a4339845517a51cce3b2876716061a9c34d80450f561da43b185e90bc61c8c2b6842b09fa19cc57582250d562ee2216c49f073610b2353c03b093e0e6c53c8c0c8cf31a5451a45c784ae06e203dc49f008a019c1cd803b0bfa087c334843700f615b4614407b808a019c24f839b007617f410f866900f610da1cac7670eca24ba1b7c819049e138c0239239075101ee2f185db22f623fa023c69709c61342022c7690eca127c1cd8045007617f430485ed0bc602cc23286730c0e17fc43c87630712011c1b78063042e058439285c700f62b4c5e98c89193a32bc21f8ba5160d0dbe1c783930076009c0e88205147600ec01381d1073617f42f685db06de0e54246436f873600ec8ee83de816708ec02c821e808f011c0228879093e0e6c01d85fd0bfe181c30487690eca17b42f185db08ca19cc112836f091a1dc45bb8a3d0cf2095c059467998ba30f463386530d4e1a745dc436f97aa19e402f917b00761d8c3b386f315a60dbc63586a5106a449c0c981db19551a965d28cae8cf3017c33c8a3b07260e3c10086a504162b745fc85e90bc6141c54f8a7b19111a962f485e30a0e0e4c1c78389070231646328c6717ea13a454f467980be00941cd85ed0bd2105c1e586a5018d011e24f839b008a00ec2fe86070c1217fc43c85ed0726011c012805f043e0894334823b0cf2119c06383df01ea1a96020800c8cf30e4c1c782010ece1d9433c8c971906329c5e48653087e2c1c56b869d15a919e601d87670ec6297c33c83e507961bcc52d836f0d4a326c62e8c990dfe076c54c46a58e66449c3528a8118b11cce329884b106a1a1c3688cad22f62e92352d12721e6064c1d381db087e2eda1b7c393071e0e241c08c41188e31345d98c4f0ca610fc34a8b06808f0e4c1c78201007617b42ed848d008e00841ef83e506de311c5ec8c4b08e219e21b7c36f0ee21da43b287630e6619e45728ae315be320c65386770d4a1a7457747338e66076c62e847117b51cce64b847117d10dbe3b4876314c6297433d8a56808f0e4c1c782010bda17a420b8a5f192e31945d38be9189607642388a56808b127c1cd803b0bda17a42f185db07260e3c5708b9d008a011c1b781ff0eea105c2fe860709fa1db424687f50e6629a45558c828edb2e7424f8ae10ec61d9461487250e46178c2ed80470aea04e4443805707360094061891323890dbe3b1876518521c8c2f185db008e15d45708b9d110e127c1cd8021075d011e02287630eca30a43918551215a127c1cd803b07260e3c1c48381100a1db46348c5d18aa2d842fe90cd0c0e1a5463340458ec61d9461487230e4a2b845ce8887093e0e6c01d87690bda178c2ed8393071e0e04013927b03a217f42ff8607040a003c8e28575100a0a6c006817500aa12343b883df07c621ec023804509a62444441836f14222c444ae8a6902122ad25d2c6950d2e32cc4028ca4973b127c1cd803b14f12e6612981b896c31da43b290d3176210a45c68bd5161f0834578c22515e1244e2f683931226221c00880f492271da43b28b0e92231d8c489891115c9244e3b18bd51225066e3b487650bda17a42f18465110e066c3394b4f8b961f9a587c081010619ca57cc80517312bbe3f683a895c3127c1cd86090859220691c86308ee322043b487670ec61dc2569c65319392ade031831704452a7e3b48767153e19f45bf8a8b0c522d22555cc9f09c6329a53dca7b194213946014a7b89c613a45ff4a698ed21d8c5778ae90cf62b624a6c03b00c212040638b6107bd24be5758aed0d4e2ada3fac393071e0e241c09171125e315203dc76917aa253457c807a8337066c0088775082d023e04787f4906319dc2fa47a98cae2c1a3c3c7b903251c0e3ca883d0c611b2602e8174893f1b242ff876900761d9c32383e5093e17b42ed848716461d941c983890f0e1ea44188b5f049619cc381843b14d2271e23689c694d32d746228229177d271e3298865a2be1092418c6c90bfe1da401d87670c8e1e1c32481d707ca271c41886530ed21d941e287fd1762427c21248318d9217fc3b4803b0ece19240eb87870f52127c43289c70ca620c45558c92938f194c3b4876517aa11b45ae8c5b161e06e2497c25504a62f6a432c7670ed200ec2ff86490c8e2c8c2f685e9081e07ec44347a98f0e194c3b3876900761b242ff864903ae191c1f2849f0bda176c2438b230eca1ea449781fb221610244e39171037221943e087bb16ba) (ReplayFast.packedGroup 6 0x66e022803b0bda17a459185e3085a0e6c8e086ab038a119c1f183df0336105c006804507260e04136807b00aa02bc44381e70cd2293c02441c58ee201ec02985e3192e2c8c63a842d194e1a740e2477180f6014c2f18c97164631d43b887f119061d9c3b286070ef11dc632b8045049a1da43b290d31762083457884248d3b1a5434b8ca9100a327a216c07b0bda176c24380530bc6202c3b88607194e32342f485ed081a2c8c63a87670eca2d045a1869d0859202e03d91ec8ee3014c59185e318ea01ec64b8657008a09343b487650cde1dc433645e3964601141c983810bfe178c58482688bc729bc21d8b230d562d7c2ff876900761d9c32481d700f61d94405866f044a217c2f18b150cae311a42fcc7f0cae31b2405ca6f08761d9c3b4803b0bfe19240228b230d5606fc5af91c10eca202c6368c4321524292405c7670ed200ec2ff86490d562d7c0eb87652152202a425c6950be9202e022824d0bc6459c10645e3962a30fa239c07b0ed21d942f685e30c0e11cc336823b08c91e9e03d8c970ed21d9421d843f0ce608ec5e4462580f6194c64b40539646014a191c6251691014e02983230d55014e03d87650ec6178c2ed8053097a1e9c614475b8cae1d6a3bad16903710e568ad8848838b011412687690eca195c3fd8b070ee62c3a029c1c5194a014c4058cae80a707146598053008a09343b487650d2a1bfc1ca8c7b0cae43343ca90d3107a21bc10686310c5608940eb867308762c1c334867b244d0e560e2869b194a0e7c03d803b10f217f43048adc838b014c31081c5072a1dd459d8c728eeb011412687650ec6195c86690d317510e5602987630eca1c9417a8045049a1dd41ca87630eca1c8c2b890e7185d1dd63b187650e4615441eb843b0e67194c89043958cae43020e2c045049a00ec3b2876307260e04392872305ea15441ca8ca3073e17f43048b3b0a3631e48b18467038a47041ef826d2386015439943958ec61d94391872500f6178c2ed87750d2a1d8c3b287230aa21c9417a85f3008a093401d839f14f2202c6268b3b0bfa31dc304821122c632143e787c9049e449c1ca846d191d202e1cf803b04591eae1cf822c80a701ec5538c9d0c4200ec3d58c95073e29e42fe860700a51fd615d87c7854e0a823d5c07b0eca1d8c2f185db097a1e9e39287230eeb0c542ba4771887608943add1cb08491aae3558044833717a42f6840d00f6470c0cd47338736071c006468180424442334c03b07260e0413682690046074a328c7690eca182c48a451b80f61da43b285ed0bc611945d1888689fb18243b4876507260e24339927d1496005c12543958ed21d941d3843b0f4e0dbe1ca8672838b2fec03dc7330cd217a42f687ab06de1944206807b0d36178c2ed8681038a32ac3ad84fd0a362bdc5558b46838b071459187710eb61dd23b8c6810e660dbc2f485ed0f561944206807b0d36178c2ed84fd0a361dc44058b468ee3176c39985e906de146c3d5807b0ca219a434085ed081a1d9c27187708d031eac1b78651038a195402141c58e6607143408cb28eeb195463d4733808a2c8c19186ab87260e0413446818cd2071401d839d0f5601ec1b785e90bda19442068681155a29e462987690ece1d9434a86ff106a2d6487983a7075210ec3558673044a2ee20e2c07b06de1d6c0e287328ee3328c37f880b16a1071634a8697038a328a399c5e30f5617a403d869b0eb613f41b786510cd217b42068b23008a09343b287630bb61c9417a81c50a3643040218c7310be138c5a346818eca1d8c655875b193e1a5c41d88170d022dac023468180761d9c3b185090de62bda334c7ab0cd232221b7c7ab06de1a0464446d98dfe1b62340c7ab06de19a656685730ada30c407d8c8086df01140e3807b00761ccc033877106de0f7c1f1843516da0f94284843b0aa20e9c3f98817008e2cec652436f80f61dc43e3860b0e66019c02281c70d02089433483d7086e154401d8ca506de1edc62991bd180d1a061c98381008a120413785e30f5617a403d869b0ee213f43e386810bfe1da43b28673087610ac56683230ed21d9c3b18ca5195632cc27186ff07562e145bf824f10611a0634a86808ee31d6c61447338f8e182c2ff807b008a071c3d5839d049a00ec2f685e90bb60e4c1c0826d00c2120452a83df07c610d48be83e5082e142421d8551074e1fc43f990d3102e011c399843902ea00343b6c04101891cce1c9838f07120e046248bc318e61a9e114867d8caa083224fc48114a9108e3ff83c4872b08940c941c787260e04012802704dd01ee03d86070f8d01ee01d87670ec632bc03d8cad0dea071c10582c918cd01ee1ca807b18ed0e5656683d708560e521ebc0450ed21d943b1867304261c921cac39516d901ee03d87ab190a01141c98381040e1954136806107ae19446478ca707ce108c233842d8caa2e3a211c7ab190a45f421a856d087632841d386990fd90f5e030848122fa0e562b9856d186e03ec6504045885a01143038c2280f71d943b18699195e0f5c65040458cfa01ec02287650ec60e4c1c783890702127c1ca865518f231ec39184230646315224fc42d0bfe30821cac49f008a19f4340807b072a2be463c46818eca1d8c34b8ba50e4615b4211873319450e56353849f008a1eac33e8c13007620d489390f30d02))))) (q (q (q (ReplayFast.packedGroup 6 0xac41cb4c238a8614ec1f04c218baa17842464243848a08fc1cb423d847a090c1cb4c1786ca16e4377875898271b241f14b0d86722c32606c24f108d301e0308481086930165bb92450d25300e30e802714d20f8c29e841694ef0a2c53b8b7714d12ffe30b864a97f7186c2fe47138a7e1c4a5fcc78100692fd625c80f297e712bc2d8848e97db185c0e94be9802a1154123809697cb079c008801f0c0a185c92181ad00a62f8e0e9836105be00ea5efc61103592f6e3fe83c4966b007c008807b05d20b8c59a81ac80f7012459b807a97b3105c1f04bd586d617040bb4bd38002067c0e84bcf843e000c0038bc983a217dc0d54bbb979209641098bba979b08841118233045e097c1cb4bc983d218140018007035608549214bbb83d2181410f822116b225ac12f82df17752e3e11a821f044224545c747558b661c843aa4bc386c20d641c74b6d8b5e17c429e853b01a92d065a08b6d07be0f8c441c5af11052efe25a80f4977b10fc1d34ba7846e182c33a4b8f802a08d40e38b8f174e06ba5ddc32d072d2ede03182209767093410f4ba9800e0004110821f035606bc5cf832d17512e9e1968ba6975f10fc8a883aa97570e4c10f8ba986b62e9e1438396974b166c0b14ba38b2e058a5cfc1af05ce06aa5cec01103ee06b25cdc3ed074d2e3e11a8015038e0b9c0d74b8589b6136429d852294d3009c5344b77896e1a4a5b5c33914bd2d8600881e716b92d7e2c985f096bb06ac19a81ac96b307a430b81ab0002074a5a8c02707c529763058233070a0de410e82210006017c0d781ab04de0ce40f48a5c9683019c21a4b3b865a06ba59cc05303ce2cd62fb81d2965f00448914b238b7a1d5a58dc3e9074d2c563a3872c9623007c0f781cc961f187493d4a6f94de18c2584c5b10b6e136a583c56d09b52c0e111832f043d2bf60c88844910714f44414af988e210a2570c61d004e2b8257bc2e5045a1c6a578c58d08c92b860e88ae104452bae198813702bd2b96033861d004e0e3c0e88ae1843e0d6456fc2e115812b761118ac1043d2b5e1b18ad58b7605e2569c4710f1b10a43c680ac959b0d740bc4ac1851a0cbc1cb4ab589d20ea2556c1cd15570d641114a9980462a62553c18b0312007c00881e700912a7e0c58185153309840614a818cde19c419c85990e8929ee53b84ad0d26121c13882970b7e030a53bc4ad05161a4a537c7ff108d29a630e83de94bf17dc52ec6750cde296e259869294af14ec527c5b70be128ee2b68436946b0d742da813902e91b3e85b90d7078e1b3c0dd4a118676057a506c6e92459282e29f8718808b14ec02249fb866a0cbc151480385de200a4fcc5890b961cd2364c0cb018e16ec1b186c893bb113421a41178a9a0bc408b498d852e03d21cac1dd0c620e540dd49878a9a04524b5c605035125762fd85f90c9125362b684d8925f1184907491580b2087c1ad82209227165c26c49118b1a164c26c403b80764962482c03b180923fe01d9176911300ec91848878076484a182c03b0609220e01d8b3890f700ec4fd487980762222434c03b1779209601d88248be300ec2f8439780760e5a432c6930516217e118821e901700ec10f81d103aa08c41708396900b1b5c34347d188761f0e23384348d4b1a94524449189221a1a3b7c76f032d1e9e1d58789849e21a21d2c2a707491de68cb83a88ee32774518811f165d049e4c68a0d024e282a3b4c31704411d9e0ee81b88ecb119c615442d873210b23b1c46d10c91aae5028a7f01462412352cb35023e27e234ec063028919a62bc84d88ca3057c04c464780b2025a312c00f163517b689381948bd310fc58345e3804e074a2edc24f075113f61128ac088e744ec899442f803a49721ebc21123a602b21c9c06704410e3e03382228713016c2278434870314241e1420b804e0f820e3c235085d066e34a8c3481732134342407b803e01ea05bc01d16e501ee00881e7009d014e0088788808b134c28f4043905a20d201dc03b00f6305a01dc043073600ec57e8653008602e443c84730bda13f403d85db091a011413081c700a6066c05b83d718b2082c64440b796761a92029c05307260e3c1c4838118820fb405b419b808602e423985ed09fa01ec2ed848d008a09840e3819b049a0f5c3fd8c5922b6146a0cdc7650ec61f4435240b783360e4c1c7820100a60f9402284fd0bda01ec2ed848d016e2fb45cd43d7808602e427e84670ed21d948668bb1084a10ec21f867307ae08ec5e9451b83b606e20e3c473008613f4233819b1906189465387a70d3a2c1a05cc0450086014c0e384fd0bda01ec2ed848d01720e6c0cd800d0a36221c0078c210bc6195c02184fd08ce014c022824d0eca1d8c2f48baf0e461c942a882f522c117a61f68c128bc731b41f68b9e8a37194428d44fd80a60f94022803b038e0f7a021c19b00a601141c983811646010c2fc860912d6146c0078c5080870114126804316ba195c53b404388da011412687690eca010c337866d044a10ec3ad40438bc617a4591819b00a60f943b4876507260e240218c7509fa11841f58b9f0f86079c8a645e980f617b42ed84868bc72c8c355442d803200320cdc05307ca00ec3b487670bfe191a029c0450ed21d941c983890702066c3048053164619bc336846104962d7c13441c585520652029c0531841) (ReplayFast.packedGroup 6 0xf3629f8a0c875b12ec4c643918c1224ba1c6c0630ed10e1e178898686ff0d7c3aa43778c2249f2045c59701150db63678630868b08dc0d481af0006004410f8c3105410c861f683a885ef06ac001822085db0bb408a42dd895e03c213ec39b23cd09e662682a084eb17842f384ab07720edc3068500845711d412b8aa483130d84143826904de0e5c02f82fb0546209411041858afe11020bdc58f0e89053e00a82470355052e724846d1c9d04b6390811f8b661d5a06bd0e301ae04bc06b90e3024a047a093c81d0f3d047e87180d7030a061c095899081af061c06b89cb21c6061441040d7a1c6061431f8947023e052c0a780d706da2c044fb8539024e1a944a88843111605a408690e30c7e047c0c2818b11fa251c0a5814f01ae0db409389510d4a210c4478829145a223442e8347142a0d14510802b005a281c61886210c860b6c1c64127a1c618fc4a3811f0296053c06b8185030e0d2c0968347142a0d1451082f7031623f4190817b071a06240938667030a22942ee837f0eb21bb42fe4189894e01b411587d50fa61e6442c80db0d1600ac01686211862281a0bdc185114a17742f7839106fe196434987970eb1053e0c5818521c618fc08f88fd030e1d843af838d1492197c3308a31013201bc5ca414b83160614871863f023e23f42ee818706fe09f41418127071a19840a5872b0ead052e0c5818521c618fc08f88fd05060e340c3827d024e198c518806f0cc2197413c8a15114a1c9c5e88a1f219617f206bc18521c618fc08f8321128e05ec0c380d70b8a172429685330a7214dc5218a3f13ee28b46588803025a1fac35940d7830a438c31f811f128e061c06b82cf05ba0b5451089f7143a4294096814b0d4a25443938843111e2214449814f0b4a290c37481890e920e320a7c18b030a438c31f811f11fa05ec41784a70e960e34363818882970e1c2f286b50e5a1d1206bc18b030a438c31f811f11fa0c844a385eb02f6061c2f787e50fc20ddc40987a3105228b425080d7029e1fa44a885870296160c3b8810f147e197c01583ad071a105c3108274829f438c31f811f030a28b42e1809f030a438c31f811f114a062c47e85dd030e17bc1bf8477146e1234247841907960f3452185a5025a1d5c3959111146201bc22040d782f618fc19087e109421fac44887e52416062c0c290e3023e23f40c3814f01ae170c036806f024e1dc433587350d4912860c5818521c618fc08f88fd0642061c25084a70ee20e3432f89f90d49053e3f287e92416053c06b47378b121cda31fd0e3030a047451342758506129c13a457d8afa1cc21c6c185030e27d408f8a448313438c2f5838d0e32251c0c581890c8218fc02889a5175a00b4019891e934b06140c389a5023e281a4fbd0e313ee2cca352d0e3030a061c352514b846e08724fbc185030e27da895c835105a1ac2891c05b086d44561148bb8a22319942fe51078caa46ca873c2252279438e0c281870282302286cc51909b5432e2f7839106fe1a4c30b8268a15b016c22a8436a15313dc26c49958c021c14324489d88e209543ad48298f461e6429b8828900717ac0c282d905aa281c50e86b710051ace2f5838d030a2274448874b0d8e1c5c34d86b3132932c62ee837f0dc21d62580c185030e0d141a58a21214a04b23a4c185030e047c852812d031623f425383210bd605ec580922d12a22924393869b19621cdc4478749105d42962ee837f148f1b8c3ac49958e6e2922414c02f094a043c0a480da904304a44ca47df854a1bbc26d42bf8fbe225415f450d9052208428649f793ee047c5234951823e16245244947830a061c0c48951023e251a5fbc46d234e0ef41f2843b17ed3a5607b80fb1d291cee2c6873aa13f16440af4a118b222842659c2fd054532be17d82a2995b08a40c94cab9d5a03dc7c54bd9992e2f62654c5af0a39329e1f39178994b09840e84ca384aa19543424ca18b7605d264fc0911749327617586b70e35326e14780f489f713e427d85f09933113421b478d88e2095c3c64c9787c212ac1f1476f8be61dba64ac33d050a092a649c437095245f2647c7390e5532363a2833319170abc1514c89870a0df409c8318990b20f43d94c83895a1a4a640c311072531fe271911e98fb19542fa4c7b85661b1263cc01121c131de2b784da84b7098c12d839698eb005c86c4c73854631c616f82a48eef175c2ec83e30eee0f725d4c60b17512b7e1ac81af15be47c252bc4a91222136c52b84d8883b0e9c20e83c481ab0e6406a4c6d86160b1c1524c6b801e438a634c9dd0b6210da633c2b323e131961f281d70c99318e0c58185004a1204062477583b21dd48d74c5da2d2064a62dc7050d7d31665c686572229315630087050c99314e112819698a343cc89383a902120652627c2ff0e49313617382df03a530362748b3b87da1bfc1d48c0d0c6108ce00a8247035d032e2fb81f7072e08cc59d82208193032400380ca98970bf41cb4c49827a311e2c88162988b100401083de9887012402784b916c531061508c3f865a0a9261ec2df0c1606b261bc65324e130d6004800b05260a1c063477b87360e7425684868a4b1dec06c45218a4a175c2904c3185c20a1c0df8202985f17040bc4173985e05cc1524c2f86c62b5c0bb85b509b530a60ea81d305420a941ad828705ce)) (q (ReplayFast.packedGroup 6 0x4c5da523b80ca48ea8cbc065232d08e60318238934b18544d252d5873a009405f52d3815a154417a8165028948161ce9204a2070e6c881403f807e45c23eac60704f91966013865900be1f52968c5d70ae94b3e39c87229d232bcc1904ce39d22004467152cd83b61e1a5f1c60517c54b2e0fd92c9802206b2963c05f04414ac6002800917c5161e0308481004a161a595c39d16552d162408b44954f4ac455352798e7219d288ac65522292a9e86b90b7078a49e40dc477196c22a9c0f38053045e1dc249ec3e703b624f25f6c1e917d94b160d681af03ca08f23b8c771072d4b0e2a890ac9ca7194c7294be38c2e2f8a960c7050d794afe39c866c847308e41808220a57b1ce4647872514be4aee1be8abea5730acc11952b78cae3ca2951c739254549e60eb9278a56b13a43d152b386d61d62951c6c50d7e28ec95152b18d121a12957c2250ce14a3e39c928f191d4ab639c86c4a557195482052a983d206aa953c65520953ea63298fa88abf11e423f85f108a2157c21b4c59887e08a462c52a58ca63d32951c54509fd4a86825869920a54a7e7de86991f614a767aa86991ec14a6e2dc87568b0f0f7c2c383e2a427484c37950cf8dfa433a94cc25507ad4a4e5539292920b1c1436145878b0e12044828c06a1df094c8775297846a06ba94ac7050de54a4e5b08ac903ce014c0e981ad050a0d84626839697c7490c0f481ad17c606aa948cc4d00754a3e3918b8f86be1d620c3cb8f046a061a946c2b7035d1f5613087d4a5171b14944c6bd250f0bac505528187ca0f72410c05315920a14410527d85521e8a93dc4e90641432e22d90caa4e3181c80e4c7b89d20aa463d525989d23aaa242c48508fa17c2929c7b71823093c8898c11074d49163298471185548ee2b98436a473181c80a523184ae146a913c0dd012931760ed825318b9144e28983ff07c1484e37c83651645483e172871a90270d740ba45d39026174a8fcc72f0d6147ce30390069eaf181c2ff8f56a3e317fc81e51ed8bfe3bb28f3c4e90d5d47762df81748fc709dc3f151d983b6317662e851aa36746cc41a51d382ba0cc419dc33b0441472e0248b37009d46f627291bca38b13942718d78a38718246c347a58f4a22428e0c6071ddd1df60f0877d10c546f62718eaea377080c0d351b3a1e62e428cbc57322f920461f488108f8710ec3e183c4a2f30f9c40087f7078a1f445c8517784aa11d45c3483390661ac2049c0dd01252c6e15381949023204458d517183a207541708204a2cf076c0e2499583be26528b0c3e90789457e1f48ab4a2a3150408942ed85da01328a6c5d50bc2121a86ed0dd0091447e1f48530a2230a241cb510985921be2880c0cf012d438e1b38174a1bb044408a854b0099166e04980970b36057a865c4630be142962d8927e9c3f0f94284820a8d0317e434040f3800200840794cb1860e0a941b08222994b0bec19a82209943024c880809a993f0bac38d4c9d8ca646b263dc6af1069062e1f6818a97571fb4190418b83be1de20c3c1870316024a079c337066a2eac0794c7189b231a426d40f3870a0cdc19a80f3012531a629d850698c710d42d8857698970b240e74c4587d2332a61ec335065a0e4a617c313044130860ed8195224e194c41a4c1385720c4c6384bf786c200ea5f4ca991c191ab639786ac97cb116c075809697a319543fd4bb38eb21c8a5d6c5e70a452eae04d84b50125114e1ac8396889311242294ba988fe14543bb4b0f86b22c3a5b6c5f716d92c3e1ad8b0e972b17846108c0296b31c7c5ac4b6d8a1e308c26b4b5986661d125a8c1df16752ce632986551c79293e8be8c93149d2cd61ad81d4966717542eb8506960317842f3850695ef387c2368e1c95cb38f42368e3a95c30d9c0bc4adf89ae136c2c58506955b4a0408a4249849209041cb4a9f8ca617d2357d12721e620b40ca83a90c521aba54cc0f91be1295e16482a09493094c28d4a4585ea0a8a521c3e9075128fe1298e3e9477162c2c98436946f195c2144a3189d237e2503ca07086d28b61f383c682330ea408c9246944f0fa429a4a2186260a8a50ec225176528562d78522941b15b451d8a0794ae45f24fccaf713ef151426b49f58b1617c24e5c7fb0576456c0dd49a5804210041f0450586220a8a281c5050bbe140a4cac1950d5218c24c6d0dd0545261e1898a1e92a303ec711494787ce2bba497c1db07ce1de248fc3e903b21de2229c4530be12416441917c91fb15b485642c385860a82452c2532211210e3298bf680f7079c03d40cb8022032a0c4c2e103111e36329878c90530d646254821803e24121a2c60b068920760f38b349007009460947e98c1e2b7a3f2c06717551f861cc8b6c8fab2b8458747d38d2e494a356c6950d591e8e34a911e84eb12a413a479f85c230f23bdc44d18d11dc612f8aac8ed32b9458741538ebe054a3aac61313291d260118ca48d9f183c63d46b5846e2ea2359c05b17d11a961718114808b16bc022469d803e2ce232ec60516b1196602f8a9e8c7f017c54c45ef86221a722f5c6570849179630a923a88730e7c21c45dd8b12210a0a7c60b029d04b61af812c8b930d8c65045c58676327a2e1c5451939161e0308c628a7318745a845378b7a1dea250c615188908ce305823288ef0dac617420b8c3a082a220caa717c9) (q (ReplayFast.packedGroup 6 0x187429c8c970b6217c28d0c5b10b1613bc24285f110d246829ccc229032d4e5e2da85bb09b50cee18882a486030c0419d41ef83d607bc1cb459d8b3a0cfc0af53958b72148a9c9c4a92723100c1dc50a589ae429426d538f89ee220a9c6c39f231547f6010839b001e22d40fd91fd271523fe30183b908b223fa9c5c401004201329c4cf8701f640c2441c88309ad45668ac81b8961f0a941508b0f268f0cb41cb47e983ba2cea1c0c38109ad035e06b87e898a3035c6284c2981ae30a2441c0d711054a4606b9290a223035c8884b5f81ae2d7a99ac0d726694bbe06b92eea5cf035c97352dd81ae4b72527c0d7149d4bc606b92f0940f035c5034bf781ae2fda972c0d725c9114e06b8452a58b035c9a352b181ae4ac28dcc0d72589432e06b90ca97c7035c5f1455f81ae157a410c0d71041121606b8484941b035c506444981ae1122124c0d70491062606b818889f7035c27d423d81ae08f2414c0d71051032e06b80ca979b035c5e6424381ae090a35ac0d70d69096e06b825a9777035c5dd4add81ae2b723f2c0d70fc92b0606b8ac08fc3035c3f04b4181ae2d023b4c0d70ed1202e06b880a8077035c01d48ff81ae23fa444c0d71111221e06b8886860b035c182487b81ae21ea43cc0d710f121a606b886896db035c8dc482581ae20922f8c0d70be10e5e06b839693eb035c2fb83e30b62325c26b8b6d13e94e1e15d85090cf148de22292372707000c21a523787e2111421a83b9000e48da23fc0d708fe17c42ca9382a70b035c226860914520ed400183f507e60fc43bd8c990be2163c9c1c66d0cea4c9e1488b769937022464d466380324c9c5ef860506ee469c331864b0c9e184c2a286b705d61c5a957c23f052a4c9a106c87121a611d412a86551946083434492ae984f01843bd4baf8be62eba5bac61116e9035e06b8c26a703182422689dd00060ee29bfc013017d455e30a9156a6fb001c02548b5802222d293cc60724f14dee21f8b8ca6f308a48a4d149225d30be02c8c2e8edf0bd43b74075823a01d2997c237265d294e18982a4935707640ca495580264812480ca53120200bc4aa490794c22a140538a0880df26ac0378906a6d34da48b7537784521dba9bac77326e74624898916ea6e3182433a52a98c0a4aa29b7c219245d306e2268a4a87670ecc26c4bf18c2e455a460c3f517ad22e645c88ab0cfe230206bcc1b01ae2fc20e7c1e90c2e073a9b6c6570419035e18a857101ad4dae8979369a17246229b3c033006223529b2c39b23151f3632a87cca3b309448ec4c0988de0f125f8cc0917e14d8e23a83c8a6c31bb43ac535f8066236a9aec6190bf902fe1ce80be981303dc6044c1b97e203e460d535b9212029c47c53598ca643e28b2c25322ca46ba3adc25308da1d6a3c4c3210f121e8a965c60525954d5e1468202817f007405f535586be0c629a9c5930a014d4615582a0a69f16dc28f534d8566183c36153238c2200640f9932300a14d2e1f38534a69310fc87c52ff86ba4bfa2a0c54102294d1e00c8bdf158206ba61fc2c9187e295a625c61b18954d1626d84d90a7616dc29153438b5e13629a0c52315bd4cfe03080cc94171c6450589f683a7074c14381d4a67b07ac12e8792a42b1d6455f9214a6770ba415045418a82151c26b4bc9851e2f22850d0a1260a327e29f8c9ea6730a4c07a53379c6611b4718419d8332067436248b58c0a22d299ac53b0b2a17c2999c3390e89216e1ce885a87df0f041f7533186c60b2a997c60b03554cb62fb866ca2230d84888532b896a119209ac13500194ca61ac82caa64f18440d552f389764bca10dc059046a086a992c22f03e606aa3f4c2b30fd14c8e14781aaa6431874949531f866e058a98ec14126370cdc5d1445385be114a614c5fb001230a286dc25d21b52fde16f8c2f17ee45ea657c739191e1c942d9858b0ae9329602c8ca5195d4c6630a85fc981b0774606516d83b245b298bc2c502e94c5630d861d0a414c4e033830704be088a5efc01917bd4c4616281cca5cf28ec973530f8006087a986c067043d0b0e15582c2a61716342bc53098566183c0d453078c1217f430b8a5ea60b0b2430d86faa03b0a9456382a28fb321743ec433b80c60cec09e4ea19d42401480384e71d353a8680e8ea11d3d407627484e520394c0e290851f0a7a0f7a980c13d25ff0d8c1524bcf83c62f3a8eec0c323ba031a97ec02303994bee25d8692a5f317040ba41618b3a058297bc59702bd4bd6188806304354bce14b80f0979f08bc12c8bce98a3000415982a10fd31fa415147818f0207646288036a5e3135c000860d11054bbe1b0828b072d4bb636286bd0a920bac38c52eb8ce219b4974c33d0b2a1d12973c53b149d4b962c5853b0b5e17c2971d18f0c95220e44191a6a5c310fc21352df896e19b296ecc93237245f296dc2df05ca1afa441c3bd110613625afd1a7077214ec5af52d984ae3fca92cc4e324b128760ec91af143a06e28aec25322ba2f42951c607254502f605e8144811b02345d2407b803e01ea065c1f301951dc600f8770a58b0054962455f80ca157a410c60f104106260e4818898ff1a5463f418780b2061a96bc4191f514a4e00f929281e700940794be5801e2f9240ec38b10391b6634a86d8a56318149584c5b8c02316a960c6012581144e30c8512976b) (ReplayFast.packedGroup 6 0x198a56acb99217219f2106c4750006306c22683e5041a2f6a4f6c7390c1a0ee493c93270cd90b5e39c82d686cf031487180c6862f000c05dc60d271d022e1cf806301160c5c55b800d028a02ec16ac36715a9049e737935f1cf1042e0858e771e6613947a8410b821639cc2748f2e8217139c2718e6c8213042416a84eb024e042a4bdc3c1275525964bd89790dae25924dfc9bf13ce1b5c4f6535f8a1639ca97dc00326f949ae0c1817f11d92cd600485fb06b22cd2714c74d275e1c62531c29725f51c76371871d0549127613b802d24d50e8e24e857f074516962d185a5150d0bc62a682f10e3129465288351069a298a4b6c96d26be246a4b6c031005a25b249bc683126d333e71481d9199d496623a93bca05749648159046a88f0d5c3a5408d866e02322ccc53d0962145c96085990be12f8e00c8be28a3b17642f3851ca88b16e496753dfa7be202247fc01711fd510e23e802507e20f72222c4450be14ab630392aca883076c3dc543f8a8a170c94282a08def0a9409686f6a87b000400185b10b6a03321f1c43125ca0f8aa1dc2a1287350e4152523788f248da613cc2700c213ec23d89dc93f3138c29a43cd8bfe17e42fb83cd13f14a6e37c86f506be4a6aa1cc1d303aa31349df543780c22832a1ac4db09b250ce28a943189e617c2021c69500861e8a9ffd3ff0541284604a8a11012d50be123845b24f14eb638f93aca85b0b248e7542b887649e2a14c0171105509e27b80170c1a220aa12c4ab09720312419cc0f062a0a9c41953e594ae0b24152812d21414d3e1f393e514592b861f0934f07bd03062df80c115c10ece30684f7076a0ecc8d3542385460a8417a82bb26d1508630d8a78a83f115433a541da77e0d9c09e524787ce491aa0dc0990cea466c2ce5419896a19c28f4c05523d1505e161823ca8170e5c11e935183ea06aa884c2cb03c60e5a84ec37d058a080a84bd0970eaf1a6484e4753a0d21a5c83241c3a82e0da487e940b0eae17dc30d81c303521d4ca0c93be8eaf502c1b490fd26a21d5c94d87530bae0b24884865d247e1c6a9a8d40b06d2505c9a8941985161c748ea541786d243f4a0582a3055e0e5c14382a50392182c0d5800514f1505607c8e64a82703ec79d541199160e5a752c0f71d49503e07d8f86a81b03ec07b8e72a8170da487e8242a6a30bfc189839704d243f616093509587194c5618af883e307c487e4af98ca62be2569c65315a51ca60308728a8130004a03c6190a32501626d84d728070f8c64b85b10b16308c2f854018a322b7a2a5c54b0a8e179c2ef83bb08c92dae1cb85f704862dac0d74453865a114a9c9c5b1095217c28d0c5490e2d26963018013134a02743bf84a10a76164c2db93930be123061fa86150c0614641f083db000223048d084daa5631814958918ca6330e6c98c53ff86b206bc0d682e115814a563099294a1fb185c3c9801f073210240098ab3009a12d456d80af00fa43f29fec25d03991a962a085470d4a4cea9fdc46115654fe6189839385460e4c15243318ade113c222844b00ca13bc2f883310b7631da198c145027e0cc45d24275a15a29542d88455002e306c30482751452150c60085f08e071a5437f8702a6db08a49b6467d84a619f25e1c4710ca610fc212439385be0e3c1c98bc300754fde14d922e8bc718742f14b9f8bf2088410f81af173e0a1c9df524999fa108e1f5842295730fac55c90be992310fc6485125a24a0f9c9245125a24a3e829fac06714194fce0278049097210323dcc7b903294fc621f865324412b3609f8acd02854fbe9f485f4a7db11bc49553eb87da077c0ca8c850c614fa63ff824f078e4f9628492670751478e127921c871b11bc41f408b80c6486c2b8838d062e022c0a14a9f87d207648f1442388da108c54f51b387da077c8f147d18ffe093c1e287d1074d1f0e1f393e48bb71e548d990d70f850e5620983950f821aa42ed53e797220e9c9f2c3ed1a714f8e3298f44a5cf15bc97384daa7c349a433c53dfa1ae46724fac9f509b524a61f3892917214b9e2b7806525cd4f7626b855710f54b9e97384d8a7b70a8c639803aa7b3018c8e78bf70a092fd61448bf4a7af0dac97c53c38b4a4f0a9eac29505c20e5a5b2d20b01b5190614a86410d251df65b280310c4e1df29e9c30b0e5a0d9415253d1800e000404d53cf869e16ac0b550fd851203c264ac5b109192d3e3368c950ce128ae1de8a2b0769149629e85f086eb0d6456043738be643f206bc0d7247d0dc61b8837306ea043e292810e8e6f0bbc1cb464386561cda2d4c5a9092e20ba2c4c17f0b122d3c2ee44ed852a190a1d1c52f074613b29e6c70d0be1190e3218b76859f0b3c08653cb82fa126c05193c98b56209a9e3c4b519354f162a682f10e2d4f0e36b874aa783145c26d4e359c6a09547fc53bf865a0d6c1cb53bd887e20fa434c9dd0c1232644348c1aa77713bc2f843cf879e12ac20a53b988da094c8b153b78d32321c92353b5837a42e49b652f189ee4bc29d9c4af26714ec625585f0a75f0e2c34953ad89a61b129d5cf2b1e7a0fb467c53a983b233629d3c38b06f609a29d2cf0d1e2e142c78852118a864842192c325032d15762ae8436a74703ec73f5259a4b240a42738ea4a05746f481553a18062036a9cfc66d0522092a9cec2e902211dde2d88776a737)))) (q (q (ReplayFast.packedGroup 6 0xc3639c92c1245e0a920cec75f0745066639c92ad0c0e1af417580870016088c1cc839d0bf619b40cc819d0486053c32584b108ca163439d835f259d088e19a8231072e0c3439286e10445066639c86070cda1af438692c107320e742fd8087255a0bac0cc830f0c96102c1b5824908ca12262ea858d251d0dae30387390d7a19b495682eb010e1c340cc830f0012001419a837d049602241c38048861f021c39c86070cda1af40048005255a19148c78089070e012a0ccc66d0bf606643258825051a463c0ff90cb166a1d44392419987320e6c258840e81234ab404383350c0e1ce435e82eb091219b429b830f0dc22adc1b58335104a066404846e186d200ea1b5c6070e721af495682eb010e0cd4244866d0a6e0c3c1b58399073a2adc048824908ca0c5439d436b8016090c0a78ba506be0dac09e409180160df41af836b0496024409e430f87320e7439c8725259e0c3c2c6824908c914de39c86070d7a4ab41758087066a1224365866d0962116c2f385fb05d614dc412864b0e321b8c8e74641859a15360d9877c8a6f0bac3a783690e322adc97144898e720a4418283970e561c943a8874f0ac212242f3868d0e3112269e6869281a71ce439292cf0b1a16d409c8574810f021c39c80d30e4a28d496740d3810e034c004800b0c0e1ce433786bd255a0bac29b93d708ee1224182828b2479122639c92790e7624e439540878c0e1ce435e92ad010e0a6c39587250b660d9452341c18b1a16bc2f84087a55a181c39c86bd05d649e433780d3010e0dfc0e0408787360e7425987390912021c392854d0b62121a2a6c009001603340628289277d021e259839d07321634232839f0012002c29b85b30e4203142ba808702791226004800b259e323c29b832d06be03340628289072d0dfe1cf839b0a4214fc65486e1259d0706069839b073a49e430387390cde12cc0e0848906fd15262a4840c86ff034c1cf800907320e6c002800b073a49e430387390cde12cc21d92ad054e1af415886cf239e0a941858c29070e5144347829505160a5c2cd804908ca10442c693ab0f3a0dfc27084df92f6137c46344e1916222cc0d988a689bf0e641cd897b097e23121bfc8bd117612fc45f41c181a617ec93c86070e7219bc25986bd255a0bac0e0868f021a16cc392830b28a107062eb89410df61c620b4c257115904369678c8f0ea24d1a069c6070e7219bc35e80d30c66462a069d27906fe4b3c2c68551255a1ce439282f50382181c33784b30d7a0bac34d822d0a9a1c649c985f10d8e2fec34986410c32167c2da856905160a5c064831315d60e1c4b3896f10ce234c0c084df09c2041c4af875f0e622214445888f112605a441780d311c6511c47a40d381a6126c08682d9133d234e469890b1466028456c490b8146029450948d3924a24dc485486790ce236446980a711a925be7058e031c124ee470249679cd639a473793b91ce1257e4f28a010d0626da2a6c6070e721af42a4854d0bae49e41bf92cf0b1a1c940e084bd0cde10ec95682a70d9e0c54185857528a2113414a829700a203e44a5495981ee3b924a5ce671cea39b48d98cd8864f4af4193437fa4f2181c39c866f09661af4956894b0b1a0dfa4abcd011e0a3d648d98f34929749e430387390cde12cc1758c8f065a0d7c1cb868f1282517c94741c18c0e07042fe49418bae38a249cc60724f21ce433784b30d7a0dfe2d985f10e1a1c1c1bf479d9dfe3c4479d8f2f153e33f21bfd2bb0d25070630387390cde1af431981c10e561c9436f837e8383070428484d7062a0d52167c58d0b6246620b5c16b0f3a0b3c4a58683128105ae2d38893240e4f0c0b580a71371207e24b858889d7168c24b875f0b110d56739832981ee3baa0e0d2790c0e1ce433784b30d7a4ab417594610aa216340e09393110e17c42d985b50b5e15a43928aeb045a18cc38c8bfb0d26190430c86e704e60a2c14b80c905ea0c4c08a897906520d5408389f313661a0c4f0435592be259c4ab81b31c690ca674f8eab1d764ee476241c1a55a181c39c86bd0cde51842fe86070e721af4383853f0a921534386852724f2163433784b30d360dfc3928aeb03821a4a193c17f020e25bc4c0897f12ea1d7439885a9111d0706139829505160a5c4bc92bd06522d4c558897f152a24e44f882d9006601b4193810703810ca63af873111162234448881f241613ac4ac8945135a268c4d9818106520b643f5835513e52566083896f12b223744ab806d094a4e824bccb7b24d62df45578a8915ce25e44f3875f06520b641aa926d0bb951861758607259e323c1af832d072e1a3c2fe86df0e32175c947545f8dbe17f295ec5830b0227c21bfc37f257951763478396a8b7186428c83daa8b350d42b385f08def295c164861b2871170e15084db09ae1bdc37d86130b85515e2d785230bbe15e2a2aca5317ef2fdc510545380c60c4451e93db0441514615682b1072d513e00791028fbf15c490d8c0f062a473c35d872706ca1f7c90a544d8b6a05d2a25c56d086151263b987cc8bb70f9c2ed53bd9dc203dc73453af872e08f40f981a6a7570e7c9be8f10a71f0c341cb537d81f239a29afc01d00aa03748ee53278fee20e43f790b7225f06ec875c7f50329438e12890eb225d2f6e1438361037e09a2331c0270c3a0742204c1fb0812) (ReplayFast.packedGroup 6 0x1a2a0ccc6070c7617f20c1c4a927262db496741278c0e1ce435e80fd0e1a4b040939319272a05f650a92ce824f03f404886070e721af409386390bf9049e30387390d7a049c1c384de824f1ce495686070d7a0bac33680870d36034c0938493096a085c370817d030629fc5028a7515122a542d581988307060c2d185a71405060e0c183a3150a2a6c33f8a608307296453e867f151505f60be818311ed085e0938493042e03f430380d30e724ab435e82eb25824fdc33680870d361c9401d813714a210ac2d2853704461d7c29386d7133629941878a668a4f1524547442b94fe2a5c33d8a90833314bc0cc412781fa181c0698127042e1ce433692c109124ab435e82eb0e1a021c2f885b30e4a0c34232422395421b5c53641278e724ab430386bd01fa4b049fb866d010e02749e38126842f03f430380d30e7219b49608489255a1af417593f7010e4b3c647928f06be17640868249051e119404e8127822e049a069c0fd0e72181c336809110fe135c069412789be03f4303864b0c2a2ffc39c92c10cda021c35e92ad05d6149c39292cf05ea154409b84d70076049c064896f042e088a093c09f024e10aa01dc35b0075049e34d81268a4f135c95686070e721af417580870dc2032426f80fd0c9618545ff92c10cda10ec19a82250d3610ac293839706be1d44395873b0aea2adc2e281271c1638143ad8e088a4f1ce407e92c10c0e2ffc3258615255a1af417580870dc2032421584df0cda1a6c1be824104621d6455f85d50bb2323c23282f517ae02348e781271c1625bc6ff85531c19137e07e86070c9618545ff87390d7a1c34960866d08760244956808705d60a9c34d9137088e114458391970be22dbc2b492cf021a45f443f86e1047e0a3c030842b024e37c47008e0d1c0e13948ef412790ce1aac296812709be041c12b8a588857380c9d286aa871f0a348d2410f93c6043c5b843718302168c0cc89fd15fe160c08380a506e1043e42887a50bb9029e2c18107014e24845aa8b3f159628bc3af83532795029e3b0810f1212246447c849906a6029c48e81810b46209a087c28105b200b450784a7021d057647489d5139e274c4eb842b13a103f695686070e721af417580fd02ba1c642eb8b8f071d10ae25385a307450e3e39c86070cda021c95686cf0d7a057494382eb01fa1b8438c85d70bbe0cd4395842b08aa0e3c95d824a89d725cc0838b4c89bf267c4ce88e51342268c4d385a3092e060c0cc442b89ae15d49fb91ce864f041c4988925126a246c2d1881e85e323c40838932859f17740838b8082d7237446888d911ae13ac47040fd8c0e1ce435e92ad05d6057438c85d70bce177c943866d259e1b2c26f80fd08560b3c8ff846481fb4ab430387390d7a0bac043866d02ba4a1c38c85df0bae1c9496792ed0d9604dc29382f108760a9c34d86450dbe0df4139823f050a0a34147805109ae0a6ca268575019244dc4a583270a9a05ac07e810710ce03e470640fd81fa25920b5c9bf0e0e1b94528899f11ca266c4c5893f005e05aa383c9bb0dae2762372c627132e278c4fe817d0b56125c1d1454d81ee3bb2193c6e5064e25144d189b311de27044f789d305b21532372c051151225b45a38b790c4e33fa322d2ad0c0e1ce435e82eb010e19b40ae92870e32177c2eb8725259e4bb436582f108760cd432282a7047e0a34147805109ae15d489b89568d971ce43654137826e2dba36fc7390e4a4ab404383350c0e1af4175864586160e5a26fc45509ae15d20aec7390c0e19b49568087066a1af4175870709be05741cb86418e9e0c2c39245818506190229bc5370a921d2c44b889b0b961ebc0ce8a6d1412241c9e78a848a932a5c5508a87153a26a4294875f0932162229bca8f14b21a0c53e44df888e11442f885690e9a4b3a0aec087050a0a3c11886070e721af4383809117f619b40ae845d08ae17c43a68725259e0bd42a8856b272616d45b785fd070e186426f40a1819202820a4caf7266e05246b08d5f2772356a26fc0c912ce028626f896f10ce234c083899311d602844d744df8192137c4b7886711a6041c4c780a311cd137e064896f10ce234c05380a5020e238a205cccd08ea346a0aec6070e721af4048815d28be1c921d1c5290331057630380910bfa181c39c86bd0cda1b940ae430f8a5e16220aec31502b906762c0873083331d7c2c0830e82bb021c12080910c0e1ce435e84d70bfa0dac36f92ce81234ab404383350c0e1ce435e82a70bf60e74005800507360e64004839f012206640ce83a302ba1424205837d0522090411f8285051a0a3c33681d1009a10ec1b591dd04e21e7426f88b889c3177c2f3846488170bac1cb845306be4b3c37d87190bbe4b421d1c72b0e4a16cc2ba85e10b1a19b41bfc2910d2506762a484b125bd057639c92ad0c0e1af4175808701220e7c1ce833502ba0d741cb82910cda4be4069415d8e724ab430386bd05d6021c0488335061a0e8c0ae866d05220e5c1af83870c0e1ce435e869b06fe067446488a1020e227a1d1c73905d6002c111830d231e0e7c0048399073a17ec1b592cf0dc2074414d837f09c24eaa1b5c58d0aea1764232430d861609220ccc739255a181c35e82eb010e0cd40cc8291072e0c2c186430f8fce172c398419d9146230c46588c9117a23340be85ad0339)) (q (ReplayFast.packedGroup 6 0x2f420a9ca770cc5054635a800c82932dd400c8a2906ee2c342768672826f4f4c5d941358a3a4b92093c4b901dd04861358289122a09ba08bcd6b01ee3662087c45b012d043625d9418820f14f425c85f081fb38bc1298e3881e338c41298e3a81b70f9c0ed86570e050366274908e81a70764053c22915a902967c3850b1f11028e44384da814315ac2f840919be203dc6ff408786d20d6c39240339cea07747344031810e00c430392ad066a1ce435e82eb05220e5c04885fd0c661a4c2f386410e3100c630387390d7a03f4960870d2632028411185230e724ab430386bd05d603f496080910bfa185c9fb866d09121c3405082230be21cac2498725157e0d0c043833503061b84078887f0c724c640cc81270c420e1c064869b00a200a4051803103020b6408680a507de137c29380a7061e00cc49d8371171102963af832b0bba2234448885d0fd604dc13b827f121900c643380310149028e046813516dd00c6051827f006222340ce8643128502961f789850cfe258a051c16b11ba14a446d40a18e724ab430386bd05d603f496080910bfa185c9fb8639263219b438684890306021c0cc81270c420cd434d803b01e202942e28151014221fc1af87210eb20e5c2cf8273070e014406980a310ce036442e8031026e237a06cc88d104610ac4c184df1292254c4bf857b097e04842aa4031a416217406c8137006225c2051c0d30192060406d810701460fbc215888d10ba04dc0878b668147102c051813702a606cc0a440a390c221643cc85cb01b2127421580a31431041e178813710b2172c215849907dd034e2e885cf0b9a034c0b5832701b6041c47640d3894a129c24d8b3e8143054495686070e721af41758087014a19b42e2833501fa1c3404892c10912060c01d80f105ea17f430b93f70c724c640cc81270c421a6c9678551070e034c24985f102e215a418980a0820f1744083815d0946125c08740db92da00cc083815c81a7473c18582eb0076171408b828101b6027c0bb8551061a0bd419a8397046205f42b480d282fb17c422391b0822f045c13f827705e223520bbc5b506ba04e40bb411782a6045c0a4c1491369045e16681b3022e278c34189fe822f045c44587c503c225b4083897d130a25dc2d183a282a725a458f81071385054630387390d7a03f438692c1263214ac0be414995d2041c4b04117859e190c4c240db8ec20c1409b817f10c221642e5864307de137c2758527020e160c2d4898881a70324086817f01a6041c2c1834f07de05241a988670ec2085c08b885710c2218c01588950f320d440a982cd02fe0af40d987eb121e054406d435196262cb429785a8869f05fc3af832b0bba2234448885d026e0d3c3f582cd16522c6455e434f82a62ca41ab8a2282a70d341a783511435034e26f85dd110a2234903885d026e034a086c10d02a6275c47989fd136e16044e2452b8b722e3a052c0fd0e724b04052852b0a5b4b3c2dc928e8a57029430387390d7a03f438692c126322852293c5330a5e25ca26fcb4d17022c8449a858115d90d4e5268b5512762bfc5c98353014614bc3ae93c881a72d9c5208b1f01a624ca182c68b10c221643cc85cb09be067418283ee89bf23b44b680d8860b19ec5004153833a27ac4ef867f13610436442888d240e2174086813785021a2a086c9e31386265c47880d381464f3a052c6070e721af495682eb010e0cd433680fd0e1a02449608489030600ec07893f70c421a6c052810d09261764223928f0e4204dc0698153137e0674446885d23620c14139868b13fe270c36b89ee82a71ce4303866d0d7a03f43868091258212240c192ad05d6021c19a803b01e2043422385d9251e029434d815281a71ce4303866d0d7a03f43868091258212240c192ad05d6021c19a80f101a6032494785fd0c2e4fdc98c8199024e10ec112869b0a4e137c0a9c153023646c2293d0171c6e227426b8ffd156e15d226fc0c909be392c838825708e226ba26fc0c909be3944329846d0ec623ac4f189bd0b0226ba26fc25708ea26ba086c6070e721af495682eb010e0cd433680fd0e1a02449608489030600ec07885fd0c720664086838700a1043604387390c0e19b4086809101fa4b0424486bd0e1a17c42b4856b110e060c95682eb0bfa185c31c8199024e0c341b580d509bd043639c86070cda1af407e870d01224b042448183255a0bac04385f10bfa185c0cc8127021a090411f852708ca027426f4527a59e1ce4303866d0d7a03f43868091258212240c192ad05d6021c19a803b01e217f430b86390332049c96e8003000e013426fce692752399a215c57d033a190c4f443a382fe1d7c2c483a30a562d220b8c87f0b6a4b3a078c4b5051e326c04480f10be20e5c04e846502e2007499f40a5a55a181c39c86bd05d6021c01d80fd258202442fe93f70c7219b438684890306066409380a507dd0c3e14084990d1621843ee830e87df2d0c58e8ae3125a16045b840a581fa181c39c86bd012217f431c866d0e1a4b0424481830332049c310842b16aa24ec5c48b8115fe14bc24b803104fe02941f7879b01b110ae39c86070d7a03f496080910bfa18e4336870d0912060c0cc81270c4210ac24cc67f121d10ae140821710c21f7424c830f8cfe2bb457a8acf0a5200c41f742238e5616cc39242178932) (q (ReplayFast.packedGroup 6 0x364c28486071b2219e44368877224e456c0e281bb1ad50dbe0c287270a2a143c2f88495008a364c26c85090bee074c15d875103c211e4256874f0b0621b4893882d06de18cc0cd436f8c0e15e42c682a3033a0dba319c6330ca637723a8c185092a364c3038a6907ca364437f858315fa18c2144c6ff051218c238cc8350ff6449c8ad912e808b364c0c287190e4e182424a874f1b0e1bfc01084dd0bee1d5c02283df07ca0ea43f787f3107a210431887a303b646aa022c5090a2a01143ab802109ba1824303818d0bee0f2c63489110b2a1a9436d87510b0e04dc3ac82a105764a940cd47598c0e18840c685f7054e0cb43d182b910d60e2c41c8c050fae065a3a8c607031a1d4415d82a1065a0ae41c582e705ba01423a8c6950ea219e23abc69509ba160c3a8c86d0d5e0aa46b3474f8c0e36423a5c4a908c91cee60b872c8e3313743048607092a1d2c38c873a8e97364c26e86071b22125430481850e96160c43a886d049e20b43d182a91ade0c8465a474b8e9636aa393c1850c12181c24a89f509ae009c01084dd0e4e36d46d58db70e972d4465d4727830a00843048607092a1c9c39dcdcd1bd63314398c3ed072a062a393c1850042181c38ccd91092a18246c387e9196d1b6e15182a5203a0b7c1bc82b88d53158c2ab93bb09ad1a2e0ed82512271190e32a91388c6715c432141858982061431985ff0d1506160c291c28373102c549912c830b181c6c887190db613040dc86a9178a2f046f182c90b120a8400f82a71982062c20593eb224e20e434f818510691aa631084e31b260b242c482a1003e0a9c35447198db613040dc8dd91ba6181c30482c91bae37142c482a109c6007c153818b197d1b6e6c491c30982181c1f38d911b1a046627181188983181c6c884c11b2617fc8e181b91b1e36241f393e907ce1bfc34a884710ea212c318862b03be32dc00f8589057619dc36d470d83be0fac537912c8983470c0dc84c10e0f007c37b44c1898206e452b82a70bfe1aa66c7818b196d174e269812d2609130626e81b90bfe136430393e4837306e46c14289908e2114127819127c20ea20dccd89092a06e442787c10ffe093c260934f092a06e442787bb224e076c14481c50c1235ba260c4950372470c42787bb1056449c3e0824f22b6076c30383e7127a06541d4862f0c621d843548bcb1bc2061426087fa8b53019c50341b9837212522d1c5a9100112562ff8d8e83730aec0dc8db9239e045a20ec0f71ad506e615d81db083a12542d181b90f661f1c0ca45a38b4a367407b8d70892b0aec15081db054e06543d990b7037229246de41b9a16e06e441e90d707ce0f1433f862e883b0aec3048dcf054a294c17a8dbb149242e485a41858fee20041f383c5078e2e4420e83a90b4612540c2857f0a52174a380c5f900222b6a0dad13103691be615d87868dd3137429a46e583b616a499386e190024d3a36fd4510aa50a2630386091b9502be0038003009e01240578289166d047e309811e8d9f0a9460b8726811b000c18a8c0f247615cc04681428d5b07ac1864643862a1ab402e86428d97009492e46c189b20a8c98d81428d5b0c542b8872b21e2050a355c47517fa0c12345c0f91aed107e3fb881b008e1a5c8f5841f0ff5191612993b48c87136426d8641854a0a8c56b931c8c7714644fa463985460aec17a90bc8c6717fc6ef45dd98ae4db22e8c24d26d9173e32b85cd845242c22e5c7b70f8228722e2c43f24a632b2054c00f0aa901d611480d1235e09443d987b722aa1e2c03a80a88b57075c12686628b53456c41c912e8b4f1fd40dd45a580c632c4a29459f89ae0a8436082e50dd2282a2c6c2a70d5a4fda2c4c5f72875160e2fb802703a64e1c4fa44b980ba0332020c041097203d22c0c2e105ce0a821cac2a70f7a0e52293c37d0a4d15f60f7879285c70b8c99d457ba27646222aac39d23e90cae19582a0894b11c412a9162812b2e5c0648001102604c404a42798bee12920e9c02703a609e45874553a1f60a842a4c2c1072d14f6152872b05460ce416f83968a6f120c2f8453383fa0e5a26ac4f10a2213521f9c3f30a1e0f82297c1dd1731149e14991dc88bf117c1db451d8cae417a289c455013513b62a9924489d70bd458a402d92024d9c484802d12b503f607e825525b1137e2ab85f0823f1c1494a86f906ca047a25fc6bf0d8a151494244bb8dfe220433c44a5804e128e52b849d859250e21b6c3eb03ba20f41b6449b83b21ee224cc17d03f207d41cb44979ac608a47164489850a0a242cd43538b16308c1a9442ba7fe0a8a205c1df03290fbe1be941c879b32bc018408b8ae2022a1d1c65321fd04262998108871f0b84884438788e22b0a1bac2c9214101ee008807a8293052460543718c0e0f321b4c37b21390d760058b9e86a7009c9cd435186124c021a7c61125890d0e32a917682e318440b8432b85ce0e3a193c5ad288d0c3e34b8756861b008c9fe43058caa1c02178c01126410b6635a9204859f182489b42cd80324aba15ec02321b50a06008932484ff0bec6454187802a061a13bc011252509ce300890481e7001c079421785c20dd20f0c58d272506762c78b588333170495941838042144a0c0c65521dd05f615b874318b505de30c8613082105c61c88461048e053c276867082d7096442f415da892) (ReplayFast.packedGroup 6 0x294c1508f65054e195c41d8841045a31fc7b742e39de23b949b2839b1dd23b7c11689331efa3dec7bf85fd0d2a1bfc52982a1054a3dd4153865727d6010c68284dd0042136444485510e3e0b8a499c39b045a3ba4777869514a60a9417a91051dc524c61298b0b218124b6153849a8b1316242fe492589ba00c2491c61104862a04605492187d64eda48ed0fd04864c2236fd1930dbd246e28590c8921f5144151490d87321e823aac01901ad179623a825722b1126600881fb094247f42f2938b01624bca0bec17d09320e5c347875492170fa408c490983b21e5441a90b7224e241e0dd87f51355241630287969203183c159923f054612fc1ac871f0e860d1418c45c38fda457a096c4db054a04b42e148f985424ca415148f78022035a47ac70d219e06e2479c50907ca484429a852309ba4d0a472d257190a065234ed28b09b200c4472403b83ce007c34e803b039919760e7803b0cb90dde22b837691e3435c85b83c718ca06ea477d0c9152626aa476c05f28a9223628c85150a1e183427b8891111a17c2475ce91082523a612b832186422bcc3b346a18d4218c21efc8d107bd239e599927e8d8b183427b90a923fe1b142d793ad11cb163c2bc43338566183c91f84bf06d20e3c19982a28c03180498c48e3910e50d2470c39b1545237e8ce846d164923761f3853513f213747b780311ee5236e2fa824f0349231e2ac8bdc8ba7136c2e984d685d311b412988c683df008c5b986ad03de004c56d839725fa0ba405748d998d63422176c2ed0095235e2a38543009507ae1cb81ed05950126074801f03d6012246ac3eb07da37120a5c14b08ea11c483745258b5e1492469c46d0bd123462878484919b08a43c948cb8b6e17c2463c3eb21aa1d9a462c237258d230e11490e2917f0fec2f842dd81ee3b32076c0ed166e0b7444f48bd846e052219fc6f3241e1bea0b0c33f02c122ee00b8a10896f12b425b93808e9f183427b91ff10f60ed219ec609059e326419e86708a6f182497544af80b64b9c29b889b142212bc21a453789de13cc52784da876f0edc255874e88f711ec29b433d867a05ea45cc8b904ae09547fb48b99c66094c71e448b9c6a095c51f40f180c2019c24580f09167005c02d8868824f03bc09384af270114062ea85d70a01155e2ab9202838f18440e348b19e963d1c37f8f48914f164c9dd48a389b6135c2b393ba91434bfc0ba489f80420f7244dc4ef09bd225e0098c38881b12c420647eb8a7650c2222c50f0a2a111444b850f08f250cc3f54897a46e137c218489587f2224e03084df0be224442194555802a15523f2c7e50725041e030802506ce041c1ef47e58b020bec1838ac10fc91016009801d080a039402548918c1a4a2c2c790a88777004c1fb83ba88bf17c4448845f0c06105222fc01709e6117a328c385051a1942448c4f318e922361f891a7076a000425491b491171114279944b27620ee2442c48f289522062699289275921fe3e7878b21c9112e1b380f524ee0df492d4445889611122afd3350e551146032845100ca157c21a445188a2111c0e08a4e90eb18549c6486da70a113491b92e5193210c400183cb1835218e2d785b70861218622b84050026292a42fc3e50721217615d8a5290b313dc018485789d244aa428cc1314a6211619c93f6905f137444147db86d20b2a2d0d3df186d0d263448670863f195c12893b523124da403f831f0f820d248898a370b421f6a415c61d09ae0d4c26d43fd8c2a325c1fe83e0904f186c86c851906a6135a411d15b26e9207e07d8f84903703e473c481381f239b23f9c0f71da91fae26c84df8ac6137a3f3c451088e17c23eecd0d01ee339a3ebd40d1d091f1634c86951da11ef607c8e808f5f03e49d147a581f23a2a3d1c0fb1dc91e7607d8ef08c5f0774317479ba6a20e5a1fec3fd0be11e6612887668f27094c85d867c8efb0d84555477983c607941cb4763845220e4637475f8e06387c0cd427385664d3491f82a304e61c3c994475d8756063c3f882a721a626323acc197031e1edc26e911324aa136224ec00709391cde22c80172335032e8d39353077101ce146873680e30b84618828706c22f6c100826f00be032a036c06d11da01c44ed406d80da01cc49147578a16285a248c65309211d4634a90968e9f2c24243874f27ba13623a7ca3b0e63150c2f84727a72e204a357c0fb282919e61c582b88cef0bec19a821c8c77008431d45338b0214ca316c259092b0bec1cb4353804e0d4a0c1c1830bf217dc53c8d8083071d3c3048d87030a125431682790306360c6c6863b0a32008426b8cb709ba1cc2319c83922b619da0c1c4e304f2060c6c1863307da32da33bc1db0b4f43ac42741838306008427182790bee360c31983e507be169c07d8d7f0b4a157c6c286571b15169e0ed84e30d2e20d43fd86af22b6169a319c3a90fde42dc0ed85a70ef118b6022858381f2359a022c0451b190e56415912707da077c4ca8b3a86df0fb41ca93ea85c717dc5dc8c2b22420894233843b0ce612dc1ef4045892a0614393804509b20dbc0eb81df0a1e0b8c4438d9485c732dc2fb802107f60f7c257805105c627321b7c04509b20dbc2ac8d9486df12543938d930a12181c1b782bb05420a9c6c88695032a1ecc893883d10de20d431686770db10dbe1b78727092a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105e28c84db09ae429493f940328b62f842ec8021082d168e126935e86e31abc49d83710b463daa44fc031264e2c5a2d1c5a31f12227c7d545a38f223eaa1b8c93b1dd23b7c1b885a31f2e3e4c3f7889f1f091fbe0ed825308da29248ac87c10a12444c26d8551146d168e49d8edf06e23ba42d1889f1f425154529805f05761fbc71192690455168e7748eed0b461e460ed86f394921eec886912705ea2b1489a45a383b63e1c1f3846d0b460f121b8c04f12763b7c28c87910c76436409682bb06e21bcc39082a3054e126ca208d0e9287292485c913c9283017c02c8e1724b2365a49dcee9271a4d947cf85ff127224ec7c449398cae17fc129846d12721f2c4048211227a17ac21482f5044a10ec2a8867127a61a3c29e493fa266388249ed2f709b124ee3368a529273213455349378d32242249ac37d235124ce7768eef22ce39921d9c4f7076647fc1da85af261524be7418f871a163e8c15493fb222a3672444c2bb111123c615d876e8dbb1b74689404f960a013a44fc89f14a51be637c876e91df1e947d748e5a28e44f2470c4f71f0e237626c84d711b3154428483a2911b22348ff487786b20c641c182ca909f142c8d647b19f1636849b9944f1c451e9e21f8c108dbb31ac6d246b989b2515c26b4667801e2382319cdff1afe31ac678404f809e3bca196d15d1f4e094c23683e0842f310410b428985420a94196821786320dec15c40db8d2a3eea027c04f0576085c06d8f9b1f2e3d9c7bb82891f2a1a643d88f671f2e076c15d8ee90f4e3e12144c0db1eee085c02782891ece3e5c0ed8f9b05763ba47c286570dba18cc7cc40db842e013c06d86671ee23e047da889f1f6a076c15d8ee91f1e195c36e8fb90d2e2da2333c0db042e013c7748edf109e1ae443b8f7f1efa138c18982a3143e0a9c3338d9890ef3b7c35c8877113f0aec3d84889854e510243bcfb309c61fbe15d83130cda0a8c50f82a7030610fc1d5818f0fde089485b92250439213e7748ee105763bb40ed86991dc61e9e32b8b688ccf31fc21f87a681b7085c02782bb1dd2036c7b88f811f5e3ed43338f8f0f6351041538a208ccf3e041cf82bb0cae08b47dc81db28824b345b482a70d4608a4a1188eb1b4a389c6358d1285130a243c840db809e085c77486dd01b619b4144804e86df10fc91042898626407491783610cce087206dcedf0576036c7bd8f7f1eea3df434a8657106a17d40cd83952226142468284db09ae154426e8a37128e2bbc2338f7907ca227a06dc2bb06de036c14486570f621a547d98fa307ce213c9f487c085133e2c7c68f8703b60f9c14447b18f2a42dc8ae87b0909338746858c6b1b3918ce34a8b6886df0dbc32b888909771a54777436f9f163e3431981db0dfe212443b836f0976008468348899dda1c660ed87188c6718cc7c540db9f563e247cf80db1f591ae6336831305461ae49fb486fa7ee12fa3d8c84f1f151b7639c822d0c0e12fc1cf829b0799085e02782170f4a3ba43d893651dc217fc34c82bb1dc6195c3ca886f1dce142c36e88f086db17fc98c421786da085c9c68f7a842f085c027466d8cda17f21f0c1bd154a1efc3688a6a842f4e3410b83e11f121ec68c5866d80162fda1f0cfad0d2a0f7e15d915c842f17fc9c680310e720f341ac92db05fe0e5c34782d70cda085c1248bef0c950b8e01283df07c1013e77482e3009e3e947b88f811f361ec47da88891f5e294c1508f8f054e195c89a892f224e131c41a488987ce0a8415389368f630db452982a1054a3e3c17a830b0cae3e3c8c587c71f721a5c862436da71a3eba027c2e31dc23ba41b6804f11121a643d88f971f26076c2858a5305420a947c282a705ea195c860868b120606e43ca824d1c36366c68490d724c2442a3d8c69914a60a8415387b10a1623644998657194e3bb246cc2a1054e00c426e892f1dd91ec67d08f87226a195c3d848899ece3db47b4850b11b9013e1b68edf1dd2013c34c8a53054a3e1417a91048c9b142c34c8c9c883f194c55d404f8bfe1a647748a5305420a948c5924f054e0bd418580090f8e222428588ef220a142c7c68d070232107c1f28839032a075c32693c5009d22268828f868f8f00c415694510d6e1a3c16b895d0492463a1b6cee911121f1c7cb8f671f2a0e7c11685fd1f321a541b68a531f090db61cf81db1f26195c481868b0f2a130470d836d11b11f1e77488891dbe1f1c49a839f05423e7c7d58fad054e239249ac7c714a617f415082a5054e0bd44998657126a3e7c7d588e51f5924d649a86951f463ecc1f38937a26a4fa43db49358ff6430441c8251226a065c4d58e230452343c63584c092673e2c7c38f8d11cb076c1f388e48f8f08b4018839f09ba3e7c7d587c7125d2226444938d1f292226774893311111dbe15082a5054e1dba499d38d23163e7c52982a1054a3e2417a830b0cae24cc8638fac92670a9c018945109ba1adc347891f12ba07f46864889a71a3daa171cee907364d9417188891ee23e047da8a5305423e3c1538657226a449c41a822d0d2e3ee2444c39b1dd222247be8f770d32294c1508f75054e195c41d8841045a31fc7bf48898d323ba44448f971ece076c1cd8a531f0a195c11687fb1f3220e40e28e8091133ba4444869914a60a8415282a705ea441434c8c211f1522261cd8f6d0d32) (ReplayFast.packedGroup 6 0x142c8ce880122b60cb21f0c3e11de51d6e236897e87c30114052861307c21b5430a86131f4a3ba47cd846d28aa1b5c02c88dd1b4a13745d743e1808a029430986d507c11c2e8ff88d921510f8677480450c26185405283e10e161a54236831328aa294c5108059245e237426e86bb1f322ebc6d1470b9dd2011430980a50c2a0f8436bc65312b50f861f08f930dab5154510831710a10f861f089730626294c39c922e87c3194c1f046d38bf6260a1f0d45500b20dbc6ce432da8aa294c02f82bb2266385a0f6c7ff222648ca06dc313245e294a052c0db1dd2011432986150c26185c0528f8103da3de2052c0450c26036c4778ee9008a185406d8653065a0294774846d04a60f8424840a58ca63e24052869923590cb677480450bee185c309861501b61b4c19686531f0e18547cf8699126e441c685822927f63672369c6531ec63d947b88f6b1ed2142c23682530b4246745c3843b0ffa1a2433890d321cd036e19680450c263ba43698fbd008a185c7708ee9008a0cb43698ee90c2a3e9c3298f9111ba13dc06d84908da7184c77886170da63b82248c25308da45742fa84910ffe1b5c8ce46d38c2e184c30a8edf0daa1c2c329846d04a6237427b895b0da62334593885f12f51c2e32986150c2623844b8895a8dab21644b98f790ca6242442c892e865b3ba402286530c2a184c36a832d253e17d43ff8fa71f6249cc3d2432d8c263ef430b8f830c2a1b74329895b1f22094c369832c8dbb18547d346d59dd2011430a86130c2e1d6c76f86d50ca63ddc7cd8f931f0a3e5423682530d32142c8ce8b8711be1ffc41846d59dd2194c30986170dba1c2c4c686530e16184c36a8f8f1c4e3ebc4118801101e1fec8ce84c915f11b56329870b0c2e11b44ca86991f12388424586d4932b17d43fd87ff24e63e244118e208e17185430986171ef23e947c38f9f1c3a1a644b746dd9dd2027c38586530c26185c36e898d9f0207b60f68f7a8dbb3ba404f870b08da194c309898d1f1e3ebc36e86971f720f3417a84cf27711b7630985fb121217a436e498d813e1c2c236865313161a647c4825307c31b4c1f0498b88da17ec48485f50bd21ffc9398d0d131331ac6cf470b8ca6185430986170bf63de47d28f871f3e1a64484870b220d1b5618f86d38daa1b4c46f498386de21223adcee9008a1d6c4c489828af71a542bd49898c2e194c309895b1bfe3b842368ef11dc6261618f88230daa20048ce49838c2a3b9a4c0ce270d2a38924b7c8230ff51d6e0228ee912de3b7c77285fb0c2a194c04f802b0eb625d4236895b0c6625fe5d784dd11b925e611491068eb717ec635802b013e194c30986170eb625e24bec69506dd1d6e236895b12e225ec21f8229175e1d643ad86a31efd25ee6d186951b4925e630a86130bf621244b9836e92ef233411482bb0ede441a4bacf931f0e212421f8229006213743ae496f9dd225bc02249739f4a1a547d1496f8c2a194c7738ee508da25bc67849719f1e1a547c646c98d923e6a4b7c3e9129525b668986951a21128e16484a305420a944a4800705d60c1c3168add1895259e96b879521ae46742858eea922f1c5c91682eb054118fe3a4891708fa4ce42e4863e909f1ffc88987b4897712ec7784045960a0112405c4a300122fea350c02304c2017c48b8b030efa202a13cc02304ba47820f6c699109d0116a0a80451dd5013e13c827c808b1a8402281ed009d1c2e1148848809f0e7c02782c914ae04b44a4822d193d07b6350804512ce013c1648c3f054a2524183870b072e18b40f68c4a92cf1a84022804f0592295c61f82a526aa0c6437a837b0e0a0ae2350c04f008a1a8416486f714a604b4152882700463e1428482f51f261aac70d46a1809e3b7c9c68967104e0e7c1648a570dee04b4152801f045a142489283750e42136426e83a90a6a093c7d08d0b0d423e8a4b3d38d009e3b7c1cf8ee90dee194c413822d12cd25a6236919d23de28da4b2c2c914a501160228eea807f18fc130805f0e920a4c01f800c8d3b145434e4045808a3bca4b0c743063101160228ef092bf36946358e268d43077c3db88470d42102a4a2c94f06091b2634a8f988c4b145428785f1004e234412e80e70d9101160278045078351541898a2114a6464c0038c4d07820744412821c878309649b7873f072d01167728945009e3ba44b080450cae3b8a022c39f045a259402286951f66255c7d140459dbe0e7c2fe9193045a0dbc02289670b120aec160895f0492142426d84d70aa213748908c2b15de10ec89283c10c4a491470e4967803e44943ca87fb0bea4fa4577883d10723e847d189951a1525967c58f871f1a0f9c9f4884a92c325140278ee90ca625824b1c0e106cd25861cf85fd1056142401385890576257e776819b2381257621f82292186083c853875887f317c41fc82e292b711b4495495788da254e1f3865712970f1429887fd09ba2ec4915404f809e3b8244bd2f1062e225a26ac5df0bae15e426a45b3911a146486c84d709de49fc2d9833e925b0aec496404f960a013a4a4d29b0549013e357804e86e317d41278819027630ac1e08046809f013c1b88f9c927724ec68741b3836606523c0c3e90f01013e1b88945009e3ec2372d1272269013e1b8804f082e1b9476f4945a71a3baa372cfa70dca3eda49dcc6b1c45)) (q (ReplayFast.packedGroup 6 0x11b451c41b5836a062c0228eeb097603e436a86991d1512ee0da8ee9008a02740c584bb1dd63b7c1df81b10c3e1ec407c84c88f630c4c52986ed0e5a154426683a2899311b474381db1cfe094c52491590f8213243d2d113146d12ee0da804509761a643d286191dcd12ee0c580451f3e12ec30c818b013a3dac0da8faf0d2a3eb47d581db079a0bd4189910d1f1112ee7bd861d1f3d06d67748653008a06d425d86d58c363b8225dcef11dd2062c25d8eeb0f2a435c9398ee68da711844f644bb836a011430e8ee087c334344c48e20836b3b7c774865307c2076c866879521a642dc0da89cb14a506d677181db04a606d4108418b9de63ba4022809d03160f8419684bb062651545298a2105be1b4c30d86ed1eee1c9418b833905711b4e5298a2105be0c4c91783390da6464c0e48397046308c410e46d38daa3dda25dc4bb0c3618647bc83e70ca611b464889871b3112ee25d861f0626294c510919303920b0410e867704620e5a25dc61d0ca60c4ca2a8a5300b248bc6cc836f0e721b92196c3e11dd2011404e818b14420a9c52982bb28823db4a2a8a531442017c1968f6912823d9c18b8c1306f20e1433b81c904dd0cb6a2a80591b2e017c70b80031442294c30c861d1ee23d8c329832d08e21f043dd9113105a10945e1858d08763d9c90c8f6e8703119c9408aee83173b7c04e80451dd2062c1c0861b1dda3b8c3f78ee087c30274776438183163b7c04e80451dd20e0477683e109761b4c32b8423106a17d4866882d0ffe444c8698ee50f6208a457d47b18bee17ec3d8801311061ed426e895f105e31ac6b4927d1b4520be6f9927d1c491ec62fb8d111a26336c65c82a9002e20bc02146d38bee3e3c7c28f8d12e239fc1548653106a010c89384dd0816220c0098d0687c3216477243818316027477483e10da6255c1c046e59f021a547bf438187ce3e3c7c689710ca6212c4a3846d0ffe13741c046d39f16237c32b895a87c33b7c0c5809d008a0f847744325918e1ce401884dd287e13c435f82a7064a089493c82d7096613ae44385f1288a028a1f0c4eb08da0f82275c5f71f6a3e2c32b86dd0e7200c426e943f09e21afc15382ad0d1636842758f7d2326485412492cf24f2159486544eb8bf6247c275893a8d17195c114843f0eb913ae32b846f1309062e76f809d008a062c30d86191ef23e1c3c88fa083173b7c04e80450bf617dc77484eb1f4a3e1c7d086570d163de48c9921503163e4c741885912e63e8c1548043222a1374a148d9c83173e847c386571f4a062c4b98fa318fa2f4441a836f22261dcc1ca8849128a2be20c5cf870cae0e847d0873903164b3c39289750aa20bd4252468b9f423e1c32b85fb03b61b4c7c9885912e61a2c484890310911b4e7d08f870cae17ec2fb86e512e61a2c48486d28dcb3e1c32b83a11f421ce4018818b287e25d435f8251054e1b26372851a89d73b7c04e80450bee3ba430e86530d923dd47c08f7d09d63ddc73e88591efe1a541548043222a1374a148d8289d73df47c087b11efe1a5488d883506de434c5d88871072a3664682944f1c3211c412a8af9060a1a1c2a884ea8f633df436e87390062062ca1f8d050d7e02949fb82550ede3864114944f1b311b2677480450ca63b7c04e85f70f6220c446c86c912e2237c2fb894310be08a44b6897b236e1dfc277845911c5237e7da86951f65236646c88df11c222047c248e189ee46da46fc8df10be216468448df90b23e1246ccf971f1613dc05d91b7002e343c0698da090633ba404e8edf0f62194c418869b0d2a25c47da82531286076c1148da50d3e25b4a2788df1c4d1a7e190869f0d464faa418cee9008a027476f87b10ca617dc41888d912e23ecc4a181db045225eca27898111bf508c2e382a70dcb1b943dd48d98bee23640ed85f70e7200c426e943f0d7e0a9c9fb91df054a10ec1859279265a0a44a2848d99f16220612980a4906320c44b8896d1f66217e12981d90ece1eec886912705ea2b144d548318ca620c46838d0f12860894114803124f232e427890cb0a2a159426d48319062062e39c803109ba50fc8fb818a906307647c58b990f761ce40189127287e47dc4d547b18ca61ec44188835224e216449947b18ca61ec2418cf851f2e076c484868b1206342470d944f1b351ec61b78909219a1e5486990b70e321ec468746dd906a449c39c803109ba50fc55d86bf08760a9c629927887c300c426e88fa814b008432b8739006250fc27886bf27ee0a9417a830b042248543e792cf222615444408887146e0fec23383dc813b011430b86130c2a0f8404e8f811ef23ba43268f7a813b011430983e1014a3ba430b86151062027447786130dba4a7c4b3409d8c2a184c774885f013a3ebc3298a5305762fdc02f8e27226608ac85b84cd0f29027646c86130c2a217c77488df0d2a1a647d683130c26294c15182bb245e0a9c35d849b013a343246fc653062617d43ca87ff216e467428582a505762fdc899805f1c412366309861510be3ba446c8faf1f36194c2368a5305762fdc02f80591c4e369411584cd0bd12366309861510be0c4c77488d90d2a1a641e68fac91b3194c2fa87950ffe42dc8ce850b054a3e544c582bb127d217e7748fa51f3e1a643298795216e294c15d8bf72266017c70e48319ec63dc47b58f691ee6) (q (ReplayFast.packedGroup 6 0x476094811d139118ce1288657089200f488980ad025610a22dec25708de435c85b884d142e201489945738c2631522aec6090769127e30183b488f309440ed847889071a548244479a846146c153916a87c3094441743a58cae11220afc2bb226504de30c8b04824b0eac87a8bc2817b13942718ec8811b323c3038739011a49e204fc11b0aa204bc09581250e5a1cac5ea81611321023617f8313273d01360469437009a3804046856d017a136c284896d013d02f605e808d01e315b426d851521b2136423c813707aa4cd4223944a817b013477d409f811a01349fa8ef6811b027c02680bd090602347b5409f809a02f424185bd1ed501360af808d02be50dc0af804d017a027c7ca93f91f1203c445d8d9e81e3029c0ec937f1a19027e02680bd02be018404f839d27f23e244bb8d9f093e3e7c07883e082bf0e9447e83a5009a02f40af85bd1c41057e0af85bd11663e520afc5bd02be15cc7cf805b0caa157446c8fab044a23ea2b9c65504a21a7ca11891f1a19057e2de815e874b16f402680bd0c661bac2b983a512ee35621d2c3a51afd1bae2b986eb1c3a3564114847918ba185471146eb92ae35fa319c04d128515ce6cf89571c41057e9fc8f88824302342de40bd817a02342de80bd92823b7c05e81211176057a090c0bd1282057c09087bd013e016c035839d01e218ca090c0bd02be04844a086eb1dcd057e05e894102bd15768bc915b1491057e4a18dff00b6115452a855d08ce1954129886911b2508c01e82250156033c04c833702bd02f62b9808d017915ce2de80bd817a250476f40bd928a1abc046c573232e01841ce808d062a02f48df492d981e24b48e7497198ba3cf24b6c47516b621a24b3cbf90ff125164a285bda32e01942b9831512ce16f43964967a39e0c54868814492bf4f6478e4945928225146bf926f12af08a432a88d8928b25044a1d3f91dc520be417916c928312f4241462f87d618ba49fc509145924ce34b893292770fa43e8493783ba190a434c7cf0f8221a2499c25322ba44c45f34483809a3a52224c7c10f9e4dca090c05b024210d48be85690891048602d848308f611242ae408981120482026c04d11fa503247dc5ff215a115452a86710ad21a3424748bb80b6113c1c4912316e602d445d46d58492025a026d3f9009906163e787c104a642d489881bc80eb1e5c824404d809a03ec03a40f183b20fa43e880d38f6e1f044834075a86e03dc461404da7f2013403a80fb1c0e03dc30488311bf101d607883bf01a601d407d8185126501d603a888b0daa23ce07b8e7481a7222c03a804d1b0e1b547984075809a03ec03a8e0511e623ec30188311ac6034c66a48fb9aba333c053407581f623cc44588fb0c0601d4499c0f7106235d203ac075125f03dc66c48fb809a03c447d8d86923f0a9c8b648fb845201d46998b070a1211d45fe867c91e723ec479804d122f25dc6c348fb809a3c6c479c44d156523c61f28a4a809b4fe4026479187d21f442e5404d8f2203c402680fb199607644708e3f014e358a477c8f1006d1e4607880fb01ee1e4447088ee91e31e0c3d989aa91df35d403a8eaa91c32c1c4a6850909ba289a461c8c31d551e46078804d01f603dc6738cb519be0e96583847504ae08a428483a4809b4fe407880fb009a238447787911e9d23be2b684db09b203dc28484dd269639d21d2caa507920aec3fc83a50541238602680fb01e2238479048e58a1213749a548e1960e253428484dd0d774d2c791404d8d76013246cd36b11e2450a35dc39d0a67184c8c5404d911603ec07888d91c1a15b45838a0d129a000c003853b27a60efc90a87230e5a0bfc29986bb122e013235dc6bb1149236644580f111b215b4583850927a6485439688df85ea1aaa46cc88b01f603c412884750caa229441182a7100221543fd819707921a1c3688de2918725dc6ba488b81ee39aa026c8f3009922169e2864e809b0134979864e81e303ec07841218242087a375c481180e016c01285d70dd521a632a93728c87094c3214849984e00c23dac01310d11ec639c82b881e303c4a0646818d0245b2375d10301060d9a364c6eb0e451306488888481e313042b684db09b2281c47e93d30b5217dc0d886c901e21ec430992150e5a20c478e82f50caa08443e7824f114a0a9c3da48318ada136c26c853b140e000c226886311151ed629d84dd0a46218c21d83ab032e37123d8c1b10ada281c26d84d90a76000c2fb861f27821bc4375888b05421c8c35d85950a0d1b262b684db09b214ec1ea85150fce10c2260c4c1227d1a7e01080a8898317fc2604681854e2292260c4c10d0241cc3da839d04a619543d889431c8e08a46e98c6b045a2c1469c90750d3e4152340d13f0d024fe479046818b0e0e7412986550d9239544a1849700b61a0411688b319aa395c722869f8d3e4502364c6550d9220be15394228d93094c0cb882f00b61a048b686c91a9120be4178dde832f19540cb482f8daa060a332c6551bbe065e11488e5032d13062608479a27e2c1c28a856d21b2253409b93350cca11e4a2544c1a27e4fd447e94371e3a19542608e491abe08a44a144c18caa2294153937909811e1e11487868f6b4fe481847b183b60944461851b1ba61f043df8a55007a434c23380ad025245ba36ac22923b113260da8ef28977) (ReplayFast.packedGroup 6 0x134738434b88da132a0a3c34b27b20d2c113814687f3185428a83f8828f051c3e3803d069601740a387a111491f1e01e834b00ba1e843e345c58cae171243fd1e9072d051e43f8147069622964968cfc90ff051c1a587c7925a1c8e07c8cd889971e5461590d709960f222c9c59309fd107e26384cf21f1063e34b84e3083d051e391834b007a051c0c7803d0696473c15d8c0f054e1ee40eb87c71b19063e01e834b0e46051c01e834b239e0aec60782a70f72075c3e38582828f01740c78f2f062a10fc0a38f20906f03e4735414784521e5c2e785510f16051c0a1418f9026303c15380f9087e39ac1148797098a063a3e3c0dd001e473c60782df0eaf007486e4723809a3d1402686f581f239c21a5c03d11da1bd41a5804d036a1ef40f6888a8deb0d2c0268875100a06d2332c22910fe4db21a5c34b0cca01340da87231e8a194c37a8f2101ee11b40c29113085204bc88681d919cd1bd65598f2108761bd461b47238cca01340da80f706da3aea1a5c03d11da1d5c1a58723009a3cb40f68f1a8b9f1f3c3db85ce8eaf00f447687c706961c8c01e81ed073e23ec3ec83e90ead07b632b846d03da06123ecc6530eb6256a3e3c34b0e4601343e387d9115a33ea3eccd2501a7034c3ff824f12824322069c1d901a51f1e026803d06960e7c63588371e3d0d2e01e88ed069619943e38f208f8b1f1476941b385760a9415082f5054e06cc86047c7915a33f21a5c04d036a00f433287231e8a03dc1a54491849a43021a5cf210f8e0d2c32b8f511ea61a5424847c7879a0c2c46188a50f8e31aa391c36d0e4600f44768f1d115a33e2391c36d0fb114ae391852b0e551f66795803d11da0db43ec8665007a3cec78e839f18d6362449cc68b24521e5a3ecc03d11da01343ec8f1f06da34dc456c2530d01214e4848cfa8fb300f4476804d1e3e013401e87d9289e20de4bb8d8a8fb3013401e866520da0e7c63589771ba11e861cc8c328f2f195c9708807101e449c3b985cc8eaf33d46358d848ccb01342dec0fb03690f7e6248144863f49e416b843b0d12214a03bc43f00ed02be0ca9169036d00f601e831f009a02bc0da91cf0576303c153944107be383a2bdd07327b2411460782a70cca015c333892d1a910f7e057804d036a473c15d8c0f054e51049ec87d91e450c7e01e804d015e06d48e782bb181e0a9ca208f468117022c93142f9a1ee17aa043c689194501d639c8086807b00f403a804d015e06d48e782bb044e0c5460793d9167215ec17c831f1cae38fc1298939037a184c85b88371cb10c7e02680af036a4f6460791cf062a15ec03a8e05063e0d2e3098938863f013405781b527b22ce470291cf05760c7c72f846d04a61a5c61584cb15490c7e9ec8e050d320f7c8e742f9807a01d41b68e0884571d5c34c8c8680eb02bc02681b5239e0aec1a582f9077e089c18a8c0f27b206c413582710af608ac03a42f988de0c7a03ac5ff08de411c12b85bd115a01d2115c5ff08de01340da91cf05760c7c11581690f2d08ae9ec8c0f239e0c542bd82bb0456142c17c904e8af71ce42bd87a1245d0d2e02680af036a473c607822727b20d2a44cc0f91d6115ee3e3873906ca1c921a5c5ff06da0aec0d8826b04e215ec16387970f8e0d2c44c903086970d2c44cc25108e222b22bdc2bb27ee1ce444c8653206241dc2bd907491330d2c3ecc471063d0d2e81a82f98d2e194c239403d809a02bc0da803d044f498c2b887df181e473c18a86cf05be041639f82b8807b013401e8e0a80ff184c082403d9286188402680af036a4f648e782bb00fe40ec12891890f821efc01e90d310e211d432a83050f9a328c05586870696089c16d87d905f101fe02680af036a473c9ec807e864f03e4754407f8c420aec23a8257226608ac3e087bf0a1600f44388f1f0caa328c055807f0d0e0b6c44c8326928701344a1836d20d9250e02680f906da3ae24a0c50924ce290a48fc3e911f711b4329894a815f02bc440c0f71be121767078e13033638423ccc607110116f632985bd106d0586a2a8a210626294c9fb805902c2047231dc69512110f8632b83e08b8f076c2e3421185420a9415382f5032a451c10845e58cae08422e3c25708e2171c3e0803d222602b40958af8815f02bc2f2863b01ee336473a87990f76449c20582a705420a8c51082bb05ea39ac32b93688f331e64209885d1cd522ee8898af88bcb503445d863b11f607642e385e50f82142488984db0aa22be247dc0af125d22eea068875100921a628c90d92802135c2f38c9517c1201607b8e6e8f4b142440384d721e6487206dc0f71cd902bea0680db1442294c16f82bb054e515402c800700060c4c3dc81d70a8202bc621821c823b04744c981231449036e06d863b08de18cc445463b809a1ef206dc0db0f4a2014010940d03625154510831314a6000c02c82df0c7640741be854110d118ee1cf863b26b921a610091ca900b1e9406d8a2114a60a9c15d94411e791e9606d80f7009a201473587a51ce921468c18af8900b3d1c78f865508f11e9632b847881b703dc3d2940d271a184c51080db0e7221423d2c04d281a1e9440284a108ce18cc73548058f4a3c7423886328f7b03dc73847a590ea3ce237ad113030904163829295020a1bd21d2c7a507491bae34b90888b4f076c3db87c10b4d)))) (q (q (ReplayFast.packedGroup 6 0x8dc79b84dd0c02508c4344417813e105c8ab86530c220064441842b054e13747b08f5f00863d6a03ec39b00420fdc3bf8bb5001a12d403e9282882f04bc04f8f370ca6182c7b089891ebe1fec41a8823105a39ec07b8f29263216941a282a707c34ad477643a592b239b2196c6951db5057e1c388090e8e42dc0af86fa823f08dc987932e813f04bc08f803d1c02047c1138419025e0cb401e84710c663bdc529831328aa0aec02c809e823f10642398619074a047c20b85a51c02501c010812f1c1e332c42f8e04874b11cc86c85510c3204bc20c811f082e16941f08471074a3bda1f0c4730a32106408f833f23fe186420b812f0b4a194ca03802107c23c6c798885f19ed0f8628c84d709ba501c010886908f20f8467f48699e4623a467a433f8a32186420b84d710d2255c2779213067e1c6c1bd8b229183195c816411f88e6436430c8419118221a428c811e88e711cc70a45c78d2a3982239c473025e171c78386531e5211e47ad45c788e604bc20c85a503163c1c2e38f5a88e718047b0812f06da2644329898d08e60aec15082a713121fec41c8823032a076c79149919e0e10640d892a513121e5485b86f9031603dc9188e74931b3fc434a87fb10463f62239c47320a211e484d44738d2a11ca4c5cf6113131a547af4971a0a21a5482943fd8bbe175c28783fc90432084199891c825f25ec3ea812e908b03dc733482781ee39ea097c12f12f618743bec39b14f106d616082c50aa621141cb412f92f61df430e8827073625c420c81b5004e50ec15d882b0a1204bc4c1865303360f0607b8e76825f25ec3be827d0c3a209c1e0839b12e210640da802728760aec415850910ea3c8c7ab865710ba3d6434a847104aa30ac09790c0925b50ec15d892d03363c146c989391e4d261e0a78233055e1de23bec97b0c3a20ac284802728760aec329877d104e26147b045ef8622018c2f7827f189126160cd8f5e930703dc73c49819e6a066c799497f8c3221a24bdcf1912eb1cec9de4973a48a09540978be68b1b0a8c2c682a48e7715c493183150e76473a4b8ca79044d256e22b83b492af136c26b83db0b16159c5f085f107e22b7a2d9c25515a50e061c08c2a882f16cc20b494ba0461a548124943830609f20eac0270c3a07540e882bb03ae1d7a496cf031e4a1d8c6c849138bae123245dc5511175240e46094090c2a035c434449987360084008849900190cce0f48332812b015404a45a78baa169a05bc017016d1b4e00b86d291e725941e043b38c1a0eca0f5c2e103d519461498650895f005c2574537889a14da448c4f711210cf6226833c8a7b4f4c29e48d78552479a293c2870a4d12261c2848887df0dec1f7458f8baa163a418c6091061202e30d880a80e306fc038462d84be18b2093c8b3024d230e2779432914b18740e94553a326154a3bbc5af0eed1dc63808770913f11349b84049801e012224ec61b09391d46363875090a30e7c00643538c3a0d4a269c39f22e904d6269813486bb00141ae45918b222baa01ec18d007911fe255847e8fdf0e64983420d8c1208321fcc5cf280a143c1fc477d90ea3d6a37cc31100c60cec3be901c8afb0b2c8744285850a24442c78672850b27ec124824b050a15f22c7c58f266a1362379c6951fe11b56415850f004e18748da85dda8b2156ca1a45cf8ab62f722d3c55b12262b322bdc5c521861772294c0570baa056c2ad8acc8a1b4f642de446b83363f8221ed1170bd5027e899809f10a1084646b80b107b9051e23e91b4816f118436a40af9b8240a405b8d26807b10f40578147007a013411381b508d6084407b87ef1ce111ae4768f4703da3c8a234c695128110f605785cf028e00f402688ed1e8a3d3c79081db0cae15ec6c68055087a3cbc00b87a119fa0fac8b285a7044a1e1401a8461220110f60ed8c1d18320f9c2d387ff049e28b41e28b91075211ac234843d0a521434381889f1ea115ee11486f9128106de58d8c0e815f01340db81b5044e01340db81b50b9e051c4798253181e473c15382bb0af6076c05741b78de6194c46181db036e00f4108c0f711da39aa0dbc25304220aec45281b691e700f42e788ed1e41230e0a388f28de7230c026803d11da076c3798f1e914b1eec893910d214e0652444c031207d1e5e20285f08b9f22942e78797028e00f402680fb036a01743d0892d19fd173e2e788890f2f01343cb4889828e00f40268d8f01f606d460791cf062a31cc49682a7057633fc3dc801d001e03740eb90dc8b9f01342e7879781f606d46078889239d173e3cb81471e62173c79147978f2e013446181db1e5a0f9c2d3824f034a227c7a448c3828e01347a347978f2e2296476803c8f2f1e5c4618903026e013401e81470732250c6c48c6b114a33e24a1c22912e1240e4618797026e3c72461c797118620dc48180f91285251602e87a0928700f40128b730cae051c4a28d931286363a4a2c9410d3239e24a1c1db0cae1a6441a9127032a0a9c52291449283433441a90d3224e1732481c0f91cdd23c621d88f091871e5c461804d028e00f44a0802516e63d2c7a38d8b0d32076c32a89029283013479c48c3809a3c7a3cbc0f90f2d1f1e26e84e70062416a3cbce6d0f8e39ac46185cf007a39bc66c944f1acd173e21f85cf0f2e093c8f548c3809a229649685bc8f8f) (ReplayFast.packedGroup 6 0xa8c1ac85c911a20b2c0668211871609a2072c069004a004442880d70efa17dc21582ab0a82039426b8adf24220842072c0110bee10ac155925100d20094428850f07a2266497d839701ca0ffe44393d287fb009430e90fd28760af441482c528210fe692890fd23260e5c30e82bc850b01a4012805f10a223b426d84d70b161694852857907ba4e5c3b68776811b023421a85a5031601a44768826807f01a4012839b0c3a09844528749007e45c42e4828d25e9023623583ff0b3e0a140468f0707fa22fc30a8d030c763d7c41383f91de516ae89891448b3f0ffc783828507fe11ac2cf885f1eb5167e04683ff1a0511ae79483ff850a00f40788227064b21140c542ed8caa0dba142c87505090b8e413818a850b0a141928f06850b0c9477a82ed064a01a4012861d10560a14a1d850905760ffc78186950caa01a411382e300aa20ac28482850c3a03c4012943b05761fec61688b1125a3c021ffcfdf0caa11aa192c43506490f6610b86da864b0bb419283d91e3201a4012861d105650ec28488bf05760ffc27ac9851eb50ffe03480250c3a02342cf83ff09ea3d6c0ef8d950b8a3d322cfc069004a1874a1d82c5058220ac2e786250ac720a448744f580d20094677818b07fe331c6a3861d0b550ffe03480250c3a50ec162882b00aa0ffc1fd85e10b1e13d21eccf37064b0bb4046822707b2158c7878f1319e6195c1f681df0e063c5430383248ac701a4012861d10560a14171943b0a12195402a82bb08a224e4410894088a3363c0cd8d9087ff01a402a80250a1e145446889630be10b8e03480250c3a50ec160882b0a2a464c0ba850f07f6154c1cb829b06721b3c2ac8887284a0b8a1fdc02504ba149c33143d980d2009432a8f311e16187441582852876142415d8980850b01a4012861d28760a1441542ed811a01a401282ed1f7e3f5430e882b020e50ec2848fd10576194c0cd8fd7050a3f62176c08d00d20bb4a1b8fff020f01a40128ba90902187441592e71806178408342ed811a01a40128f091e463c7c67a861d1056077ca1d865305761d7c7948f25050b231c31286de811b0db40468285086a0bb477b83d90d2a3bf478387991e050f6632a8069289e360421a836f1df90bb621a8069289e00f41768d9504523d34345843f09ba1d6426c82a70aa20a8c17a8c5885db00f479442859e6e023401e8ef8811b0db4034808d00c20ffa046c285011a3fdc7e29003203201a4a278daf0caa08a44a08695202a48e41fd408d850a02341ec82ed12723bd2176ce991ffe089c052c0f703150236034808d050a513c6d48dab1b7201a4a2781830cae35ac6d38025044e0bb434a8db5118e1ce401880a510de13c412682a5090a1c9c06642ed9b6620d436e88d71b69023614280690006017422883d90ac602347e586570d16257426e894b09ae181c34e408d8cae01a4a27893905da0dbc34a8fc90062023426e85512691158e142845107b23efc7ff80030736194c1b786951ff6181c116873900620c94176932d0d4a0f9453192fa87b33fcc7e08657201608a44a086950ede401c8f983d888a301a40018285289e36a40c18da71b5636cc32b8db91ad60bb42b1822507f611446da43fb8e721b74437876e85db01a4a27802509c22444995846507f60bb22b1d2790cea36d439786950552215a142c069004a1874415943b267a30142b1851505820b142f0828489eb514427a859e9227005494b4435a5ce10d21ffc069004a120421c83fe912b4ecc061472980d2009430a814707ea4604461849f08ba0b8a1fec069004a0ff430a8481168a48d428a88948ccb07cc8a9456380d20094332443580d20094030848107ff1ca421a856306ce12d426f850f07ba0ffc52a844a917f195c47343f980d200941fc46658cca50120a3c025028d199628a850f00d222fc17145ab887e17142d586649207194c47344518d2a31ea034c451120601a47794903904e01a6078806888a301a463b845100d11bee07b8ee880d31bec034873b11d31ef477448218d2a3d2229cd0fd1041027e013861d013e14e2473c6552085224630e8a7891172c3499646a98c1a223427b91ff1122143c28a83d112b617c2222d237088a1aa426d48778c3a2c12435c9831de11146287845090d3209c77946fb80d23d32334c6952115124624881d48b8f24442f84519a3421922239c25517cd10a677e803d1e1d0cfe19f82a487c31784580866885e3182c178433f95ae050210bc877042e0a82097c4db11ce135a04fcc9712262f62034c09f08320cfc1f08069085204bc70844298fbe0242097c0690ca6384c1f0812f013e06c434a90cd106a434c416887508e6383c2c68e0505ea42d21f0c0691c290f6639c886e87a7171c731415f8f821f3c0c040698ca601a430c8519025e11c412b90d90aa2057c214433f8c320e6c19f86110bf90cfea0480d712fd01a6329833f013e04bc0d8841910ea11cc39d847100d20f8437d8ef080d31cec305839b14f200640b8888300d213bc42883d907a60ddc05143e188e2180441194230c6621ac15382b31dde39941f08ee48df718cc793460191163b8a239ca2114a60c4c15582cb06c2452a20bc1ad26ae06ba19fc09f0832105ca0480d712060cfa20bc09f025e105c329923f05660a8c1ac80d70032004430781b10596160417293090d86)) (q (ReplayFast.packedGroup 6 0x3bda172c3e927dd07b61f982e503da3bd419283f305ca3be42368953096a3c02252c47d23de25b2095c12b0252129225ac617271912be26d84d90a5a14ac2ca8c6885cb3bf41f992e705c9126601186f6890b0eac1e4843b08ce10ca21cc56f09b2136c29d85230b6e10e2240c5090dd111ee21d867088d75144150444f80060004a1e88a10199111620187ea864b0c9477b43598a2e228a192c3f306b20c941f98445089e237438584810aa2136c284847b08d6017402b82f50c81120677a847d88da28dc40490b7277244c4855447b91ba0efc284813508d60bd41518c730d82050c0ac82b888d746743fe90d30bca094c77a413f826a148c2dd813e889f0fcc11384450e1611ac52b8c3f0c360b24227446b9e0a11141f9870b044e11b432a86f31255114628b85f0889f252417582b8888b0d6477e4213a1a62ec410944358c2e462a202d18501550ff6030847b22f90fe63a38a6a86b30d641f9ce6701f23bfa1acc3bf06b20b921f8c47524e90f8623a8ca287b30dd4390874d22fa324c2474381889a0c5c2ab8380860b016c182435980ca15bc142835887ab13bc05143d18c0e0ab438884f10d850f2e26c88e509b50eee2268c990ef615dc2ef85e1147628aa1c0c74f13b90bc61f382f1194d0dbe1b7838101f23a4a1dbc0670f690e0677a838106dd0ec612987fb22b616ac0de438981f2338a1c0c04d01f23a5a1bbc4e515dd0dbe1b78efc8643094c190852f09ba1f0426b87ff127d0dbe17292e71dfd0d6626d84d9060a0cc4360843305fa16dc5d18acc850b15bc26c84db0a760194279833105090c162278017095e0edc1c442f1a4d22bba172c8451dbd0a1623d8432842f03ec264421395f211c412a92d30609083e01f87d51ea10606866879521a642dc0c04069887e187432b8068828f10fc114889c81eb03e476540f18736186453c40e584520572067c229041d01de30e857a80d3171460881d70f9e1744331403f80d20094a038069004a01dc22280cf0e52039402f88ed10a21aa400c803f01e2423433492a5042d03c6072806911da3d8403b844500d20094072805f10a2006439480cf007e1be447686a90db60bec183857d07161c9c4c492a501ea17dc07884f309de0ec424283dd0d9a03144618213021903d6034802516e60fcc0a3943501ea15443b280c481e301dc222872901ca033c034802500be214400c803f0df223b45b984d709b214541ea85790bc2112a01fc03f1055039603b8445050a3d2c03b84450e520394308801911060a1407888e708560a9c26e80bb1e8e010c7a4428580ee1ca4072801900d21b2c43580770e52039407886530c220064441842b054e137403480bb0d96209c14240f180ee184400c888309de03c447142859dde010c77640f187e20dda072c069004a01dc5b980e5044e03c4354850f0bba178423e81470daa1b6c17e83090e8a15f41c5824b14bd085e77e88531e1d03c603484d7288613bc2ee40e581e2039403b84450316085c0e0c03d108903c607280f100d2009403b8b730382089c35486db05fa0c242be838b0496297c3a2819d2419085e03b86a907b1070607293bc81e301dc034802507e622340a386db0bba50d4443821681cb033c034802500ee2dcc30e882b07e6051c28a85dd286a230c0e080251452157400183cb0895033e034802500ee0eec1fb84f309de1a94242840511860f7203bc07710d61cec7b0408d81ee3bc203bc39b011a033c034808d01ca01dc0d886f9086a0a1428a850f11da0bc2072c39b011a033c072859f01e21cec21a82e506b219a4473883521e633ec7a38e7124f63d221acc2e501e2039404680690736009486f873b00ee167c32989890ff6456c1b78d85196e14bc6c742e5811a03c4072923f00ee06c415982a306b20b2c172934d0e76137415d859f1eb623ac68140f18b3e02341e880f10c4a142424088e907a20fe2078c0e50b3e023403b83d101e20e0467d8f471ce230347a44381811a0f442cf8069004a0e6c86f865300d200941f0850909b6135c2a884dd07024d2434a8d9087c30f841fe80f712fa3bba1fec97d1ced0f461e884be81cb167c034808d0932004407286cb01ae4b54312850911d20fe603480250736437c329898906de0f866c78d671b22114427481078fea010a03bc0690736023403b8435050a143c28a8107019e23b437c82f1868a0f842f8858f12222e9a083c51500d20e6c63c802521be187413088a507fa18fc98b86cc80ef0e6c0468077019f185430285fc80ef01a4046810707fa01dc21a8f0e80ef02340348025020e0ff41cd90df0e76167c329807712960dbc6c1407780d200941cd808d21be041c39d865307fa01742cf82b3247e173c1518cb306b20bd41c782cb26120e2c172822504d24d342788485018e033c784820f0f9e1e2c03b8db8820f023417883f908d6041c25f86251e1e120628a850f00d20094030848125aa224c1b384b52705041e41581070a12239c27a446b811a0fe420c865308d614249de84f5811a01a4012861d28760aec162853909e90fe6034808d07f24ef21e8c06907f224041e884da85e3023417893bc8c772c0426c4625886a04ba25fc2b3247e183c15184bf06b225822cfc3a51e6d0d16159834488d7136c480812e874b1cec1d243d180d2009439d88ed01ae0acc91f88c70006) (q (ReplayFast.packedGroup 6 0x9542388b050c12186c83b869502ba446c3d4822510e210ec1a4868483971954582861b0b06143c26491cf1282072c61d8d888a4f3cec2d1860d073217f430d8f410d32149a2d1cf3b160a186c2c185278a1e257c264450f89da3ce20c7c6970d323d72072c0e5073a10d2072c0e50faa1ce428f8f2a81cb149c28780e51e5e149c28785a301cb2c140c788b30c36177c83a90771ba61a5407245df960a186c0c78583128236222d1c1210f4515ee09080fb1dcd14be7528f848a4f1954287451f859e12dc345450f82424fe4287881f2051143e0c7938889971fdc370448384264332240d04107e240ea23fc4db09b214ac26e91f884271e3c10944458caa15ea1fdc65720a10fe626784ca87e7133c329846f09950fb61f88f4a87c711d45ad8c7c86a7180c222431f84aa11d435583c90252461a17cc47522c10b5666581df1c1d07561cc83f883a70e748c6418f804e187491b91570c120d4c22693850006292c611818e810f181c2388255063e08943e6889d0f9610ec4268087257d0716226923a836f00fc16a81450eee4c0c28f85e71929063e23f83e280d3185c0344125887e0492054c4db09021362034c39f23b5011601185df015218742c386590faa0114027836d03a62c1413e82bb036a097433181d70526200c233818f0ca606dc0e281d505f2060c03484830bd10be62ef80a90c3a074c02781b500aa14bc1fd41d5a0c61d7c83041c59fde1d7c7f641b781521f540228f50831f40ec840907f0a1e41f2022c5df01521f5432c861d0b0e013c1b681d3160a09f40da825d267a198c0eb82931006119c0e28045036e063c0ea84e323be0a9c607862483ab3d5c0ea904f1a56194c34c87ed173507567ab82f9087a13941f68cea831f063c78141b78bbe02a430e85870faa013c1b68b0503a609f40da825d038a0114331828d02a610ec21f867303061cf42978650808b198c0eb861d0ca60754799869701f61fec0228839036d07567ef8fe103aa3f8a0e2c0a90bbe18740e9804f04fa06d412e866303ae2c1499e836d0faa19642c383f30a4e07148208d25207e1a8459d91f0838b3d2432a86970ff620e40e28e708a4f02a42ef861d03a6013c0da825d0cc6075c15d8b0506da1f5432c858720b2409c82d905d0a1f19543af43f39fd63f9c7ee8d171fd2143c59d43958d321baa102c0df0b3502a6054826100be45ec2ef40a9840a02a4790420581520fcc2ef802323261bdc10286cb0a4e1954839907720ea1a544a088351ba620b4541858d20aa0bd418a839517ce168c69c45278d9a177c365820500461bdc05485268d9b2a0c05483f30bbe081436684698caa3d442348d8c8d9b008c2f2c6f71ea517767a28f510d2a1772293cf531ea2195434a85e48153008c37b85270d86177c10286cb0b0602a481b903520661b348178653107621042c68315281d1b36090940e8b071a6434b907a8153177c10280a90caa1b2c01186f71e823cfc79e883b1082163418a821681531b2c01186f71e823cfc79e8655106a25042c18d891e5602a41ca8cf88af7194c8134527906e1b0c2ef85270af516f632b92aa8af716f401186f70a5d081636580230dee464c36f860700621ce41c2943f0d7e4fdc35682050619149e2ef86cb0a4e1b5432a812100461bdc366857a8dab1b2c32a86d482330f9c08c46d58d3215ee09080230dee25042c186d501f21b6c054857a8db7361c46d8d8e8dab03ec77745839506160a293c0610242008c37b86df0e72212495193f70a4e0c32366c69701f63ee2365c0230dee185c13c81b528751b0e0458efa89f700c439c822309f5106e91781cc86e3212c1b8824f0996106c8f546a98ca60d2e1a584cf899a133c1d146a189ba138c44440bd89ba00c405e87c71d6915a610488a887fb15a41fe459d8b3a1a7653180988d17227c1bf82ce8d0703dc7d6467f8d3241aa33bc655276d192e7a68f2900d23652323c6550ed50cae02f8261004616943508617119e087c581830723ba0a3c1cb82c116220cac0e6464199f6102c7a3463f8fe61322312c0fb0089186641b8f208bcb3cbc7a7810b128d177e2d58f548bbb49247a745d181f23b0a1ddc60907751716a098f9e817302e43ca45bb9cde03e479d45ab81f239ea2cfc0f91ced16563a8909884f3185c13c45198a32192a2beccb3072d13e630684f88af71e5486b8e791cda246c66c45778caa3ca227cc4f9076915263048b4e8a730f9c1f48d4085cf0b9c5658ad10cf62e2a173c24d17161a0c33f8b5685af182c1218670840b0b9c102882505720a5416b4439807e10e2180c08b07e600fc77d40b181621e82060c0270c3a1da49898c811682096494880c1053a0c042a4452fa39e0c5460782c1245e139e19c87b082a7009c30e8153052a301225fc4e700850d4e4368c9906a64e1208ec8ed06f20e1433b833904de25949fb408b87e607b41df8f07011623b4a2a831327f228840b9818b04e2016425f852f11ba4c6c08e452fa7f23bf2296c3e70ca62bbc91484ba88bf0fa422cc43f138d111600b888309de111426d856708be11649c844458a2e111447f45158ace121a1fcc01710f901fe0de807f07f21efa287c4dd09c600c47f4423b8c26192a059c01708c20e4411d80b317ea191a27ac9dd0ef60cf425b848e897f11b423a8e2a864b001c37b41ed83da) (ReplayFast.packedGroup 6 0x3ce4089c03f0ada253447e93f9160e13745c28d891e3a218c082c2290caa10ec3ae40c194a62884479831303920302043c08701eb027c01640e5807e3c7204fc03f1e85021e016803f1e7200fc4188f2a809f1adc15c4047807e3e9a016c04f1c1a027c0278047005a021c1648f45281a132452b833b0e0e12747908cfd04261ff417c4087809e021c7a940c189fa0872043c04f1eaa013c023802d1e8a03043298f2101ca051c2648d8d00ae021c24186951ea103964b98695010e3d42060c6c70626294c0da82590461027e0278f3b013e013c060409f813e013c7aa409f809e011c79d8f450d8e072c790865706da083c7a78695092101de02b8c0f02b20ce48e38477189d013e54c809f0d52027c072804f00ee011c07a40e5808e03947a68965064d039603b8047208205ac846409f813e039437b80271e85039603b881a813f011c1a5802d008e01dc04f81571e82195c3ea818f1eba4914276883b09c6154426488411065027e03b8047013b044c79c407780ee142c34c80470d8e05741f1848080ef011c04e807701f613242e8804702ba00b404f86991206009c32580e52199027e0238f4c80ef02743638047042e473c18a8c0f18e601dc79c922f010e041203bc0470caa1a64016839b004e077c03b809f075e250a04fc0470d32077c0ae86c706da00b40238655004e01dc30e8c0f054e0c541d0809f02a61fec2fa88391822065421d81d70cc606dc02b8183169d077e013839b181e0a9c5e891151072362c1d784350c8105760ae86990d8e011c0b592a503bd05ae023850c82bb081c0abc09d02ae3c7401386f71e4d055e04e804702ae3d0416480fb067613220abc0270dee206a089c0270dee3d2a04ec09d0c3a3c7430e8699008e169428784c8813b027434c81131e3a007c016804707363c7c32985f501f61e9c26483af1b090276023802d013a185c0ab80470b4a085a04ec16b013a0db478e409d813a23cc2e8409d808e057404e416b808e00b408981578d323c7c7918cf508e2194c61584c51755044e47985d1008e08e2060c0270bc9011e02380c1008e3d52060c12106a9013e16482a505ea044a023c5ab008e048406082c9054a0bd4027926f02271aac26684728183011c16a804f0242195407d8ef10d320fc2023c0470dee009c2e886f7004e15ea023ca990226174440d802d022603043ea8699004e187432a8bd118fa1d8c12788191ebe04ec1f2820b0a12011c9618d948183044c07d8ef301823ca2089c121009e1e74090869901f63b9c13e865508e620d417a882d238216348f6404fa7f204843d7402d805a3cbc0168e07009e00b43d1942d1e6d013e027802d02263cdc0ab84451e5a08ac79a4157a7b21e8a089c02d1e5e00b40898f36824f1a5c34c90668227048401687a28167420434a907e806b378c34a8de0805b013c01a802d1c1a1c1c30481130026049c05992a71e8a4a7492640b38226049c79080130c123d1404380b2824f044c3da820d1e41044e009801f073247441db886109921fcc30483bb062613ec70680b3a7c63d4c7a28f510d2a4932016c035009e02cc0168f550732182421a8bfb022633547268e3f1caa3964236842315721a5424b86d31cad044e1cc84350c122fec089860907322fec21a8f530bba021c7a241139a4e412481d904508ea108c1f58ab90d2a271c112942b208d00b601a8e0d006a02cc02781570c12049c459844d077e412c12a820d0ef6277427a848f0bce12dc2558113059e1524338874304960a340168cfc82af0efc5f881571166147c39c8f2108d23d4a059c035009e16941cc83bf077602cc31f831327b210d41e685dd1ea502ce30493f903a605aa01ac035009e0fb438380b307e6385459c8e1310c207c42858217239e0c5415d84fb10b902ce38383f30946004c30480b30d320fe2059d24d0165128e32a852687e71c1c009801f10b6306c1f280fb1de219dc77143ed806a004c00f839923a2085c01a801f12a90b56090926e806b0b5401a43d99c9e1c34669434ba85a085a16ac61b1609055e164861b0732055c2c4800705420f641524035806a013c1f682d507e62ce41a58e5087e70fcc2de83f981ea11bc1fc43f387e6410216ac4a316722fc434c85830ff6085c41c8c0f054e0b540ca44a389461a6428584818902149e3298f1e85b709541a180ab015a1a1c16d85ad06ae48240b344a38d32142c1f14481a3ca17d43ff848087db0fb407c8edd02421e721f6ca99006a013c1f685aa87e317d43ff83f087db048407d86990a160f8c771403587762fc401a41df845602ce2fa87ff07d900d602784a30a1a149c73180b31aa603ec264831100c6364c0688f5907d6077c01a87830f6629c485f4527809e149c72985839cba248466b4527a54a08ac7a644a3809e0efc9fc816a87770b2430d8a530945013e0278e09009e21dc70343498b6a05e214ec0f91af9013e14e804f20f20a7402785d082d7019c98984f5077605ac188890e813b03ec04e429d809e21dc79b4239842e0576013861d0622018c11c8a3d044205ac12f9291072e0b0414e404f809e2fc41b68f2a81cb015c109404f81ca05747958f2f0692195479887d5009e3ccc0c78f35092320ec248884105ea16321a4c50d1e35072e30e88f282bb21dc293815d010e3ce20aec8770a4e19540e5907520da))))) (q (q (q (ReplayFast.packedGroup 6 0x43c39d810f24a20e7c01f8171002a035c0d883d3080a104c305814f0466091c53c81d724820a54338866f0876118c22d8c71110e067415282bb0c3e06ec28887c123c6135a21cc03f1009104e087925107a610140b88207002a035c0d8860b029e08cc123858124820a5410286710cde10ec2318c710aa2067415282bb01fa06f43e09113171a3cb2202c0150c0a10ac155940a87a7043c1cf8171002a035c0d8837d18da0c2c15282a305760fec2a8860b029e091c53c81d7248218dc0dd86710f8210ec8898b8d11d1043e00a810f0c0a10ac15782ab2816043c1cf890507a50ff607b8ef287b3427c49e43d3802a05c406b81b107a60f641fc43d3802a05c406b83d307f30fec01f9457025d0f4e02a92ff040e0d4418483d3054a0aec1b0890307f10fee26c8b3302b90fe600a80d702e2056c087898b01090fc634a906a810b179c3028015007e2da40eb81ab010a121c064410f8c16043a1f6d3d12336056406f839687af0a94620859110fd056e01f9340826700541cf90df01ae13646388b331222165c0ae941727a1043e1eb805502e2005406b803f08560abc15583ed07e208f41cb81ab01be47a4143815b021e31c4099851501910fce09980c887e3005421582ab0362080a1f6c01508560aac15783d703620814101c37d0406053a102c055002a08f4102839687af182c01f8171002a035c0d8842b055e053c123924105260fb401f81b107ae0fc21f6c4d909ae16bc1eb8579213e0fb21f8c12f25ee31a41f6c91101310f8e0218e4a87b300fc1ebc02924bd0f4e97f83090ace47221ddc6951aa50ede1e984a502d50e1e1cb823d0cc90dfe18482a486bb35942178da086b700641064357891e10c21a9c72d033205021a5c73900620ccc93c92bf034647ec2a284ff0bc20dfa05dc01901750d0e0018a0c866713842c942f987ce0be2196c385065e46ea193cf1f27da3812192c253229d0c7e460851d204d0c3e95b80b51e990c162fa824f0f2a435c172934f1a510b861838494834f244c11a8059194a18140d38915043e0a8417093af18610be61f48d28809f013c3b342eb8952121a12ac43f07ce24a48f791188147114405140b584aa155452a80b50d650b6e027841285ab10fc90f937a859f057c3ff911312d10a360a1814100ba11da141c6d7204d054611b932f06ba0542043c475010d096611e81aa84af090c0d5425594aa1acc5f990ac847317542eb83fc845707741f5822a8463090c3cd422b81a2259c604421d80c628f4188824d044208943ba42178a3e2ddc1c28744841f095c6ad420d8c22057c23687ff222617ac47883c48417115c2018a4a83e33c8c2118cf483df194c46941df807e0d4a03ec01300f9072e0f38332836f00fc570416b8cd242320b3c32d1db9058601f830482bb00fc5c2415380aa489a0a3c01510f904ae1fd908a823b00fc9a2407b80f60122082c30f0b2903962f0858e8183207402440ad808a3f1a016c18d005901160228048813b0e640f74087a2c20344202404fa2b6132a024c301005b00b4043803f1c1200b404380490e0e039428482c9015a089c52b861b187e0a9494d82eb05721c1437e809d009e0f62056c0ad010e3852056c02d0092295c24e8087141a04aa024c087005a01241138e148093021c70a802d010e02b408e81050182381c7058939096a384c6ab8e0f123e14b4665869500923842082c11d005a02b4043803f0ada253447e9345086213746ab81051c0d04760168087023a04ae440818a823b4fe470240498dbe00c4352804882270b0423540ad810e02b470a40f5871621e2060c03f1c1102b60568207010e030459c802d007e38247098e0b08da21647088df10d2a0aa441a8c2b105a154423f40ad810e3814043802d015a3852060c087005a10e404840ad94422164529811d1825021e089802d0182089c04381470caa046c07a80ad0a12136c2a882551e9a1b5c1c386d11ec102b612a847506861aac9b182f50ffa0a8c3c790d310e20a9c05580ad0f9a1a1c25382830b5a0d5c0b3822905b61eb40dc8b6481eb00fc07a4113805a030411385a51e510306043802d02260b2407282a50a120bd4355802d0226039428482c9054a295c153861b187e021c095894905d603041ad862d063104ae4b28600822704ac2648827010e04ac2648153022600b20abc69527d9044e8c9921508ea19540ab8113063e142426b84dd0a620f9c25a8f4682af1954089831f1e5a3d2c28491ff1e921a540ae412b82a600b40438869232615b4583921502561cb20a9c02d010e05cc0a9803f04e213240ab882682bb4fb43de415788ea05843004153805a021c434894d27f22c1c41884dd0a123c6c25a86ba828f0b2407282a50257142446f40f580ca15bc26d8b850a124e5c46f814481cb0b242e982a4809f295c30d82c9044e25241758c3f009e2372060cc4b03ae06543d990d726c5027652b849d141a186c01f856f0b4e4f0404e8acd060a4c7a043c0f5005a021c20c822703160304072865502a60b2415282f50256051a0a9c4190caa089c0a940c192ca464c90a831301821cb445d87b682a7464c90a818b022704ac089414788e24a62089c47104aa16cc4a783d6810f00b4043809e813b136c26c853b0b4e295c16489490d6e141a043c087005a051c04e8a0d064a044a0a3c03f0d8e) (ReplayFast.packedGroup 6 0x13c038804701ca013e3008047003218440278831016a0b3c774404f808e0064308888301ae043c05a8f91016a013c77440b5808e00641cf80b5025e01c6189807114a5028e44184ef09e631b41cb8243059a19c422b80a2825f011c05a860101ee20c41ad8e70816b011c30880191106035c05a810f803218441cf8537183617f4166863516ed02d602380b501cb0064308842b01ae0e7c11b8a79117a4cbc54082cd0c6e296a05ac047003203dc759820d1d9902266f48cc71bba0ba46e1404f86b6011e023839f01123bcc21c8047073e013c044d4550626294c0018071811201c2027c0b5009e011c07b83451ced02d602380e511ee02d2072c047009e03dc06d812f01ca1f940878eda81cb04cc07287c1222639c421f8c36826733ac22f8ec8825f00a46be410f846e4c22072d23f057606ec0de81d7049a047a027c047073e1a6c0278011016a03941898a5300e329e4997807122950396023804f00220b640148047009e004479b839f21c21a6c05a810f01ee0392087c0f71afa37f421f846f107e3b6205ac03f0c0a4b2c0448281055e0aac1cb8307054a0e4c163812f28ae0fea027c047005202d40878133009e4fe452982bb01ee3b1c16d8ce4809f00a402380b5021e04cc01f84110d3603dc6be80e500ce1f948e98cef07d224ec4238ed9009e077416d862f069a267492b86310ec209ec0bf814d05a20afa072c0471d8e04bc1e585090b5e24a42bc843b01ca2e9a099c13314a623b415d80f7028e10fc0c482db102211bc6fd4189887e33a41c68cc8828f32d416d8d768267106434d80f7025e14246be843f12523b62087c0b500521a6c023810f01ee3ad403385a90ada09fc0bd82370c162e9c337844710c9043e79b88ed01ee33846b78eb7045637d205ac0290d36011c3028089016a043c07b8ecd072616a43f2827f060e05ec11b81a90cde0aaca2e410f8d361064097850901ee043c48f8cb4816b011c79b80898c0a51541898a530cda000c8a58189265d011e300808911ee004401f80b50266051c77480bf0342011a0a3c03f1f2623dc7d18e8309d200a46ce8657087e4d241d585510fe2136c63890d301ca3e9c36782f5215d04ce05a808911ee00fc772814702663ba4a1b81a18ada25346388b01166624441ab4133894a195c01480110266068412a8eec83430d740c2c3e711f5051e05a8ef2821f10fc2d040b58872022441380db01ee043c0a381850ffe093c9a78ec7286e2c1c05a8dfa828f23dc738839f0ada2c1c638890501ca14aa087c7d9021d04ce0088605059d043e0088029021e03dc6b98185286e2c1c3ff80b51aa9043e0148183059d03ae1cb82430cc902d62849362813703dc6be40898c02026c044809b10d23b9405a810f07d203ac09980d706861164774413387d2094c22c80871dd250dc71240eb805203ac6d1410f9a2203ae32a8050816b21a404d8ee5005233c41f480b50a1243243fc90f322be0ea41d38d6909ba10fc4a68ee8816b2c1c47d8ee8813710e4434802901b624bc07b8655123e026c4708d7281370fa447080a90aa244647384089807e3b9a028c253247e0acc31c403981ee3afa014c0390b4a05c400a80d700720224087803f005201444b8860b029e08cc0eb81f7055e0e1c18482a505760c3c5b44089862a021690d857124c62c04599855e8053043c01f8f1d002a035c01c81b124be00fc014808907f6159c0ad810f12e202d41878084811308cc157814f0b02091c01f80b5002a497c209813307ae0fb41cb856717b6116c06f91e9090e0fca042c1b1002a00e492f803f0052043c0448605010a0abc2154089860a3c6a042c03900ae101497f835106120a9415d8361010900e600a80890c2210ac15782ab07b2051c11a8059038e07545f5803905260e5c650830704c6086a044c0150362022402d8147034e0e4c11a930d187a0aac183825b091209ba044c01501ae02240a381a7046a016415794550b360f6409783f901d6026c28885170b8d02260448147046a30ba0a3c10f0c0102661d583a709ba485c1f4919d1a490226044801501ae0fe2044c39f007e043c0d882c301124944636823d072e0814014814701320a9415d860b029e29e40eb82950a5e1bc40dd867109ae1f0421d91e28133022492882c318da0e5c11e801501ae182c0a782950526506c3378463033a31c2044c2c3002a035c09785110a2e022415282a3058e0abc11e839707b2053c86582930131022616180150362068418382fb046a016410283d90b36022404d41a1802a0cb416181b104060682196c10f002a181421582af080a0b1c15283070c01043e087803f0169068618c82af0659043e00a80d7073e05c40878c6b081a015c1d7852918e215442b8814f0466091c0eb81f303ee00e41578397012e0c2421d82a5057606ec3e09113171a3d32028c01501ae0e7c635852918e2015c01f82c30a82104c11e88b5088a0a8c1578387072e0684074809707a60142222c2fd0b220e5c074919e88270b1c1bf440d873e043c01f81b1081a053c0fd861f14f110360878171002a035c1618541081a04bc28885170c16053c1198247219607ec15783d90132298c540440d8586005401f925118da4ebc1c38397080a0684074840d24220142206c23d002a4ebc1c38397034203a49f980070b350f4e908840c821f)) (q (ReplayFast.packedGroup 6 0x17640448551017b2e3437a40b18266473c15d8315181e039430580290caa02c49fb81f104a6191487881bd044a0d4c3e081ab0aa2444c1b493d508f62e32058c029026608f48e780e50c1603c416382431e8a057c0d581c727aa11ea055c0bd01f23ad46728ec71d921e24765404b827e3522019c1330c1600a400c8033089a05ac11e8c010e7a4f4c121889e80672c1400c860b005206c4075804b0065026681d9049208e41143298042806702640198836813305c401980eb005240ec7558d27021e00a46e081330362473c06582bb1c7e122c238913301a245fc055403381d62c1400c860b005206c4019804b881221840b8861f0efe46dc1fb80210a024d4c2a3804b16be4c8c07680b107b900ce04c80eb041a03e4019836d1cdd00ce07c803319b1083600c820d0131032e02e8204813303ac0998b0500320e643058029036205c432a80990812051c430861f0efe46dc1fb802108ba137428093530a8e012c5af932316d603b418581550aea1cac3358c0b054e086c07b8ed31da2010c76740998052026400c81710c1604cc9288041047a00a4075831506a615842b5823b06da032a11dc133062a00640b8860b00820d4c2a891cf057600a432a81f10c8a094c11281bd16ea1f041b493d52226488c16b40cb8476032a12cc60b028e01c412182ff055e1cfc1a0423d85561e7c15040eb8052186411e813701f203ac737420d841a1bd212ac60b028e49446368070847b04cc09b80190c164944636842b05560e5c12182cd0ce208ee21d80290c163d140e3815e846b336c7418e8b12163a22117c0fb12663a22115c133024202d210dcfaf1f56010c7d64213802a0962102d2510409083e07c80fb1dd21aa47414205a39e303c18a83df05564cc2065c0cb07721cc41de42038c0a07d40d582910a3105060a08605026600a407291cf05760b1c1cb81f5035608940fcc6451e8907c683e80b3064a34fa0f5c7c503d61a5434141eb81ee3eba019c1b10066063c32141dd9a4e335410987bf226507562e282e91e9d071e8898c371e7504fe84790911d9e1a5409f41a786222eda08ac5e70229032e2f384030195068634b8eda83131a5c730417f802202fa0a4c611089a147c1de92e9029105f61ce8a7882f335e46b78d71196a242c6bd416b8772468c1de414d9bc2170c660414785562e720a0c605055607e40d6413fa0e6170c8304139926e37ea099c5ab026504d607c8e74826700a47aa412b80523c8208dcc6b1c19043e07b8f8881d70d6c73880f906b600a47a240b5805202663eb802906510226152814302820b1c02e8178808f213c224404197462e941de40298052011c072805100820c442f78c7325fe4e5c1cb822f25ea096c0bc4051862a486c2b892630d822e8c02840418082027a038c60b01d5010602380410c22006444184f300e215bc032833109b60ee443d843280e30104308801908560aac02380e50052220c5d184f301122184451810f00e10226020801901ae0224023809912e20394014861111062e8c21582ab09e602d40f88f1e8133184400c842b0556220c27984130486052422b8359114d0226020808912060262087c30901d502d6118820b061201c44514099808e184400c888308560aac27980991146115c0a4822504860c2415282bb0f250266014801901ae011c072861111062e8c277842b007e01c409f829b00ba0edc49840898082184400c842b0556035c02380e508260e5c166892280e300fc09a86c100a3017419f4041808e4b9c038803f0362014404490511e36026402380e50052173c0b180d700060d4491f82bb0c1e23dc0d882cb03d6010496d870f2612198432783e5016a38f46df8d251172021a05ac46d08b2083c593408980a201c402382c308263c9491f88f7057605f4121930903ae06ec3e0915b0ffe3c6c17c84cb078a11b481e40518112240c02840998c3e134a020c2b305460c2406b80030c1e48fc62880e5007e0e3c165827326120e2c96d870f07a21984134813f0c9e136c020813901850226044802900e204ac834809902d60ec204cc6d70eb637b2044c0470586104c0878089016a240c0be8098816b02240238071016a04ca044c071063e0222087c0710be6043c08d80510267011c072841305860e5c30582430cca04cc84283211a8504ce0c2909a8237011c20982c302fa02d4023410f8be601c4044c0511e6501c602392e71e52240c038869b0052022479b809902d61d6c09740899206182c038804701ca00a41618413072e090c3328f37013202243ad90870642351a04cc047023600a42fa896f049e444c0878011085e4fbc1f38098821f17d4889824f05ca4fbc1f3853905aa330a04cc35d05aa393a038c04725ce1a6c0238029120602d40388011026625c408785f505061ffc12782e5013210fc692413392060ec434d869502d641ac48f8d5280e3011c34d80b512061814072802908560aac11892ff06120f7c02e807112e20c9a038c60508560aac02380e504620c2401492ff07be1a6c05a805d120601c205ac60501ca00fc16184130c2608c41cb8243002202d4347864904761c2420785e109623234339410f821e36ea097c6951bdd043e6b685c3197903961578cb2816b067c0fa857c80e30edc0c04047808e00fc77380470871013e6ea80431bb1011e0238019073e) (q (ReplayFast.packedGroup 6 0xe0401e820723fe42a4a138897036202f4a2b85af062e183427b8029036228542f392110a7e0f4424384f90d7a197c878864f06a207fc99c8287203a322406440bd8c1a0e7c30f85fc8163025405880bd0052013407583b0817b02c404a80b5005201349bf8207050a0a2415d8161101a02f406881d90f0d02c604a839f016202640768c6b122d03b604c803d01d6094c8a08d3481d70fc483440b1812a00a4058818b038200a40c5820705120aec40680f702cd036601e86c281a304bc6f640bd87763542058c0b5128a00a41138d031316242204ac095016200a402680db25ce3e7204cc029040e0262058d37f005201340584095812a02de01e80b580521b0a04ac0951e6d02660f68fda812b025444b8099002e00a4361890d016a08a40538c5d03b233fa05accb71b12362c1748d8e8133183497884f72432469c92e84b109aa10542cc91fe812b025400b801304a600a436180990452065c33e82a70f9643b4150409980521b0c1298d7d196e3644154916c812b026401481b1040e118451483910a86015442882e300aa1e841c8846103be104c20a83cf0bb2038439b80b7048231cc1348094813302c401486090d86220c04c8517278204b42a882bb119a362423e8d8a816300a436188ad1a05026635284f309de1e5a049c0110126183c04c40ab8c1e1ce40a78247285e19bc0f986928133090c9468070812707dc15a408980220542043c52918e101ce07c8e46806701540494029836200a4099860b006a00cc1898237118a452c15282f706c20a1c1374035856600d43aa92a30006035a01ac2b30e7247ec01892b9183e182c1e6830b05fe00d41999279048601cc387834b18cd00d65ef82ef069d00ce0998033024200d43d78133006a00cc09080aa806b08ac019c133006a021c01980290c16051c0d8925104aa01c418582a3054e02240588600811340ac41b8098810f06c409980350112021c05886af0266182c01a8147011222d4121830b054a0aec112802903f102c63058147116a08fc0fd814f259600448e780cb040a4fdc003866121ba310c59b8884811302240998035016a095435781330c16051c11982af00e2053c0f981d7048e00a4185853d054a154415d93f70e7a15d42ec80b0816b02243578033006a0224014813304aa182c0a3925100e20df418593d305460a947a2836b05764fdc39e82530aea17643498671044a4ed2044c133006a0954044860b002219540c78180811304cc3058035028e039403893d30aa20df48e782bb005202240a7824700ae075c5f280b183761a4c3e08671222610ec5c68f44811300a40198035002204cc305814701ca01c40d8825527a615440658f4502be444c05e937b15f2358a01ac035106e022201ac0350156022201ac089006a053c0eb823305560abc1538015006604cc30591cf057602c41188c6d27ee06ec39787bb105a02d432a812716d102c601a814f0266473c02b808904660abc15382470066182c0d8924106d20a548ea86710e5e10ec1c78133239e0aec18a81d703761f043dd882d016202d63e9859e816319548898f2d084a2e342338551028a1cb43768477186a29e2044c12b016a00d411982ab029e00cc09981b1239e2f6c04480b106da1f6a058c0290266473c15d83150caa075c0d881bb0f82444c7978253016207d429e85511e8a28dc2368f3a8163012c30f84110f8622ac53c40898266473c15d8029006600d40a781d704660abc12380150c1603c40a08c6d03764f543e08671049e10ec79793e7075603647674035806a04cc0448087005200cc1b680b11e3603e47588eaf1d4e242c66f40b1a07640a46e08d2708be40c201ac1330112021c1b68033006a02c43d180f901f608d2058c035026602241b68087006606c48e78c0f062a032c15d93f7054e1cbc87883530aa202c432a80f902f2094c0de87c10f76444c41692e10fa63b22058c1b11e5a03f40de87c1222628dc07c84711be900d60998089010e00a432a803501a1021e3058905000a08f49288c6d046100d6014813301120db432a80330362473c6078315057602c406593f704a643c40de83530f82154488980bd006a4b8469f906d010e393201acd751ba600d40a640bda0ae2be472240b1920a00140a040898162022441b40b180523c84044c0b1011202ae07c822e811302c4099860b0112493c9288003006600a428181b1239e303c18a83df054e0aac0d1819f06c60e5c05e80cb0156063c32b80f912de04e466440bd981e473c15d831502ee1b9c37886ed273a153c39685510ac215ac2f8810d0d2219c414c843b049a06f43e09113017902c605880290caa1f747a281d501e203460f583b0816304cc04492510c16493c00191cf181e0c541ef82ab03460d8c1cb80b1026602249288003062a0f7c0b291cf057600a432a80330362032c0f8819903ba1cb42a8878d1c8a395472b8e5914621fa2058c133239e0aec18a8c0f005200cc281860b01e205dc37386f10dda3d149ce854f0e5a094c2b0856b037a17c43e0869108f6071a044c1b10c1604cc11e8417054e02c40198089031e0ec432b80aa811302c404480f1041d02c605a8089806604cc607823d054e02c404480ab031e195c3058180811304cc8e782bb062a039430582c7048606ac0eb93d50376475433887c10e7a43c421d84652226) (ReplayFast.packedGroup 6 0x155c44d84df067a1574203821682a300147ce893b1f4d04ce4f6845709f5049e10e8004823f50dc024408980520592031c08b1fc9001609980050ca602242d280631d990226002814c80c703dc7d4405980520132002c13327f2059c0998059000a02240148161046e182c8a5866504de0d845294059862604ca002c16702662f3c0b9800500c62f32002c16703ca05cc099808900b22f3c35a82370c16054408f822103522dd40028bbb08a63134a1085e314be1c7c25786531a62351469b81271a7d05ce0998167000605cc0f2932e82e704cc0b38bcf00c6452c0998bcf00f7097c52e839680c70c0c9c74059979e05cc005805900c6030403d81770bee2b2412f821504320e5c5978339155a1caa0bbc17300b20456060801103ce007c08a805282e71c043b88187018102260b3813300be02241308237043d0226099805f02ce00a4099808902c1059e09988ed0ca601242144165807a0c02037c63b09b2136c599933480db01b40378aa882c3194c68e415f8a06148475093a5119104ce3298133005215dc026803d0caa3f420a6ce7b0b5603dc77992e71ea905060228011165504fe00c8b2a8267128c0878133008a0124a1b8576822b4374621811516c504ce305810f21fa04cc0a0813f002204ac0d682c5007700ec15241418266043c0f3813f8caa34ba099c60b09460e7408790fd086a44fc09991930273078c12187790e7e297a099c10f0946182c09090fd0266090c0d58343016904ce8c9810e825f195478f412b8c1643f412180528253114c01d41279a82142c29c81190a6a24946a141238c1609da08dc3d509ad043e32a8f0882130cac024410380ba031a07fc019221e090c5ba8c0b056e1de207ec6990d2e4082076c0f71ef102c607c8ea2815300a47f1803d20d500de2f980372541029e0148fcf007a40e2023c0fb1f0100966318436804301fc058802500fe025402380210d3e029a010c047004a01fc04a803f007a0e6c01480a700420ebc26480a908f2424c25084670c663d12054c03f1c19029e01f8253014e508c153916d01d9029e3408cd4808f009403f8095007e094c6c68229015223640ed836d1ca9009603f80b1012a009403f944f115a03b2012c09500fe011c01283b1007a029a012c047012a01fc01280ff045203f42c340ff807a00fc6f24025812a009403f803f1b1a08a409680fd0f4e3d1207ec03d007e185462e9092814f131c6ca812d024e093c1d58f4d0876301a023c07f0162025403f80a7008e00f401f906507ee0e42023c03d007e03f46e4825312f208a43a98047015231740eb9061080215ca07ec03f134a00f407e8c5d1e9d03f601f82291bc9029e04a807f007e03f412980a701fe34cc4178e4481ff00f407f803f21260fd41c840ff807e00f423c8e5a81fb025401f8f2f012a009403f8b73014f03f40ec803f014d03f601e803f1a9d03b601f8cfc81d700a478340a98452428a04ac03701d9021e73780f71dcd01fe0148300806f034401b810e80cb47145e3405b8312396a01bc09501a2040c095803700ca00a4026805b0892385202dc05b127600a402685ab00520134054929d010e016c014804d073a094c0758f4f0e0a184c4a482bb00fe11d408d40eb87ce1f42054c029009a353a032c09502060344095839d18d602a43db87c100ca034e0ec8906815300dc1ce8c6b00b600a402680ff127633ba043c029009a03f4014804d01d500de01b80d3010e4b9c014804d0122508c15382b122920f64112882700b634540078512810f0e7463580d300cb00a40268d02806f00dc3e083a100ca04242b7808680cb00a4026839d040e31ac0328289057606ec0ec812e80cb00a4026856f01520fa46814037805201341ce8065006e04260b98029040e013414482bb036209ac70a825128464da416f82b9066e3bcc0918129131d00de014820705120aec1278785097a31ac09781d907d2290c01b849b074e15fc3518108825f0ff4677412b81a204ac0814065849e1ffc032856f09b6136428484dd090904b63e787b70b9903fe07f80f919f904ae014804d12ee3652081c10301a200f47a64127887e107a081c0d10206043e3ca90b7215620d489381b28207025406881270206133c0874103812a034407c812a81ff07641f49327075203fc08188ee82570264093c0d3127212941cf803d024e35f46fe8c6b19dd049e252803d1c2a04ac1cf803d024e31ac681412b83b20fa43c093270ff20ea493490c8824f24e401e8d94821f00f476a40fd83423b52075c0f91ea90346014808a812b005c06840478cfe419200bc01700520254180804701fa043c01e827528460a9c075410f80520c04411942310aa0a9c226860922920894338868907c103f601483012846155c01e820700520e04973933305120aec9b58225113d005e00b80d1805203441804017802e03b60148301007a3d0a075d1490452376a00bc09501d6005a023c029060200f470a4017802e25bc5f4401780520c0401e80fd002e385407680f92106182402340ed9daa06840768ecc81fb00a4180803d1c2a508c153914904520a746f240ed8c1a011a075c029060200f470a84a51e9902f634c8d52816300f42d540a7814e363204ac095016102d63578354816302d401e85ab013300f47aa40958162025405e809901a300f479b40bd816a)))) (q (q (ReplayFast.packedGroup 6 0x2ee07b86e4814b3d1c1f58cfa812b13dc42c8381112e42a426b85510a12027c04a83a31a8d025642c8095017613dc30684d7007e027c5f886c30a1223d47ad4095812a216478c4095807e00a406c8029036200fc04a8ec31fca0e0400280a7112e060469e82a703b2029415d80d2814b0cec05240d380521ee47f24095812a0e0438588971a8d0256075817903b213dc26b850901a620041e383e5093e10ec1c080d3101e13dc26c8551007e02540c380ff208505e60ec860d09ee00148ff850911ea061c82640d3912e03ac06983810e16351a069d15b1072034a012c43b087e3c3c39c8741004905be27186970261028660080a082db0f9c09941698ace05bc8e44021a14e191a002c0050041005e0028016825b00140964167800a1c6204ac0050129012e002804a809f00140274157800a055a0b0c00523c902e600280b882bf00145d54159800a0dc2067c005019d054e0029348829700145774149800a170a021c0050085050e0028762827b0014925413b800a066a09cc005109504ce00293b68263001455d412f800a1fea094c0051069048e00290cc823f00145dc4107800a1a1207fc005084d0376002842081af00141bb40d5800a0b92005c00b18d502be0578a8d1516188c53940af815e2dfc3138b4a815f18a4191409782860d2409e409388ea11c48064033873e0e641cd815e8057022c7e1400f800a44e2005c00b073e02d2005c39f01264eac0028021001616941cd839d001e00ac2388475205d00ae002802107360e74572400f800a1694010800b0112390400580d507360e74138816880170354004839b00160e7400780dd2216030c2df80d7000a00cc1c5800901aa002c06e80c302da442c23385a5073e024c1cc839b001e01ac01582a30eae20940fe8097087602bc07f810700423c82083d005201e0f9c80d40af8b4a0e7c1cc839b073a02bc07fd3ab000a008441b40af800a03a401080af206220fc82240e9a00a404c21e8ff88067002406a800b01ba030c0b6800f01d20a8c639839702b20cd401940e98012035400580dd0186442c2df839b073a003c06bc13105d6054a06ac5a5073e024c0608211018216941cf8093001e0354133839705fa05649ed803281ab0024007828701d24372060c36106fd024e2fc85fb04ee0112048c6170c0a080c28c828b17a501ce15782b3023e0dd40b082a4807743f4008801f03ce01cc15790dd007601ee87e82c522222f241cb40738c1601ea02dcbd9225206da01acb95004e1874601848d0bae232c5ec4007806a01240038e1100021bdc029c167247d00d602480d7000f04bc0248053003201cc1df869b006a001c0a48e0b00e60efc01a800701261a6c02d8e0f0846335a003c04921fa014c0b880190c1607a45f192a917be2d74003824300820b140e783ef0121024e024805302e2182c08a40538092182c0498011031e079c091807b00a6053c11f80c116d604a48c840938126381a055c0050be9024e002869b00e60efc01a805b0bea093c0498cd50b8637e2049cc45027501ce039839b11220122039cdf7025e01ca03ac0050f2900d6024860b1016024c0248e4700ea390c00c8035054e0a7c03f4035800a024c7238e4b00ea390c0248bf11c9237dc01a84bf1c2101d6725869900920e840838075256204e203ac0490c16063c03d8075054e05e47084093833203547068e13020e03fc099407580924ac439c860b0156024c00f81e700f603041be80750252106a099c0050a161a6441d8795106a14d440b90d721e60fa4268927307560f242a8843b08ce10c40a5818f19a5041e26e84e3032d03fe285869907ce064429a89251c2103567068e1300924ac470380490032035470880ff061604ca06ac0050092142c34c80d509ba067c083819a833f012428580190c16067c1f28c1b0772393c21d85a0833f067c72781c512a1067e00286990a16321c8ca40d58032182c60a80d5089a0f940c888431c9d0646002884b0dfe20ec3ca87ff032220f41e186d90cf618aa0ccc0490c16202a0cbc0311c21035e06b8e10832b00142ed411f83d2047a097c12f1c29063e220804883170b141214189a2e627dc38b4187a3fe0e042848181054e1ee40ca82bb0f660cec86b911d0765060628286c5054505e600283e31c9105de0248173a47e0b240b3c2c5039624720b0c1c306be1de4625415186160bfc3bc4139800a33447218bab1c9104be39d8090823f43f437b82c914ae312c62882a5038619741ba410f807e15b44a68b0727822c042608c6881330014178407b83ce4b22002c653000a15dc08f809900f6043c002c09927f2047c08480051e31047e08f823700ce069c00293bc823f02642bb8121023e02d2087c005021d049e30590fd086a04e412b411f8aee026430588310ada0d0c4a68b0727a6035c11e8b01166614ec99a82430fce19d204cc0991e99019e87e8067179e0b8204cc11f0132011411388e8823f0264093811f0caa3aa208fc11f0df5049e87e831300cd047e9ec812e81330014787407f8c1606b40d782450ef101ee08f804480cf2f3c03d914a800b01fc01e8e7b00520c0407c8099007a001448180050052049c0524005807e00f400292e702ce019c2e5816101ee05420b0c381067a12dc0b04167807a15da0b2c4dd00623a82053c0a71fe9058664c844d0702) (ReplayFast.packedGroup 6 0x3412063c03f1d3a33740b28ea2816f00c400a925107b209648c980292779029e0a984e91cd102068c98126806300c404080b701a600fc0f68005014d02de0188081018d00c605b8031010204f401e8137007e15b4583894d0a76137429185b910c64b3c21d817b1e2904f605b8031007a020409b856d160e4f0428485110fce10c4233803f027a04b40a1413d8ffe0f2478641379e1e034c49c8f08816f020409b4031810200c405b8137807a3c2a05bc0310102034c09b4031860200f4040815b160e3c3c05b80311e2a00fc786803d1e2e1a540ab813c82b7020401e801502b614240b08f0f11fa10720b0c03d010202dc0188f1502de00fc7868161027b04f4701417b826205be34a8f16806300c446384f109d605e40b78f0e82f315b4257416f8062137439c839f045a00fc30f84af0d1a1544996816b88764d620adc4c911fa366205bc39f0a6600f4040803f016e3c3c78681851e2502de47e8d828103012424c8049096a05ac2fb8081016e50dc531828f01be19c4488932a816f00548c98049010209740849437008200fc8ee8055019204748a685b1090e12b43a585e7016e056a047c8d524c902060b58049286e010425a801501a600fc1cf86df036a310415284af0aca067452f824b00aa023c006932d010229ec1b3416b808201241cf858902d609740da416b873e01042c487ab232600540249437007e07440da829302d605d40648067090d05ae9cb8b090191059634a80d482c71de41094159912a03320aac25d04ca0e5a0a4cf0f286e3c620a2c02321bd050e0698f08827b4fc406a8d83001633ca09bcfc1000a3f32092c03f28ae0472084d39702e9034e07880d300b600a4079c0f701e5041e8eb8d3281ff03e406940f38b4a1322078c05b01d700a4180803d0299034e02d80290602016c01e8e7a806b187401a40678bb2179c0ad405b81d6019c0694035806a179c01f805a81d7042406940e9887e05ba06ec03f1e19036609e87a506e5034e2d293bc8197002c6db40c7807e00aa048c1e9012100de25e8036818317fc11840b3872a02ca05bc607257d02be005818e81431a5c0ac402d805a050a04bc5ed0251024e2368106809b00a402690790f22353a03eca0f26b6246203bc6e70d7d01c6586817b09b101b6056803f1f85014684a90631a9a0524769402d804600b2020c023009100ce0448974805f00a46794015802a0e64582802f23261cec0228019024d005660791cf05be0c5402080330bf2181c30585ff057201142738337066a313c00a82230aa201440368673219610ec60791cf05be0ae41c283790082011428193d902420b2c03b86ef0dc6002c134939d0a9e0f94208815501e6020c5cb846700e2001401e8ef680e301147878f1501d2037434b8bb1024501b62ff865b0d39014660791cf05be00cc30584e70c0e0ae46278335066e0e141bc8041008a140c2ff85f70306014432d82cb0dde298c5bb8c8307b61b0c01e816500d9014602080330c16011400a85ff181e473c16f860705720e1410084e7189e0cd41bc85030bee04843398af109c20784258871b0596011437783db0d8600f40b280af1e2500ce0208c0f239e0b7c9ec8121062a00cc022801509ce1c941b2805100ae0cd443c829105724afc199803080af19d433784b315e101468e78315181e0b7c01984e70e4a0d940208045059601441cd935c80a30c5460791cf05be09240208033008a4f64361803d02ca01441348397121e0ce428180d90bfa3c244578569116d0146361803d05be0e1415c873901b24eac1164033806601449e98987002900ce9288c1f0052010460791cf05be0a9c09083150066104ca1680f1072e090c78780151e2a05942a8856b188e01c4121802905ae475421d872f00ad01c614a828b052e1a440d5848700060004063809680af03fc9ac807d200900ce0208c1f0a06494460791cf05be0c5401992b1232606d413e922f0e2a01c412187790a421cf4878939d082206ac1a9854f249e15ac2f881c90d22043414c4033983e00a40208c0f054e048418a91cf002a3c3c78a81650066032c2a88a791c060364397805715f201f6403882d01f21f4c74d4057a00a04946d840518aa201440a780570082307c281925100524f6418a91cf071e464c0608165006629e403e86150cce0da203ec24700524e942908ae716622abc1048f0880a3053c9288c1f0052010460791cf05be0484209942d1e1e4f5478a816505ae10ec9ac87330d2e401200ac041181e473c16f8315191e1cb439593d30a061cf439f82b90c1601c4028816300ae00540a7814504624f542e082d7219601f438e86ef01e24e74042c4110a9d01f66078ac7239d014618a828c80830c543ef8084805f00bc113925102e20142017cc0f239e0b7c18a8b050c12036439c873f01d602dc39e93d902420ae400c817101a6010406584570cd60d4c1358c95014206ac3f0854b005e185403e8369071d00be701801902e2182430f8093081218f40fa823119e62efc1b193a510ce249c0178b3c81d700a415c40b7826e02dc18a91cf160a1bb43968551026e0e64299873f0e72303c16f81211e1e3c34075901b08da21cc40490d7078a0fac68f8255057103ae5828315026e473c376872d0aa21ce47868f150d2e048425d8f0e81b34fdc376872481a705ac1de858b2401)) (q (ReplayFast.packedGroup 6 0x21c00b82a700ba13240f691150135017604c802d00c6025c02082c10572000400b831b05360a9c024806d01a607b427984ef09ba007c043805d02d21b042f885510926027404f9115025220b435885850886205444787348083010400b80d30542310415282892876015c18480f500dd000601f8099012e1824031802d010e01b400b80d31106135c26c80010032004c389807d22a21544a2b855b0a4a07b41da843b014a015c1c5858105820bcc125806f2875029665982a70139027e88a8d90813b44540918bb1171a377204bc0992562018c03680d303da021c04b82a705460bd404e82a90c8e08a46b3409d81324ac4016804904f2185c020943b05820b141cb8097054e32cc1e084c8812f02649588617008250ec1608063031201b406981ed002e18240168087222a185c04b81d70c920744344824d017211b46ee4099810e00144bd4063805a021c002806302e2028c541804880c7007c016806b1e5900b600b814c803f01b404c809d013e029430b85ff00da005c06a801f015e340a00fc0171b2a04bc03680d5010e005c01f82ed005a351c00f8062814b021c00280a380d63c3a04fc5ff010e00141cf92e70bfa185c9de409d802e3d6a047c60b003f04ac08a81e7003e09949884087802e034c794406b8dae01b2034c60708aa507c034859d0ce1019e027806705fa01ac043825d02260552043c055007e030c06680e10a2a0472033c04f00aa00c401f82a318e605a4487824901be09e412e8b97090e29ec03340778082012400b80d30542310415282ad02aa0c6449a81cc80e70a8c00b80d305420b1418c832f0062014c6058071802e0fe2037c01700e219e452f406d802e027a02bc0390092010402e804f006200fc1cb815500ae0a8c03584b90186047414780e30ace056402081d10bee0434243406ba72e28d40ae405780720124020805704f20174018801705361b040b4855b00d607442fb806d02060a3c14b867115020254995406d802e00fc53d848700fa12a444584d680d700e4024804100ae00c414d8169009e034c01f918f27aa0a4c081848700cf005c01f807d0952135c586867280af017401882a50d5a0c341498159020628d408e40398072013e18491908073005c0b980e50c1643f401882430ef206a45ba807100ae0fea019c2430ef206aa018c6f70592295c0398040802f00c4304839f002e2fec0194017802a00c404a806700de2c1403b806b00720e2c2a9804f00622c1404a806700de01dc03580390716154c41880150992021c1d080d3007e12f400b40398062019c00a84bd106213241d080d3007e00e40478087002f3f3c00b806c810f03dc043408f802a00e4027c03d277900e601c80310c122c1404a806700de01dc03582df054e31cc17a85811062005426480d3007e012405186c3150609345a7843b08ae046c2848601007e013c04780a51bad013e5f380a50d2a364a01cc031160a0254033806f00ee01ac16f82a718e60bd42c0803f0d86013c01c8033096a01240518a83013a09348598be7014a1f2434a9127198a102c6f34039806200fc03386c3007a2c1404a806f00ee01ac16f858101a600e478480a38082073201cc04f007200c401f80670d862c1404a806f00ee01ac16f82a718e60e2c00a80d304da4e9c541809d096a092c52d8b770fde15740ce84dd09b614246558043037234b2027c031007e019c361803d160a0254037807700d60e2c00a8f15096a01240208a5b19061a4c5318b770bb2292c0018366807300c401f80670d862c1404a806f00ee01ac16f82a718e60bd42c0838b1062005426480a3096a012402081cd14b62ddc541824d0aba137401c80d3007e013c78e80a5a6ee2f9a051c03d01b9021e0688e8c8103000c00080cc80ef0bfc39f8c4104464d84392406b80620254304806700de20c400a84c9160a00fc15c839705460a8415d80770a121bc42e4806b096a01240e4921500fa02042eb85b701920a3c14b80e30ce2105421d808705ce1684052408f81ee16847644087812a00fc79f803f01ee3af409d8ec0810300fc03e87eb02ba121c227888280fb17645d6407780622c1404a84db0236067422b8691265901ae018809500ce01aa037c37906f6464c636806b857223e2033c0670062006411e92510c12220c277820b07fe0302033c06b0062019c582803f0c3d01ae0188019047a494430480a280cf00c400c8b05073e0202018c015007e0e7c0188a79074a494405b806b28424ac402990fd2326261c25780810822090c1cb85510ada1594063800300020674152806702120724243844b000e03bc03e806f0a723ce2037c03f00de10fc39980d9010d01be01f808f196d01ae1cf803114f2182c014806b00de3c5439c82b300ee48fa037c03100d60b0c9288c6d072e090c1cf8a79074a00a400a869b0176106403785510ab2029c063819d054a1bc426b84dd1b060e5c0a7816b0ca1031e305805723aa0a540a7406f89b601bc36440bb9e1e0524087406b80620e9405b8029002a03b403581171e2a031c05d843f02f23c3a05dcf1509d202ec09841178062182c39c82b302f248fc15184af25b60c2c121805681db00c4014801501da3c5495c811681db02dc01883a50052005401f80c701da00c401483a5016e031c34d801501760e940188029016e031c00a80d501ee) (q (ReplayFast.packedGroup 6 0x6a40d781bf00060562012d0fd0315002600481448043204c0008f2e803b43f403f82af0039007e0b9803121fa182c0f492430c2e2fb428c82c525de090c15781a8803b182c01940138602004c180802926f9004e00080291e2100160028012803700043918cfc8027034c41b80011e4100469be8020801f000405a40098bf617e4004800f058a50ea007d0fd23720abc0b1400b8002007c005804526fa004a005c01b0026007c008800b19e623dc07e8f150156093c007801d128a011a00ec1a500a5003e47b8f15023203e407d8e9b128a3b82005c00f003e004478780131a36002c01689451849004600e801119f10076007801d002233ea00ec0111a021934009401b803a004400e80250026007c00d894508122e0a00dc00f003e3c3c012801d0016004c016802f003600ac804402f91ee3c5405091cc805b36b4800802b91ee03a478a40258002011400f801301f63b840008045003e005478c401d8e46004e000801f001e33f4000800b00b6004c008901f1e1e3fe46d89005087e00740568229025a1e2c12780790756040474f401d8002401447b8f150d2a3a8409840118002011430580110039004e00980250812184400e861f16090096000804500430004788401d828e00740f38b6121ba055403d81cc803f00040078029000a007c01090311a4e3f4c005803d2542009481489450c0100960008dc103de40ea010c01f001e008404480250002353a012c00100be1e84797402180023cec01080250002022494e4025805203cc0008ce70002002c0f78d74804300047a2401f801e03fc0108005074203e400f4021800a33d400281b101f600b44a28f1a801f003c0108025000a00ac00280f1113100ae00080f1209100960008025203e01046a64025804a05fc6804025800201140584021805e003c0758021004a03e434c8001008a00ac679812321a6016c0058e991ad6033c8539114804b009402180f9007d010e05f8cf2807f004466e40258c0a074a010c00119fa000402d83a10c42018400580bf002201140568c611ff2317c6d88e9f045200fc3c580210d2a3c6478a81210ede3dec872802527ee4a8a010c021023d01062208044806f00042dd402f800201840178005006e1e840788042806f00bc07880051e3500be000802f26fe02fc0088045200a03ec7bb81211e3100be000810719e6000409f8044801f0104024802f006e01340078d21000a03c4696400f88320dbc027800503b6000400780f11a4d003e34c812f1072003c1268193044a4c3467a404f9a3634640008d1f0d3202ac3ff850b02660f241f2846727010136000803700820124030804f009a346c0b68d1e809b00040308041009200dc0278005009a348c69382f90265013600080610082012401b8419005e0dbc027804d02da33e2027c0011a7635346908059017a065201bc0010082012420c802f06de187c9bf80f1009e015401b901f000a412201bc04100921064017836f26fe013c078861f00aa015c1f380371d46006c7fe84e50752093c0964037800a016401b80d71d61015e8088005206d01560008055000a0164950816680ab00041ce8055201e3a7c00692710bf901560b68f0c809f014c0008055000a013c8024055800203c4027902880a702a4804404f8d3204bc41c915b239a00140ed851b03260934112930d1e3500be0bf802e80930004030804500462cac21680110092339c6a68d391a6600340b98d4a809300040228011031a0e24680869901561ffc92391d68087337c07c8d26808301040788f22808300140008f13028233fa01fc7cf0f6e32b49cc80cf0d4e0b4c18e83470fc5007e00f80291d1e00f4759401f9e36007c3008e99007246f4759800100723abc02290fd232650b46079251072e3ac4153809100863ab201cc00102e60112016cf750052132200fc0011d55005e38a8084801b0f9c09c824f15690006000809900da00c4029808b010e00e40068939005a007c264801705b9003600680171b2900e600080990062014c016801f0992025406d401f81320004027801f0716044a00fc02d001a02640008057056201ba006c00d0002005c069809902ee002c018805325ce01040348077058a0922006c06d00720264018800100a6005c0bb800b073e008c02a800d012a021c01f801f00e21ae403b84dd058a0424040824d04ba243c17a90b30f9e093c7968a431a8d00e604c80310002014c00b80d302ee002c1cf802300aa0034043806d0832007c020807100ee0b14084824901020314126825d02aa020c487874305ea42cc33987cb0d122134049401f813200c400081770046019a00dc0cb1a41000600080310131000600b898b0036018c01c808f00da034c0f68001005a007c094812f224e1dcc024806b1b8d01260439399214e033a01cc01f0002021c0028f0a803700040318087000a00b402e80a3073e00e4024801b174101c600b812521490176000802d00e101061bd8383063231ca000c0970132018c016806d002e000426e8041007201cc04782a700ba01f404680431db1023676b8ced08463b2a03ec02d00c6026400084dd008200e403982a700ba025c04680430a99017673b80f71ddd010604c809700c600b4043806d002e034c0f680410582017415182f500de13243238229013501be659805680bb00b4031806d01a6) (ReplayFast.packedGroup 4 0x50022000c00080448007063400183010052001c9be800100523c44003c001008a001c00c8001008a02d41bf801c800f00040228019058a0072001c301002600840018009000200dc01d80070072002c016801a8017000401d8037007200c400580b308de006c000810b223d002e000803900620414090800e80130c040098003004e00ec018801f006a18740be400380420c0400990fd000600240008023006248fc62082a5020a05540a881cc8013004c1808021000643f4004861d057a2c3a004c01306020084001802317da002401d8031000200dc91f800b07d201d4094814b21ae43cc03283c7177a130c0258051002a41fc0068ec4802b01840ca4003804a0acc000802b004a002487e80230076140c01882c5055e04440aa8779072e07443319315002e00bc082801527ee007439e800323ba0eb407382d70be208e4995402f8002002c01b802d87d2042c0a5402b804a43f40119243055e0552012d0fd004600940f4924312d6099412140258002009400490fd004600ec0158363005a06a40d781e3037e000c01780310ac6154c082801b00660004085815e8067000409a8f4e805f05d48ee85d9267100b6015836321fa17dc15e83970002039405a402b8002009400490fd007600ac2fb82bd054620a405a402b8046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36329 : (runProg 6 (evenMask 217) (s36329,get4 s36329 0) p36329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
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
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h11 h50 h51 h55 h61 h74 h75 h89 h117 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36329 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7588,(R u65 Z19 65)⟩,⟨Z1037,Z5192,Z1037,Z1037⟩,⟨Z1854,(R Z6212 u74 74),Z1854,Z1854⟩,⟨(R u113 Z2550 113),(R (R Z7054 u11 11) u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z3866,Z7801,Z285⟩,⟨(R u32 Z1219 32),Z5393,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z6544,Z2016,Z2016⟩,⟨(R u55 Z2802 55),(R Z7192 u74 74),(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨(R u9 Z466 9),Z4785,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1500,Z5583,Z1500,Z1500⟩,⟨(R Z2185 u74 74),(R (R Z6777 u11 11) u75 75),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3077,(R (R Z7314 u11 11) u75 75),Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5046,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z5848,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2360 48),(R (R Z6918 u11 11) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,Z7421,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7630,(R u65 Z118 65)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5253,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z1892 u33 33),(R (R Z6272 u11 11) u75 75),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2628,Z7075,Z2628,Z2628⟩⟩,⟨⟨Z308,Z4168,Z308,Z308⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5417,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),Z6644,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2950,(R Z7224 u74 74),Z2950,Z2950⟩⟩,⟨⟨Z622,Z4864,Z622,Z622⟩,⟨(R u32 Z1522 32),Z5691,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2239 u75 75),Z6816,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3147,(R (R Z7336 u11 11) u75 75),Z3147,Z3147⟩⟩,⟨⟨Z924,Z5081,Z924,Z924⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z6940,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,Z7455,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z180,Z3793,Z7665,Z180⟩,⟨(R u118 Z1137 118),Z5294,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1948 u54 54),Z6362,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2672,(R Z7117 u61 61),Z2672,Z2672⟩⟩,⟨⟨Z346,Z4576,Z346,Z346⟩,⟨(R u89 Z1388 89),Z5531,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2086,Z6724,Z2086,Z2086⟩,⟨(R Z2995 u121 121),(R Z7263 u74 74),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z4907,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1570,Z5765,Z1570,Z1570⟩,⟨(R u112 Z2275 112),Z6857,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u118 Z3201 118),(R (R Z7368 u11 11) u75 75),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z968,Z5132,Z968,Z968⟩,⟨Z1770,Z6073,Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z6975,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3505,Z7491,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3831,Z7748,(R u65 Z233 65)⟩,⟨Z1186,Z5338,Z1186,Z1186⟩,⟨(R u118 Z1969 118),Z6423,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2775 118),(R Z7171 u61 61),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z383,Z4749,Z383,Z383⟩,⟨(R u96 Z1444 96),Z5563,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2143,(R Z6754 u74 74),Z2143,Z2143⟩,⟨Z3031,(R (R Z7294 u11 11) u75 75),Z3031,Z3031⟩⟩,⟨⟨Z721,Z4975,Z721,Z721⟩,⟨(R u96 Z1603 96),Z5813,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2331,Z6893,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7397 u11 11) u61 61) u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1014,Z5166,Z1014,Z1014⟩,⟨Z1815,Z6132,Z1815,Z1815⟩,⟨(R u112 Z2478 112),Z7019,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3615,Z7528,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,Z7595,(R u65 Z27 65)⟩,⟨Z1044,Z5206,Z1044,Z1044⟩,⟨Z1860,(R (R Z6234 u11 11) u75 75),Z1860,Z1860⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7059 u11 11) u75 75),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z289,Z3875,Z7815,Z289⟩,⟨(R u96 Z1235 96),Z5397,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2025,(R Z6568 u61 61),Z2025,Z2025⟩,⟨Z2840,(R Z7199 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z475,Z4816,Z475,Z475⟩,⟨(R u89 Z1504 89),Z5624,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2189,Z6783,Z2189,Z2189⟩,⟨Z3086,(R (R Z7320 u11 11) u75 75),Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5056,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z5858,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2364 48),(R (R Z6923 u11 11) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3372,Z7427,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3759,Z7645,(R Z139 u75 75)⟩,⟨Z1101,Z5267,Z1101,Z1101⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z6292 u11 11) u61 61) u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2648,Z7085,Z2648,Z2648⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4344,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1327,Z5474,Z1327,Z1327⟩,⟨(R u112 Z2058 112),Z6668,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,(R Z7230 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R u9 Z630 9),Z4879,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1534 32),Z5704,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),Z6823,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3155 u117 117),(R (R (R Z7342 u11 11) u61 61) u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z931 u81 81),Z5087,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6020,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6959,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R Z7467 u61 61),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z188,Z3800,Z7671,Z188⟩,⟨(R u118 Z1141 118),Z5305,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1954,Z6376,Z1954,Z1954⟩,⟨Z2676,Z7139,Z2676,Z2676⟩⟩,⟨⟨Z350,Z4652,Z350,Z350⟩,⟨(R u89 Z1401 89),Z5543,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2095,(R Z6731 u74 74),Z2095,Z2095⟩,⟨Z3002,(R Z7269 u74 74),Z3002,Z3002⟩⟩,⟨⟨Z676,Z4919,Z676,Z676⟩,⟨(R u32 Z1575 32),Z5770,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),Z6863,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u55 Z3228 55),(R (R Z7374 u11 11) u75 75),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z980,Z5140,Z980,Z980⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6080,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z6994,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3517,Z7498,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z244,Z3848,(R Z7767 u61 61),Z244⟩,⟨(R Z1196 u119 119),Z5359,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1978,Z6444,Z1978,Z1978⟩,⟨(R u118 Z2779 118),(R (R (R Z7175 u11 11) u74 74) u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z391,Z4758,Z391,Z391⟩,⟨(R u96 Z1451 96),Z5568,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2156,(R Z6758 u74 74),Z2156,Z2156⟩,⟨Z3035,(R (R Z7299 u11 11) u75 75),Z3035,Z3035⟩⟩,⟨⟨Z748,Z4998,Z748,Z748⟩,⟨(R u96 Z1607 96),Z5824,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2335,(R Z6902 u74 74),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7402,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1019,Z5173,Z1019,Z1019⟩,⟨Z1822,Z6148,Z1822,Z1822⟩,⟨(R u112 Z2482 112),(R Z7026 u61 61),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3619,Z7543,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3672,Z7603,(R u65 Z64 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5227,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1867,(R (R Z6248 u11 11) u75 75),Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R (R Z7065 u11 11) u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z3879,Z7821,Z293⟩,⟨(R u96 Z1242 96),Z5404,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2029 u119 119),Z6596,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u118 Z2882 118),(R Z7206 u74 74),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4825,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u89 Z1509 89),Z5669,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2218,Z6790,Z2218,Z2218⟩,⟨Z3094,(R (R Z7325 u11 11) u75 75),Z3094,Z3094⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5062,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5870,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2378 112),(R (R Z6929 u11 11) u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3388,(R Z7433 u61 61),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3763,Z7653,Z160⟩,⟨(R u118 Z1125 118),Z5280,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1918 u117 117),Z6312,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7098,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z330,Z4400,Z330,Z330⟩,⟨(R u89 Z1340 89),Z5497,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2067 112),(R Z6710 u61 61),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2971 u50 50),(R Z7236 u74 74),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z647,Z4883,Z647,Z647⟩,⟨(R u96 Z1548 96),Z5732,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),Z6840,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3179 u54 54) u61 61),(R (R Z7356 u11 11) u75 75),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z936,Z5108,Z936,Z936⟩,⟨Z1753,Z6044,Z1753,Z1753⟩,⟨(R u112 Z2429 112),Z6964,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3488,(R Z7473 u61 61),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z192,Z3823,(R Z7686 u61 61),Z192⟩,⟨Z1160,Z5328,Z1160,Z1160⟩,⟨(R u118 Z1958 118),(R Z6398 u61 61),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2680,Z7150,Z2680,Z2680⟩⟩,⟨⟨Z354,Z4733,Z354,Z354⟩,⟨(R u32 Z1420 32),Z5550,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2104 u33 33),Z6739,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3011,(R Z7275 u74 74),Z3011,Z3011⟩⟩,⟨⟨Z688,Z4932,Z688,Z688⟩,⟨(R u32 Z1579 32),Z5776,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,(R Z6882 u61 61),Z2295,Z2295⟩,⟨Z3253,(R (R Z7380 u11 11) u75 75),Z3253,Z3253⟩⟩,⟨⟨(R Z985 u81 81),Z5150,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1799,(R Z6098 u61 61),Z1799,Z1799⟩,⟨(R u48 Z2469 48),Z7001,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3525,Z7504,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z263,Z3854,Z7774,Z263⟩,⟨(R Z1200 u119 119),Z5374,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u55 Z1993 55),Z6464,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R (R Z7180 u11 11) u74 74) u75 75),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z403,Z4764,Z403,Z403⟩,⟨(R u96 Z1458 96),Z5573,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2165,(R (R Z6764 u11 11) u75 75),Z2165,Z2165⟩,⟨Z3045,(R (R Z7305 u11 11) u75 75),Z3045,Z3045⟩⟩,⟨⟨Z770,Z5017,Z770,Z770⟩,⟨(R u32 Z1636 32),Z5833,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2340,(R Z6908 u74 74),Z2340,Z2340⟩,⟨Z3326,Z7409,Z3326,Z3326⟩⟩,⟨⟨Z1025,Z5181,Z1025,Z1025⟩,⟨Z1845,(R (R (R Z6170 u11 11) u74 74) u75 75),Z1845,Z1845⟩,⟨(R u112 Z2487 112),(R (R (R Z7037 u11 11) u74 74) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3635,(R Z7565 u61 61),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3704,(R Z7611 u61 61),(R u65 Z71 65)⟩,⟨Z1082,Z5233,Z1082,Z1082⟩,⟨Z1871,(R (R Z6265 u11 11) u75 75),Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z7069,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z297,Z3884,(R Z7832 u61 61),Z297⟩,⟨Z1250,Z5412,Z1250,Z1250⟩,⟨(R u48 Z2038 48),Z6620,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2907 49),(R Z7215 u74 74),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z617 u74 74),Z4860,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1516,Z5683,Z1516,Z1516⟩,⟨Z2229,Z6808,Z2229,Z2229⟩,⟨Z3103,(R (R (R Z7331 u11 11) u61 61) u75 75),Z3103,Z3103⟩⟩,⟨⟨Z920,Z5072,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5968 u11 11) u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2388 112),Z6933,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,Z7450,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z173,Z3769,(R Z7659 u61 61),Z173⟩,⟨(R u118 Z1130 118),Z5288,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1923 u117 117),Z6344,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2662,Z7108,Z2662,Z2662⟩⟩,⟨⟨Z342,Z4560,Z342,Z342⟩,⟨(R Z1359 u74 74),Z5524,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2074 112),Z6716,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2990,(R Z7257 u74 74),Z2990,Z2990⟩⟩,⟨⟨Z660,Z4892,Z660,Z660⟩,⟨(R u96 Z1558 96),Z5749,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),Z6849,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u118 Z3189 118),(R (R Z7362 u11 11) u75 75),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5114,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1761,Z6056,Z1761,Z1761⟩,⟨(R u112 Z2433 112),(R Z6970 u61 61),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3496,Z7486,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3827,Z7742,(R u65 Z226 65)⟩,⟨Z1175,Z5333,Z1175,Z1175⟩,⟨Z1963,Z6412,Z1963,Z1963⟩,⟨(R u118 Z2771 118),Z7156,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z378,Z4743,Z378,Z378⟩,⟨(R u32 Z1430 32),Z5559,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R (R Z6748 u11 11) u74 74) u75 75),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3020 u51 51),(R (R Z7282 u61 61) u74 74),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z705,Z4960,Z705,Z705⟩,⟨(R u96 Z1599 96),Z5786,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2327,Z6886,Z2327,Z2327⟩,⟨(R Z3262 u119 119),(R (R Z7386 u11 11) u75 75),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z992,Z5156,Z992,Z992⟩,⟨Z1811,Z6116,Z1811,Z1811⟩,⟨(R u112 Z2474 112),Z7007,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3594,(R Z7511 u61 61),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3858,(R Z7781 u61 61),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5380,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z6488,Z2004,Z2004⟩,⟨(R u55 Z2790 55),(R (R (R Z7186 u11 11) u74 74) u75 75),(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4774,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R (R Z1489 u25 25) u61 61),Z5577,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨Z2176,(R (R Z6770 u11 11) u75 75),Z2176,Z2176⟩,⟨(R Z3049 u121 121),(R (R Z7310 u11 11) u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z775 u75 75),Z5036,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1643 96),Z5839,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2345,(R Z6914 u74 74),Z2345,Z2345⟩,⟨Z3335,Z7414,Z3335,Z3335⟩⟩,⟨⟨Z1030,Z5185,Z1030,Z1030⟩,⟨Z1850,(R Z6186 u74 74),Z1850,Z1850⟩,⟨(R u113 Z2509 113),(R Z7046 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3642,Z7571,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3658,Z7589,(R u65 Z20 65)⟩,⟨Z1040,Z5200,Z1040,Z1040⟩,⟨Z1856,(R Z6224 u74 74),Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R (R Z7055 u11 11) u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z286,Z3868,(R Z7802 u61 61),Z286⟩,⟨(R u32 Z1221 32),Z5394,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z6548,Z2018,Z2018⟩,⟨(R u55 Z2807 55),(R Z7193 u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u9 Z469 9),Z4789,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1501,Z5584,Z1501,Z1501⟩,⟨(R Z2186 u74 74),(R (R (R Z6778 u11 11) u61 61) u75 75),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3078,(R (R Z7317 u11 11) u75 75),Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5049,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z5849,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),(R (R Z6919 u11 11) u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,(R Z7422 u61 61),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R Z7631 u61 61),(R u65 Z126 65)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5254,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6284 u11 11) u75 75),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2645,Z7076,Z2645,Z2645⟩⟩,⟨⟨Z309,Z4232,Z309,Z309⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5423,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2047 48),Z6648,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2956,(R Z7225 u74 74),Z2956,Z2956⟩⟩,⟨⟨(R u9 Z624 9),Z4869,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1523 32),Z5692,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2240 u75 75),Z6820,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7337 u11 11) u75 75),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z926,Z5082,Z926,Z926⟩,⟨Z1723,Z5996,Z1723,Z1723⟩,⟨(R u48 Z2406 48),Z6943,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3437,Z7458,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z183,Z3794,(R Z7666 u61 61),Z183⟩,⟨Z1138,Z5298,Z1138,Z1138⟩,⟨(R Z1950 u54 54),Z6364,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2673,Z7128,Z2673,Z2673⟩⟩,⟨⟨Z347,Z4600,Z347,Z347⟩,⟨(R u89 Z1390 89),Z5534,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u9 Z2087 9),Z6725,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2996 u121 121),(R (R Z7264 u61 61) u74 74),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z4914,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1572,Z5766,Z1572,Z1572⟩,⟨(R u112 Z2279 112),Z6860,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u118 Z3202 118),(R (R (R Z7369 u11 11) u61 61) u75 75),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z969,Z5134,Z969,Z969⟩,⟨(R (R Z1786 u33 33) u51 51),Z6074,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R Z6981 u61 61),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3506,Z7492,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3832,Z7752,(R u65 Z237 65)⟩,⟨Z1188,Z5339,Z1188,Z1188⟩,⟨(R u118 Z1970 118),Z6424,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2776 118),(R Z7172 u61 61),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z385,Z4751,Z385,Z385⟩,⟨(R u96 Z1445 96),Z5564,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2144,(R Z6755 u74 74),Z2144,Z2144⟩,⟨Z3032,(R (R Z7295 u11 11) u75 75),Z3032,Z3032⟩⟩,⟨⟨(R Z723 u74 74),Z4977,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1604 96),Z5815,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,Z6894,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7398,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1016,Z5168,Z1016,Z1016⟩,⟨Z1817,Z6136,Z1817,Z1817⟩,⟨(R u112 Z2479 112),Z7020,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3616,Z7529,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3665,(R Z7596 u61 61),(R u65 Z30 65)⟩,⟨(R Z1064 u17 17),Z5211,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1863,(R (R Z6236 u11 11) u75 75),Z1863,Z1863⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7060 u11 11) u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z290,Z3876,(R Z7816 u61 61),Z290⟩,⟨(R u96 Z1236 96),Z5399,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2026 u119 119),Z6572,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2866 u54 54),(R Z7200 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z588 u11 11),Z4819,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u89 Z1505 89),Z5635,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2203,Z6784,Z2203,Z2203⟩,⟨Z3087,(R (R Z7322 u11 11) u75 75),Z3087,Z3087⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5057,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z5859,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2375 112),(R (R Z6924 u11 11) u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3378,Z7428,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7649,Z141⟩,⟨(R Z1119 u54 54),Z5269,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1899,Z6296,Z1899,Z1899⟩,⟨(R (R Z2649 u50 50) u51 51),Z7087,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4384,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),Z5484,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2061 112),(R Z6672 u61 61),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,(R Z7231 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u9 Z631 9),Z4880,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1535 32),Z5706,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),Z6826,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7353 u11 11) u75 75),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R Z932 u81 81),Z5095,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6024,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z6961,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3460,Z7468,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z189,Z3818,(R Z7672 u61 61),Z189⟩,⟨Z1142,Z5306,Z1142,Z1142⟩,⟨Z1955,Z6380,Z1955,Z1955⟩,⟨Z2677,Z7143,Z2677,Z2677⟩⟩,⟨⟨Z351,Z4688,Z351,Z351⟩,⟨(R Z1411 u75 75),Z5547,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u9 Z2096 9),(R (R Z6732 u11 11) u75 75),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3005,(R Z7270 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z678,Z4920,Z678,Z678⟩,⟨(R u32 Z1576 32),Z5771,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),Z6866,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3234 u61 61),(R (R Z7375 u11 11) u75 75),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z982,Z5143,Z982,Z982⟩,⟨Z1796,Z6089,Z1796,Z1796⟩,⟨(R u48 Z2462 48),Z6998,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3519,(R Z7500 u61 61),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z247,Z3849,(R Z7768 u61 61),Z247⟩,⟨(R Z1197 u119 119),Z5360,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1988,(R Z6448 u61 61),Z1988,Z1988⟩,⟨(R u118 Z2780 118),(R (R (R Z7176 u11 11) u74 74) u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z392,Z4760,Z392,Z392⟩,⟨(R u96 Z1452 96),Z5569,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2159,(R Z6761 u74 74),Z2159,Z2159⟩,⟨Z3042,(R (R Z7300 u11 11) u75 75),Z3042,Z3042⟩⟩,⟨⟨(R Z749 u11 11),Z5001,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1608 96),Z5825,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2337,(R Z6904 u74 74),Z2337,Z2337⟩,⟨Z3318,Z7404,Z3318,Z3318⟩⟩,⟨⟨Z1021,Z5174,Z1021,Z1021⟩,⟨Z1828,Z6160,Z1828,Z1828⟩,⟨(R u112 Z2483 112),Z7034,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3620,Z7544,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3675,Z7605,(R u65 Z65 65)⟩,⟨Z1070,Z5228,Z1070,Z1070⟩,⟨Z1868,(R (R Z6256 u11 11) u75 75),Z1868,Z1868⟩,⟨(R u113 Z2603 113),(R (R Z7066 u11 11) u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z3880,(R Z7822 u61 61),Z294⟩,⟨(R u96 Z1244 96),Z5405,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2030,(R Z6600 u61 61),Z2030,Z2030⟩,⟨(R Z2891 u119 119),(R Z7207 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4843,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u89 Z1510 89),Z5670,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2223,Z6791,Z2223,Z2223⟩,⟨Z3099,(R (R Z7326 u11 11) u75 75),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5065,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5871,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),(R (R Z6930 u11 11) u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,Z7444,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z161,Z3764,Z7654,Z161⟩,⟨Z1126,Z5285,Z1126,Z1126⟩,⟨Z1919,Z6324,Z1919,Z1919⟩,⟨Z2659,Z7099,Z2659,Z2659⟩⟩,⟨⟨Z332,Z4492,Z332,Z332⟩,⟨(R u89 Z1342 89),Z5505,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2070 112),(R Z6712 u61 61),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,(R (R Z7237 u61 61) u74 74),Z2984,Z2984⟩⟩,⟨⟨Z648,Z4885,Z648,Z648⟩,⟨(R u96 Z1549 96),Z5744,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),Z6841,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3181 u61 61),(R (R Z7359 u11 11) u75 75),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z941,Z5109,Z941,Z941⟩,⟨Z1756,Z6046,Z1756,Z1756⟩,⟨(R u112 Z2430 112),Z6965,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3489,Z7476,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z193,Z3824,(R Z7687 u61 61),Z193⟩,⟨(R u55 Z1161 55),Z5330,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z1959,(R Z6400 u61 61),Z1959,Z1959⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z7151 u61 61),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z360,Z4734,Z360,Z360⟩,⟨(R u32 Z1424 32),Z5551,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2110,Z6740,Z2110,Z2110⟩,⟨Z3012,(R Z7276 u74 74),Z3012,Z3012⟩⟩,⟨⟨Z694,Z4935,Z694,Z694⟩,⟨(R u32 Z1580 32),Z5777,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2313,(R Z6883 u61 61),Z2313,Z2313⟩,⟨(R Z3259 u119 119),(R (R Z7381 u11 11) u75 75),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z986 u81 81),Z5151,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1801,(R Z6100 u61 61),Z1801,Z1801⟩,⟨(R u48 Z2471 48),Z7002,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3528,Z7505,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z267,Z3855,Z7776,Z267⟩,⟨Z1201,Z5375,Z1201,Z1201⟩,⟨(R u55 Z1994 55),Z6468,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R (R Z7181 u11 11) u74 74) u75 75),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z404,Z4766,Z404,Z404⟩,⟨Z1463,Z5574,Z1463,Z1463⟩,⟨Z2167,(R (R Z6766 u11 11) u75 75),Z2167,Z2167⟩,⟨(R Z3046 u121 121),(R (R (R Z7306 u11 11) u61 61) u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z771 u75 75),Z5019,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1638 32),Z5834,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2341,(R Z6909 u74 74),Z2341,Z2341⟩,⟨Z3328,(R Z7410 u61 61),Z3328,Z3328⟩⟩,⟨⟨Z1027,Z5182,Z1027,Z1027⟩,⟨Z1846,(R (R (R Z6172 u11 11) u74 74) u75 75),Z1846,Z1846⟩,⟨(R u49 Z2499 49),(R Z7038 u74 74),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3637,Z7568,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3706,Z7612,(R Z87 u74 74)⟩,⟨(R Z1089 u81 81),Z5234,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1873,(R (R Z6266 u11 11) u75 75),Z1873,Z1873⟩,⟨(R u113 Z2616 113),Z7072,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z298,Z3885,(R Z7841 u61 61),Z298⟩,⟨(R u89 Z1281 89),Z5413,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2039 48),Z6624,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,(R Z7217 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4861,Z618,Z618⟩,⟨Z1519,Z5684,Z1519,Z1519⟩,⟨Z2236,Z6809,Z2236,Z2236⟩,⟨Z3104,(R (R Z7333 u11 11) u75 75),Z3104,Z3104⟩⟩,⟨⟨Z921,Z5076,Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5976,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2389 112),Z6936,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,Z7451,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z174,Z3771,Z7660,Z174⟩,⟨(R u118 Z1131 118),Z5289,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1924,(R Z6348 u61 61),Z1924,Z1924⟩,⟨Z2663,Z7109,Z2663,Z2663⟩⟩,⟨⟨Z343,Z4564,Z343,Z343⟩,⟨Z1360,Z5526,Z1360,Z1360⟩,⟨(R u112 Z2076 112),Z6718,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,(R Z7258 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z664,Z4899,Z664,Z664⟩,⟨(R u96 Z1559 96),Z5760,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),Z6854,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3190,(R (R Z7363 u11 11) u75 75),Z3190,Z3190⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5128,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1762,Z6062,Z1762,Z1762⟩,⟨(R u112 Z2434 112),Z6972,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3498,(R Z7487 u61 61),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3828,Z7745,(R u65 Z227 65)⟩,⟨Z1177,Z5334,Z1177,Z1177⟩,⟨(R u118 Z1966 118),Z6416,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2772 118),(R Z7157 u61 61),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z379,Z4744,Z379,Z379⟩,⟨(R u32 Z1431 32),Z5560,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6749 u74 74),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3021 u51 51),(R (R Z7291 u61 61) u74 74),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z706,Z4969,Z706,Z706⟩,⟨(R u96 Z1600 96),Z5787,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2328,Z6889,Z2328,Z2328⟩,⟨Z3264,(R (R (R Z7387 u11 11) u61 61) u75 75),Z3264,Z3264⟩⟩,⟨⟨Z993,Z5158,Z993,Z993⟩,⟨Z1812,Z6120,Z1812,Z1812⟩,⟨(R u112 Z2475 112),(R Z7008 u61 61),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3595,Z7522,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z276,Z3859,Z7794,Z276⟩,⟨(R u32 Z1210 32),Z5381,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,(R Z6492 u61 61),Z2007,Z2007⟩,⟨(R u55 Z2795 55),(R (R (R (R Z7187 u11 11) u61 61) u74 74) u75 75),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4778,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 Z1497 89),Z5580,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2179,(R (R Z6771 u11 11) u75 75),Z2179,Z2179⟩,⟨(R Z3051 u121 121),(R (R Z7311 u11 11) u75 75),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z777,Z5041,Z777,Z777⟩,⟨(R u96 Z1644 96),Z5841,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),(R Z6915 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,Z7416,Z3337,Z3337⟩⟩,⟨⟨Z1031,Z5186,Z1031,Z1031⟩,⟨Z1851,(R Z6188 u74 74),Z1851,Z1851⟩,⟨(R u113 Z2513 113),(R Z7047 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3644,Z7575,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3660,Z7590,(R u65 Z23 65)⟩,⟨Z1041,Z5202,Z1041,Z1041⟩,⟨Z1857,(R Z6228 u74 74),Z1857,Z1857⟩,⟨(R u113 Z2552 113),(R (R Z7056 u11 11) u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z287,Z3873,Z7805,Z287⟩,⟨(R u96 Z1229 96),Z5395,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z6560,Z2021,Z2021⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7195 u74 74),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z471,Z4793,Z471,Z471⟩,⟨Z1502,Z5585,Z1502,Z1502⟩,⟨(R Z2187 u74 74),Z6780,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3080,(R (R Z7318 u11 11) u75 75),Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5052,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z5851,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),(R (R Z6920 u11 11) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3357,Z7424,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z7632 u61 61),(R u65 Z127 65)⟩,⟨Z1095,Z5260,Z1095,Z1095⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6288 u11 11) u75 75),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2646,Z7079,Z2646,Z2646⟩⟩,⟨⟨Z310,Z4236,Z310,Z310⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5427,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),(R Z6652 u61 61),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,(R Z7228 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R u9 Z625 9),Z4876,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1532 32),Z5694,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2241 u75 75),Z6821,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7340 u11 11) u75 75),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z927,Z5083,Z927,Z927⟩,⟨(R (R Z1733 u33 33) u50 50),Z6000,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6944,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3439,Z7459,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z186,Z3797,Z7667,Z186⟩,⟨(R u118 Z1139 118),Z5303,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1951,Z6368,Z1951,Z1951⟩,⟨Z2674,Z7130,Z2674,Z2674⟩⟩,⟨⟨Z348,Z4624,Z348,Z348⟩,⟨(R u89 Z1397 89),Z5538,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u9 Z2090 9),Z6729,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2997 u121 121),(R Z7265 u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z4915,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1573 32),Z5767,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z6861,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3207,(R (R Z7370 u11 11) u75 75),Z3207,Z3207⟩⟩,⟨⟨Z971,Z5136,Z971,Z971⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6075,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6992,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3510,Z7493,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3842,(R Z7753 u61 61),(R u65 Z238 65)⟩,⟨Z1191,Z5353,Z1191,Z1191⟩,⟨Z1972,Z6428,Z1972,Z1972⟩,⟨(R u118 Z2777 118),(R (R (R Z7173 u11 11) u74 74) u75 75),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z386,Z4752,Z386,Z386⟩,⟨(R u96 Z1446 96),Z5565,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2145,(R Z6756 u74 74),Z2145,Z2145⟩,⟨Z3033,(R (R Z7297 u11 11) u75 75),Z3033,Z3033⟩⟩,⟨⟨Z724,Z4995,Z724,Z724⟩,⟨(R u96 Z1605 96),Z5816,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2333,Z6895,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7399,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1017,Z5170,Z1017,Z1017⟩,⟨Z1818,Z6140,Z1818,Z1818⟩,⟨(R u112 Z2480 112),(R Z7021 u61 61),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3617,(R Z7538 u61 61),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3668,Z7597,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5217,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1865,(R (R Z6240 u11 11) u75 75),Z1865,Z1865⟩,⟨(R u113 Z2556 113),(R (R Z7061 u11 11) u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,Z3877,(R Z7817 u61 61),Z291⟩,⟨(R u96 Z1238 96),Z5400,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2027 u119 119),Z6580,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u118 Z2878 118),(R Z7202 u74 74),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z590 u11 11),Z4822,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1507,Z5649,Z1507,Z1507⟩,⟨(R Z2212 u11 11),Z6786,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3092,(R (R Z7323 u11 11) u75 75),Z3092,Z3092⟩⟩,⟨⟨Z883,Z5058,Z883,Z883⟩,⟨(R u96 Z1653 96),Z5861,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2376 112),(R (R Z6925 u11 11) u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,Z7431,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z158,Z3761,(R Z7651 u61 61),Z158⟩,⟨(R Z1121 u54 54),Z5272,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1901,Z6300,Z1901,Z1901⟩,⟨(R (R Z2650 u50 50) u51 51),Z7088,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4392,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1337 89),Z5487,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2064 112),Z6704,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2968 u50 50),(R Z7232 u74 74),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z634,Z4881,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5707,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),Z6827,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7354 u11 11) u75 75),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z933 u81 81),Z5096,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1749,(R Z6026 u61 61),Z1749,Z1749⟩,⟨(R u48 Z2411 48),Z6962,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3464,Z7471,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z190,Z3820,(R Z7677 u61 61),Z190⟩,⟨Z1148,Z5308,Z1148,Z1148⟩,⟨(R u118 Z1956 118),Z6392,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2678,Z7145,Z2678,Z2678⟩⟩,⟨⟨Z352,Z4692,Z352,Z352⟩,⟨(R u32 Z1418 32),Z5548,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u9 Z2099 9),Z6735,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3006,(R (R Z7271 u61 61) u74 74),Z3006,Z3006⟩⟩,⟨⟨Z679,Z4923,Z679,Z679⟩,⟨(R u32 Z1577 32),Z5772,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),Z6867,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3249,(R (R (R Z7376 u11 11) u61 61) u75 75),Z3249,Z3249⟩⟩,⟨⟨(R Z983 u81 81),Z5147,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1797,Z6092,Z1797,Z1797⟩,⟨(R u48 Z2465 48),Z6999,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3521,Z7502,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z261,Z3850,Z7769,Z261⟩,⟨(R Z1198 u119 119),Z5361,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u55 Z1989 55),Z6456,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R (R Z7178 u11 11) u74 74) u75 75),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z400,Z4761,Z400,Z400⟩,⟨(R u96 Z1456 96),Z5570,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2162,(R Z6762 u74 74),Z2162,Z2162⟩,⟨Z3043,(R (R Z7301 u11 11) u75 75),Z3043,Z3043⟩⟩,⟨⟨Z764,Z5014,Z764,Z764⟩,⟨(R u32 Z1628 32),Z5827,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2338,(R Z6905 u74 74),Z2338,Z2338⟩,⟨Z3320,Z7405,Z3320,Z3320⟩⟩,⟨⟨Z1022,Z5177,Z1022,Z1022⟩,⟨Z1834,Z6164,Z1834,Z1834⟩,⟨(R u112 Z2484 112),(R Z7035 u61 61),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3632,Z7546,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3677,Z7609,(R u65 Z67 65)⟩,⟨Z1071,Z5230,Z1071,Z1071⟩,⟨Z1869,(R (R Z6260 u11 11) u75 75),Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R (R (R Z7067 u11 11) u61 61) u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z295,Z3881,Z7830,Z295⟩,⟨(R u96 Z1245 96),Z5406,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),Z6604,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u49 Z2895 49),(R Z7208 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4848,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u89 Z1511 89),Z5671,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2226,(R Z6792 u61 61),Z2226,Z2226⟩,⟨Z3100,(R (R Z7329 u11 11) u75 75),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5068,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5879,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z6931 u11 11) u61 61) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,Z7446,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3765,Z7657,(R (R Z164 u2 2) u3 3)⟩,⟨Z1127,Z5286,Z1127,Z1127⟩,⟨(R Z1920 u117 117),Z6328,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2660,Z7100,Z2660,Z2660⟩⟩,⟨⟨Z333,Z4512,Z333,Z333⟩,⟨Z1348,Z5513,Z1348,Z1348⟩,⟨(R u112 Z2071 112),(R Z6714 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,(R Z7249 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z653,Z4887,Z653,Z653⟩,⟨(R u96 Z1556 96),Z5745,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),(R Z6847 u61 61),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3182 u54 54) u61 61),(R (R Z7360 u11 11) u75 75),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5111,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1759,Z6048,Z1759,Z1759⟩,⟨(R u112 Z2431 112),Z6968,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3491,Z7477,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3825,Z7734,(R u65 Z221 65)⟩,⟨(R u55 Z1164 55),Z5331,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u118 Z1960 118),Z6402,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u55 (R u49 Z2694 49) 55),Z7152,(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩⟩,⟨⟨Z374,Z4737,Z374,Z374⟩,⟨(R u32 Z1425 32),Z5556,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2130 u121 121),Z6741,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3015,(R (R Z7277 u61 61) u74 74),Z3015,Z3015⟩⟩,⟨⟨Z695,Z4938,Z695,Z695⟩,⟨(R u32 Z1581 32),Z5784,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2318 u61 61),(R Z6884 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3260,(R (R (R Z7382 u11 11) u61 61) u75 75),Z3260,Z3260⟩⟩,⟨⟨(R Z988 u81 81),Z5153,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1808,(R (R Z6108 u11 11) u75 75),Z1808,Z1808⟩,⟨(R u112 Z2472 112),Z7003,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3533,Z7506,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3856,Z7779,(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z5376,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u55 Z1996 55),Z6472,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R (R Z7182 u11 11) u74 74) u75 75),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z405,Z4767,Z405,Z405⟩,⟨Z1466,Z5575,Z1466,Z1466⟩,⟨Z2168,(R (R Z6767 u11 11) u75 75),Z2168,Z2168⟩,⟨(R Z3047 u121 121),(R (R Z7307 u11 11) u75 75),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z773 u75 75),Z5030,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1640 32),Z5836,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2343,(R Z6910 u74 74),Z2343,Z2343⟩,⟨Z3331,Z7411,Z3331,Z3331⟩⟩,⟨⟨Z1028,Z5183,Z1028,Z1028⟩,⟨Z1847,(R Z6182 u74 74),Z1847,Z1847⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7043 u74 74),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3639,Z7569,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3708,Z7615,(R u65 Z115 65)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5242,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1874,(R (R Z6267 u11 11) u75 75),Z1874,Z1874⟩,⟨(R u113 Z2617 113),Z7073,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z299,Z3886,(R Z7852 u61 61),Z299⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5414,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2041 48),(R Z6628 u61 61),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2947,(R Z7218 u74 74),Z2947,Z2947⟩⟩,⟨⟨(R u9 Z619 9),Z4862,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1520 32),Z5685,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2237 u75 75),Z6810,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3135,(R (R Z7334 u11 11) u75 75),Z3135,Z3135⟩⟩,⟨⟨Z922,Z5078,Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5980,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2390 112),Z6937,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3432,(R Z7452 u61 61),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z177,Z3773,Z7661,Z177⟩,⟨Z1133,Z5291,Z1133,Z1133⟩,⟨Z1929,Z6352,Z1929,Z1929⟩,⟨Z2664,Z7110,Z2664,Z2664⟩⟩,⟨⟨Z344,Z4568,Z344,Z344⟩,⟨(R (R Z1381 u11 11) u25 25),Z5528,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2083,Z6719,Z2083,Z2083⟩,⟨(R Z2993 u121 121),(R Z7259 u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z665 u73 73),Z4900,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1560 96),Z5762,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),(R Z6855 u61 61),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3192 118),(R (R Z7364 u11 11) u75 75),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5130,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1763,Z6064,Z1763,Z1763⟩,⟨(R u112 Z2435 112),Z6973,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3500,(R Z7488 u61 61),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3829,Z7746,(R u65 Z231 65)⟩,⟨Z1180,Z5336,Z1180,Z1180⟩,⟨(R u118 Z1967 118),Z6420,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2773 118),(R Z7162 u61 61),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z380,Z4745,Z380,Z380⟩,⟨(R u32 Z1432 32),Z5561,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2136,(R Z6751 u74 74),Z2136,Z2136⟩,⟨(R Z3023 u51 51),(R (R Z7292 u61 61) u74 74),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z718 u74 74),Z4971,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1601 96),Z5792,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,Z6891,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7395 u11 11) u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z999,Z5160,Z999,Z999⟩,⟨Z1813,Z6124,Z1813,Z1813⟩,⟨(R u112 Z2476 112),(R Z7015 u61 61),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3613,Z7523,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z277,Z3860,Z7797,Z277⟩,⟨(R u32 Z1215 32),Z5390,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z6536,Z2010,Z2010⟩,⟨(R u55 Z2796 55),(R Z7189 u74 74),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u9 Z460 9),Z4779,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u89 Z1498 89),Z5581,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2183,(R (R Z6772 u11 11) u75 75),Z2183,Z2183⟩,⟨Z3052,(R (R Z7312 u11 11) u75 75),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5043,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z5842,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),(R (R Z6916 u61 61) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,Z7417,Z3339,Z3339⟩⟩,⟨⟨Z1034,Z5188,Z1034,Z1034⟩,⟨Z1852,(R Z6204 u74 74),Z1852,Z1852⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R Z7052 u61 61) u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,⟨Z3645,Z7576,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3661,Z7594,(R u65 Z24 65)⟩,⟨Z1042,Z5203,Z1042,Z1042⟩,⟨Z1858,(R (R Z6232 u61 61) u74 74),Z1858,Z1858⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7058 u11 11) u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z288,Z3874,(R Z7807 u61 61),Z288⟩,⟨(R u96 Z1232 96),Z5396,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2024 u119 119),Z6564,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7196 u74 74),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z472,Z4806,Z472,Z472⟩,⟨(R u89 Z1503 89),Z5597,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2188 u74 74),Z6781,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3081,(R (R (R Z7319 u11 11) u61 61) u75 75),Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5053,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z5857,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2363 48),(R (R Z6922 u11 11) u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3359,Z7425,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7644,(R u65 Z130 65)⟩,⟨Z1100,Z5263,Z1100,Z1100⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z6290 u11 11) u61 61) u75 75),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2647,Z7080,Z2647,Z2647⟩⟩,⟨⟨Z320,Z4292,Z320,Z320⟩,⟨Z1307,Z5430,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z6664,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z7229 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z628,Z4877,Z628,Z628⟩,⟨(R u32 Z1533 32),Z5702,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2242,Z6822,Z2242,Z2242⟩,⟨(R Z3154 u121 121),(R (R Z7341 u11 11) u75 75),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z930 u81 81),Z5086,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6008,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6946,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3452,(R Z7460 u61 61),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z187,Z3799,Z7670,Z187⟩,⟨(R u118 Z1140 118),Z5304,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1953 118),Z6372,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2675,Z7138,Z2675,Z2675⟩⟩,⟨⟨Z349,Z4632,Z349,Z349⟩,⟨(R u89 Z1399 89),Z5541,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u9 Z2093 9),(R Z6730 u61 61),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2999,(R Z7266 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z671,Z4916,Z671,Z671⟩,⟨(R u32 Z1574 32),Z5768,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),(R Z6862 u61 61),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,(R (R Z7371 u11 11) u75 75),Z3211,Z3211⟩⟩,⟨⟨Z972,Z5137,Z972,Z972⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6076,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z6993,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3515,Z7494,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3847,Z7766,(R u65 Z239 65)⟩,⟨Z1195,Z5356,Z1195,Z1195⟩,⟨Z1977,Z6440,Z1977,Z1977⟩,⟨(R u118 Z2778 118),(R (R (R Z7174 u11 11) u74 74) u75 75),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z389,Z4754,Z389,Z389⟩,⟨(R u96 Z1450 96),Z5566,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2146,(R Z6757 u74 74),Z2146,Z2146⟩,⟨Z3034,(R (R Z7298 u11 11) u75 75),Z3034,Z3034⟩⟩,⟨⟨(R Z747 u11 11),Z4996,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1606 96),Z5819,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2334,(R (R (R Z6901 u11 11) u74 74) u75 75),Z2334,Z2334⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7401,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1018,Z5172,Z1018,Z1018⟩,⟨Z1821,Z6144,Z1821,Z1821⟩,⟨(R u112 Z2481 112),Z7025,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3618,Z7540,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3670,Z7598,(R u65 Z62 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5225,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1866,(R (R Z6244 u11 11) u75 75),Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R (R Z7062 u11 11) u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3878,Z7820,Z292⟩,⟨(R u96 Z1241 96),Z5402,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2028 u119 119),Z6592,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u118 Z2879 118),(R Z7203 u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z591,Z4824,Z591,Z591⟩,⟨Z1508,Z5668,Z1508,Z1508⟩,⟨Z2217,Z6787,Z2217,Z2217⟩,⟨Z3093,(R (R Z7324 u11 11) u75 75),Z3093,Z3093⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5059,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1654 96),Z5865,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2377 112),(R (R Z6926 u11 11) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,Z7432,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z7652,Z159⟩,⟨Z1122,Z5273,Z1122,Z1122⟩,⟨Z1906,Z6304,Z1906,Z1906⟩,⟨(R (R Z2651 u50 50) u51 51),Z7097,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z329,Z4396,Z329,Z329⟩,⟨(R u89 Z1338 89),Z5488,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2065 112),(R Z6708 u61 61),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2970 u50 50),(R Z7235 u74 74),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u9 Z637 9),Z4882,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1547 96),Z5720,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2253 48),(R Z6828 u61 61),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3158,(R (R Z7355 u11 11) u75 75),Z3158,Z3158⟩⟩,⟨⟨(R Z934 u81 81),Z5107,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1751,(R Z6028 u61 61),Z1751,Z1751⟩,⟨(R u112 Z2428 112),Z6963,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3465,Z7472,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z191,Z3821,Z7685,Z191⟩,⟨(R u55 Z1155 55),Z5309,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1957,Z6396,Z1957,Z1957⟩,⟨Z2679,Z7146,Z2679,Z2679⟩⟩,⟨⟨Z353,Z4720,Z353,Z353⟩,⟨(R u32 Z1419 32),Z5549,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u9 Z2102 9),Z6738,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3009,(R Z7272 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z680,Z4929,Z680,Z680⟩,⟨(R u32 Z1578 32),Z5775,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2292,(R Z6868 u61 61),Z2292,Z2292⟩,⟨Z3250,(R (R Z7377 u11 11) u75 75),Z3250,Z3250⟩⟩,⟨⟨(R Z984 u81 81),Z5149,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1798,Z6096,Z1798,Z1798⟩,⟨(R u48 Z2468 48),(R Z7000 u61 61),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3524,Z7503,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z262,Z3852,Z7770,Z262⟩,⟨(R Z1199 u119 119),Z5362,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1990,Z6460,Z1990,Z1990⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R (R Z7179 u11 11) u74 74) u75 75),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z401,Z4762,Z401,Z401⟩,⟨(R u96 Z1457 96),Z5571,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2164,(R (R Z6763 u61 61) u74 74),Z2164,Z2164⟩,⟨Z3044,(R (R Z7304 u11 11) u75 75),Z3044,Z3044⟩⟩,⟨⟨Z765,Z5015,Z765,Z765⟩,⟨(R u32 Z1629 32),Z5832,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2339,(R Z6907 u74 74),Z2339,Z2339⟩,⟨Z3322,Z7408,Z3322,Z3322⟩⟩,⟨⟨Z1023,Z5179,Z1023,Z1023⟩,⟨Z1843,(R Z6168 u61 61),Z1843,Z1843⟩,⟨(R u112 Z2485 112),(R Z7036 u61 61),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3633,Z7550,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3703,Z7610,(R u65 Z68 65)⟩,⟨Z1076,Z5231,Z1076,Z1076⟩,⟨Z1870,(R (R Z6264 u11 11) u75 75),Z1870,Z1870⟩,⟨(R u113 Z2605 113),Z7068,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z3882,(R Z7831 u61 61),Z296⟩,⟨(R u96 Z1247 96),Z5407,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z6608,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u49 Z2901 49),(R (R Z7214 u61 61) u74 74),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z616 u75 75),Z4851,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1512,Z5681,Z1512,Z1512⟩,⟨Z2227,Z6798,Z2227,Z2227⟩,⟨Z3101,(R (R Z7330 u11 11) u75 75),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5069,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),(R Z5964 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2387 112),Z6932,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,Z7447,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3767,Z7658,(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 Z1128 118),Z5287,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1922 u117 117),Z6340,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2661,Z7105,Z2661,Z2661⟩⟩,⟨⟨Z336,Z4528,Z336,Z336⟩,⟨Z1351,Z5514,Z1351,Z1351⟩,⟨(R u112 Z2073 112),(R (R Z6715 u11 11) u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,(R Z7251 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z654,Z4888,Z654,Z654⟩,⟨(R u96 Z1557 96),Z5746,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),Z6848,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3184 u54 54),(R (R (R Z7361 u11 11) u61 61) u75 75),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5113,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1760,Z6052,Z1760,Z1760⟩,⟨(R u112 Z2432 112),Z6969,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3495,(R Z7478 u61 61),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3826,Z7741,(R u65 Z225 65)⟩,⟨(R u55 Z1167 55),Z5332,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u118 Z1962 118),Z6404,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u49 Z2700 49),Z7155,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z377,Z4741,Z377,Z377⟩,⟨(R u32 Z1426 32),Z5557,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6747 u61 61),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3018,(R Z7281 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z697,Z4946,Z697,Z697⟩,⟨(R u32 Z1582 32),Z5785,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2326,(R (R Z6885 u11 11) u75 75),Z2326,Z2326⟩,⟨(R Z3261 u119 119),(R (R Z7385 u11 11) u75 75),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z989,Z5155,Z989,Z989⟩,⟨Z1810,Z6112,Z1810,Z1810⟩,⟨(R u112 Z2473 112),Z7006,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3572,Z7509,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3857,Z7780,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z5378,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u55 Z1997 55),Z6484,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2789 55),(R (R (R Z7185 u11 11) u74 74) u75 75),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4768,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1480,Z5576,Z1480,Z1480⟩,⟨Z2170,(R (R Z6769 u11 11) u75 75),Z2170,Z2170⟩,⟨(R Z3048 u121 121),(R (R Z7308 u11 11) u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z774,Z5032,Z774,Z774⟩,⟨(R u32 Z1642 32),Z5837,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2344,(R Z6911 u74 74),Z2344,Z2344⟩,⟨Z3333,Z7413,Z3333,Z3333⟩⟩,⟨⟨Z1029,Z5184,Z1029,Z1029⟩,⟨Z1848,(R Z6184 u74 74),Z1848,Z1848⟩,⟨(R u113 Z2506 113),(R Z7044 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3641,Z7570,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3710,Z7616,(R u65 Z117 65)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5252,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1879,(R (R Z6268 u11 11) u75 75),Z1879,Z1879⟩,⟨(R Z2626 u119 119),Z7074,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z300,Z4100,Z300,Z300⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5416,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),Z6632,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2949,(R Z7220 u74 74),Z2949,Z2949⟩⟩,⟨⟨Z621,Z4863,Z621,Z621⟩,⟨(R u32 Z1521 32),Z5689,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2238 u75 75),Z6811,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3141,(R (R Z7335 u11 11) u75 75),Z3141,Z3141⟩⟩,⟨⟨Z923,Z5080,Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5984,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,Z6939,Z2401,Z2401⟩,⟨Z3433,Z7454,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z179,Z3774,Z7664,Z179⟩,⟨(R u118 Z1134 118),Z5293,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1931,Z6356,Z1931,Z1931⟩,⟨Z2671,Z7111,Z2671,Z2671⟩⟩,⟨⟨Z345,Z4572,Z345,Z345⟩,⟨(R (R Z1383 u11 11) u25 25),Z5529,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2084,Z6722,Z2084,Z2084⟩,⟨(R Z2994 u121 121),(R Z7262 u74 74),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z666 u73 73),Z4905,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1561 96),Z5764,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),Z6856,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3193 118),(R (R Z7367 u11 11) u75 75),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z967,Z5131,Z967,Z967⟩,⟨Z1765,Z6068,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z6974,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3501,Z7489,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3830,(R Z7747 u61 61),(R u65 Z232 65)⟩,⟨Z1185,Z5337,Z1185,Z1185⟩,⟨Z1968,Z6421,Z1968,Z1968⟩,⟨(R u118 Z2774 118),Z7170,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z382,Z4747,Z382,Z382⟩,⟨(R u96 Z1440 96),Z5562,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2140,(R Z6752 u74 74),Z2140,Z2140⟩,⟨Z3030,(R (R Z7293 u11 11) u75 75),Z3030,Z3030⟩⟩,⟨⟨(R Z720 u74 74),Z4973,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1602 96),Z5801,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2330,Z6892,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7396 u11 11) u61 61) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1005,Z5165,Z1005,Z1005⟩,⟨Z1814,Z6130,Z1814,Z1814⟩,⟨(R u112 Z2477 112),Z7016,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3614,Z7525,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z283,Z3861,Z7800,Z283⟩,⟨(R u32 Z1218 32),Z5391,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z6540,Z2014,Z2014⟩,⟨(R u55 Z2797 55),(R Z7190 u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u9 Z463 9),Z4780,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u89 Z1499 89),Z5582,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2184 u74 74),(R (R Z6773 u11 11) u75 75),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3054,(R (R Z7313 u11 11) u75 75),Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5045,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z5847,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),(R (R Z6917 u11 11) u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3341,Z7420,Z3341,Z3341⟩⟩,⟨⟨Z1036,Z5189,Z1036,Z1036⟩,⟨Z1853,(R Z6208 u74 74),Z1853,Z1853⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z7053 u11 11) u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3649,(R Z7577 u61 61),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36329 ok36329)
