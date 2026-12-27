import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s19388 : Store4 := (node (node (node (node (node (lf 1204359) (lf 1671368) (lf 3490077) (lf 1108019658147938420)) (node (lf 981886983818403986) (lf 1089990970954113170) (lf 7600770210677578252312) (lf 1107976775717404694)) (node (lf 15906218149) (lf 1117024664621465800) (lf 134151425556596) (lf 945853789289201714)) (node (lf 65424633159703) (lf 140204310323383) (lf 1098962980869931034) (lf 8560235097389424853030))) (node (node (lf 112711552868493) (lf 1035945575865442438) (lf 3162439) (lf 747687707626749966)) (node (lf 99517413531813) (lf 1794139) (lf 90170288513050) (lf 801730903960600602)) (node (lf 855780697969049742) (lf 132507057627309) (lf 97865662578738) (lf 1044946175231066186)) (node (lf 12416639129) (lf 69827377979483) (lf 1044926382411153446) (lf 9076689894855773044786))) (node (node (lf 96766755192972) (lf 13826097355) (lf 3318163) (lf 8707773007988211138574)) (node (lf 1035927981531660455) (lf 1794255) (lf 137448349827194) (lf 9224119719063502241818)) (node (lf 102816619602099) (lf 16175136944) (lf 1108000966181830738) (lf 129753378832492)) (node (lf 12550824091) (lf 139105067245805) (lf 945864782794866758) (lf 9076843028238220197958))) (node (node (lf 1252030385236410391) (lf 113813078204559) (lf 3285391) (lf 108862657576982)) (node (lf 128105521160357) (lf 16577781959) (lf 90170289356826) (lf 9224434971037418749978)) (node (lf 134702591025331) (lf 139104664576213) (lf 11007000598) (lf 9224173768856100552742)) (node (lf 12819325103) (lf 3350935) (lf 115458117058642) (lf 9076861044835752968266)))) (node (node (node (lf 13355786375) (lf 1468220762757857351) (lf 3227943) (lf 90169483116558)) (node (lf 12617752716) (lf 16376307922) (lf 9371765731446508404766) (lf 1062958370958917654)) (node (lf 130304007577765) (lf 1117024664621220008) (lf 891803994811842598) (lf 1098976176620077106)) (node (lf 105015642841255) (lf 9150697582724241866934) (lf 111061681406026) (lf 9224317884044176670758))) (node (node (lf 112161729937549) (lf 128106595147913) (lf 3293511) (lf 945846091231412238)) (node (lf 12081004709) (lf 67626072694811) (lf 84671791693850) (lf 1044925283839049754)) (node (lf 16174686383) (lf 131957301805228) (lf 945864782526431302) (lf 1107996570014367818)) (node (lf 12416524441) (lf 13946306040904549089338) (lf 1107976777194455078) (lf 8707773027779420438578))) (node (node (lf 14161240211) (lf 15906480331) (lf 3195235) (lf 9224434964440348983310)) (node (lf 1384489) (lf 2089175) (lf 801718808124735502) (lf 801725403449671706)) (node (lf 133603213598867) (lf 16443662515) (lf 129751499784300) (lf 135250937036910)) (node (lf 9224227824150620029082) (lf 139105000063164) (lf 1098987170125742150) (lf 9224434995226674561094))) (node (node (lf 10330573028833030774806) (lf 1728595) (lf 3277173) (lf 129753378816022)) (node (lf 8560118009301034107016) (lf 1908841) (lf 1062934183582466074) (lf 801732004143317030)) (node (lf 134702591025317) (lf 1135043461982863572) (lf 111060070252566) (lf 8707755006783841157158)) (node (lf 12819226783) (lf 3293455) (lf 1062977064804384872) (lf 9224471026222716846154)))) (node (node (node (lf 92918464454791) (lf 127007486189767) (lf 3162419) (lf 1098956382188781582)) (node (lf 105014032031887) (lf 47834326425623) (lf 9371909846634584522782) (lf 1098989367538040854)) (node (lf 1433647) (lf 8255299691) (lf 1062940780652232742) (lf 945864784405479494)) (node (lf 9076653869361651925158) (lf 66528440393833) (lf 11007000686) (lf 1098969576329035814))) (node (node (lf 1216014782356914191) (lf 12175328519692063703115) (lf 3260747) (lf 1098968478562287630)) (node (lf 161631833489447) (lf 16846119115) (lf 108861047504966) (lf 1107975678622351386)) (node (lf 11879653521) (lf 13503584177088541573198) (lf 1107994369112064070) (lf 115459727671378)) (node (lf 11585104751533025091610) (lf 1144052860663513274) (lf 945853787678588978) (lf 9224281861844227407922))) (node (node (lf 434201) (lf 129756131049612) (lf 3342691) (lf 747682203089190934)) (node (lf 92919941079177) (lf 2089119) (lf 11006967830) (lf 891797395997245466)) (node (lf 1089973376486105234) (lf 16846315731) (lf 1126035155900645494) (lf 1126035157779693686)) (node (lf 16980091067) (lf 69827243728959) (lf 1044946173620453450) (lf 9076897071433748742214))) (node (node (lf 50031738740763) (lf 185823505596499) (lf 3277175) (lf 137449960325142)) (node (lf 1425580) (lf 1621361844068098088) (lf 91270472073254) (lf 1044926384021766182)) (node (lf 1098979476296319140) (lf 1135043461982617780) (lf 9396142102) (lf 9224263840848648126502)) (node (lf 1564857) (lf 3277079) (lf 1126027459587686504) (lf 1126029657402884204)))) (node (node (node (lf 900803498022609030) (lf 1035945575865450695) (lf 3326259) (lf 6567734522651896659982)) (node (lf 104464276209806) (lf 16577650899) (lf 9371783759039157452854) (lf 1099008059235991574)) (node (lf 12819226791) (lf 13429788193594314408012) (lf 1125991175435534374) (lf 1098987171736354886)) (node (lf 1107989974220161190) (lf 136905708437688) (lf 801732002532704294) (lf 7748524321546269409330))) (node (node (lf 927837190414786694) (lf 1486246157188972619) (lf 3227987) (lf 7453232281387094294542)) (node (lf 127005338443943) (lf 138003407855771) (lf 129751768432748) (lf 7453232287984164061210)) (node (lf 32439284441139) (lf 1974385) (lf 111059802112074) (lf 127554355576936)) (node (lf 16845873339) (lf 2072701) (lf 1098976175009464370) (lf 8707773038774536716358))) (node (node (lf 696373) (lf 43435743043599) (lf 3244397) (lf 1107970178647539734)) (node (lf 128105521160359) (lf 1982694) (lf 127552476479510) (lf 9224281848650087874586)) (node (lf 7852171315) (lf 1675407239156768820) (lf 945833996469288974) (lf 8560090982201348735014)) (node (lf 12684992669) (lf 3219847) (lf 1107996568403755082) (lf 945866979804856394))) (node (node (lf 120407060603027) (lf 1089990970954121427) (lf 3219847) (lf 1044926379994693654)) (node (lf 11879686309) (lf 136904835915977) (lf 115459727884370) (lf 1107976778805067814)) (node (lf 34638307680295) (lf 1684415537923153974) (lf 90170289389594) (lf 909818391576526886)) (node (lf 1515697) (lf 3195163) (lf 1126029658610942060) (lf 1515697))))) (node (node (node (node (lf 1196166) (lf 1736904) (lf 3490079) (lf 1126034056657453172)) (node (lf 981886983952621714) (lf 1744981) (lf 8855419023669752184856) (lf 1125991174495322134)) (node (lf 12684992653) (lf 1117024664621465768) (lf 135250937184374) (lf 1044932981091532850)) (node (lf 101717107957927) (lf 9372063017957968363734) (lf 91270472106022) (lf 8707809049979369701414))) (node (node (lf 112711552966797) (lf 1646665) (lf 3211591) (lf 801730903155294222)) (node (lf 98967590600869) (lf 51133398278219) (lf 90170289299482) (lf 891802896508174362)) (node (lf 11879702701) (lf 139104127393965) (lf 1098976174741028914) (lf 1062960573740580938)) (node (lf 12416622761) (lf 68727731871803) (lf 1062940780920668198) (lf 9224263847445717893170))) (node (node (lf 96766755192968) (lf 14631403723) (lf 3514795) (lf 9076707889463073259534)) (node (lf 1035923583082487942) (lf 2089179) (lf 78074452557838) (lf 7305712378589747757082)) (node (lf 133602945179827) (lf 16577896691) (lf 1126015364691345490) (lf 1108015261712040044)) (node (lf 16845856947) (lf 139105067180221) (lf 1044943974597197894) (lf 1062958371093446726))) (node (node (lf 1252047979033067543) (lf 13893197967) (lf 3309935) (lf 111061680865302)) (node (lf 128104447385737) (lf 16577781927) (lf 747682209665957914) (lf 1125984577426145306)) (node (lf 103915996995749) (lf 139104933028021) (lf 91268860657686) (lf 7453376409769309945894)) (node (lf 12819325087) (lf 3547567) (lf 1098993767195508818) (lf 9224434997425697816650)))) (node (node (node (lf 11208351879) (lf 179225630408775) (lf 3260711) (lf 747675606019391502)) (node (lf 1302559) (lf 1761367) (lf 8043708244528061857822) (lf 108859033698326)) (node (lf 130304812884133) (lf 7449976939) (lf 909818393321357350) (lf 1107983375874834482)) (node (lf 135802505322675) (lf 9372063017957162926262) (lf 115459727917138) (lf 1044926380397887526))) (node (node (lf 112161730035853) (lf 15638012041) (lf 3342663) (lf 1044925283033743374)) (node (lf 1368103) (lf 67626072629275) (lf 11007000712) (lf 1062939682348564506)) (node (lf 11879686313) (lf 138554371571884) (lf 1044943974328762438) (lf 1126010968523882570)) (node (lf 16711622825) (lf 139105067229371) (lf 1125991175703969830) (lf 909824988646293554))) (node (node (lf 14161436819) (lf 13758980237) (lf 3228003) (lf 1125977980356378638)) (node (lf 57727649128487) (lf 1761439) (lf 909805199181824014) (lf 9076599809669085937690)) (node (lf 837769598330101906) (lf 16846348531) (lf 1126029658342506604) (lf 137449960325230)) (node (lf 12685107381) (lf 139104597409980) (lf 1107994369380499526) (lf 1098987168515080262))) (node (node (lf 1253512) (lf 1522266157846528083) (lf 3309941) (lf 11006754838)) (node (lf 12550791341) (lf 66528037642281) (lf 84671523045402) (lf 891803996690890790)) (node (lf 134702859460773) (lf 1135043461982863540) (lf 115458116829206) (lf 891803993067012134)) (node (lf 17114325167) (lf 3326223) (lf 127552744964200) (lf 9224480033421971603530)))) (node (node (node (lf 110510650499207) (lf 113812943986823) (lf 3195187) (lf 1107963581577740302)) (node (lf 10671579279) (lf 65426781003799) (lf 9371927861033094037534) (lf 1126010965704917014)) (node (lf 61026049777679) (lf 7449960523) (lf 91268592812070) (lf 1044943976207810630)) (node (lf 1107989974287311026) (lf 136905775554793) (lf 134151425589364) (lf 1107976775717994534))) (node (node (lf 1216014783430770703) (lf 1486237360290627659) (lf 3293515) (lf 1107975677817045006)) (node (lf 161631833538599) (lf 14698504347) (lf 111060070760522) (lf 1125990077131866138)) (node (lf 16174686377) (lf 13503584177088541573166) (lf 1126008767621578822) (lf 1108000968060878930)) (node (lf 12685107379) (lf 1144052860663316666) (lf 1044932979480920114) (lf 8707809056576439468082))) (node (node (lf 696345) (lf 1695823) (lf 3178857) (lf 801725399422943254)) (node (lf 128104447402149) (lf 12987084339227268874272) (lf 91268592222230) (lf 9002902905366661087258)) (node (lf 1089973376620322962) (lf 16846315699) (lf 78074720993294) (lf 7305712385186817523750)) (node (lf 12685058221) (lf 17114783935) (lf 1062960572129968202) (lf 9224471024023693590598))) (node (node (lf 1270064574955225115) (lf 118211795902611) (lf 3309943) (lf 801731996492808214)) (node (lf 1523884) (lf 1621357445551554600) (lf 97867541839922) (lf 1062940782531280934)) (node (lf 1098981675319574692) (lf 2023543) (lf 134149814779926) (lf 7748542329347709157414)) (node (lf 1564849) (lf 3293463) (lf 129751768219756) (lf 1564849)))) (node (node (node (lf 900812294115631238) (lf 963883583378350214) (lf 3506491) (lf 7305604285601620901902)) (node (lf 270367) (lf 16577650887) (lf 9371909859828724056118) (lf 1126029657402867734)) (node (lf 11745419407) (lf 13429788193594314407980) (lf 945853787410153522) (lf 1107994370991112262)) (node (lf 8120639513) (lf 136905708339384) (lf 891803995080278054) (lf 8560181060790966075442))) (node (node (lf 927837191354310790) (lf 120410416455883) (lf 3277139) (lf 747675610851360782)) (node (lf 100617059360903) (lf 138003407790235) (lf 9396355182) (lf 7748380193164053757978)) (node (lf 168228903354419) (lf 62129856946281) (lf 1107996568135319626) (lf 1099005863434027112)) (node (lf 12819325107) (lf 68727732084845) (lf 1107983374264221746) (lf 9076707920249398837318))) (node (node (lf 1243039680132513816) (lf 61028197556239) (lf 3309933) (lf 1125984577425457174)) (node (lf 128104447402121) (lf 16577798375) (lf 134149546344470) (lf 9076743924857162055706)) (node (lf 7852204085) (lf 1675405039931916340) (lf 1062927586781134862) (lf 8707664934791293583398)) (node (lf 16980091053) (lf 3252619) (lf 1126010966913269834) (lf 9076743951245441122378))) (node (node (lf 837756402579759250) (lf 981902380739747986) (lf 3244411) (lf 1062940778772611094)) (node (lf 15906250925) (lf 136904835915945) (lf 127554355789928) (lf 1125991177314582566)) (node (lf 30239992635415) (lf 1684412239320891446) (lf 747682209934393370) (lf 9002920926362240368678)) (node (lf 104466222612656) (lf 3244315) (lf 134149814780014) (lf 104466222612656))))) (node (node (node (node (lf 9597689991) (lf 1736908) (lf 3162407) (lf 1126035156169080950)) (node (lf 10478164998020239958042) (lf 7852433491) (lf 6715425577628246376478) (lf 945853783786012694)) (node (lf 15906349229) (lf 1080992019110232232) (lf 137449960439930) (lf 1062947379601047602)) (node (lf 135802102669491) (lf 9372063017957968363702) (lf 97867541872690) (lf 945847188595556390))) (node (node (lf 94568470151309) (lf 15638012103) (lf 3227975) (lf 891802895702867982)) (node (lf 11544101029) (lf 67626072694859) (lf 78074721927182) (lf 909817295017689114)) (node (lf 11879702697) (lf 138554573168844) (lf 1107983373995786290) (lf 111061681160266)) (node (lf 12416622745) (lf 69827243499579) (lf 91268861247526) (lf 7748542335944778924082))) (node (node (lf 96766755176584) (lf 14631420107) (lf 3539297) (lf 9224281842053018107918)) (node (lf 1035927981128999046) (lf 1794207) (lf 90169484050446) (lf 8560090975604278968346)) (node (lf 133602810945683) (lf 16846332147) (lf 1099005861554978920) (lf 1126029660221554796)) (node (lf 138001260109979) (lf 139104664527037) (lf 1062958373106712646) (lf 9003074066341757288518))) (node (node (lf 1252047979033116695) (lf 13893165199) (lf 3342703) (lf 115459727441942)) (node (lf 8560118009301034123428) (lf 15503777959) (lf 801725405194502170) (lf 9076897047244492931098)) (node (lf 134702859460787) (lf 136905641074869) (lf 97865930522646) (lf 7748524314949199642662)) (node (lf 17114325179) (lf 3211535) (lf 1108000966450266194) (lf 1107996566927294538)))) (node (node (node (lf 13355835527) (lf 179226167279687) (lf 3309863) (lf 801718802353143822)) (node (lf 17044242358287) (lf 65426915254343) (lf 8855364983772758523934) (lf 1044946171204288534)) (node (lf 130303739076749) (lf 8255283307) (lf 945847190340386854) (lf 1125997774384349234)) (node (lf 135801968418983) (lf 9372058511608756486326) (lf 127554355822696) (lf 1062940778907402278))) (node (node (lf 1171471) (lf 127556839325832) (lf 3195211) (lf 1062939681543258126)) (node (lf 30239724216359) (lf 14698569931) (lf 91268861460518) (lf 90170289143834)) (node (lf 11879686289) (lf 69826438324303) (lf 1062958372838277190) (lf 1044950573277577298)) (node (lf 1531963) (lf 139105067032763) (lf 891810592150044722) (lf 9002920932959310135346))) (node (node (lf 115460667555987) (lf 130305886871693) (lf 3260771) (lf 9224480000436622770190)) (node (lf 97318121824421) (lf 2089167) (lf 1107963582786486286) (lf 9224173762259030786074)) (node (lf 1089973376620331187) (lf 16577880275) (lf 137448081277038) (lf 1108019659758551156)) (node (lf 12685107373) (lf 2089087) (lf 1126008767890014278) (lf 1107994367904038982))) (node (node (lf 1507481) (lf 185823237144659) (lf 3211639) (lf 134151425392662)) (node (lf 12483674284) (lf 62129453998121) (lf 1098962980601495578) (lf 909818395200405542)) (node (lf 846777897163571364) (lf 1117027414004367540) (lf 127552744914966) (lf 9002902911963730853926)) (node (lf 96718788214909369626001440) (lf 3277077) (lf 1099005861823414376) (lf 1126015363751723090)))) (node (node (node (lf 110512261177481) (lf 127008023060679) (lf 3277107) (lf 1125977980355657742)) (node (lf 12819095707) (lf 65426780905495) (lf 8043744282121173909550) (lf 1108000964973576214)) (node (lf 11879702695) (lf 8255266891) (lf 1098969577671262246) (lf 1062958374717325382)) (node (lf 1107986675685277862) (lf 136905775554745) (lf 135250937217142) (lf 1125991174495911974))) (node (node (lf 783713206245908614) (lf 1486246156383649867) (lf 3162451) (lf 1125990076326559758)) (node (lf 100617059377319) (lf 138003407855819) (lf 115458117271634) (lf 6567788572444494970906)) (node (lf 16174686353) (lf 13503521126143666798638) (lf 945866981549686858) (lf 1126015366570393682)) (node (lf 138001394393267) (lf 1135045111048782010) (lf 1062947377990434866) (lf 1062947375977168946))) (node (node (lf 5704687641) (lf 44535523139655) (lf 3211625) (lf 891797393312530454)) (node (lf 128104984289447) (lf 2900074) (lf 97865662087190) (lf 9076689881661633511450)) (node (lf 1482805) (lf 16309182643) (lf 90169484083214) (lf 7453286337776762372134)) (node (lf 12685058205) (lf 140204511772862) (lf 111060070547530) (lf 9224480031222948347974))) (node (node (lf 1270064576834273307) (lf 120410819158163) (lf 3342711) (lf 891803990382395414)) (node (lf 1523886) (lf 1621361843598065704) (lf 108862658117702) (lf 91270471860262)) (node (lf 1098981675520925860) (lf 69826975031351) (lf 135249326424086) (lf 8560199068592405823526)) (node (lf 1548473) (lf 3326231) (lf 1099008060846669932) (lf 1548473)))) (node (node (node (lf 900812294652502150) (lf 1035941177416278150) (lf 3350935) (lf 7748326143371455447054)) (node (lf 270365) (lf 135254360342726) (lf 9371909873022863589454) (lf 137447141654550)) (node (lf 12819226767) (lf 13429734148749316948012) (lf 1044932979212484658) (lf 1126008769500627014)) (node (lf 12416639157) (lf 136905574121656) (lf 909818393589792806) (lf 8707755013380910923826))) (node (node (lf 1187857) (lf 119860593524939) (lf 3293523) (lf 7453286324582622838798)) (node (lf 127005875364007) (lf 1126020317460381850) (lf 134149814943860) (lf 747682207921127450)) (node (lf 168229171789875) (lf 16175169768) (lf 1126010966644834378) (lf 1108013062688784488)) (node (lf 12819325083) (lf 68727732084829) (lf 1125997772773736498) (lf 9224281872839343685702))) (node (node (lf 47832447000599) (lf 61028197523471) (lf 3211631) (lf 91270471270422)) (node (lf 97318121808009) (lf 15638257863) (lf 135249057988630) (lf 9076843004048964386842)) (node (lf 7852236853) (lf 1675407238955171892) (lf 1098956383800164366) (lf 801732000519438374)) (node (lf 4228341791) (lf 3285391) (lf 1044950571666964562) (lf 8707908148962381332554))) (node (node (lf 981871590655615122) (lf 1089988771796639890) (lf 3277179) (lf 91266847391766)) (node (lf 12684992677) (lf 136905372803241) (lf 129753379045484) (lf 891810593760657458)) (node (lf 65424633258023) (lf 1684415537855774774) (lf 909811796520026138) (lf 9076707902657212792870)) (node (lf 14295867593) (lf 3277083) (lf 135249326424174) (lf 14295867593))))) (node (node (node (node (lf 11208302727) (lf 1630279) (lf 3211559) (lf 693632409685639182)) (node (lf 12617752730) (lf 16443416787) (lf 6863008537417445982238) (lf 1044943972181000214)) (node (lf 15906218125) (lf 1117020816129196200) (lf 801732002264268838) (lf 97867541626930)) (node (lf 135802102669479) (lf 9372063017957968232630) (lf 108862658150470) (lf 9076743931454231822374))) (node (node (lf 112160656195725) (lf 13490512009) (lf 3260743) (lf 909817294212382734)) (node (lf 12080971941) (lf 50033349713947) (lf 9396355094) (lf 945846092036718618)) (node (lf 11879702673) (lf 138554573168812) (lf 1125997772505301042) (lf 1098989370759610442)) (node (lf 16711622837) (lf 13946297033705294348346) (lf 1098969577939697702) (lf 8560199075189475590194))) (node (node (lf 12013756563) (lf 1679437) (lf 3162467) (lf 1062927584767868942)) (node (lf 1035927981531652230) (lf 1761487) (lf 747675612596191246) (lf 8707664928194223816730)) (node (lf 133602945163411) (lf 16443662547) (lf 1126027459319251048) (lf 134151425392750)) (node (lf 16845856923) (lf 139105000128700) (lf 108861047291974) (lf 9076861042636729712710))) (node (node (lf 1253401) (lf 113813011087502) (lf 3178869) (lf 127554355527702)) (node (lf 8560118009301034123400) (lf 1108013067185733798) (lf 1044919785072951322) (lf 9224480007033692536858)) (node (lf 134702322573477) (lf 139104664330421) (lf 108861046964246) (lf 8560181054193896308774)) (node (lf 12819292335) (lf 3244303) (lf 1126015364959780946) (lf 1126010965705211978)))) (node (node (node (lf 13356032135) (lf 179226167328839) (lf 3326247) (lf 909805195020648462)) (node (lf 10551816850933027127310) (lf 65426781003847) (lf 8855401012569777553438) (lf 111058056986646)) (node (lf 8707709976289488437388) (lf 7315742795) (lf 1044926382142717990) (lf 909835987386449990)) (node (lf 135802505322663) (lf 2039929) (lf 129753379078252) (lf 9076861025044543668262))) (node (node (lf 43433863667727) (lf 1663051) (lf 3244363) (lf 90169483837454)) (node (lf 161631296618535) (lf 16846119123) (lf 97865931227186) (lf 1098968479367594010)) (node (lf 16174686381) (lf 69826438094895) (lf 108860778856518) (lf 1062964971787092050)) (node (lf 67623924949019) (lf 1144052860663513306) (lf 909824990659559474) (lf 9076707909254282559538))) (node (node (lf 237593) (lf 15906480269) (lf 3309923) (lf 90170288455702)) (node (lf 101716168335525) (lf 1695903) (lf 1125977981296001038) (lf 7748524308352129875994)) (node (lf 1089971177462849682) (lf 16577880243) (lf 1126034056389017716) (lf 1126034058268065908)) (node (lf 12685107357) (lf 69827243729007) (lf 945866981818122314) (lf 1126008766681956422))) (node (node (lf 1269787) (lf 185823505580115) (lf 3252619) (lf 135250937036822)) (node (lf 12483674284) (lf 1621361844068098120) (lf 1107970179856252954) (lf 945847192219435046)) (node (lf 1098981675520925874) (lf 1135041812513849524) (lf 129751768203286) (lf 9076689888258703278118)) (node (lf 1564861) (lf 3211543) (lf 1108013061078171752) (lf 1108015258624966764)))) (node (node (node (lf 756688309946753158) (lf 118210990497927) (lf 3309875) (lf 738675010813771790)) (node (lf 12819095695) (lf 14430134471) (lf 7896134304032744914996) (lf 129749754937366)) (node (lf 11879702671) (lf 1941613) (lf 1107976776926019622) (lf 108862657904710)) (node (lf 1107989974287311014) (lf 136905775456441) (lf 137449960472698) (lf 9224480013630762303526))) (node (node (lf 927828394321764486) (lf 1486246157188956235) (lf 3195219) (lf 7305658328797149446158)) (node (lf 96218610196615) (lf 120410684874907) (lf 127552745177192) (lf 7305658335394219212826)) (node (lf 1466419) (lf 13503584176538449985582) (lf 1062960571861532746) (lf 1062977066414997608)) (node (lf 12685107355) (lf 1144052310303523002) (lf 97865931014194) (lf 1125997771565678642))) (node (node (lf 434205) (lf 61028197556295) (lf 3178861) (lf 84669777526806)) (node (lf 101716168335497) (lf 1990887) (lf 108860778528790) (lf 9224263834251578359834)) (node (lf 4094074931) (lf 1675407239156768852) (lf 747675612864626702) (lf 7748434242956652068902)) (node (lf 16980091061) (lf 3187075) (lf 1098989369148997706) (lf 8707809069770579001418))) (node (node (lf 1270064576834289691) (lf 133604958691475) (lf 3187075) (lf 945847186716147734)) (node (lf 1417261) (lf 132506789404841) (lf 111061681373258) (lf 1098969579550310438)) (node (lf 1499191) (lf 1684415537923154006) (lf 137448349712406) (lf 8707773021182350671910)) (node (lf 1548465) (lf 3490073) (lf 1108015260101427308) (lf 1548465)))) (node (node (node (lf 900812294652559497) (lf 1035945575462789254) (lf 3522881) (lf 9076491716680959082510)) (node (lf 270361) (lf 8120901657) (lf 9371927891819419615318) (lf 747687708432056346)) (node (lf 105015105872015) (lf 13429788191944845393964) (lf 1062947377721999410) (lf 945866983428735050)) (node (lf 12416639145) (lf 2056315) (lf 945847190608822310) (lf 891810590136778802))) (node (node (lf 79724190736521) (lf 119860593524939) (lf 3342675) (lf 9224173755661961019406)) (node (lf 819750800968704134) (lf 1794263) (lf 135249326571638) (lf 9076545766473557393434)) (node (lf 168229171806259) (lf 16175169712) (lf 115457848623186) (lf 1126027461198299240)) (node (lf 16845889723) (lf 68727329366077) (lf 909835985775837254) (lf 9076743949046417866822))) (node (node (lf 47832447049751) (lf 13893198023) (lf 3244399) (lf 97867541135382)) (node (lf 101716168319113) (lf 15638257831) (lf 137448081276950) (lf 1062934181837635610)) (node (lf 101716973740197) (lf 136905641320661) (lf 1125977981564436494) (lf 9076599816266155704358)) (node (lf 12819325111) (lf 3318163) (lf 1062964970176479314) (lf 1062960570116702282))) (node (node (lf 981886983952629915) (lf 1089990970819895442) (lf 3309947) (lf 1098969576328445974)) (node (lf 11611185293) (lf 136904835670185) (lf 11006967918) (lf 909824992270172210)) (node (lf 65424633258007) (lf 140204444672231) (lf 84671791480858) (lf 9224281855247157641254)) (node (lf 14228750536) (lf 3293467) (lf 137448349712494) (lf 14228750536))))))
set_option maxRecDepth 524288 in
private def p19388 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24ba0cac19903e206524c6c1ad103d262e00284f0931305fc40a4987850e080a4c2c1810cd5260e00484f0930306ac1cc497f848e08124bec225040125ee22b844692f30a1c102497786a20a024bac25911a125ce0aa813a92e308e44b7c86b04dd25b620a813e92d70f341be496986760bca4b3c39906112496153892492cb21ac11c49638456080a4b0c28304dd2546007895092bf0604032495d8506256e113820292b30b74112821c92af224c3f9495185ba2542104c257041125560c080b2910f0604443495388e2027a233c46708e5100e201841a92a3089410f492d912624b44a7c203050625024a6c22312970a0c1014949879a0ec249cc2231272080a4a3c2a1046d251612382830409250e1c8835a9283119c04d480584b2201411a493f840208141118283127b083449dc84704d924e6141826c926f067c0c9493582d2033c053493384a6206202ac13b00aa09b2498c159027524be101892d84460832495c283125305541b64927851e0a4c3304925847221ac220492383b60f2a471c28502b2225a0ffc247050607fa439c39108f3215c236837a88ef06b404f446f86a60714234c04702a1119e41b826c88c3200c11a44598446238a22ac05900a60fbe09d83ef00c5110e1a2836c88830a9c138441d84b2083a04fc37d04e20f3415083b6813b068c4394085813a0212034c09f00d1100e22184028833107420c43f5883a0fd21ffc44107fd0fce22083f288a7118423443fd88c20ff21f6c46107d9113e2378458883f11e422a43e388ee119a16ac47708a5026e22782d4811f026c04742d387720ed20f6c1ed05a60f8c20f4921854e08e248fc2230415247601f8028921700fc01b47f7851e242a22fc2d50fee117a48dc3130469232e18888ca9233044407a4917868e0b6248ac2a10471244e124824092230124448490f8236002c01d47fd862209743fe490d869a0b62485c2a51091242614887fc88ff0974425443386a20b621d4c3a908fe10ca483c10701e5241640182389207046c00580c685db0bb4058444984ae108e16a8449089e11e422084230866213e105884f048e08d2480c35505b123fe3fc841291fb06bc40b43eb883a0faa47dc86701650fa622083e891f30a5410748f7855209c247ac009000523ce125824091e3001c00148ef87220dea476c2b7048911c6230847088fb118423e48eb81922162474c313101d239e185881c91cb0a8413848e3848e0802470c8df0849235e46b820e91bf11bc22f447b86220f3c23d48dd879e0ea246dc315055608e223dc3a907b70f6c23d48d98616114246bc42511ab0c441e7846f08be0cda469c11107b12346214820e889b113413848cf906202c2466c17b1029232e1e7833688bb11e422e485390a602ca228c45105a923261238818918f0aac462c31510151fee16a87fb04150d861b082d8918704b402048c186260cd411a88bf901a118a175c33305d60de245ec367078d22ee025828091730d2c45848b783f207c41728120916b046c07a48b3868622c616d82d8915f011c00148ad844e0802455c1c102a5100622184009153089c00e48a786860b62452c2610489228e113801a914303fc05243f788860fda44fc37d113b104c236c47908d9226e0d7881491330344053489784da20ac09d489584560802449c7fb05a9111e22382d490330b5440c82349123002c001488f81c60292446c2a105160a02445c1fd06d122261a981c5008e054a443c831016522160bd83d891070124001488183aa021a03cc1d500f2021a413c33b0669111605080ec871704940764387870e0b5c1c543e387c611121f7c82707dd21fe23c83ee90fb1cd4153872a87f711bc1fd487b823203d243cc1df01e921de1a582d890eb0d1416c487383a604ac0fd4871801e000a422c84507dd21be17282d890db078c04c43e587ca11e42164407908a101a435c42f087111fe220847e90d31fd42164867806610241f3c46f07cd21960888863838603d2430c2dd0e710f7603b83fd07ba10c411c485f88de11ea42ec2250431216e07f8024887b0d3c16c43df84de10f41ae83df08d5115e23b845687af0f5c22b831890b320c4057485788920b521f8c46107e12156025800288531104214440f9006082a1f0c3e1081d214e207820f07c210aa1fcc08d00ee00cc1fc885188f20f92421c25910850f661ec80b2909f088c100484d908e083a425c28f1093083c13888478846211623c843690870c3c403442f88de10ba420c28504d920fe1a982d8907b092c102483b8192029221ac28504de10d41eb846702b20d7241cc13d105609ba41bc4410879113622682d4906b0b54137844d889a10ee230843a90670894180483185aa101c23c8448905f0a14137482d84920c92415c43d0882105a414c1130165209e23c8412904b05f440ac2d5102a04fa1ecc40707b2104c09f48238fea104a410c13b08260f6420380b0903f05f409f481d889a0b5240dc81505a920663fb842e902f056416a813d102b113420ac4610829204e01f800500712046123880a900f201c11c480f85aa095c2278239101b1104219480b900e08da404c00d0005201e1ed842e900b083c401c7f9085920060c080b08fff001400147fd85aa083c3fdc4490ff311e421143db87b6112e22582d48fef11bc22547f588f2101a3f9c257041d) (ReplayFast.packedGroup 6 0xd242014a498692292250dc1c1143522a600488a895cb07645724a7785ca29da55ac2dd1569280e1728a0294ab012c52a499986aa2662497c355125d2c2e08080a89537031406380cf019a2a6a00cc019035306a40364b0983b60f22583c24911592c1612e811310a52c0e0d98ad8832f079c0cb4b01852a083257fc11310520c2c19b8afd91be10221d5c1d107560f1a17ec2fd068103be08080ee95f7111c57cc3e306b92bde17182d895eb0b341d949f9862227e21bec3cf06f92bce126824295e30e4c1804aef88ba0cca576c2a510152af61868abc93fb0a3c4fe4aeb868a0eda548c24b152223ca230c19d032d0ea618981af0556236c1e783a88413095c10182050446091c230820895d3048c0874ae78236030a572c02301112b8e0d3836507392b86124824287cb096c08983e495bf074c0b64add811a01824fac22713e92b6e0e080f295b3047408b81fa95af0da40d3836e95ab011c0a8819d02a508fe125823e94cb077c0548a65014d200e12b87f31006236a569c2c712ed2b461858446959f2a444894acd868a2b2e1e08994880706140b0814c83bb237c413408f83ba06c4201808e95930b741128304958f247c1004ac58622026a561c167014d277618589dc87bf0eec1ef4ac1852205ec4714abf87260daa55ec3bb063d2aee1a981b50761068e0d1819d01892ae608680a894e7037c0fd80fd14e603ca55bc08900f52ad611480090439275618989d49567067c09280b501cd2ac61aa804b05960b141404aaf855209ba556c24b040105160a280a88217042c08481fa917b075c45e4aab84c20902554c2e310ed2a9e148826c954b03140f3819d137d282e50584629543001c55081a5014d2a8e07f80f29543010400b4a9f87920dba54bc0f9152d29e60758a78953b03cc07a80fd01f22a6e08c81fa9533034c0d380a6952f03f416f80d301d603040ef80a7033a07ea54ac0ff1529267616e80e3014a04044ce4a9581e203cc51d8a8283cb07ac0f280f490f3079c43c4a9384822a461608242951f091415f8220863b0cec18e4a8381fe228453d8a8301512a361dd835c92e30a944b84a8b822203c2544c0f301e22a1605280a91502072c5424a8383962a0a543c1c701012a160f08a83824a07ea540c0a90346029253fc0df014911ae235894294fb037c0534a7b81fe22840d180a894a3003c528496981a229ea210c42105aa25a253dc0a503a6029a53cc0d3014929de007822094eb03f40794a73839602a20eac0fd10b6075405440d7800e035c05f49df85ca277a535c2a514d529c6147892494df03d40e680f094db096c11c4a6b847221ac1384a69837203ca533c2e5001e03d406180f103be29960cf8a5e94c703d452f80f094c3096c1f2c23907ca00ca52fc12b039a07ea52ec879017d296e005811b0069296621f826c94af0a444244a5586aa09f2529c32703ae0f1a528c2e50439293e1a08326949b019410783f50855292e1a981509493059c0a64a47807e24740138a4583b2021a521c12701e104b607a80f1039a04b40874a4183b60c8c1e44a3f856a090a51ec24f040128ee07881e101e505ce0158027025a010a0b8c17303ea05c2094c341067a04a451cc0fb01e128de07880c3018e03ec51ac19f03f528ce2288419126128c608983d8945f092c121446b906e11aa41dc25304150bce179883b063928b61258894945703240534a29850a20d2513c857083e25a2512c03f0031288e0e380f294430a4c4a0485f90be0e9a11ac2570469287e0bd813a92db06b44b6445f88be209a1edc3bb07b60e9a50ec34905b1286e023808294330a9c13749e9801e03121bbc9e906ed285e0798243142b06b415083a69427022c088803a942320c44144a0f85261132506c03307d2026a505c3e90065282615b82429033091c1878818940f096411a4a05851e2502501c00f043d11e60bf84789403001c068801c92f700144414377879e0dda18fc97b063d27fe1f1844693fb05f442948a38012228a4fdc1c7120d26d606489b493f3117c465493b9276083a4fbc08d006527d6004821e93e7041c07849f1801a220a4f7c9e906f927b6152844c93d70de44f4c4711039206e40d813a93cf071c07a47fb838203d217ac857083e0bd2207c25706261fea11ac40f0469278606889e093cb0e8440349e3849a09024f0c0070185277e00780c693bb0cec4bd831c93b70d4415c804904fd2766111830493af00ec01b812700890dee1c7837a93ab095c11a49d3851e083a4e8c091023e00ea4e7c32f06f92736149826c933b038c4ce89b70149272e0be80b093930814141835c938f0ae40248976907703dc41d49c58146270e0fb81f902dd27060bf813e937f074c09181fa937b0344052498f931e0ec24ddc39105e926e60be813a86b30e441ac49b7825e0cfa4dac155014d26ce40e841510ae1fd44d8c17d12e702c40648972935f112c04d842f0852213a4d6c0e3014d24b6147892c92e725cc05349a985be26a24afc29312bd26ae147820c9353034c06149a78346039a4d2c44b013610bc41b823504da094c145821a9347059c0a749a181c2267e0b480a6933b038c114830493370e3c1b449998096054a4cbc25711f126561da82c30761264e1db83af03a20f2a4c8c0db0039263e0eb83ca925f012c0a8484f84b2213a0ccc2790516)) (q (ReplayFast.packedGroup 6 0x27825f9c17b17e30404410c0a91042029249bc90315ce22d45b381df126d2e4e0bd8bc2875f0f041d74b6785c6002c08d8b6717252f962e3830b0b892cc654a86ec81b70b7c06d8b3097272b9c08d8bf314c52afe0068b92866b0d0c55f40af866a02ba5ecc3c1065523865ec8672904f209c470820a967f04041e0832694570c4c5f249d984a624ea4d8c427085610541f089b082730a3c09c40af8ff21fd410589d9015d25a6147864982fa19245b2431992d203444de80f917e10bbe19d831905dd1f0638d89a90f8104e659f826d086e10fc3fa8419027226e24b9c17b12e504e60aa813914552cfe1478b3f103d2fce0c7811f018d2fc652e81fa97df088c5a94307860e04cc19f4bed851e09b25e7c28f02fa2f3a325c64b062619125f5c30b0bfd2e261548b8893530b7c4d44bb385060d0c1d3c41508fa04f45d983a697d30d0c57b47dd8fba2c343904be7869e22c252cc29314b1212614882a504ae21225f2c28f04ae24925f1c2570fed2f8638383110e192f7e149833897bb1cac18887248db31b6418a86e290570a4c4154a21862628823dbc313062a1eda082c105036e03ca0c5c18b149120ae0c0882a908b21141364bdb81ee2e6e5cd80f293b303244ec424d820e241c579824d075a0caa410c15501922082587cb0f103d237618888dc979b05fc149889686730c445e6433586720cd24cdc3c106dd25be0be882890570a941be847304e11f8e0d78aaf1056207a03bc08d00ed1f7e3ef831506261fc23efc7e306221f7a41cc2a712de2c9236cc31306221b6234ec2a70efd1a4e0ac88388d1f1a4c18a83110d1d1a4e34983130d390c664cd831897b3011c3284bd786161f9a5dac17f17692f560bd817f0f0d2f4e35d80470ead005e000801697a30b943bc4b1592aa0a4c58a42f386160bca5e7c26d106e2dda3afc75f008e1afa494c38f12512f3640e8bcb88e20df25e4c293167e2702179c33b05e52f1e1a1839306d92f1607f80a89787114440a8bc187c22c3a1c1c39307052c261c980a906d72c241b54aa5861a051a4f0c96913c203444de80c5014e048c0f381a303f526a64d480d3014e2a940524bbf82b22a32515ca2b01612ef60d189be906305ec51941479062051a1eec2ab035e02341ee4bbb81fa05ac054499b8772266a5dcc11b13bd051e0bd881b136a02c20a2c001028e051407e8a9a976f06bc4124bb58cb205ec35f4bb387722eca1bdc37b06d92ece0aa836e976306bc23d4baf8e6601243584bad85c221da208c41107c6250a5d5c64f008e197a5d4c11300652e9e0e5816e83bb2e44089830b03ba1022469c9f311a6241a5d2c08d04b611925d1c30b104d2df61878b7c87ff0a6c132822080370ffc09f40198032006a5d0c313173f096c4034b9d8626026a589c2bb0485282e16682bb16251196089846492930ee44a444658616282c41343eb87d611925cdc0f111a706b44694467852605fc23388ee88e720dc2394b9987220a4c23c4b9781ee27725cac83117212e4e1308a8e972305ec414423b848a090411d82bf14ed2e3e0bf837c971b2b9403f4b8b8cca012c32f4b89852211325c3c06f00992e1612c890508392e0e33280490c9d2e0635480490e592dfe148844083ff088c0ff4b7d86161de25bdc42916a519261f084190c910196046806496f30c2c2f5484796a6211c55341d983b203ca1edc30d07b50b4e1858ad1106a205c1f182d296ef103420b86489047208c09d43ff80ee0ffc20b4b75852a05fc5264a1f82b2287a032c29500c92dce08888630e692dc615d824485a706b415082d306b92dbe186809a96db04444f34b1b84a62c6a5b5c111079a0cda5b4c17b16d100be5ab8065005e02ca5b4c06507e221fc21384371631005e01f801696cf061c0634b65885610fc58c4b638186031c0cf80e896c32d8418583110e892d863a0830d0e951086210820a913f05fc44f41a9807e00040d44b5f838603ca512c291054e21220d4ca250352006a5aec06d002d00de01f82c5006d2d6e0c6890296b304444094b578522083a58dc29116352136148884d154d100e53481c310c6100c56c4b55850a25025a9c29104192d460438024969f088c1458a02969b0afc1224b4b808600921cec1a70739255e18989569693072c4cc4b4788a60d7257dc3bb061a2bea060c18d01810f7e15283de968b074c0e580f2968705c40ba81c3033a26625a0c04b02e12cfe415826c967b079c4df489d913a23ba59dc1df03f5264600389909673073c0434b37875a07441e34b3582fe206a599c2c704892cc600380c4965f001c44141a1834201b2596c25707512cae185809a9643012c5904b2981ee06b40794b278446280a592c2a7046d2c8e4228062964306340a74b1f8096053a58ec1c3120d2c6e15088489633083c472c25311ca091258bc1c3125d2a2e07b8a8a95a70ad45698244962b101c1364229801208a410f4469838211a2589c1c7076d1926587813e8c83192418a830d0c811926322830f0c912c46152831510692c3e05981ad12312b3e1d1835c94d3040c5344839835e0aa441c42098626082222fc30b08bd0dde1888376832f067c0cb43e586260f92513c30b144d2a860688aa0950707845414a6784922b3a52ec11914b9277e53389de95e30b6c5784ae780162b9a45dc35511752c360808a888807) (ReplayFast.packedGroup 6 0x52a1c1c343070522ae02388aa875b08bc61e41d183a20eb21ffc2e107fd2956000832585ba0c9251dc2db15e20e4c18349d78002275a093c127147604823c3c1590e8d1a562ba817b0b751a0634086950ede0a443c3469585260a543b246858d2a05f434241eb8ca205f432c41df855e25da0c8c1eb03c20ec20a0c141132a077c0c8499b83c226fa17ec2b1048905b602687fe81f70d141e0899b06d2069c0b681d301f607ec0df83b101ea07ac4df413382660c9a0b6c3c1068a26540e1899b068a0f041b481cb034e05b41a283c106d20c9c17e80a4863b0c2c18e438d85860e32482c257120a1fca1c6cb1f06aa22ec52a8c91071a0b6c571418f987e308458b418783821fec63b80f282cb063c0c381fa82c305840b281fa93b70ae44ed846f038a0d9c61583b298b7044c62d4ca580020b1c10f4ca385c224321ebc30b15a20cec1eb4281869a0a02650c01f034a01b2541c907150627ca64fc047069e07040a1414b8382052a64ec005007e00e264dc00f05ca030a182c0e304560c125ecc29503022c12553c0f312460eca192c225154d04be1e08bd9025e0c9264cc1c70596020a64bc66d02b2197a09ac135068104ce0998340875b0eb41e44c95826a0cfa649c2b104a13026604814e958f095c214880d13ab27541238ac693370d144cd4c9185860e1a647c11308bd0ebe1a283ae981330b44cc4389850e30221c2c38905920e12616cc2d018e068c6364c8d852e0a0203ac9ff1285015e0d782ab047210c41fe841500ea015c09e4a45804e2914014436d85ae0db2468cb2b04ba2342645c181119d2a9e10f821d858e08724a5cb530446252c5534c53862a314a422c293108a257a644c31504b2314a643c2d7190b031405380c301760292641c17f180d07560ea8b509347012c4d14c8198da02a263fc25b08bd31a60af89be919309644648204967b10a4406884e94db0c4c5364a618626298259dc35311fd2bce0e58b3a956b03e40f281fa938304940fc81f314c508a611482c7156918ee115801c87070b6c1c1441182b210444dc40db8456036a0d0c06d034218ea47fc1c3028705440a1815284f723e447f89c080fb0adc125807d059e23b203ec08300fa073c0444217856e30040018af303fa085c13d4af3852e097c10c49e395e60b044f142f587220bd20a1c19d01ea2cf407941418282050c4ca4a5180da007205dc0bb017a31a24f4c2e513d1280e52882c71405285e07b8a1698fb03cc07881bd036e31f2543c2bb150d31f608a81fa86b727fc1ad4c7b966622ea63cc8f9052a109c2388b8e98ef011c0a88ad5137d31d61a98889184211a2639c12700850bf609982fc98e307240f080f0981b07440fd49a3981a268a0e6c1cd18df06fc0fd4c6d839607840fd4c6b801e0b9406189e9014e0294634c1e717792bd65b882bb038e2bd2633cc0f03f606f454e4c65951203f460786b9169207ea109c2130459318e0c0829500c5302e1438c0a98c307dc0f7812101d9227e44f89c08d0319d4340828f0ced317e0ac86ae98bb05643934c5b92aa219e046886683b306dc0ec4aef8622284202ac413086e015249cc33b15de215a20bc28f0826105c3fc88371271276641e88f30506276262cc4f302b2140262bc2c1050131561a3828717f9314e152880698a309645354a13801a2d3410d412f825e0d024c8c261122525ae4af8a1312a9036e06d81a113210c864b583b6860b0294053820104060c84182830905b60d940d383988213042409980a4948701044618a42989f0b8c21e485d85ba2172626c35104f1312e12b88da989309d410248478506211a535c31514d5311e1238978927324e44d54c4586960e22413c30b104d310e08080a498830d4c0e18152987f070c4cc4c3d861e1f7a61dc25b18730c4c4904c378492080211ac31304690bbe18582ee986b08941014c3385c210f2618c34f029d039e09580e693470d244d14c2f879e0cc25a4c0cf02be029a52fc0a714be02a2590c18d16922c82060c2e3018130b60628125018d30ae16182c9117518ee0d28b1e8c6f18e431d82570c6d30a6050836e9497079c0f081f103de05d40b6834902a506d60da8a4a984f0a9c15286d6984b03fc0764c2381f203740524c0d8692059c6064b3b833a2cea610c19d16be2cf44314693850a1a4a60fc2dd05b121f643d86b30d4e0a94352487b90fa0aac154871e8d831d2c35682ab0e491aee49382910e351ae60dd887a8d3b1a743c486bb05561dca34ec69d05520a9435c469d8d3a1b0260ec355009609fa60dc321136d30661a7818d05c60e32230c99908c224ba0ecc1d900f5305e35883cf0d59305607e81630151303e0668c0e807300d41678038963f0d5458f4c13801602fa04cc047013130460fb8086981f03e40524c0d94ca0542605c34700022ff65fe827c98130d1c13f4c078276104c3fc8b00980b076c1e34c03868e0a1c13e4c0185ae2ccc1404b25859a0912435c44110d62c925ffc2bf16652ff615f827e97f3048c5fc4973881a105c4b94a0b94162dc25fdc2e1114d2be61dd8af894e7037453949e5862a279218cc0070631051616b8144832f02f40cb46d9845e1b624f0c00713c12a860fc8aa096b70b8c5ad43ff801a0ffa590c34d164108a616e822897f3020c0f4812097ef0a840414a2584b228925fac00f05ca))) (q (q (ReplayFast.packedGroup 6 0x302260ec00f1351301e58f8a65125d210642083130d59210640e843b10820a4432748ef851e21ca1bdc30f103908364b182990d520a2c3588203057e088c60e820d0d42109c0be837b08e20d1c47786ae86f705f4134828b17fa080c15f8b830446066444e8c07084e1abc0aa847106f508d614389790406091c111823493270d441288287164a264a4a1c5a10b3a250c2d44b3396660a02107c29300021fe443f87f5041e094c4b5445993ba11645134c4d820203ca4acc95112b20a2c1298a6a980b07dc090427f869a0ab413f4a9f85420e9a416c1af02790ca64168c05065108fe15688bb058e08fa157c2ad0485086614b8c57043108f612f823c84eb09d410141f5855e31320ebc2d703ae0e6c0fa81a7153d075e16b836d03ae0da2631c00d0435050e1aa804b0285317e004821a987f229416289d7101124c652089310791075e0eb83c898570a1c1a38278974f02a45408ba694c7298c0788a6f03e6043a11ec2ad0479054e024815286030b741128300980308944c34b4195d203d256ec2dd10e924c60eb80a8913b227449849438b06250c1878b0d0b45250e2c189430b3e2b742cc85a71732158a56ec5831286167c2d38b410b560c5456e4b418b06250c2cf85a70b4a2d0463a857a96830a9c1898a2888d711ac4e64add854a28a24a1c5a71682166411789430b560c5456e80c905ea088c101828302b201d256ec0a7014a300408085a29287169c5a08599045e250c053815901922b7403a894d05e92d06025835517fa0a0c5a08075062a063c2d54add845e0c5418785ab0b46250c5858582809f02340278adc96870a1c07d4b4182aa2c7c4978a650b0505060b88351168630fc0fa81d70281250e2d3859d1682168c600894296832c344a1c3510b4e05545a08c2b088e0f8c4a1828317f930ae18985a4980305542ce830f0896111c22782d507c6250c1418203040a088c12382f30b49054e15b8c00829f054c0e5814e969f033406781fa83370bd45a7887280d3066c0344ab38512080a539c19f156604940f38a7301c9303612883c905620eda5ebc1bb03f5252e212843912952ebe0be8b76971f0a3c20e4b8186160c3c2ea47df875a1f7c1868bd6937f045c08e89bf18da03ca587c115036607ea230c3cf10cd05460a8815308c206740f78174947306cc51c81fa96030c442f9496d8222109c4b680f493d7023452643b385920eca0dac04b0796075c0da47f784b21fda039c11300e5273e615814e939707846064103820631824b3c02111850c8e0ed832315d120ee0d682a100ed16361c889ea8307060c0fd449b85a20b0c04140559522163402a822b0955015602a8c91040630dc141849b1076161c4b3858d05b616524b3c28f127609742c84845811a211241dc6250c5618b416d862f107618ca24dc2030506126a41dc30b1409126e24d80551922163416d85870b2a00041478b6512760fd41f0825312d6158202acc9100aa2e2c41d804b0e061bf416d82df0e0e1c2c3748bd90c4618ec2c2483b80aa2e2c64887110e5a0b6c16f87310e661bbc5ec86290b1618ee13188f280ab015431d872d05be1bba31dc59300aa126e2c682df0b05015664880550e22104e2c9858680ab18ec0be805516ee10a42c58aad11e6088c41d4055882618ec4e580c90936015416b8c9112ce2ffc156827892cf02ac0be806f05ae0a1c13a8a67048a090c1668993049607f41738137173630f44db89668c77126c39985930b29126e2098c9105b61ce4333817b172202cc31581110b1a2ab464e822c8827102c20a841309360b6c396858d0b2720f412582750485126e399866f02f61654498883d050e1d32209c0550816105440f81af02fa102c20a840d085224c420982230416094c122824111e6244c649859688272ab4101858b050e164a02acc9100aa2e0c5c0849b05b60b7c02580490d5a2ebc34f86a10d460604209840d081610a420a8b010276088c4c38c5e8827060414a864912aa104c3fc846d139e23e202acc910002015435186a905b60b7c358869f051e2d9420b83f507c219245d58c631002019c064863b09c119260be8b0e80ab324402a87130cce0a444ec858c80ab011c648800105b60b7c02a871b0df219bc385829102f62d941fa83e100c602c403386490a05015616f80471922000449380550dfa197c374818116ca0fd41f08c630162019c2798649819218ea02acc91124e0b7c32487170dd619840be82d714162ddc38e83f3171e018c23680548c93324449382df0c9227642c146499922249c324449b85ae32445c18b810e221a9c45882df008e0a743988baf0dde1c040ca82950302282c39a8c79079e094c24d82c304890c1e18388b504a606b413d4c9980aa018a648ca551522163263bc17b02fe1be261dc131007124e616582cf0441219e185893880e7219c5c8404f809e01ca411c159172205ec4114bc184b630ec45fc8bf174525961538ba0905f25944174a9b82fa20945e084509073091c41c416582ca2a6a506c08d14190c1e12282c5121d0c061838300987b07e40fa810f185b31c40794c2b985a054a5dac15114ca30c24fac00f05ca08764fa8227043907ae5da81ea98430ae464c49058626241255ac0fd15692bc6142841095db0c545764a1384c2284a4b8c31512e1085e024821680fb012403e414b808e) (ReplayFast.packedGroup 6 0x1a9a0b0c2d7017a04640b0814c825f1ac4171869e813f11dc36a82e50d7d0056356809f0afa0c4c06580150d4e1a7c17282e30d4624b435840d984ae275204fc0cb013e15f435386a901b21a8c12b827d025e1aac22f840f0222088c078820104ab03dc12389dc825f04bc127857881b3032c35380d90d4215f4189801505ae0b8435884e112b6089c1418825106a25040d682a105160edc1668c5e81b315f435680d90d46032c18986a71952193a06cc0d9002a0b9434f415d849e04ba06cc0d90afa032c0ae825483db06044aa81ed0815095609b86a70d462eac148893a841b0c4c65441ed85ae10ec4a9415d802a0b8409b857d0d621ab418980d91756218c088888681b3036400a40cb802a032c171869f02ba15f400a80cb05c21a8c35686c30d410576065804b0d8a15f400a86d905c21a8c04d8b3d1959056e0d688b481971b1400a857d0d661ac406586a10c3e1a8c3568257029f31e432740cb8d8a1acc358857d062a1b1c00a82d700961b3435180cb0d3e1ab460b825719261abc2c689f902ee13840888b1f029e035c0ba40cb8d9a1a8c02586c50d661ac42be831509461284363801505ae324c3578391088e0f8c270820d050601d41ab815502b605741de8b1f02ee1634467887307a22794065828d04aa07b2366c57d0d8a1acc18a86b10d8e0054172869f182e324c357858d0302193a363c09f0d511b162be801504d2063c350861f0d461b1434f82e30d621ab41898257173a10a459e88f90c2e2e0c44846c5831e1a8430f86a30d5a1b0e1898269173a103c59e82230c2e1384002898700061abc4188b828c3f0b8417286b10d3e1ab40be831309c2067c46a447785c60b8435b419f850e256a04fc01505b6067c2be82d705be0b7404f40d985ae23fa04fc69f0d621a9c35186ad01b20a3c3f98427082a10ec238809f0d4205f423b881e813f04dc0e188ff1756060404f461d8226232a30cca411859108e4cd8a39125d067e0cf801505ba0b6c2be86b30d621a8c3568ac50852265c327419f802a067c2be43899806326c1c441b384ae0c4c211419f85b60b7435186ad06261ac404d8257062609a4214880d132e1fcc5c1828b122a25da06ac18d1862329c571809d845a080a00ac09d002a238c0cf857c813b238c00a88a7013a03540d9857c802b243400a419f8d661a9c51386a2802b229c471809d002a15f40cf81b390fa185c5d086ac833f035406cc7f70d61005604e8015026e238c453857d0366064c35986b10d46185c327831502fe0a5406c8c471009064e5738903033e21e40c941b3813a0054471857d18da1acc35886a90d5e0c54327817f182e163204ecc53114d005647188a70afa027456480150d9a1b2c36186c5062a215c22587f908ba10bc30c831513021b243638257185d0056564809d11c6229c2be81b3002a187436a86e70cb21b6c51b861e8c3b1b6442b844b0ff210bc30e884f0caa2f2c367401580162b9c4c0811b187600e45b18015007e094410047f78d661a8c61386a68367229c4718ac90afa1b64025809d192613840038c0902ee036635886a30c9e1aa4357829510e503560078ae70236087461d8b62813b229c58780db013a1394471857d12021acc35886a30c2e1fdc353409d914e238c587857d15ce240c08d80d901aa1acc35886a10d5a1a8c0c48be303f61a9c0d9892f013a03b230ec61d125a186a471c8a715521ac465988750d5e10cc353864f02fe0a4c4714cb3907e1a8248ec24f123932c614889ec99370a2c150890492771ab412b893b05060822629c0db09c118664278618984f2f8c3564bcb984e283a4bac97501352c8614a8338961f003c1924a3785223142513cc9b0d592606005811b120629bc43c8a3688d70a3c4ab439782aa11aa060c18d1642266465381bb072e07ec58780d501810a06403828b05420a02449c893132d2046408883485df0b5422b828304060814111824705dd23161528b1110230a0c4088204914f15f465988a7196209a435786b310fa2602275ca2709d5229e4538bca83ff09a42be86a30d6621f43568b11118a07fc207484184ae314a363c6c706761b2213ec6a310821aba106c20d04f932ce5e5890d0d4d32c643b8bca995f00fc00280188843095c2104cad8c2e1ffc2704cab801a0c92654c2571211253e111894e994f0d3c1c24c9b9092193a4b0c43b12c20e9a057c85708ba02ba5e5c69f17961ac2576caed128a2c425e5cc9b0afa1acc653831515922f2c3514ac9843a13824c0c315145120ce56489811065329e64d86b30afa0c5435389010d4205f446a89170d4d0876004821c993b0a3c5814c9b8d62326c21986a70d5221d4357883f15e21a82636c29718d9326e35884330d4e20fc350817d19361a8c147883f0d4221d447186ae993708a42704bcb851e27b246aca330d5d1a9646a84088afb1a9454a857c96f70a0c07d4b03849e24fa4f4cbcb084d27265bd8b2a93630d3c0c689ce85d7032464d89e9022205dc17549ab957a0eec12389c8843f0b841138009043d0a6e1708001043f0a6c10f4139936204e44a6c94d135528e64df80f493372c0c0dd8a38871b0e3445d40bf81a2001c4de899b017d2c5e1a688b08283050458b4c939816215244ec17f11393246172890098db302c61582c104411046141841098af099410d4c0986aa)) (q (ReplayFast.packedGroup 6 0xa1c6368c0103ad243607f88208c7f08bc18a864117e618fa480c28718da23fe101821503e9039e05380e7015104ce0808133188518160be860491c721a4414489784b62ea2426c355030d192e117864a90670c4c18a874a8c970c54325469b861e0c5434d4801946618c2323c1c1182a2ada063c00f05ca031c06181770192066a1bbc30f0626191a175c44b11be0e441e7837705d60a2c59389ba8757303c172810105b20d0419383ab14ea0f1a3cac22301920bd2237c3431611058608a816081830b7c060432984920ca2231c1251875116e1a78bb480af0c5402b421994aa086222ac2dd106502d605a8a72853f0b8c4d84069853e01a210bc2171411103e16e883306020cfc0fc8398880f0c54189879482eb05d40e98c60830f22ac0c381e70ff5100e4068ac487e705dc45543b58556201a136c29712a10996172875c80c7005c031815d91ea13e2031c711002e018c3808731062613e43ff8629167a1ffc314840d17221992031cb3b002f0ba40b6801700c61c3c392826504da1ca40be84f70b1222b40ae8b9b048e2e5c391426d82da005c0318bad0e1d09960b6871f0dfe198c023801509ee16244ad821f044e0a0c39481a9108a189a0aec15d049e023e144820480c7005c0b6871f0cc616240b6872505220ba446a816d02ba28f43938223050a24f2028cb6d1629005e00b805100c60ba4047817d15e2055c33584d10ac219b4132815d0c1219a4135c25b191d055e1498208811f005c0288bad0e9219bc2ca8503062605ec11381a9142218ca031c01700a213e42c5821f115a1ccc123824f02fa1cc43978bdb13b901460288661036619aa030c1ad076901460318017026e0134037817b073e082414885870e2e0c4c4fd87151656205440d83f302ae01440308a11011d082622a889704da014459140638cca1c4400b813702f601343988ac708dd005e00b806317562e2c40084d080c7005c031816d04120054023870709e616144ad821f044e0a0c38581a9162a044c3114209854e08241898a290646082418982a705d212ac280815d09fa2e9450784c507fe140a104c59109fe256c10f822705061d240d488450c5d018e00b816d0e02011c00a873109f2162c1138a3d03521cbc5d28628802f238c00b806317560a9c268866b06261b6412b8ac7145210b4425845b08c61fe4337820b0696088c10082470412161451e870517462a2c18e42098386218c2b0866d03522b2c0888609178219a2031c8e3002e0a44031826b04ae0824141884c84d705b400a80470e0d018e148806f054e013448284ff052224142c88063061e2c743a04063881e18bc14881a904462d4c2128427085e10ec11b894504d5005e174816d0cc21bf42c3804709ea005415380170e361c5c1898a290e32057438a8ba50806189200bc2a7124e06042038271019210dc43f895f00c6023403380170c49238e38087110b161cc412b8ac708c6218c58e811117461cba46ac72306162222132c00102da087c45682270cde2bc40d4866d04ca086c12882bf03890fc621387f907e23262400c66b06260c8a220cac708b60c721e1c0490785101e1498801080e1102408c2a71021229e083891c91130a444a789c88d9f00fc5ae436d85261104492843704a621fc3fa896a85f31b3c5e7815505060db417c8202910f0c4c187854890e7095c4fe47c386260c3c3e145378a720c2c29b42b592c60ad444a4839835a26523fbc11304ba02ba237c40d16da02ca045c08b17ed0f0e61089c68767071c4f38bf914450ebe1e08345038e26520e2c2c9075d06d64e382b913b611bc44481c5076606740ba83c303691b9e59e840c8db70a9c47446d984ae30e2367c41713711b3612d891a84330b741a88225043119261f084190c911b1e12d80728d87096c62d4579861e2042009c107049e28f40098028894702345ba440f84b2295a191c8ad12b60ad6141883882db05b415a8a2f02da09e61a882b5147e091420782c704f105b6548816d0b15008e5898a870046288a0b6ca9102d90bc61e682f1071e0e1a017c17b16ca2ddc1fa83e1085200ba0b6c19102da15e20c8cb1313ce288c1918af482db128c31d8269094601bc0c8813702da12aa251ca910aaa1b1c361819114ce128c1a588b10b2219a425086668d8f1b0c0c889690b291b0e54883bd0b0d076e00486608323064431d8585032218ec0ed43d181360ac641b8429051e2c620edc2b10d860d4c10380ab05b2076c17342b183220f4415886fc87a3064431d80ab0b0e0f4455f46c585ba2afa361c2e906a60bf459d419195220642232c25d08c91afe129890885fb015416c4191815606442c2412784c60bf2010c021024d010e0b98c110085076e43b8a6703b51abe5bc85e88c3f2b8448982a104a6212a270cbaf085220dc23b44a3852202345b444a184ba323a23bc94d17d9103e12482b513250e060c08064824f049c07842b1856222920c8c3530321076e16b81c316be2d045a281db15760e040a6419183862d7c4318123024207bc0f8887903222d040a683c102e907b614981ec87a30b5c0e18b5f10c60d5c0918aab024222dc0f78879168205345668174877b097c17e435783862d7c431832313290a3615a825f048909f65ff8c2a83ff0a34103827d002a07fa146c27d0afa005435986a309c22574588427d8196) (q (ReplayFast.packedGroup 6 0x1ebc18881470efa0b944f0853a82830b846518135002a0e64238814103020cb43d887ab0f5a0ddc3d3432d865a051a0a0cca308e20e6400a813508161d543d687a718d6280c0a087948817328c238817f081511c609a8b0d05d5102e1cc801507561dfc3bc877b06ee1dd21d5c399026a00540078141102a08640d788830af90e666518135161a2452170c015026a0d442198a9510de0b841cc877d0f5e05ec1c843998b3a06042d7839197e2051c5c085d286f3176c18685d2865b2fc43ef421994661fa20a0c3ab0fbd04d609a814104be13120a0c0150c4e04d609a8141047a328c1da816d049609245b082190cde1d245ca870a843305b4196865f0ce20864335432d82da2d840c08a110b21050600a8399002a050411484f6828304d400a81410e561c94041866282830cb400a8373026a02ac23d8140865b005409a86ff02fa0cb43958aef0e490cb609a80150e42198c23d872707221bfc0be80ab0e4a01b420587f508e2215c1e1837901960cb462d447b833e13da12fc297044e097c62f4409852e300a09ac015026a0ed464886ec876b0a5c15688ba826b04d41da829719460c8437c43b5802a0e666518728826b04d414b823d04960c842c14135802a1bb40078135064a1c841728c6d0e4e1cac37f866302fe1c941bbc3cf062216320ebcc6d050e075a190c25f14ed0ae60a182b918f50bd615b8c7a857306b4150847a846f06b4190421982fa2bba0fcc3111725066e1cc830281070604577407782f62bba036c6ff0dda2e443924015802a324c036804b06aa08bc03b8c0702c623d425284a70106328c60f84bf02e6250c0c084bb04b620a4089840911be232c260417385ca003c4e78c6b03122d3a03bc06d008212aa036c015109a01dc00a8c0702c601b404380ff1142216c0988b4a80ef0054426806d045e0054262819b1926020c65180cb052e22ec1508151035a2ce40b98247049e1f7c11b843107fa01dc463867082a3012c1aa81508337324400a40dd811a0aac1f24083831e0052036c0150012215200ac083002a0b84219401580da005402084ae802b01b404180150cbe066c26a401581060d4410c806d002a21bc27983771506147c28e8507099214845d284e4802b020c036822f001227d40cd8883002a1ba4311870b0d861c1a036c06d01ba010425340dd952a01b4268808300da086411389f5033628f4304866b0cce19a4135865c80db020c1a8821901ba010443784a512020ae4117894309521b1c25d40418012089c00c804103f204c403688a881bb2a5406e419b86a200240cf8227115a28f400c829712ce086c0548ba7059a263a06ec08303360374262822f05ea0dde1a882b980920ae464642f5802a13fc36384f081bb020c0cd8195045e0d44004819f044e220c0b88a3d01ba005463b82f506ee200217ac08d090a09b4363878684db056437b419b810604d61a8886e81bb0b44162886d076d020e6518082818f233c4da881a8107020c06e860d0c2a184c18a80c7026a2fd4305817d033e184209ac0830986037604180dd0012089c45682470c960a5c499821a81bb031c04180dd099218fc0a340dd818e020c11780dd150619041758915026a003c6358a0311060324111829714ee094c27484c9076a066c32641358106131a06ec0c70106131c2668a03044631ac06482e5183a31b4275831504d9031e041822f018e00240cf88830196192c311863511fa18c2063c4c50107031c04180dd152a159206ec0c7152a031c09a800901b904d604180c7026a0bd426e817d12190bd609a8083018e2a0c175891509ba2a0c34d84d318d6280c064822309b20bd426d4135894e020e0638a950106002406380dd833e089c45680190082259c06e89c48107020c2938083018e04d428a8525062a060446780c91141145604184ae826b0c5404180c70a0e30746358a030192088c28e852505ca31b417a85228107031c0418135001205ec11388ad0032259c41041358106031c09a84c102f6243209ac083026a031a1eec97d1836115209ac315028d020e063822f010600244ce819f044e2fd44568019026a259c0548ba714fe05bc529810304a1020e063808309d62a0c175851905ca31ac63680c907ba15440cdc5470336153a275c51905ca30746358a0318da032411183dd04da15421eec30f06260eac3f84083818e0c540418a8305d614540078c6b1406220c0648223052e29dc12983dd09d313a427584e68a2b145c18a817f1236138c4418c0b14661452175c3251816103a041c31501060b9460e8c6b140631b40648223097e09b625b82f50979020e28b817f1236138c0248003181608bc4a18c0b00020a5c22a897d10ba306c16082cf174e020a063c0c70cbe08bc13686710cde0c54268800911062edc065426d8cba19c433782e5001e0c54192866718da19b440e844708e20b54175866a818f031c13687070e1a1c2c12d81130d4a2552136c83304da2e543a5426d82f608bc48d81ff11060024281817b095613fc469825b079e2bfc27e40c7924a1edc37487070e1a1c2c172826d04b631b438189f90e12044406349259066249437d875105ca05fc636874f94661d3a492c22f124a1d2437c800f11062e8415580ca924b08bc0bf891b0196220c48ec00f1305246e04681af0556006a0cdc17f033518465198610922b) (ReplayFast.packedGroup 6 0xa6c14187290c922962082c093052d0396072896e81270bac04940e590d21b32049c09302e60cb40048313043a20cc00a823310c1024e113822902e602ac0df81ff115a005410f821700c6086407287ff0352094400a822900c6086440a81ad044e1ffc0d488ad048e202c150809300fe041404440e5802a087c10b8229043a22b440a81ad01ea03cc09188b712ce0394451417385c20ce41138201048e080c1418a03001226945868172865b089c004820104060a0c196433985c227d42c1822704060a0c1008009147a05cc196c24713490b8600a89f50593167c54a86ee846f05f40ab4233802e000a0e2cad901e906fe0df81c50dfe2a542d741bf8452089c0e28233002a08dc0df82eb0ffe080c10f82830e521c843f180170e5506fe10f81be843721f422641bf838a06fc10d87e50e520c2c58687e0843707141198227046e080c45682e10506189c4228662837f071411b82270466080c14182c9038a08cc11b822704060a0c10e82d7001211444a0883508320a2c150821b059a0edc0d681bf104a04f4394815514fa297a164c451106a0f8415486450fd625bc3f3429793ea1bb211bc21f038a27d4376821d152a08a4113820118460d041018015046e0a2459f8250846f01bc00a82e517a21df434e8bb10efd08ce0e280150f4a087c4fa87db0ee605f43ec823306161f5c5f8871e846700544fa8773043e1f6c0be80c70e3d07160e2829706460c4c1108b0d0e0d071614b82a7044e00240e2821f043a080c19188ad05ae0a0c189830f048e09bc21b8439087e11b421784190466094c10d828b057e08dc1648b0d0626097c1db898d0e9108de3ef87ef02fa08dc40f41c593ea0a9c11482270012087c1018323115a0a0c189840702e6091c137878b0f2610e4217823304a6086c15f81c50cfa119c3c84297852e0bae113820105c32c3454a8250852f27d41138015052e080412388c70e690a5e1148015051b1bbc031c0630e59043601f810d157222040124273862622fc490422186260c3c3da4219862a0c4c3f6421797aa1a1433b421584b60ea200dc2a10035075e29c83110a7905ce189830f0f1900566518015001a21540b9419583020ce20b9c1d7002a2ee40068173064a085c0ca84ae83af05cc10b84f282e705cc0eb82150432085c26e419581fe02940ca80a883ab03fc01f81d4843305ec4868217097d08560b982170a05075e0b980151772085c28b4173842a05ca0cfc77706261e320b9c19f043208840eb81731365075e110819f03ae05ce0b9868e844308640be822111a609cc5cd425f90662f72110c219033e088412f81468443067c12f81d7843205f40cf821703ae28cc2804219802a064c0cf821904422c3432e42218cfa1a0c33c867b15a20f8c11081d70cfd08861dd815906b1086610c8b0d044108f60bf881b125211e2110c219002a2ee40bf819f0442075c11e89910ef20c443bf42758b4227742d2419385ca064a10cc17f002a067c110825f03ae27c40b9857d102a06bc10c425f82e61f7a110c17f033e00541108bb9080e075c586823c844308bc0cf80150fbe097c0eb822f1772088212fc19f02fe00545dc81d7047b09b440d419f833e08f4146825f0d1a24042198691082223fa12fc17d04be085c5f884d084bf05f412f830f1535097e34b8313120228cc34c423d82fa2e6c324823d04be234c139c101042e12aa12fc25f11b20a345cd872501fe0e4212fc28d0e4624341c8423d82fa2a6c189823d11a6085c25d423d861e0c4c3a08217121a12ea0cfc01517720a340cf865d1202088654a8942833f00545dc828d033e085c285419f802a2ee40cf82170a25067e0bf819e842f005400682270ffe256c1398c56833f0c4c00a8bb906a22054225881b035a113c0aa80f301ea03dc088819f0a1e085c2888b0b168609b20cfc01501e605545dc8227033e1ffc1368275161629f455a8aa6842f0cec433894906350856655801484230b24166822083af00540cf8c6d0812261c108821512f230ac0eb82c5049e275a0cac463134d05ce00a82ad114904d60bd889a802b04d41da8014826b04d400a823d04be092c2524141879e227a09ac015026a085c14b823d04960924190827902e6050435e86e30d92195c55286de828305cc00a8ca3052e0c8410b8141032a1b2c35a80830ca506560a08173002a328c14b832104be085c0f58aef09c505ce00a825f047a092c25d8015026a097c54480fd01ee328c14b823d049609e412482eb03ae0c841238217028205cc08984af035e0f640be869482e7065425f82e102e6141a170c67f157a19ea0b9c08d079e05cc0bf886d039207942444173835e02340bf83cf090e0b4424c4141802a097c11e824b04f21302099c0f101e607846028c70802b00540998141009623d42654141826600540a08ca30c85050609980150c7a04d41b9860f02fe0b840b986390282051a0b9c17307550b8600a8133026a183c0bf8351152a21bc1c8863882e704cc00a8135183a300431c83dd104105065f88640826704cc09a8015152a15a2099c0150282012c47a8133186614ea099c1350282012c1aa8bfd180e23d40b18173050605546498015065a22f41bb81330fbe0b84228818107c220a429c437786aa307a196c18f02810b863bd80750ee905061708ca3026a00540a087eb0fca))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5a226c4c9089a094c12e89130c422d845c944c997d2130e226808b84a609741208245122618d431882470542022c316448980e2008c264834b16ce22c424486ef00c705b4031871e89130d2c5b387ff0912130c5ab8a5709ee109415082a70626237c0ff81c713ce2dac1db448982da1222264c4c90e6a0c445b38b930ddd13263ff80af09ee131e42485048987095c17a40af815e094c226ca5705422b845b08908815f0a44122891305422d842264071815e01c4304866309330c4c59e8b9c8053093c08389f318e600a2238c2db0fee189a135c4f1098a13dc27e826b09f509ee33888410cc502be01180af02da2aa432e41f78852299c59586f2815f008c23880710ce2182432e831104ba044c53386690942199c16d80ae832307bc0fb812114dd022e1ed8b29157901c63ff84d08047064401180710e661c7c189889280e301c4106872880e301c412b82f508e901c652b8b7504f601c40d6808b03fd11d612b825d0c4d022e52b808b16e911b63a888490e51008e0c8847502da008c23687330dde1a9c183862904ba128a236c02302da0a445b283f508da31dc37c869f00ca1884244c7ff09e111b6478850311e20a445b283f502fe187c158830708da0194262446d804611b223ac191091231dc24c87350e661bbc14a837d0c9211d224ccc7705222d941f08419027e06b407a81110166121437c448989121cd43998c79060e0974314448991221214243c2910ea21ff431944858c3e11fe1588b61013511ee32e88730cc511ae3378a2b0cc506460c886650cde11ac33141918cca19bc53382b1165619a2011c0230321101e23f840688e323c42684407880e189a236cb2b0d55119e0b68aa90ddd1196153890488c7198c596866e82830a540a0444f91721ce221fc2950ff90dde4b78afd06ed10e630486350c4631e4319441180ee1bb2205c29511ad0a7e003829e87d313e41f485048813005c39c440797c618d21fdc20d0cbd0fe61f38851084a10b442742ef8e421ca456882ef14090fa627b8be30a050f7640b866c876b0a145df43ab955a20f41118846875323c42554399925a16521bbc25d0c39035617180d4849b09744e94123849a1bfc1bb8122872332742c443778e4a097c1858723163a1622126c24d02450d660bb814a849b0d6437a831106161bec379824d0b050d660b68a6716c10bae1568c7a8437299c10cc743051e276430f858e836b01f450441238432050c091870f0dfe1c94175872104d213dc0da86270ffe198c00b829104350bae02384f70ffe189c0dac66304ba2422091c1430432048c0da871302da1cfc3548b890ccd06d60918219028606d438b816d0e961ab45c4866a836b08640da82eb065318ec2c342eb8c4a299c089871508be094c4798586852f19c44448744836b08640918143036a299c31d858f11121582096c12d007106d60b68a67052e06d4129825d11e615520dac1b50942242430441b58cd21aac1548a56824708640a181230dfa1c1c32f8a6711121c12091c1b50e2605b439f8739193e2b6c39e87fb030e03dc091828f02220d241a088d70e760ca412987370482091c55e41b5836a1c5c64f8749030e0d243a3898511dd0abe0238adb0ff6048c09088791496052a0dac04702da06d43ff8c9f15b61fec0c3812302220d241a083290a0a140c23084fc836b05b456d87fb030e048c1a48121068207bc0f4832915d2286c16088f2828708640a182eb055e1bfc39281b50c4e0ce602482f58ffe13da0dac1b50e560d541f98aee855f050c10c82eb05ea1bf438382af0c4601243ff84f2865b2dbc27e42eb8e221c0438f872d0e620bac3148a6709421cba175c04704ff1ffc27c41438432050c38786ff0e4a1c7c2be827f0c4e198c170c11304ba283213fc4f700961ffa0a1c21902861bf438b87110d4609fc312816d0e3a19842258aef07f605dc4cc883b18f50ae60b682b90e3909fe02582658ffe13d2109c28704fd050e10c81430d4e1cc439682130c52299c39782650cc9084e27c858b0496291a0a1c2190286084a157c70309421c14114c249055d084e2c2824b055d050e025800302da302c1098a6704521d2c3a381430e8108a60b682290d521cfc315873704ba044c5b783e913ee199a114c16d04520a5e31a86b30ce21d14132c08d08c908a61148609094219a2114c22904ba044c25082650d5508a6318862d02870eec0a18c7b089606b4150885e8427001427f80050426302c0b682290e7e1cec39b88e7077611f40a18a1518f508a60028213181605b42828501045213f2109c913042630da132c14318f606b415083f884331ba437686eb0dea086402382f500061bbc4c5862104ba0a5a10cc21913161bd437586e910aa1bbc533865d11121bca10cc6f50dd6188412e821904ca1bbc14bc9090cb9099600086f115a61bec5338c0b0de61bdc114c33b07760f5c40e844b048e11f42278a170635086637586f50c42097434f86e910aa1bbc32e829116ae109421383e7087627dc47b811110c61bea049c015045e04dc04984f8842f06dc076410585d6041437f81bf85d604141148703002a04140b988f50e02089c10182830402091c00480170f6e26920b9c227020a06fc00a88f50406087c4fa821d050619cc3af8bd314420992082c2eb0126041400a871f044e002400186630406) (ReplayFast.packedGroup 6 0x27b43a5413f8cd61c1c3a4817f082e056c09f41f78e9222e45548739002e1bd20b8c017089d052601181439526092c2c840af804618ec2c8402f80461cc401780af0e4a19ac148806d0c5e0964535874b188231d40bb89eb0d5902be017813700461cc4103822f015e18bc335829102861bd40918a9117ce08645b2874907ea0f841c082310d59050e59d8485189e1d22057c0230e6200bc59d874b045e04dc103866b1122048c5f38219015e1d22017c0230e621c1c01787250cd60a44036862f18a21d2c0a1874915521bd40bd83f10839050e148817f07e22e3a036c7ff09fd00be01187310e0e01b4317866b052204ec01786f4827723c427f40af85622dbc3a0406d80461c1c398866b00da1bd40b680ae80db19ac1838b670e91008e011813b040e050c02381f700da07fc0a4826708ea05c438f862906260fe404689f7112e0444377886310f60af45c2848b05160a541688c190e6505c623a829116ae119421284270c4e0f9c21d89f711ee0444431872a8293050c023806d03fe07dc0a4871f04ae0c4c563840d04361bbc1378733047205c443d4239847210b43fc858b09f2082c1118cae84df06345b9895484371c7c08d8b5b10c61ccc43d8295120905260a1804700da07fc0fb820705220524232812317ce011c0ff829108ca052410d81c310c620fc08886ed03da1ca210dc29110f611b4425827104ae10dc10786ec82930a440ff820702362d6c431846d053a21ec15e849510960cbc038c253093e0b44487406d80da299c11781f70286081c1378a930496086c0c8812305d20bf40a4807084372a4c125821b06a60d5a10dcc4f16c2222410d426f94ce08bc103863b025a048c1748055107e28745b086bf0c76091414482c512c6275a0fbc14317162eac0fb866308d6095c36c834f085a1fe4458820b0cce088c2b082030402093c141866912e209cc432867083ef2a4c125856082871c040fb8a930496161209dc0230276050c59d87008287008c09d8b3b004604ec0a181f787f61bfa0a1c16d0dd223c4279413b82761cd4380831102861c7c332827f0c5207dc3778bd901ba1ccc0ff834f115605dc373882883ef081c13f8267189e199438f82570e6a081c399829d052a0f3c401849d03fe070424d418d852a06044f488f8828704ec39a83110e02081c117818d03ee18a413781430dde2f645f3873284df1ae4627862904ba1cd41038733053a0f5414a83cf0816044407a87fb10da1a9c046849083ef0634117813b0e6a0c4438082071122050c3778be70e66065614a8194831b199409dc13b04be09ec1488297031a07dc1a7828d08ea2d5c212842f04de212436c86fb0c6a07fc1f98b04851b09ec3ff84c7027609ec14b81f7069e063410388b1024507de09d827b052e0a343ff83e8831b04ec13d829703ee2d6c1a7818d08ea22ac43e8a56852f1c3442486fe83ef09ec09d81f711220a36103829d08da0a44106826708ea101c39582a110fa0f3c50d82d1093909ee09d827a84df081c09184710dd907de386870b17c61bfa09dc207045e04ec14881f704de048c4598be717c22d54384426f97d22d9c26141f782760a445b283e1043207dc4ec84850e161d4437c82310d620aa42818a570ffe097431942318ff62b6c0888ae901662d141ac421995c22c6c48941f7827611fc4488486825b046c005812c827708bc103813b03ee048c16d843d0cbd07de09d8c4f0cbd04ee09d89e30492081c11781f70246225425541f78276278c1d4413b96c20f44337407788622ecc4b84023804601dc09d81b30e3d05c655488b9051904ee0fb8171041a086418b82970e5205fc20b813b027e06b45668c5c82e307dc10c823102e22aa445c865d002e199a0b8c31304ae05c436c82a714e210c421d882f04de2dec3a64171826e081c0ff866f038e279c1d7828f02220a7464b817108f6125c45a82668463086418b8231052f2aa445c86ed002e1f72118c3910e51086610c894b052224fc21788df048e235412b83130db208c40ff82a1038e279c0888337079a09065758aa68433086436d872304822aa445c86ed002e1c82120c30b0e520a3c5aa8727068a21d417782df05f21bb210cc1ff0cd2198c4f3830f04ae044422f8667117219bc147847b16aa0b7c43a866c83ef07dc38f825f089107de0fb829104322c0c1068588843307dc106825f03ee222439141f784be07dc5c1871f10f6203a0fbc25f0ce223143314077804601dc0fb816d15522a442c141f79526092c2c581f714ce08645b08291052e22243fe862c83ef2a4c125858b1526092c533858f1526091c5338b6100ee07dc1a182fd103a0cec1eb89dd10ae03dc22e80f101e604440d6867104820cca10cc63b0b1602bc03b8a6716c218ec533858f03ee18ec1a182fd103a0cec42b845d0432091c1eb89dd01ee03c40798111035a0ccc2cb82418742258210cc263048107de338866d11ce114c1da40779526092c2c58a6700ed01960bf806480ef01dc185821880ef2a4c125839880e303d457480f280db2a4c125858a8047122403680230c52126438f4023891201b4038802308ce18a439a81f700ee1bba0fbc8f109f101b62448071004604dc0fb847516ae295c213842b054210ec1f0844d15520ecc0ff8b7f00da189a226c47504be24220fbc44d02da2aa4310825d03ee)) (q (ReplayFast.packedGroup 6 0x161a021c0330086013e08280270031010e01980130dfa1c74388858700861c3c152804f0c4a096c53689710862203402c8415027a06b459589070e29013e45385790e29010e12582b3048500ce016803109e6141404982a509a200cc2788043098a29b44348b90806700b401884f301261414152800f006625642628029067a096c4b88a6b051629dc160806b00a613ec27e833b0905010e049850507fe13c401ec4d11056140a019c3ff032500c600984f4805b004c00e8022804f089c50940238e1e041427b401d952212aa00cca910081004e011801900962cec00d801d0c5e00640118c9300960d542c8823f09fe215439288f10026009c3a086c11085007600d80230032012c036401b804600640c78023003600640258389040e00b4117826704ae0d540d08031004e2ac4065803318960aac401842d0862203414587f910fe1fd41fe847d0416088c01c803d071a05dc021804f01ba02c40648b6f003a18b40098554809f013c31040438c1220a432e403d855605440d688dd0c6619bc06e86f88073131427880dd09a100ce12b86350ce21bec0468113112e120447d83e700ba10943f940318046006c00c804b005a23c4045401b804600640258b3b005a008c00c83551926006c01382eb04be1bb4331862705c2032a00dc019004600b402582070086006c39586630c4e10fc394402d80460064016822f109a032c12b804b11221ffc59d84f109a214140c68c4b100620341458503071a0614211832c805b008c00c804b0ffe13dc11f84aa804f07042348ad502e9006e02580c1053e035200cc023040e0064383806f0e4a01cc1e183510d5a19ac2c88a69005a1d04043830f003618bc1338259011a0fe459e84a3006200cc2068749007a044455488b1004e03d437a8739067a091c436817b091a0bb4503401b803201bc3928023003601cc1e18591005a1d0418784ff06a219ac0008707148e00fc12380390222046c37a817b146602cc3a3840d050e10a440689470331006e00c8707004602e403787250c5e096405786f500e60f0c356866b02f6023447d8a4d02220a2c07a8977035a006a05cc01900d902be00c813a80e7006403787250e0e008c3a5807300921644356866b035e015c27f825304b218bc40981110236221437a40738032008c09d86f500de097c3838c550e8e20c4335406f8046082400c874b0e0e008c0a4806f0e8d010e4788891036a010a037ca67036a2d8447e86ac8033008c00c806f036600041e1820903fe1bfc331858909ee00b439180af0c4e11d425180730e522aa437640af861629a41048663078600fc5238b51048e03dc01c811102361bb40bd8a3301661c9c202828708ae258c18e872080df043c03784f30ffe03a2037c06f0626315404588f10172207424c84150c42287c318406f8ffe000c268800b09e205ec057806f052a140a087c2090786043c313812f0e4600b42c4412f91a20a2c0ef410f84120bd200cc1b3003103a624c862281731264304408b89321312037c31304ae0a040574029805212aa016c24f020e241c59c802a8033008c037834d005a006439586ff08ea189c04581ff0cc601cc57b86ec811713dc59784110cc50066011834d06e6081c0b8814914ce22c40458b61013610a41058223008600644788123017204ba00cc0010b26290c00c40b9869a23c459981e3054206bc0e481f907b900b6011834d005a097c39581dd0dfe07fc0d788170e4e0a1c14c881d153e30aa016c023069a09a410381710292299c4588b6716c2048c40e802d082a078c05c81af105a20541ee817b04d902e65c18b930d3d01be074806f0e561bfc394847518f2198a037c0230292299c0458b61036a10e4037870b0cbe1c1414a88d080df0524045810f026a00042c98043187a290c5ae8a63017201bc0a040b981720b6404d82770852247c10141358292022c09a804311e205060fb865c808712ac12580431489043e35086b3029e1ac2074c0e9021e1cac37f8729035e0504331410f81d2299c5b0810f00de1c3438581950cbd01be037813481d3008c07480cb0e5624440ad86ec81d3008c5338b61021e03a4386870b02a61a82074c0e9036a07ac5e1420995a6164c13c41e383c61d3a0fbc6fb18f21be20eec339004504be30b864f0d521aac12e81dd025e0b620f1c6fb02f619c2016c34d005a05c459987ff0542141465681af0392084c0f188cd0cd1078e1ed88cd0cd9072637983db103a1bdc14383a682e3012415b8b3282b71bfc394817d1642198a0a9c8ed0cbe094c0c64149855a09f209aca9b0ea21ac409a866e821f008c08786ff01d21ba2087c023021e1cac39486ed0292032c0d7814108c505264888022821f03a437d86f9021e1a7c0d781410cb9043e476865d04a631e2074c00b116a046c49b80f114de054c16f81c903e207cc52e81e301d2043c01f8a5a827f0b3412040af84ae1fcc4b68852805f27a43f9402380461cc4017813f008e19ac35680af0c5e050c5128724815f00bc011813f008e1ab439880af0e4a0a9c2c884ff114e15e43a0413f805e008c398870702921c943358291027e18bc628874b03ee0a440bf8208827f008c383866b02921cc4017813f0dea056c3a481710e4a097c658874a82b705ec148820f086e0fc423b413f80461cc4335829102921c9409f8aa904be) (q (ReplayFast.packedGroup 6 0x1ffc0068015003613d2006c0230052003400c86ef003a005c031401d801a00643778735003a1c7c01686a7006218a406e86648063003401484f90ffe089c0d4858a805b0034029401d801a006437780290e6a008c02a86290226017c39684f900122c1c113872f00060a6c2308732803300a401182e5107e00340118029177218a439a80190e3e096c01986a70806236a00cc00d004600a45dc8629001e0b9402b89df151e313c35386650222094c39988cb07d627da00bc353183d00360118029001a0d4c60f80230052003400c835303862cec07a8bad002e044416c873d03da199a00cc019001a008c1a98029003a0c4c43786ec803b00740068023005231d400c81ff005a0a9c01889f5173e1882018c023001a0d4c014886f09e100b637682e5107d0076011800d18ea00640ff81c3005222d4376831300b90066006802902da010a006c01d006200640ff825f007a00340148323015600e4282401d806200640ff803d005a00a200cc00d0052006400e405f85ba2f9c50e8a67081d00f601e802900be27d457686fa80bf00f400680230a0a13c426284d1189e096c53582930a0500f600680310052008c01e805f03fe0af443e86270dda0b940078c4f0e5208441e7866312720234249405f8052010e548858305ca087400e403d8df61cac172800f00861412006c05f006200a402a81ff04be01ac00683ff064600f2006c00d0ce20db41ff875080d701540ff802d8e56198c0168729043e13da016c181052600b447b405f806200a402a81ff04be2ee4376805d864613c202ac02700dd00c6011806b00aa00a4018821d0a0a017415284c509a2096c1f28a6d14d6017c471405d805201540188023005202ac02e806b043a13da035c2d7030d015e00782e5008e277c35c8adb151e04545de82cf029607640c14055804600a402a86fb00ae188402e86ed04b625c4141895b09e101760e0819114ce2b6c07a8a9115d1015e023880880ab008c02388710051014e01480230067011c0ae4031801a22bc011402d88e60df2014c02300261c44014802d0e1e0c4c01886eb18ea1a8c15380330c4a0f940468660806731d435183530e222cec00080170cc20b64389836d05b61c6a018c013005a1c3c01487110046070c63a88b50d46198431282a7011a2194530402d804600a41a980130e2205b4375883f03862cec171866110c6015438d8161017a1c640a68285072d00a600987110e3a00a4375802d00621a8c019862500a303743304033854a014c27a4031854a004c37580310c4a096c1f28a6d14d610b43fa866100be20a2018c0230026011c132402d8026008c014813702461c3c27a8a2d0b0d00a600987110e3a008c014870f054a00b4312825b12e20a0c10285790e2a093c2c3402d8e221c7438782a516b61c6c1e7802d057a198435d829d00e229aa016c11b0ff500a6009871100461ae401486250062001c06d88f114ce22bc389866101321c5419e86a3189e023435d833b053a123a014c63b14ce04b2011c029002a004c01686250dfa008c01986eb02da1c3c1e186a30d8e1982019c029002a004c016862500460824387803315521c6a019c25b0626005437e866102fe017400a8b4312f2206438a402d805200540098023005a1bac0b6870f0626014437e87ff086619840bd803305ce0174143829903e900ce00a822b006500b601480150026008c37e8015002600b43878313116a2d9c0d6871b13121982028c01300e600a2016c63b04f100a60118029005a0ef4082402d80261bf43888029004600b438780510c4a096c02b86eb00d61c4c00b8c8f0e2a01d435186c703b6000a03ac9fb0b0d015e02b89650d45015e06d87130626279c088866118fe015c38a405186261c443ff80750dd6005c38982b512c622e435186610506014438d40758ffe22d40e3804c80d7225445c824701ca1c6a02bcaa90e362e6438c834501f60f041418839179100ce0d48586805b004c035402989e600c4016822f0066008c02b8075005209aa03acadd00db08945594057806200b4049831300460b94587887509f63164280828506b628cc4a08075071e05dc1458c450a0500ce0118031177232ac00684f1046613ea011c0130046005437e871d006601dc35181af00ae189403686eb146205ec330406d802600543128013002a1a8c38e8007002a000c036808b0e1d01b600a841280af004c01180150dfa1c7403b86a300660c4405786eb0026005438e86a3035e01b4387866100ae05ec12983d916b2161a057c013002a1bf438e81af062220540bb890305c61c6c0bf866080ef00cc0098023002a1bf403b8625165e1bac024801518aa1c64411866080ef008c02487ff006501ce00a84f480db004c00a871d0d4606bc40b81490e3101765198718808701cc547402380ba008c082804300da01dc0c88133020a299c5488c3d15d2290c53188a280ef08ec039c2e5044e3294478406d804e0412011c4f300ee0174021801d10fa01b4009802900e6008a045c25b00ad01de279805d00de01b402e806f0a0a2bb427b40738af213f2037c26115562d3463181fd107a30fa036c0930e3d017602180130dfa1c7438886a30062017431286930e320aa418881af00d61c3c10a8a6d04b601dc38d406b9526092c2c3405d8d461c4415483290e1e014e2bc8715114e) (ReplayFast.packedGroup 6 0x17ca043c02d00222c342da8a93151209e412380f7157a16f202dc5bb117216ca016ca95005a175c586810902b2016c01680d90b9e16fc142806d010e17445788bad0bb1042602d8085802203a202dc0d9005a2c3400885af02b2173c2e982850272021c2ec85d506960b4a016c05b010a00442e4802d0979021602d80d9161a178c2fa830f004615ca02dcb0d0212036404280110226016c2e2802d0971016e187814700b5044e2e0802d09690426008808501d312bc08285ac810b2c34074820701b20424560805b00d317cc12b816080b70a145888159061e28a41bd8a33102e20441ad82a307da114c0bc835d077e06c420d83f7080201a4042805a8213177c07ac30f023903a606c80110b622c3411080230ac9036654a8b0d00ef036403b85d301c32e040a3856881b32a5403b8015161a03643e18147002a159a06ccb0d00ee0364189830f0be5036604d81470852203406c857080ef2a545868077002200542d64077802201dc2d78011089216da06ac4af0023004406a81c31899035600881c3182a0354524886303ce054c51a8ac281ab00441a98c1503860f2c4ca40b382ce0cd45e382db06c1020e0648458802302ac008834902ce0b64585806f82ce0d240378ac301520bec1b5406f8106059c1a48ac300de02a2041c16706922c2c6118131015203f41b581fb0376062c1cd406f81ce06ac1b5401d81d2060a008cb0d01c206146118131182a07ec0dd80f301ee2a5406a80f503ca21e456c811100222ffc048818302822a5402b8a95025a01bc04d8837088e0f8c42b87f50ff22a5442c80b30192029c0aa808304e20074084895506ea1a1c34488670d1504263e387d113561f52041c2a10552091408485cc80df01bc08980828213094c084820a82830d3c1c3839d02990476225842f10ae1fe42e780d90bc1035661181c101aa30543fd80f303d231a453e81fa81c30614070814081eb305407880f501f22f5a070cc15152a2a2407c811d17ce03840fd81bb01ea044419f845500ae215c3fa80b3097e24b40c084d6823b047454a8056823b04740888bff152a02ac0af81f110f20794073839d070e215c3fa80b3097e0604253415f82222a2463488eb014d047654a805717fe2a2407c8c1501ea06ec0fd815f014e06ac532818701922a5408e816309760f3c25f4187870e0b0c5924185952a00440834163897e129c0c0829313dd05060088a95096902461138ab2806b024401a413182be29f2070c15f01c2029a08ec4df19161542084c2231565041e14482510409021e2e98afb0bb500460c78087180e05544d18011002a04242e4801505d60d540258bfd0506041c08e40af815e173208ec44707c60d742e683bb0b8902be57d85c4810f063c17589a30022021c30183550096175c05781410ab9021e0848c0702aa0044043804b0bb604242fc830f09821ffc4d7855e8213301c4d1835502020b646218a5302120bdc1a0408786aa012c5fe8283010e174c1bc8186810f0d540258bfd05060c540c280870ffe26bc2ad4087888e0f8c54684b880230d5400881c1182a29ec4558c2502a6079c0fd40118096301c0b1815f010e03fc450800310b6004409881fb169606ec08e8c24830f2be4223418587762d1c1bd4059905a0164557418381c6223c4d6822b112a259c650417b809231520bac22305e505c65a1817082e70c344ff83b482e325e413c825082c315bc2ef85c502bb05ec14883f116ad056e498888a80ab01542a583110a91055e1d28270825b04b42e0415381f20e2c052415181fa06dc630414f8682294a06ec0f501ba03c20a5c0f903f505063ff84bc82770dfc1d84135828e159a099c1cd038904be0e680f4816305ec0584107820e0c3c18a87c8825b17842ee85df09421562091c5f706ee17e208ac56d0aa612842b74113813610a400d86590c0e093432b40838c361b4432a80830da901be36b865b0dc601bc370410f937e03c2083c7b9061a1ef207dca910ab502c65bb8291016103a6071822b000a2942072c0a7014a055407b89aa81bb03e40de81fa81b7001436740d5808e191a065c17f02ad0306117817280c72a84049403981261bba016c22f037d00260048099005100260498009002f003437a4009802600b404c800902da005c05e40098012003401c80630b210026004800d02861c92004c00d106600e40048323115e1ab200bc00d002e102459d40bd820a00e205cc00d0e8d02c641b8429163100ae1278907020e00ac19581cf078d02be18a8072813300540184093802600e44fa802c811b0034335408b85ca0b8c3df405780ae2c042fc407784421ea418587aa80eb088c51d407384b225d4446880680e3255c44688e880df0c2c00d406b84b2236a031ca910209017e0bf8bde80bb0c44189853c80af0c345f54055861a0c2c2a6405384922c4a028c2df122d010e0068706807b00343924039801a13fa019c8870a6d00c6009802c80470a4404d89410852008a016c00d0e2d00a6006873080470a0c5f78202803b0a3c148857480370a4440e890908762392005c00b13a100660b5836e801b008c006818f0036003400a80230e3a006431280290dd600b43518051002a006c375870f003a0ae438d402d803200a415780228053003400a801b0046012c47884f4803b005409b8be70245006600680230096)))) (q (q (ReplayFast.packedGroup 6 0x2ba063c005015f02bc05cc00d028502be019825e80bb00cc02e81d7062a1532019c0af012602bc05f80cf188600cc0578a7b017d00ce0578033000e12e418584ba806702bc05c8032817f303c03b40b9981e2a2405c81cd153902e60018c650412033c6438a0b009902c606880b10632029c08d819d01ad02be01980b9015e2a4401340b9800a05b2057ca670067002401980ae80ef02e454e4033801201dc05880bf019e310c01940bf801201dc0588c0f017202fc0778032817f303c08c8a7503f502e60dc8c6e81630c6454a806280ef00240588c0f023622d4078810100ee00cc06b8af314f902c600480af800a2c345be819e815b259c5ae409d91862d7204bcaf3017d021649a810b014a02a40b58b4e80d303ac5424061952a166a02cc09b106e1dbc33a868102fe11e45cc89cd10360e3c495876c80af2a542cf4041848a092409f403f96260aec5b881c714460b3c5c6403b9522158a016c563152a1972013c5a50616168a00ec005017100460188005952a2c3400e8005004e12e400e8005005a2a4c0138a8901ee091c04880ae800b00745498a8901ee091c0168149000a004401d803f096200b400e8149010900ee08e806109c2048a002c02d003a0d0c5498a8901ee091c458800500762a2407e80f91526036455a81cd181a0ec201dc0af0971001600e8a93048e00b41a188b102922a2407b801100c2047405880ab000a2b9407e80f900d203640fd803b00ae026c40e8837082a04542ff80590afd001654480fd01f20d0c458812700d2036400281fa804f009c0204091983e30d41af8300802300440168091007e12ba048c01d151203dc5498247002216cc2da89dd0b6d00ee1598095037a01fa002c00504c6025c56c803a80d32a2407e80f917fe01a4116816904062ad40fd836510f20e1a00eca95013a007400881050122005425a84bf046e129a04ec01d17f600b2048ca950022007410380e880d30d0c054806901cd00fe44780e3135a258c11589b70121006601f80d9068e25ec06d810d12f20a1c498801918522d4203ec2870139007654a801c80d30e541b5401d961a01a400e85d280d32c34034801d0b8901a6586807d003a02b41348068815b00442da407d961a00742e28b0d005a177c11a85f2803b01f400e85be80fb01f400e830f026902461b28308803b01f400e80e080eb01d407c89c1014901d603a807781fa04ca03ac10f0151007603b807d062e00b404889a100ea0074042802d13420d0c51d82db11720e4c237815b02d624fc1458385070605dc1e9814b104101d62b585e104ae00b44b98429132e082c03a85e48123035407a80ad0bd6095c04840ad861e215c0a380c70ff2107c22e81770ae21fcc12b833b0516117c19880ad05e1036606f899e81ab0c3c06a8139028e15d206ac9b30bc902460ae856c810b12d409c84be80fb021403b831701aa01f4128889480fb00442d7830f0b6216cc2db807d118a16f203ec0110b5e02441118201048e01f2048c257005a308c2108827019204444cf812f014901f619d825711822a2c2204077862e01da036c0ff114202a44e1806d134d016e61180f101e629fc640401f81c626b4115801d034e06941848c95003d00b654a802d002202ac02d807d020203c40798091022e22943628b37149d01f602d807d01b2267425e40d9822601f602d806d00f9024607880f303c2048409289c480fb01f402d802d15262a2412380f70122056414280d9175a03ec08485e915e217da084c30b13ba28cc0be85ee81f717ac57885fc815f12ec4ee84b68123016c00a809101a901b600a806c80fb016c00a8091096901862ee85df13ba178202dcb0d00b6172403e828500b6018400885ad02b202bc45c85cb179a159a02dc05b005a004403e85b9016215ca02dc06100fa0a14016805b158215bc016828500b6138456080fb117215d207dc173158215da02dca8901ee2a4c123801105d216d455e85bd00b6281418585b680c300b40308a67021101865868011005a01f407d8a931512091c07b811d09c20184091c5fd0bde27742fb4061805a2a4c5448923050a056412380f701b20d2c030411d8b86171c4ee85c480c32b042b7828502b2036408e86af106a205c1508060823b2b044ee857081b304c402b80d9106a114440e89dd0832114c2fc8acf027903ee2d985b50b6e2a4c043c255151101f6043811d0bc600b413c80fb162e180c3008a9302fa01f41568581048a06bc2fd82631462157208ecb0d010e044e01681098bda17d45498a89048e03dc4ee85fa81f700442dc4087961a042404380110b6203ec45c85df0bca192446c85e081f700b408e8a88810f00b40088087022609e458b8a931512091c07b85c517ca04b2043c02d010e09e458b8a931512091c07b82ad048a098c02b80d9025a048c07d412d957a18145194109821204b42ee41318bd22bec2f8412d805a299c0168279005a2a4c544824701ee17a455e85f0821304b40848b0d002200b409885df0616051c2b5411d81ee04740a0c247152504c65498a8914ce091c07b89dd0f6504b65868109010e00b413c8159005a015c5c9881d082a04f40d680f301ee2a4c12389dd0add042608485e0823b177c55e85e682272a4c544827914ce091c07b87a3157a1e72084c02d14ce2a4c5448279048e03dc06cc5ff157a) (ReplayFast.packedGroup 6 0xde014802f004a024c043802d0092022c04680a702aa019c01b80b10125019e0008093135200b436e8295190602bc11180671402139a046c001012626a402480d109ce024c068802d009200de2778037003213b2045c02500df012c049403180023212012c08700520054018802f004a035454a809b158e1692012c025152212b2012c08b04120094037408981ee03fc044407f848e01fa037c5ab003201ba045c04909c601242bd802580320092043c029003a00fc3748507003a00642cc8025809200740ea8bc514f600940b7403f812602c400e8055095d00be01780150dd60054030402f802a00c400a80b100aa12c2014c029007e00bc04b80a3043e1432014c03f0116021c01480050f0a00fc0028781011a055405480a701ee032422c8b0d0f05022e017808a812f1c440028764811700fc0518a550ec9021e01f801d0eae0014380402f805e00a2026c121005900be01f8005003a00bc3ab403f812602c40268087008e00743cc8093005a000405280a702aa00fc090808a810f011c04980d10a51013604980ab003a00bc28d404b8002012a023c093003a013463580cf010d00be0008057005e025c05480a7019a0b8c023409785c6000400e804d034631f401fc0a1018a02ec061402f80ae02c402b803f012e00b42a0817f052a14fc2a1802f0a69025e54a801d009a014c05f8935020d00fe02b801d009a027c00e804d007e299c548801d009a03a422985df0bc6179c04380cf01c902360168bd5020102260a0807f84ea168a03bc935017d011605480a70256033c03b402d811a00140168a950162129a01ac0fd042d002e0f981f103de0074000804d011200d400582c1008a01fc04b88988167014c00e80190099027e49a8087951203f4633404b85c6012a037c0db035e038a025cc0f1512011e07e816480772a4c33e867b010e19e200ec06f000a007404f804700760352023c06f000a007404f8b0d009604dc47082a70216036c1a4804680df0074046404b803a027c02581370cee00145c5401d809600740378005005101be00e804b0072007404f804b00ad0076051809f002e00741a4809f161a011e023806f05b1011e561883f10c6070c52480b50166065a020ca95095900f652a86f1152a168200ec047003a0104002811b0172001401e40418082027c08d80d514ce03a421d82850216273455782a10f2e09140e1813e8083008c069809f186603a408d8285021610ec06a8aaf05421dc412181c30081034e0028c330061007604f801d01b5027e0008093181e2d240a28c1503f606ec0c4811914ba11140a64047808e027c0698c3300461b4a069c09f008e1b94149802301ea1b4c141895b09d9027e011809f050a011c09b80f50526034c3af80050d61034e6328092813f30cc023834f06e60b64008809e817b12fc2578121094d02b65448a67181e0cfc05682df01a60c0c54b8a99153902b654a8c6500c601440568be9017a12fc25a80cb095d02f654a84a6815b2ffc1908a9500c601441168ab280a3299c54a8063181e082400c833f00a22a5425d8a8901ee2a4c1238a67152a12e44ee81090a8a0eec2a3405185be01440698303162e2a640cd4099850603ea03eca950dd501ee044807a80f3024c00b4053961a014c63a80bd006100d608f8034806f0a5444e40218246035200cc019073e0d1c1438c0b002a05244c38205006204945868931004209441b482ff114100860108347002a0b9c16c402182f62c5c14c8020804b074c0e58c608043026400c839f02920a1c6498347181600546018c2b040a0b04077807d006e02b401083c903a2040a010cad706de01e40108a9515be009204cc019073e324c1a38287040a2c34094809915ae0dbc56f832681330f1430c4019803202641a38287181600541018979012604964d48935045a27844de82e314820e6c1b4401981e2026428c80f101320a1c6498761003216aa056c093137a034449a80ac813305c454a809881e3005400840ef84a2312200cc20312f2091c605883d01aa00641a380150cea1dc40fa828b0532045c3b74019844600640fa828b058e0b2c48580ef00110066078800900321bea02cc1230011009e01380588247009c4d74073804e01ca090c0271669047601389ee8237009c4084117804e08f208ac0271311044e01388c88223009c435410f804e2482086c0271731042e0138a288213009c18f4101804e206a07dc027106903e6013847881eb009c4a040f1804e281a077c027100903a6013881c81cf009c22540e3804e205a070c0270635037e01388148037009c00d40db8dee2a542d34023804e008a06bc02708a1007e182801e81ab2cc42ce4081840a080c123817480f70204162807a812b02543b1825b0ed5025612e82590ef1004e00986ea80ff025403f40c7804e281204dc027013502be0bf83ee813b02744de400980122a542ab40a3800a002202ec0ff15462ce45a540339352024a013c05d0066009c05180af061a1dfc002825e815f028c01380d500ba031c3bb40a3806603541d6405d804e024c0518101137a0172051c02700661f7a02aca950125009e0138a95015d009e53380c7004e00cc04980a300aa018e0688319014e018c0ce811b1825028e607810101e203cc53c80d71396033c0518169029d035e0808a4e80ab00cc02a40d5961a)) (q (ReplayFast.packedGroup 6 0x6400f80168033033c5a480a702aa035c20c813d095d005e0068005000601e40038a95001e002c05f8009801212c200ac015000a01e460780a91502072c0fd81bb02dd00560028003000e003403c8c0f126a005400d81fb037a017400c801680372eec03c401780060014003800f096212d401184a6802b001403c89350021004e0018079000a029405b80ec801b006c002400981ce10bc25484b3098201ac2524005802e2a5425680130012308c06c8021005200140a881c713ce07ec0f480328013005c54a857b002e2a5400a800d040e002c06a84ad0052002400e802a80430054006800b01aa00a46448008802b005416440138026005401c8013002a015a009c00d040e002c06a8013004a03fc010802909a608342d2402581b6009400682070026002c06a802700b1008601080088057043c218843b14320a0c089402180420032013c02b0d7a0034005802701a900ae006800b01aa00a40548b0d150205542698075041a00143c6867d07be0a44141897f0221009e1068650804b036c00680150016035414280270b0600942d180c70b5200ac0028a231172023c07b807e80570a1415283bb07be10d40aa802d0b31009e0068207152a004a012cb0d00a600ac2c1400d804e000c48e800d004d005600a8025004f01f42cd4025802a004c54a85a5004a2a541a6800b01aa255c2b182950b5100860058020804b002c06a8025005200bc00440258a26002c01880d48017002c0128035002a004c01b805b01ee2a54014800b004a009c549818300fd00de01b8a950016009400b403780160094256403580160094548859e8003000403d403380022ada018c00100e100be0008072805b000422d402980021ffa013c00b161a08a401c4025804a014404940258126015403184b480370004448400b801602b4049400d80022a5447a84ac801709a40068a67001630d404882888017005c0058060801b005c586801701122a22005c001002e006c00687ff0306002a006c041002d002e533803a800b000428c8005002a1dc4012800d01a90016002802501aa1e24091800b0011009654885aa800b00143b8401f806a037200ec0950c6d004654e8092801b048c3ff800880170004404877100461a0a002c00111ea1462001c0030003002c000801d004a003410f801100da002c00284ac802300140058016801b003400580050df2002c002800d004e007c0148b0d0f1e1e4c00888e702aa105409e81ad02a600b44d380a100b500b60058005001a22842d44025801a002c002802f0a2e2fec000400d8016009c0028025005200b4149817f021a036c07c800d007e040407a838f035a0d140aa828306e203cc5208204805f00cc0004027804e002e0058092804f0004002803c801700041728031019e277c0348a9c800300a4016800b008a009400f80050ece000401380cb0f81009e022800b003e00143b3809305c62784295400b800a0114012802904d200b40178373021a002c01b809301b60d14013403780520094016802f021a011401b8043161a1f12021c0370016001402280b300ee1da201fc02d004a0a4c01480f50506045a01bc00b00520094016802f021a05fc149804501f203d4080838f0506055400884430f95002e0178037000a0114014802d0ee21f3c049800b0f9200440aa81208017011401b802d004a09a40028771012600a4017810d0fa624d40008a83010a002c29980d1013900be0178045006e00143b880930faa0b8c4f08532805f0014022802f0ed61f3404982e313c214ba017c02f000a011404986ea805f0014022803f008600bc023876905c627842964047800a011455480530d6d010e02280250f8e299c02987bb02361b5201fc02901d2105400280450022055409e81ad007e1dbc02189e10a61010e18b82d7008e263c1d883b906ce25fc1eb403f805203a420a801102aa04f40d6810102ee007c43b803f0086011e1e6891910cd010e1a583b7057e0e1a01fc34b073a0d8c09d4037804a00dc0498045005200b4025809b106e00fc3e6829302fe04740ab800c807f00dc01280290126012c0588045005a017c2984037808a00143b5802900262c343b480e9082a00440aa813d006e03dc5444037804a2b4422b833b063a038412383a301320812008c0a9014e03dc041400d8052045401640058022001400684ff00670074027402f803a00941348b86803f007c0008325014600bc284802f014600cc00f85128067009401680a3005e00cc10680d48067007c051802f0065007e012802d0046007c0008325014600bc3754033895a00941d5802c805f00040194029804a00b4011802f00020c9401b8028805f00bc00e803f008a013c3cd403f805e007428e4037805a009401f8005003a00040178759064a010a017c025005a007401b802f0126012c58680450f3e1e843ce8ad105260b5422b80f505060202017c037005e0094016801d0087008c3a94037805e007401b8a67161a04140498506806f00bc00e80430dd2010c00e802f0eb6011c0218036808f03545448a9304aa1d72022c02d00460092021c02504d2011a01bc02f003a0304283402f800a00740214029803a1bf2012c02501e200a2012c029005e021c0128037012602c40378093005a01240bf80d7009a037c1fa8155035a06bc0328045116a133a024c055097d) (q (ReplayFast.packedGroup 1 0x1403c800d0006003c0038a95002a004c07e8011019e2d2400080a702aa002455480bc802300540088004802b01e40028003000e2a540d6801501d6) (ReplayFast.packedGroup 0 0xa30016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19388 : (runProg 6 (evenMask 217) (s19388,get4 s19388 0) p19388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h69 h74 h75 h85 h98 h111 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s19388 := ⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3456,(R Z7034 u6 6)⟩,⟨(R Z669 u69 69),(R Z2135 u97 97),Z4929,(R Z7330 u75 75)⟩,⟨(R u85 Z1128 85),(R Z2675 u114 114),(R (R Z6803 u4 4) u18 18),(R Z7515 u18 18)⟩,⟨Z1380,Z3043,(R Z6943 u6 6),Z7612⟩⟩,⟨⟨Z289,(R Z1817 u97 97),Z3642,(R Z7082 u18 18)⟩,⟨Z920,Z2295,(R Z6293 u18 18),(R Z7400 u18 18)⟩,⟨(R Z1199 u119 119),Z2776,(R (R Z6835 u4 4) u119 119),(R Z7540 u18 18)⟩,⟨(R u96 Z1445 96),Z3108,(R Z6965 u6 6),Z7703⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R (R Z1920 u69 69) u97 97) u117 117),Z3756,Z7147⟩,⟨(R Z984 u81 81),(R u112 (R u111 Z2429 111) 112),(R (R Z6730 u4 4) u6 6),Z7422⟩,⟨Z1281,(R (R (R Z2891 u104 104) u119 119) u128 128),(R Z6867 u4 4),(R (R Z7557 u18 18) u119 119)⟩,⟨(R u85 Z1509 85),Z3189,(R Z7002 u6 6),Z7785⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z2016,Z3823,(R (R Z7311 u18 18) u75 75)⟩,⟨Z1030,(R u113 Z2615 113),(R (R Z6779 u4 4) u18 18),Z7482⟩,⟨Z1337,Z2978,(R (R (R Z6918 u6 6) u18 18) u75 75),Z7587⟩,⟨(R u96 Z1600 96),Z3328,(R (R Z7018 u6 6) u119 119),Z7810⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1787 u3 3) u33 33),Z3501,(R (R Z7054 u18 18) u75 75)⟩,⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110),Z5257,(R Z7365 u75 75)⟩,⟨Z1134,(R Z2680 u114 114),(R Z6809 u4 4),(R Z7519 u18 18)⟩,⟨Z1397,Z3049,(R (R Z6951 u6 6) u18 18),Z7617⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1854,Z3649,(R Z7088 u18 18)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z2314,(R (R Z6716 u4 4) u6 6),(R Z7405 u18 18)⟩,⟨(R u96 Z1236 96),(R (R Z2783 u114 114) u117 117),(R Z6849 u4 4),(R Z7544 u18 18)⟩,⟨(R u96 Z1456 96),(R Z3131 u57 57),(R Z6969 u6 6),Z7707⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1956 98),Z3767,Z7166⟩,⟨Z989,(R u112 (R u111 Z2433 111) 112),(R Z6737 u4 4),(R Z7440 u119 119)⟩,⟨Z1299,(R u113 Z2928 113),(R (R Z6874 u4 4) u119 119),(R (R Z7562 u18 18) u119 119)⟩,⟨Z1515,(R (R Z3208 u110 110) u128 128),(R Z7006 u6 6),Z7790⟩⟩,⟨⟨(R Z590 u4 4),Z2083,Z3847,(R (R Z7315 u18 18) u75 75)⟩,⟨Z1041,Z2628,(R Z6788 u4 4),(R Z7490 u18 18)⟩,⟨Z1348,(R Z2993 u114 114),(R (R Z6924 u6 6) u75 75),Z7600⟩,⟨(R u96 Z1606 96),Z3388,(R Z7022 u6 6),Z7816⟩⟩⟩,⟨⟨⟨Z173,Z1797,Z3553,(R Z7065 u75 75)⟩,⟨Z764,Z2204,Z5302,(R Z7374 u75 75)⟩,⟨Z1148,(R u49 Z2692 49),(R Z6813 u4 4),(R Z7532 u18 18)⟩,⟨Z1408,Z3054,(R (R (R Z6955 u6 6) u18 18) u119 119),(R Z7627 u119 119)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R Z1892 u33 33),Z3666,(R Z7092 u18 18)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u111 Z2335 111),(R (R Z6722 u4 4) u6 6),(R Z7409 u18 18)⟩,⟨(R u96 Z1244 96),(R Z2808 u51 51),(R Z6854 u4 4),(R (R Z7548 u18 18) u119 119)⟩,⟨(R Z1490 u21 21),(R Z3153 u117 117),(R Z6985 u6 6),Z7711⟩⟩,⟨⟨(R u10 (R u2 Z473 2) 10),(R (R Z1974 u104 104) u110 110),Z3774,(R Z7294 u75 75)⟩,⟨Z1018,(R u112 (R u111 Z2437 111) 112),(R (R (R Z6765 u4 4) u18 18) u75 75),(R Z7457 u119 119)⟩,⟨(R Z1305 u81 81),(R u113 Z2936 113),(R Z6883 u4 4),(R Z7566 u18 18)⟩,⟨(R u96 Z1549 96),Z3224,(R Z7010 u6 6),Z7794⟩⟩,⟨⟨Z634,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3855,(R (R Z7319 u18 18) u75 75)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z2650 u50 50) u51 51),(R (R Z6793 u4 4) u18 18),(R Z7495 u18 18)⟩,⟨(R Z1357 u74 74),(R Z2998 u114 114),(R (R (R Z6928 u6 6) u75 75) u119 119),Z7604⟩,⟨(R u96 Z1644 96),Z3427,(R Z7026 u6 6),(R Z7845 u119 119)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z1812 u97 97),Z3561,Z7071⟩,⟨(R (R Z771 u75 75) u80 80),(R u111 Z2227 111),Z5662,(R Z7389 u75 75)⟩,⟨(R u85 Z1185 85),(R Z2755 u50 50),(R Z6817 u4 4),(R Z7536 u18 18)⟩,⟨(R Z1412 u75 75),(R (R Z3101 u108 108) u128 128),(R Z6960 u6 6),Z7698⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1897 u5 5) u33 33),Z3701,Z7099⟩,⟨Z969,Z2340,(R (R Z6726 u4 4) u6 6),Z7415⟩,⟨Z1255,Z2840,(R (R Z6859 u4 4) u119 119),(R (R Z7553 u18 18) u119 119)⟩,⟨(R u85 Z1501 85),Z3158,(R Z6989 u6 6),Z7771⟩⟩,⟨⟨(R u10 (R u2 Z479 2) 10),Z1990,Z3813,(R Z7305 u75 75)⟩,⟨Z1024,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z6773 u4 4) u75 75),Z7467⟩,⟨(R u10 Z1317 10),(R (R Z2968 u50 50) u57 57),(R Z6894 u6 6),Z7582⟩,⟨(R u96 Z1559 96),Z3320,(R Z7014 u6 6),(R Z7799 u119 119)⟩⟩,⟨⟨Z651,(R Z2130 u97 97),Z3868,(R Z7326 u75 75)⟩,⟨(R u85 Z1122 85),Z2662,(R (R Z6799 u4 4) u18 18),(R Z7499 u18 18)⟩,⟨Z1371,(R (R Z3021 u51 51) u57 57),(R (R Z6932 u6 6) u18 18),(R Z7608 u119 119)⟩,⟨(R u96 Z1652 96),Z3443,(R Z7030 u6 6),(R u96 Z1652 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z3465,(R Z7035 u6 6)⟩,⟨(R Z670 u69 69),Z2136,Z5047,(R Z7331 u75 75)⟩,⟨(R u85 Z1129 85),(R Z2676 u114 114),(R (R Z6804 u4 4) u18 18),(R Z7516 u18 18)⟩,⟨Z1388,Z3046,(R (R Z6946 u6 6) u18 18),Z7613⟩⟩,⟨⟨Z293,Z1818,Z3644,(R Z7084 u18 18)⟩,⟨(R (R Z931 u81 81) u114 114),Z2300,(R Z6295 u18 18),(R Z7402 u18 18)⟩,⟨(R u96 Z1229 96),Z2780,(R Z6836 u4 4),(R Z7541 u18 18)⟩,⟨(R u96 Z1450 96),Z3115,(R Z6966 u6 6),Z7704⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R (R Z1922 u69 69) u97 97) u117 117),Z3763,Z7150⟩,⟨(R Z985 u81 81),(R u112 (R u111 Z2430 111) 112),(R (R Z6732 u4 4) u75 75),Z7435⟩,⟨Z1284,(R u113 Z2921 113),(R Z6868 u4 4),(R Z7559 u18 18)⟩,⟨(R u85 Z1510 85),Z3193,(R Z7003 u6 6),(R Z7787 u119 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R u111 Z2018 111),Z3824,(R (R Z7312 u18 18) u75 75)⟩,⟨Z1031,(R u113 Z2616 113),(R Z6780 u4 4),(R Z7485 u119 119)⟩,⟨Z1338,Z2985,(R (R Z6919 u6 6) u75 75),Z7597⟩,⟨(R u96 Z1601 96),Z3339,(R Z7019 u6 6),Z7811⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3503,(R Z7055 u75 75)⟩,⟨Z724,Z2189,Z5287,(R (R Z7366 u75 75) u119 119)⟩,⟨Z1139,(R u49 Z2682 49),(R Z6810 u4 4),(R Z7520 u18 18)⟩,⟨Z1399,Z3050,(R (R Z6952 u6 6) u18 18),(R Z7619 u119 119)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u98 Z1860 98),Z3651,(R Z7089 u18 18)⟩,⟨Z936,Z2315,(R (R (R Z6717 u4 4) u6 6) u18 18),(R Z7406 u18 18)⟩,⟨(R u96 Z1238 96),(R (R Z2785 u114 114) u117 117),(R Z6850 u4 4),(R Z7545 u18 18)⟩,⟨(R u96 Z1457 96),Z3138,(R Z6970 u6 6),(R Z7708 u119 119)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1957 98),Z3769,(R Z7169 u119 119)⟩,⟨Z996,(R u112 (R u111 Z2434 111) 112),(R Z6740 u4 4),Z7442⟩,⟨(R Z1301 u81 81),(R u113 Z2930 113),(R Z6877 u4 4),(R (R Z7563 u18 18) u119 119)⟩,⟨(R u96 Z1546 96),(R (R Z3210 u110 110) u128 128),(R Z7007 u6 6),(R Z7791 u119 119)⟩⟩,⟨⟨(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108),(R (R Z2105 u9 9) u33 33),Z3848,(R (R (R Z7316 u18 18) u75 75) u119 119)⟩,⟨(R u85 Z1070 85),Z2646,(R (R Z6789 u4 4) u119 119),(R Z7492 u18 18)⟩,⟨Z1351,(R Z2994 u114 114),(R (R Z6925 u6 6) u75 75),(R Z7601 u119 119)⟩,⟨(R u96 Z1607 96),Z3390,(R (R Z7023 u6 6) u119 119),Z7817⟩⟩⟩,⟨⟨⟨Z174,Z1798,Z3555,(R Z7066 u75 75)⟩,⟨(R u111 Z765 111),Z2205,Z5306,(R Z7376 u75 75)⟩,⟨Z1167,(R u49 Z2693 49),(R (R Z6814 u4 4) u119 119),(R Z7533 u18 18)⟩,⟨(R Z1409 u75 75),Z3080,(R (R Z6956 u6 6) u18 18),(R Z7628 u119 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z1893 u5 5) u33 33),Z3668,(R Z7093 u18 18)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u111 Z2336 111),(R (R Z6723 u4 4) u6 6),(R Z7410 u18 18)⟩,⟨(R u96 Z1245 96),(R Z2809 u51 51),(R Z6855 u4 4),(R Z7550 u18 18)⟩,⟨(R u85 Z1497 85),(R Z3155 u117 117),(R Z6986 u6 6),Z7713⟩⟩,⟨⟨(R u10 (R u2 Z474 2) 10),Z1977,Z3793,(R Z7296 u75 75)⟩,⟨Z1019,(R u48 (R Z2471 u47 47) 48),(R (R Z6766 u4 4) u75 75),Z7458⟩,⟨(R Z1306 u81 81),(R u113 Z2937 113),(R (R Z6885 u6 6) u75 75),Z7579⟩,⟨(R u96 Z1556 96),(R u111 Z3256 111),(R Z7011 u6 6),Z7795⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z2113,Z3856,(R Z7321 u75 75)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z2651 u50 50) u51 51),(R (R Z6795 u4 4) u18 18),(R Z7496 u18 18)⟩,⟨(R Z1358 u74 74),Z2999,(R (R Z6929 u6 6) u75 75),Z7605⟩,⟨(R u96 Z1645 96),Z3428,(R (R Z7027 u6 6) u119 119),(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z1813 u97 97),Z3595,Z7073⟩,⟨(R u48 (R u32 Z787 32) 48),(R u111 Z2232 111),Z5697,(R Z7391 u75 75)⟩,⟨(R u85 Z1186 85),(R Z2756 u50 50),(R Z6832 u4 4),(R Z7537 u18 18)⟩,⟨(R u32 Z1432 32),(R (R Z3103 u108 108) u128 128),(R Z6962 u6 6),Z7699⟩⟩,⟨⟨(R Z352 u69 69),Z1899,Z3703,(R Z7103 u119 119)⟩,⟨Z979,Z2341,(R (R (R Z6727 u4 4) u6 6) u119 119),Z7416⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2841,(R Z6861 u4 4),(R Z7554 u18 18)⟩,⟨(R u85 Z1503 85),Z3163,(R Z6990 u6 6),Z7774⟩⟩,⟨⟨(R u10 (R Z482 u9 9) 10),Z1993,Z3816,(R Z7306 u75 75)⟩,⟨Z1025,(R u113 Z2603 113),(R (R Z6776 u4 4) u75 75),Z7472⟩,⟨(R u10 Z1323 10),(R (R Z2970 u50 50) u57 57),(R Z6896 u6 6),Z7583⟩,⟨(R u96 Z1560 96),Z3322,(R Z7015 u6 6),Z7801⟩⟩,⟨⟨(R Z665 u69 69),(R Z2131 u97 97),Z3869,(R Z7327 u75 75)⟩,⟨(R u85 Z1125 85),Z2663,(R (R Z6800 u4 4) u18 18),(R Z7500 u18 18)⟩,⟨Z1374,(R (R Z3023 u51 51) u57 57),(R Z6933 u6 6),Z7609⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3445,(R (R Z7031 u6 6) u119 119),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z3498,(R Z7036 u6 6)⟩,⟨(R Z695 u6 6),(R u10 Z2146 10),Z5235,(R Z7346 u75 75)⟩,⟨(R u85 Z1130 85),(R Z2677 u114 114),(R (R Z6805 u4 4) u18 18),(R Z7517 u18 18)⟩,⟨Z1390,Z3047,(R (R Z6948 u6 6) u18 18),(R Z7614 u119 119)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u98 Z1847 98),Z3645,(R Z7086 u18 18)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z2312,(R (R Z6713 u4 4) u6 6),(R Z7403 u18 18)⟩,⟨(R u96 Z1232 96),(R (R Z2781 u114 114) u117 117),(R Z6837 u4 4),(R (R Z7542 u18 18) u119 119)⟩,⟨(R u96 Z1451 96),Z3121,(R (R Z6967 u6 6) u119 119),Z7705⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R (R Z1923 u69 69) u97 97) u117 117),Z3764,Z7151⟩,⟨(R Z986 u81 81),(R u112 (R u111 Z2431 111) 112),(R (R Z6734 u4 4) u18 18),Z7438⟩,⟨Z1290,(R u113 Z2924 113),(R Z6871 u4 4),(R Z7560 u18 18)⟩,⟨Z1511,Z3202,(R Z7004 u6 6),Z7788⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R u111 Z2021 111),Z3825,(R (R Z7313 u18 18) u75 75)⟩,⟨Z1037,(R u113 Z2617 113),(R Z6782 u4 4),Z7486⟩,⟨Z1340,Z2988,(R (R Z6921 u6 6) u75 75),Z7598⟩,⟨(R u96 Z1602 96),Z3384,(R Z7020 u6 6),(R Z7813 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3505,(R Z7057 u75 75)⟩,⟨Z735,Z2197,Z5288,(R Z7371 u75 75)⟩,⟨Z1140,(R u49 Z2686 49),(R Z6811 u4 4),(R Z7521 u18 18)⟩,⟨Z1401,Z3051,(R (R Z6953 u6 6) u18 18),(R Z7623 u119 119)⟩⟩,⟨⟨Z300,(R (R Z1869 u104 104) u108 108),Z3663,(R Z7090 u18 18)⟩,⟨Z941,(R u111 Z2332 111),(R (R Z6718 u4 4) u6 6),(R (R Z7407 u18 18) u119 119)⟩,⟨(R u96 Z1241 96),Z2801,(R Z6851 u4 4),(R Z7546 u18 18)⟩,⟨Z1466,Z3141,(R Z6983 u6 6),Z7709⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z1960,Z3771,Z7172⟩,⟨Z1016,(R u112 (R u111 Z2435 111) 112),(R Z6746 u4 4),Z7443⟩,⟨(R Z1302 u81 81),(R u113 Z2933 113),(R (R Z6880 u4 4) u119 119),(R Z7564 u18 18)⟩,⟨(R u96 Z1547 96),Z3211,(R Z7008 u6 6),(R Z7792 u119 119)⟩⟩,⟨⟨(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3852,(R (R Z7317 u18 18) u75 75)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z2647,(R Z6790 u4 4),(R Z7493 u18 18)⟩,⟨(R Z1354 u74 74),(R Z2996 u114 114),(R (R Z6926 u6 6) u75 75),Z7602⟩,⟨(R u32 Z1642 32),Z3417,(R Z7024 u6 6),(R Z7829 u119 119)⟩⟩⟩,⟨⟨⟨Z186,Z1799,Z3559,(R Z7067 u75 75)⟩,⟨(R u111 Z766 111),Z2209,Z5572,(R Z7381 u75 75)⟩,⟨(R u85 Z1175 85),(R u49 Z2698 49),(R Z6815 u4 4),(R Z7534 u18 18)⟩,⟨(R Z1410 u75 75),Z3082,(R (R Z6957 u6 6) u18 18),(R Z7629 u119 119)⟩⟩,⟨⟨(R Z347 u69 69),(R (R Z1894 u5 5) u33 33),Z3697,(R Z7094 u18 18)⟩,⟨Z967,Z2338,(R (R Z6724 u4 4) u6 6),Z7412⟩,⟨(R u96 Z1247 96),(R Z2810 u51 51),(R Z6856 u4 4),(R Z7551 u18 18)⟩,⟨Z1499,(R Z3156 u117 117),(R Z6987 u6 6),(R Z7723 u119 119)⟩⟩,⟨⟨(R u10 Z475 10),Z1978,Z3794,(R Z7298 u75 75)⟩,⟨Z1022,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6768 u4 4) u75 75),Z7459⟩,⟨Z1307,(R u113 Z2939 113),(R (R Z6887 u6 6) u18 18),Z7580⟩,⟨(R u96 Z1557 96),(R (R Z3259 u119 119) u128 128),(R (R Z7012 u6 6) u119 119),Z7796⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z2116,Z3857,(R Z7323 u75 75)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z2652 u50 50) u51 51),(R (R Z6797 u4 4) u18 18),(R (R Z7497 u18 18) u119 119)⟩,⟨(R Z1359 u74 74),Z3018,(R (R Z6930 u6 6) u75 75),Z7606⟩,⟨(R u96 Z1648 96),Z3430,(R Z7028 u6 6),(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z1814 u97 97),Z3613,Z7075⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z2239 u75 75) u108 108),Z5827,(R (R Z7394 u75 75) u119 119)⟩,⟨(R u85 Z1188 85),(R Z2757 u50 50),(R Z6833 u4 4),(R Z7538 u18 18)⟩,⟨(R u96 Z1440 96),(R (R Z3104 u108 108) u128 128),(R Z6963 u6 6),Z7700⟩⟩,⟨⟨Z353,(R (R Z1918 u97 97) u117 117),Z3704,Z7120⟩,⟨Z980,(R Z2346 u110 110),(R (R Z6728 u4 4) u6 6),(R Z7419 u119 119)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z2887 u104 104) u119 119) u128 128),(R Z6862 u4 4),(R Z7555 u18 18)⟩,⟨(R u85 Z1506 85),Z3164,(R Z6991 u6 6),Z7775⟩⟩,⟨⟨Z522,Z1996,Z3820,(R (R Z7307 u18 18) u75 75)⟩,⟨Z1027,(R u113 Z2604 113),(R (R Z6777 u4 4) u75 75),Z7477⟩,⟨(R u10 Z1326 10),(R (R Z2971 u50 50) u57 57),(R Z6898 u6 6),(R Z7584 u119 119)⟩,⟨(R u32 Z1575 32),Z3324,(R Z7016 u6 6),Z7803⟩⟩,⟨⟨(R Z666 u69 69),(R Z2133 u97 97),Z3870,(R (R Z7328 u75 75) u119 119)⟩,⟨(R u85 Z1126 85),Z2672,(R (R Z6801 u4 4) u18 18),(R Z7513 u18 18)⟩,⟨Z1375,(R (R Z3025 u51 51) u57 57),(R Z6938 u6 6),Z7610⟩,⟨(R u98 Z1749 98),Z3446,(R (R Z7032 u6 6) u119 119),(R u98 Z1749 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z1765,Z3500,(R Z7053 u75 75)⟩,⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R u98 Z2170 98),Z5247,(R Z7364 u75 75)⟩,⟨(R u85 Z1131 85),(R Z2678 u114 114),(R Z6807 u4 4),(R (R Z7518 u18 18) u119 119)⟩,⟨Z1395,Z3048,(R (R Z6950 u6 6) u18 18),Z7616⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u98 Z1848 98),Z3647,(R Z7087 u18 18)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z2313,(R (R (R Z6715 u4 4) u6 6) u75 75),(R Z7404 u18 18)⟩,⟨(R u96 Z1235 96),(R (R Z2782 u114 114) u117 117),(R Z6838 u4 4),(R Z7543 u18 18)⟩,⟨(R u96 Z1452 96),(R Z3130 u57 57),(R Z6968 u6 6),Z7706⟩⟩,⟨⟨(R u65 Z449 65),Z1924,Z3765,(R Z7163 u119 119)⟩,⟨(R Z988 u81 81),(R u112 (R u111 Z2432 111) 112),(R Z6735 u4 4),Z7439⟩,⟨Z1296,(R u113 Z2927 113),(R Z6873 u4 4),(R (R Z7561 u18 18) u119 119)⟩,⟨(R u85 Z1512 85),(R (R Z3207 u110 110) u128 128),(R (R Z7005 u6 6) u119 119),Z7789⟩⟩,⟨⟨Z565,(R (R Z2026 u104 104) u119 119),Z3842,(R (R Z7314 u18 18) u75 75)⟩,⟨Z1040,(R Z2626 u119 119),(R Z6787 u4 4),Z7488⟩,⟨Z1342,Z2991,(R (R Z6923 u6 6) u75 75),Z7599⟩,⟨(R u96 Z1603 96),Z3385,(R Z7021 u6 6),(R Z7814 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3506,(R Z7060 u75 75)⟩,⟨(R Z748 u47 47),Z2203,Z5299,(R (R Z7373 u75 75) u119 119)⟩,⟨Z1147,(R u49 Z2687 49),(R Z6812 u4 4),(R Z7531 u18 18)⟩,⟨Z1404,Z3052,(R (R Z6954 u6 6) u18 18),Z7625⟩⟩,⟨⟨Z320,Z1871,Z3665,(R (R Z7091 u18 18) u119 119)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u111 Z2333 111),(R (R Z6720 u4 4) u6 6),(R Z7408 u18 18)⟩,⟨(R u96 Z1242 96),Z2807,(R (R Z6852 u4 4) u119 119),(R Z7547 u18 18)⟩,⟨Z1485,(R Z3152 u117 117),(R Z6984 u6 6),Z7710⟩⟩,⟨⟨(R u10 (R u2 Z470 2) 10),(R u98 Z1969 98),Z3773,(R (R Z7293 u18 18) u75 75)⟩,⟨Z1017,(R u112 (R u111 Z2436 111) 112),(R Z6747 u4 4),Z7454⟩,⟨(R Z1304 u81 81),(R u113 Z2934 113),(R Z6882 u4 4),(R Z7565 u18 18)⟩,⟨(R u96 Z1548 96),Z3222,(R Z7009 u6 6),(R Z7793 u119 119)⟩⟩,⟨⟨Z618,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3854,(R (R Z7318 u18 18) u75 75)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z2649 u50 50) u51 51),(R Z6791 u4 4),(R Z7494 u18 18)⟩,⟨(R Z1356 u74 74),(R Z2997 u114 114),(R (R Z6927 u6 6) u75 75),Z7603⟩,⟨(R u96 Z1643 96),Z3424,(R Z7025 u6 6),(R Z7844 u119 119)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z1800,Z3560,(R Z7068 u18 18)⟩,⟨(R u111 Z770 111),(R u111 Z2226 111),Z5626,(R (R Z7388 u75 75) u119 119)⟩,⟨(R u85 Z1177 85),Z2734,(R Z6816 u4 4),(R (R Z7535 u18 18) u119 119)⟩,⟨(R Z1411 u75 75),Z3087,(R (R Z6958 u6 6) u18 18),Z7632⟩⟩,⟨⟨(R Z348 u69 69),(R (R Z1896 u5 5) u33 33),Z3699,Z7098⟩,⟨Z968,Z2339,(R (R Z6725 u4 4) u6 6),Z7414⟩,⟨Z1254,(R Z2813 u51 51),(R Z6858 u4 4),(R Z7552 u18 18)⟩,⟨(R u85 Z1500 85),(R Z3157 u117 117),(R (R Z6988 u6 6) u119 119),(R Z7729 u119 119)⟩⟩,⟨⟨(R u10 (R u2 Z476 2) 10),Z1989,Z3810,(R (R Z7303 u75 75) u119 119)⟩,⟨Z1023,(R u113 Z2512 113),(R (R Z6770 u4 4) u75 75),Z7460⟩,⟨(R u10 Z1313 10),(R (R Z2967 u50 50) u57 57),(R Z6888 u6 6),Z7581⟩,⟨(R u96 Z1558 96),Z3318,(R Z7013 u6 6),Z7798⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z2119,Z3866,(R Z7325 u75 75)⟩,⟨Z1095,Z2661,(R (R Z6798 u4 4) u18 18),(R Z7498 u18 18)⟩,⟨Z1360,(R (R Z3020 u51 51) u57 57),(R (R Z6931 u6 6) u75 75),Z7607⟩,⟨(R u96 Z1649 96),Z3437,(R Z7029 u6 6),(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z1815 u97 97),Z3619,Z7080⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2261 48),Z5856,(R Z7398 u18 18)⟩,⟨Z1191,(R Z2759 u50 50),(R Z6834 u4 4),(R Z7539 u18 18)⟩,⟨(R u96 Z1444 96),Z3105,(R Z6964 u6 6),(R Z7701 u119 119)⟩⟩,⟨⟨Z380,(R (R Z1919 u69 69) u97 97),Z3706,Z7127⟩,⟨(R Z983 u81 81),(R u112 (R u111 Z2428 111) 112),(R (R Z6729 u4 4) u6 6),Z7421⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R Z6865 u4 4) u119 119),(R Z7556 u18 18)⟩,⟨(R u85 Z1507 85),Z3176,(R Z7001 u6 6),Z7780⟩⟩,⟨⟨Z531,(R u111 Z2014 111),Z3821,(R (R Z7309 u18 18) u75 75)⟩,⟨Z1029,(R u113 Z2605 113),(R (R Z6778 u4 4) u75 75),(R Z7479 u119 119)⟩,⟨Z1335,Z2975,(R Z6900 u6 6),Z7586⟩,⟨(R u96 Z1599 96),Z3326,(R Z7017 u6 6),(R Z7808 u119 119)⟩⟩,⟨⟨(R Z668 u69 69),(R Z2134 u97 97),Z3871,(R Z7329 u75 75)⟩,⟨(R u85 Z1127 85),Z2674,(R (R (R Z6802 u4 4) u18 18) u119 119),(R Z7514 u18 18)⟩,⟨Z1376,Z3030,(R (R Z6942 u6 6) u119 119),Z7611⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z3447,(R (R Z7033 u6 6) u119 119),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19388 ok19388)
