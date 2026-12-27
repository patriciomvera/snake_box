import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s11877 : Store4 := (node (node (node (node (node (lf 2113540) (lf 1450145) (lf 3490065) (lf 88520752660502)) (node (lf 46732801155093) (lf 13893165199) (lf 3252619) (lf 882780298319020040)) (node (lf 1315079681179164676) (lf 6241869901) (lf 116558836432926) (lf 84665214222362)) (node (lf 12685058197) (lf 111225898279994892218925104) (lf 136355548954736) (lf 12685058197))) (node (node (lf 92369178460297) (lf 1646665) (lf 3326245) (lf 111061479538724)) (node (lf 117659959230615) (lf 16174948553) (lf 83572547584016) (lf 666609713080860684)) (node (lf 127555698237576) (lf 6376087631) (lf 95669054717996) (lf 108856349114406)) (node (lf 16711622837) (lf 2031798) (lf 7895981166252251250712) (lf 16711622837))) (node (node (lf 94568470151309) (lf 120410416455883) (lf 3506497) (lf 630578717038575624)) (node (lf 119857371906203) (lf 1745093) (lf 86871619387416) (lf 882782497342308364)) (node (lf 129754989985965) (lf 1810593) (lf 100067638165556) (lf 129754989985965)) (node (lf 12685107357) (lf 14020102025498287898684) (lf 7527109346167288709164) (lf 12685107357))) (node (node (lf 927837191354318991) (lf 130306155323533) (lf 3408207) (lf 7231790284410349322248)) (node (lf 86441664369572614550765582) (lf 14564384981) (lf 92369446043676) (lf 1062927584633110542)) (node (lf 11879702673) (lf 62129722466349) (lf 136352864600136) (lf 11879702673)) (node (lf 12819292335) (lf 3227907) (lf 88520081621004) (lf 12819292335)))) (node (node (node (lf 4630585349) (lf 1459208065542299652) (lf 3408153) (lf 891801246972297238)) (node (lf 99516339658901) (lf 5436465169) (lf 3187075) (lf 74770146476040)) (node (lf 161631833489447) (lf 8389369885) (lf 95668786282536) (lf 108856349114404)) (node (lf 30239992635415) (lf 16174948529) (lf 6420169578360718196752) (lf 30239992635415))) (node (node (lf 1155085) (lf 57729259970569) (lf 3522857) (lf 107762944606250)) (node (lf 7969822190145161576596) (lf 1753300) (lf 94567664025616) (lf 7231790286609372577804)) (node (lf 163831125229611) (lf 14967070935) (lf 112161729380396) (lf 1044942872669356070)) (node (lf 12685107355) (lf 2040041) (lf 7526983236581629083676) (lf 12685107355))) (node (node (lf 918828892453732493) (lf 1679437) (lf 3293509) (lf 7231754255613330292744)) (node (lf 85835946946058649289785356) (lf 1761367) (lf 98966247473176) (lf 1062926485121548300)) (node (lf 25841409253391) (lf 1908841) (lf 116560312827956) (lf 25841409253391)) (node (lf 16980091061) (lf 210015311880254) (lf 630578723279699976) (lf 16980091061))) (node (node (lf 82209907429036952849072140) (lf 8117504253868195217548) (lf 3391835) (lf 675614713446580232)) (node (lf 8191210140627843104910) (lf 14564368537) (lf 109961632350236) (lf 81367216193556)) (node (lf 16174686381) (lf 132507057627309) (lf 116561923440716) (lf 16174686381)) (node (lf 96718788214909369626001440) (lf 3326211) (lf 1062938032141598732) (lf 96718788214909369626001440)))) (node (node (node (lf 2483200005) (lf 14228750533) (lf 3391773) (lf 1062938032812687382)) (node (lf 116560313385109) (lf 7583965201) (lf 3416479) (lf 1044909887320375304)) (node (lf 57727112241189) (lf 14832853149) (lf 109962437656616) (lf 1044942872669356068)) (node (lf 3825655833) (lf 16711852213) (lf 6420241635954756255760) (lf 3825655833))) (node (node (lf 42334217707533) (lf 128106595131529) (lf 3326251) (lf 107762944606258)) (node (lf 32437673631771) (lf 48933972254741) (lf 102264245534736) (lf 882782497342259212)) (node (lf 59926403964965) (lf 14967038111) (lf 131952938975276) (lf 1062960569982205994)) (node (lf 4094124077) (lf 16980336827) (lf 7527055294175667142684) (lf 4094124077))) (node (node (lf 43433863553039) (lf 59928551710733) (lf 3342663) (lf 639585916695986184)) (node (lf 86322065875085) (lf 1761479) (lf 112160387203096) (lf 78068144439310)) (node (lf 1450033) (lf 66527500509225) (lf 109963377180726) (lf 1450033)) (node (lf 1564735) (lf 1056889) (lf 882794046778015752) (lf 1564735))) (node (node (lf 114908697043081) (lf 8707854109071898083468) (lf 3514795) (lf 74769609555976)) (node (lf 270365) (lf 1810651) (lf 117658213859356) (lf 1044916484390043668)) (node (lf 32439284441139) (lf 131957301805228) (lf 138552290541646) (lf 32439284441139)) (node (lf 1564833) (lf 3514795) (lf 882794047180668942) (lf 1564833)))) (node (node (node (lf 22541666230281) (lf 179226167328839) (lf 3178789) (lf 1062938033081122842)) (node (lf 100615985504407) (lf 14027448465) (lf 3359103) (lf 8707908112678497615880)) (node (lf 128105521160329) (lf 14832738461) (lf 117659019165736) (lf 1062960569982205988)) (node (lf 12416639157) (lf 16644735156) (lf 7600977371862391160848) (lf 12416639157))) (node (node (lf 9887797121271134789636) (lf 50033081294923) (lf 3375425) (lf 909835987185123398)) (node (lf 102815008792731) (lf 1531274456545656852) (lf 116557896908816) (lf 76968632827916)) (node (lf 59927477723149) (lf 106390194915959185433296928) (lf 112161863598126) (lf 59927477723149)) (node (lf 8389107757) (lf 1786042) (lf 7600977379558972555294) (lf 8389107757))) (node (node (lf 113811198713999) (lf 114912724082829) (lf 3260747) (lf 666607514057605128)) (node (lf 1302559) (lf 5973385289) (lf 131951596797976) (lf 1062927584633061390)) (node (lf 7583703081) (lf 131957033337000) (lf 112162668904506) (lf 7583703081)) (node (lf 8523341855) (lf 2105585) (lf 725162012774154252) (lf 8523341855))) (node (node (lf 7674638256168252833928) (lf 14027448523) (lf 3457393) (lf 909801896485879816)) (node (lf 1319069) (lf 1794251) (lf 95668115193886) (lf 8560172037099036901396)) (node (lf 1378133375436881971) (lf 1966254) (lf 136353669906516) (lf 1378133375436881971)) (node (lf 2105533) (lf 3244303) (lf 88520618442772) (lf 2105533))))) (node (node (node (node (lf 872488965) (lf 9445588753034933305504) (lf 3293461) (lf 88520752676886)) (node (lf 46732801187861) (lf 14966972559) (lf 3424633) (lf 891787497707978760)) (node (lf 1315079681447600132) (lf 6241869853) (lf 119857371365406) (lf 2818883620)) (node (lf 103366442524820) (lf 16175177961) (lf 16644030584) (lf 103366442524820))) (node (node (lf 109961364504713) (lf 57729259987013) (lf 3162407) (lf 10804871206)) (node (lf 1253401) (lf 14027399313) (lf 85771570872336) (lf 666609713215078412)) (node (lf 32438747504683) (lf 8523604047) (lf 98967589650476) (lf 111055640805414)) (node (lf 16711622809) (lf 16644751542) (lf 7896134288639582126104) (lf 16711622809))) (node (node (lf 112160656195725) (lf 13826097355) (lf 3522881) (lf 630578717172793352)) (node (lf 119859250954395) (lf 1745045) (lf 92369177608216) (lf 891789696731267084)) (node (lf 129754184654988) (lf 1777873) (lf 109963242962996) (lf 129754184654988)) (node (lf 16980091067) (lf 2072813) (lf 9298122900026426048596) (lf 16980091067))) (node (node (lf 113261375897743) (lf 130305886822541) (lf 3457359) (lf 8559955857719852957704)) (node (lf 122606218076311) (lf 14564384969) (lf 94568469331996) (lf 8707908115977032499214)) (node (lf 16174686383) (lf 1639378441399271468) (lf 138551887888456) (lf 16174686383)) (node (lf 12819292319) (lf 3252619) (lf 88520081686540) (lf 12819292319)))) (node (node (node (lf 1409392645) (lf 1459212463857246212) (lf 3424537) (lf 909815645481811990)) (node (lf 117110136348821) (lf 5436448841) (lf 3219847) (lf 882780298319052808)) (node (lf 161631833538599) (lf 14832853205) (lf 98967321215016) (lf 111055640805412)) (node (lf 104465954168982) (lf 9445818463007429755056) (lf 7600761199080276983824) (lf 104465954168982))) (node (node (lf 15944059559941) (lf 110514274869385) (lf 3162411) (lf 108862456250410)) (node (lf 7969822190145161576584) (lf 1786068) (lf 95667175669776) (lf 8707529812508821061644)) (node (lf 1417261) (lf 14967070927) (lf 113261241024556) (lf 1062977062656868390)) (node (lf 12819325083) (lf 2040025) (lf 7600770212876601507868) (lf 12819325083))) (node (node (lf 1171471) (lf 44535388921925) (lf 3342661) (lf 8559919828922833928200)) (node (lf 85837127663781805736280084) (lf 1777879) (lf 100065759117336) (lf 8707754992490189996044)) (node (lf 11879702671) (lf 66528037642313) (lf 117659824472116) (lf 11879702671)) (node (lf 12684992669) (lf 1720445434923302974) (lf 666607520298729480) (lf 12684992669))) (node (node (lf 82209907429036952849055752) (lf 8707800064226900869260) (lf 3318163) (lf 8559964864919107715080)) (node (lf 8191210140627843072142) (lf 16711884953) (lf 112160655638556) (lf 1044916484390027284)) (node (lf 11879653521) (lf 139104127393965) (lf 131955086458956) (lf 11879653521)) (node (lf 1564861) (lf 3350935) (lf 725162012908371982) (lf 1564861)))) (node (node (node (lf 4630683653) (lf 47834058006599) (lf 3490077) (lf 88521021145114)) (node (lf 116560313417877) (lf 14027448525) (lf 3441021) (lf 8560172030501967134728)) (node (lf 57727112241161) (lf 14832804045) (lf 112161460944936) (lf 1062957271447273508)) (node (lf 3825639449) (lf 16980287669) (lf 6862963493724590800912) (lf 3825639449))) (node (node (lf 42334217805837) (lf 8560226109437932765320) (lf 3277107) (lf 891820489163980868)) (node (lf 50029859676187) (lf 51132995510293) (lf 109960827043856) (lf 891789696731217932)) (node (lf 59927477723179) (lf 778329) (lf 136350985551916) (lf 59927477723179)) (node (lf 4094074925) (lf 2064602) (lf 7600842270470639566876) (lf 4094074925))) (node (node (lf 43433863667727) (lf 59928551661581) (lf 3162443) (lf 8559928836122088685576)) (node (lf 8117288054694580748428) (lf 1761431) (lf 113259898847256) (lf 882783596853886990)) (node (lf 3288719405) (lf 136905372803241) (lf 136351656640566) (lf 3288719405)) (node (lf 4228341815) (lf 1056881) (lf 909815644542287880) (lf 4228341815))) (node (node (lf 7674566190327676371080) (lf 1695823) (lf 3539297) (lf 74770146426888)) (node (lf 270361) (lf 1827035) (lf 131951865233436) (lf 81367216242708)) (node (lf 3691421747) (lf 138554371571884) (lf 13825458254) (lf 3691421747)) (node (lf 1548473) (lf 3547567) (lf 909815644944941070) (lf 1548473)))) (node (node (node (lf 40133852274697) (lf 13826064583) (lf 3227941) (lf 10804838436)) (node (lf 118208171548823) (lf 14027432137) (lf 3383707) (lf 639588115316588556)) (node (lf 101166882300040) (lf 16980353181) (lf 119858042454056) (lf 1062977062656868388)) (node (lf 12416639145) (lf 16913170612) (lf 7526974227183351070744) (lf 12416639145))) (node (node (lf 95118293082253) (lf 1486237360290627659) (lf 3408193) (lf 1044946175029739594)) (node (lf 120407194837147) (lf 12544200349672429617172) (lf 119856431841296) (lf 1044912086343532556)) (node (lf 130304007577741) (lf 1827033) (lf 113261375242286) (lf 130304007577741)) (node (lf 8389107741) (lf 2072701) (lf 7896161313535881281566) (lf 8389107741))) (node (node (lf 95668115996815) (lf 112713566560397) (lf 3293515) (lf 666607514191822856)) (node (lf 34636696870935) (lf 5973385241) (lf 136349643374616) (lf 1044913185855160334)) (node (lf 7583703057) (lf 136355079848104) (lf 112163608428616) (lf 7583703057)) (node (lf 12819325111) (lf 3162371) (lf 725164211797442572) (lf 12819325111))) (node (node (lf 1220629) (lf 14027448519) (lf 3482023) (lf 1044909887320260616)) (node (lf 1319065) (lf 14698504347) (lf 109961766567966) (lf 82465922514966)) (node (lf 1482805) (lf 16107815086) (lf 14228111444) (lf 1482805)) (node (lf 1515697) (lf 3408145) (lf 88520618491924) (lf 1515697))))) (node (node (node (node (lf 1409359877) (lf 1613893) (lf 3326229) (lf 88520752709654)) (node (lf 10182981059645284720644) (lf 1712209) (lf 3449251) (lf 909801896485896200)) (node (lf 30239724216359) (lf 6241820749) (lf 136350046027806) (lf 107756703236132)) (node (lf 1499191) (lf 16175177937) (lf 7895891089861657165840) (lf 1499191))) (node (node (lf 109962438246537) (lf 40136939708425) (lf 3309863) (lf 17247322150)) (node (lf 31337759301653) (lf 16174948497) (lf 86871082516496) (lf 666609713483513868)) (node (lf 163830319906859) (lf 6375989279) (lf 100067101294636) (lf 127550328487974)) (node (lf 1531963) (lf 1753270) (lf 1116976278928293912) (lf 1531963))) (node (node (lf 112161729937549) (lf 14631403723) (lf 3178821) (lf 630578717441228808)) (node (lf 1286173) (lf 14564368533) (lf 94568200896536) (lf 909804095509184524)) (node (lf 129754989961356) (lf 1712289) (lf 112162266251316) (lf 129754989961356)) (node (lf 12685058221) (lf 2072765) (lf 963886876946251860) (lf 12685058221))) (node (node (lf 9346855575561) (lf 130306960629901) (lf 3391829) (lf 8707529810309797806088)) (node (lf 8191075032088930599054) (lf 16711885015) (lf 98966515908636) (lf 81366410887188)) (node (lf 11879686313) (lf 139104396091597) (lf 13422805064) (lf 11879686313)) (node (lf 12819226783) (lf 3293443) (lf 882794047046451212) (lf 12819226783)))) (node (node (node (lf 2483134469) (lf 13691846853) (lf 3490073) (lf 1044923634303172630)) (node (lf 98966516727957) (lf 7583965257) (lf 3375485) (lf 891787497708011528)) (node (lf 1384489) (lf 14832853197) (lf 100066832859176) (lf 127550328487972)) (node (lf 3825655861) (lf 16980582613) (lf 6346391609265000529936) (lf 3825655861))) (node (node (lf 24740957921293) (lf 128106595147913) (lf 3244331) (lf 111061479538730)) (node (lf 7969822190145161560200) (lf 1786070) (lf 98965710602256) (lf 8707556834106585333772)) (node (lf 59926672416811) (lf 14967070879) (lf 116559775957036) (lf 1062957271447273514)) (node (lf 104466222637210) (lf 2039993) (lf 6862963500321660567580) (lf 104466222637210))) (node (node (lf 25840603766799) (lf 59928551710789) (lf 3211591) (lf 8707493781512778776584)) (node (lf 85837127663781805736280076) (lf 14564384919) (lf 102264782405656) (lf 8707773006888699510796)) (node (lf 12819226767) (lf 66528037642281) (lf 119858847760436) (lf 12819226767)) (node (lf 16980091053) (lf 1056895) (lf 725162012505718792) (lf 16980091053))) (node (node (lf 114908697059469) (lf 8707854109071898132620) (lf 3408225) (lf 8559982879317617229832)) (node (lf 1318945) (lf 1794139) (lf 113260167282716) (lf 1062930883167944724)) (node (lf 16174686377) (lf 138554573168844) (lf 136353133035596) (lf 16174686377)) (node (lf 1564857) (lf 3449251) (lf 88520215789582) (lf 1564857)))) (node (node (node (lf 4630814725) (lf 179225630408775) (lf 3473695) (lf 882794047985975322)) (node (lf 954862087519273109) (lf 14027448521) (lf 3473789) (lf 8560181037701221892104)) (node (lf 57727112224777) (lf 16980353237) (lf 113260972589096) (lf 1044943972181000228)) (node (lf 3825541145) (lf 16913465556) (lf 7600833256674315042832) (lf 3825541145))) (node (node (lf 9887797112474236461060) (lf 8560262138234951729288) (lf 3309875) (lf 909834887673495620)) (node (lf 50031738724379) (lf 12544200349672429617172) (lf 112159850332176) (lf 909804095509135372)) (node (lf 59926403964941) (lf 761945) (lf 138550008840236) (lf 59926403964941)) (node (lf 4094074909) (lf 2064570) (lf 6420241643651337650206) (lf 4094074909))) (node (node (lf 1216014783430770703) (lf 100344827939109294114897932) (lf 3195211) (lf 8707502788712033533960)) (node (lf 8117414157133615939732) (lf 14967038103) (lf 116558433779736) (lf 891790796242845710)) (node (lf 3288702993) (lf 136355549880520) (lf 12214845494) (lf 3288702993)) (node (lf 4228309039) (lf 2105597) (lf 725160913262510092) (lf 4228309039))) (node (node (lf 7674638256168252850316) (lf 43435743043599) (lf 3244397) (lf 882780298319003656)) (node (lf 270353) (lf 14967070923) (lf 10470015004) (lf 1062930883167993876)) (node (lf 3959857203) (lf 16174932143) (lf 117661971955796) (lf 3959857203)) (node (lf 1548465) (lf 3178765) (lf 1062938032275816462) (lf 1548465)))) (node (node (node (lf 40134926016521) (lf 14362935495) (lf 3260709) (lf 10804871204)) (node (lf 118209782210711) (lf 16174948557) (lf 3441023) (lf 639588115719241740)) (node (lf 127555698294953) (lf 9298154428528259072156) (lf 131952670539816) (lf 3355787302)) (node (lf 12416639129) (lf 16711868599) (lf 7895918115857467949080) (lf 12416639129))) (node (node (lf 112710479126669) (lf 181424653697099) (lf 3440961) (lf 1062960573539254346)) (node (lf 120409073885339) (lf 1777877) (lf 131951059927056) (lf 1062926485121449996)) (node (lf 130304812884109) (lf 1827025) (lf 116559910174766) (lf 130304812884109)) (node (lf 12685107381) (lf 1711438235534458972) (lf 1116985075021316136) (lf 12685107381))) (node (node (lf 113260302041231) (lf 121509793849485) (lf 3342667) (lf 666607514460258312)) (node (lf 52228882915351) (lf 5973286937) (lf 138548666662936) (lf 909805195020812302)) (node (lf 11879702701) (lf 1941613) (lf 113263120072776) (lf 11879702701)) (node (lf 12819325103) (lf 3195139) (lf 88520081571852) (lf 12819325103))) (node (node (lf 29139004497941) (lf 14027448463) (lf 3506545) (lf 74769609572360)) (node (lf 1319057) (lf 1794203) (lf 112160789856286) (lf 1044917583901655062)) (node (lf 29140480991253) (lf 1687726) (lf 138552827412566) (lf 29140480991253)) (node (lf 1515681) (lf 3440913) (lf 909815645347594260) (lf 1515681))))) (node (node (node (node (lf 2483101701) (lf 46734412161093) (lf 3375385) (lf 882794047717539862)) (node (lf 10182981059645553156100) (lf 5436465229) (lf 3506553) (lf 1044909887320277000)) (node (lf 161631296618535) (lf 8389369941) (lf 94569274638376) (lf 127550328455204)) (node (lf 34638307680295) (lf 16175145169) (lf 5829873768000938803216) (lf 34638307680295))) (node (node (lf 109962438312073) (lf 57729259986953) (lf 3326247) (lf 111061479538726)) (node (lf 84628054252200188107194376) (lf 14698602709) (lf 92368640737296) (lf 666609714020384780)) (node (lf 163831125213227) (lf 8523603999) (lf 109962706092076) (lf 129749620178982)) (node (lf 32439015923739) (lf 13872528070709319761976) (lf 6346391615862070296604) (lf 32439015923739))) (node (node (lf 112161730035853) (lf 14631420107) (lf 3227973) (lf 630578717978099720)) (node (lf 15944730714125) (lf 14295802005) (lf 95667712540696) (lf 1062926485121482764)) (node (lf 1433647) (lf 9445732885817342951584) (lf 113261777895476) (lf 1433647)) (node (lf 12685058205) (lf 16980484285) (lf 10805583914) (lf 12685058205))) (node (node (lf 82209907356971112272592904) (lf 8707854109071898132676) (lf 3424597) (lf 675614713312362504)) (node (lf 8191210140627843104918) (lf 14564384921) (lf 100066027552796) (lf 81366679322644)) (node (lf 11879686289) (lf 139104396091565) (lf 113263388508236) (lf 11879686289)) (node (lf 1056831) (lf 3318163) (lf 909815644810723340) (lf 1056831)))) (node (node (node (lf 4630618117) (lf 14228717765) (lf 3277083) (lf 1157552657650221078)) (node (lf 116558702772373) (lf 5436416017) (lf 3391869) (lf 1044909887320309768)) (node (lf 22542605918217) (lf 16980353243) (lf 102265856147496) (lf 129749620178980)) (node (lf 3825655849) (lf 16980582581) (lf 7526983229984559317008) (lf 3825655849))) (node (node (lf 42333143965709) (lf 114912455598217) (lf 3309867) (lf 129753177489450)) (node (lf 1269787) (lf 1744981) (lf 100065222246416) (lf 76968632811532)) (node (lf 24741897609229) (lf 14967038159) (lf 117659287601196) (lf 1062958370958917674)) (node (lf 4094124085) (lf 16711884985) (lf 7527046286976412385308) (lf 4094124085))) (node (node (lf 43432789811215) (lf 42336231399437) (lf 3227975) (lf 639585916293333000)) (node (lf 85837127663781805736230924) (lf 1827031) (lf 109961363914776) (lf 78067876003854)) (node (lf 104465417232526) (lf 62129453998121) (lf 131953475846196) (lf 104465417232526)) (node (lf 16980091037) (lf 1056893) (lf 88519813185544) (lf 16980091037))) (node (node (lf 97316510998665) (lf 8707854107422429315212) (lf 3473761) (lf 74769341120520)) (node (lf 270367) (lf 12765570287955624935450) (lf 116558702215196) (lf 81366679339028)) (node (lf 16174686353) (lf 138554573168812) (lf 13691240524) (lf 16174686353)) (node (lf 1564849) (lf 3482023) (lf 88520215838734) (lf 1564849)))) (node (node (node (lf 1122313) (lf 179226167279687) (lf 3490079) (lf 909815645750247450)) (node (lf 30238650343447) (lf 16174948559) (lf 3506557) (lf 8560199052099731406856)) (node (lf 89464347826477860678582280) (lf 16980353229) (lf 116559507521576) (lf 1062958370958917668)) (node (lf 8120639513) (lf 16913465524) (lf 7527055287578597376016) (lf 8120639513))) (node (node (lf 9887797121270329483268) (lf 1663051) (lf 3350935) (lf 1062957275004371012)) (node (lf 1270064576834273307) (lf 1531274456747122708) (lf 113259361976336) (lf 1062926485121433612)) (node (lf 59926403915789) (lf 729169) (lf 109962840309806) (lf 59926403915789)) (node (lf 4094009373) (lf 16913219770) (lf 7527046288075924013086) (lf 4094009373))) (node (node (lf 96217938927759) (lf 130306155323595) (lf 3244363) (lf 5682263782215928414216)) (node (lf 8117414157133615939724) (lf 1777753) (lf 117657945423896) (lf 1044913185855143950)) (node (lf 3288670225) (lf 136355549880488) (lf 109963645616186) (lf 3288670225)) (node (lf 4228309023) (lf 2105593) (lf 666609719321985036) (lf 4228309023))) (node (node (lf 7674638256168252850312) (lf 12322848423588720623630) (lf 3285391) (lf 891787497707962376)) (node (lf 1319071) (lf 14967070875) (lf 94568603549726) (lf 7305793440084505690132)) (node (lf 3959873587) (lf 1966286) (lf 131955623329876) (lf 3959873587)) (node (lf 1548449) (lf 3244301) (lf 725162013311025172) (lf 1548449)))) (node (node (node (lf 40134926082057) (lf 14362984647) (lf 3309861) (lf 107762944606244)) (node (lf 117658348617879) (lf 14027432081) (lf 3506559) (lf 8707502790911056789516)) (node (lf 127555161366664) (lf 1826911) (lf 136350717116456) (lf 107756703268902)) (node (lf 12416622761) (lf 2031830) (lf 7822176175558769311768) (lf 12416622761))) (node (node (lf 112711552868493) (lf 181425459003467) (lf 3473729) (lf 5460866824533992112136)) (node (lf 120409073901723) (lf 1810645) (lf 85772107743256) (lf 76969169731596)) (node (lf 103365905588364) (lf 1810641) (lf 136351119769646) (lf 103365905588364)) (node (lf 12685107373) (lf 1711438235534327868) (lf 7527055302971760164908) (lf 12685107373))) (node (node (lf 113261375783055) (lf 130305886871693) (lf 3391821) (lf 666607514997129224)) (node (lf 86441664369572614550798350) (lf 8120901657) (lf 10201579544) (lf 1044913185855193102)) (node (lf 11879702697) (lf 68727060930605) (lf 131954818023496) (lf 11879702697)) (node (lf 12819325087) (lf 3219847) (lf 141296639705100) (lf 12819325087))) (node (node (lf 46731190542357) (lf 13893197967) (lf 3539313) (lf 74770146443272)) (node (lf 1315075283132653572) (lf 14698504347) (lf 113260301500446) (lf 1044917583901671446)) (node (lf 12416622741) (lf 13577380161132188794928) (lf 14630764634) (lf 12416622741)) (node (lf 2105529) (lf 3457297) (lf 725164212468531222) (lf 2105529))))))
set_option maxRecDepth 524288 in
private def p11877 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfda08bc11707e611fa10ac727026e1ae202ac05504290406008817d020106260d38131083104260c48108859b0b341cf4441844619ea07fc0230042088408680fe847708ec223441b82c2080a132c265068d05be0b4816f00890d8e0e281408457088c115425d82060d8c220841a84b3096412e473583820352123c2470e9e1cd209ec16100ed04ee09e813b04050c4e185831304891ce617c85c10e72091a200c45d047d097612e834687db058c0a743818256011a04bc0f3012d0a4607a83ec832b03d40ca41af83a606ba0fdc2dd070104860ad8290823f04840fd811e878304d4092430986120f02067c309019d087e0f1821e8153068c054437f83de07ec0c54291852201a4200837e87b705740a741af835e06341ed446583f607d40c14409832e0e9a15dc0a70576119420443ed82b60a441f6475783160e921bfc15b06fd07a607e80f9008106560ca81e88eab0ea41aa4753829210da205c14700b50ba6193849083d300640ab840b014d03861f783da812f025c0c881e901c102b617480ac843f027419880e6843b087414a821e883310640934751838a060a3a7c2450526091a3a6c3c3076d1d2e0a185288e730a4c23682ad0e720aaa3a4c0fd01f2010a315c0fd01ee0172215c10f01fd08ee215823a881b18ac11285ce8817102c2064747864e076406f414584e6017204ac2af02f602520a1c14303ea05123a2c02700420b8c15183468e870a940124741880a112a39fc37706fa1cf60b1838a867f0ca439e426f86260d1a135c26f067e09aa39ec2e308ad039619880e48e730b8439ac32f068d183e1bb805906f1183617581a3015902a617580a88b830be4122446d861a0c4c15541f983f211b2235c1f908d506a60fc81a888af07e422b443d83f210f21a3c1f9068d080e0fc82028b5b0bf406040b18b8216bc05885b6816702cc2d74443809e013421b41bb876602fc1da40cd83760c240668413092e0efa052c0a5088506160c283a0816702cc2db45998492011a2cbc0d10125164e00d83fc8b1f09d41ef449183b20f2a224c111020d03fe00a80fe886f10dc11e41098222042220fc4490802107a069c0d301ae071c048448585fa0aaa226c44d042910ee307860d040510b6216843a87cf0f9c093448183be06b223dc2fd055911de14e838a88eb0004222873688e70dec0b7805e88e304d401b4437886e1172237c231041d11b6107821105560aa417182f308ad0fde1fb820a88d70bc4179834682ff05fc1cc443787d604920f4c41703d10ce6231833887ef111400041ab84ea1cf411e41a9835206ac10143dd80ca000c1f083f7006d08ae1ee8735042d03c61158022819303c40644381851e0e0212ac30504a90f061e783c0819f03c406743a787a20e9a066c0f10199032e07880ca87930f341e4406781ea019a035c0f500d501a607a8068814f03cc05343bf879e0efa1dec3cf07790dfe1e9837e882f11c420b43e9886e0fa2202c4370809100e235840288c711ec2314467890a119a234c49108d1117e248845e881f11dc2074441890211d21fbc48107ed0ce62378338887f11b419c41e9888207a21edc43f03d100061ed800087d30fa400043dd87ba000206fc0ef01bd038607780e082b30a340ac442981f610a220fc0f5083d11261e9844880f303f403c407381fa01ca03bc0fd00ed035607c80d480eb03f403a40d381f2034a06bc0f901ad03ae07b80ea81cf03dc07340ad81f602b2054c0fb0151039607b80e481d303dc074423581fa08d2221c1e9067211cc2214209802a0822245c01504151136000844d09160f72247c5ad005e164a23ec5970b32014c2c743818036055401683fc82b30f4c0ac834f070108d6152816f00ed08ce11983430469115e14d830d068d0f060dd83c0887b0b8c1978295068d0956103828b04a910a617380a884b7096c021440188fa11c4200441f82b60a4403442c7858e083a209c47108250fb622b8380856f0fb423382b688171214205440d887a07a21fec0f3014e01ac205848507f90ffe238840c819f06ec06743ef87de0ffa104c20b083e040207fc209083e03fa045c08b03050fce1f984288893056c1488380885b1244247442188961084081441f883e11ac2244427884e10b410b462582ca046a2dec1fb03da053a1ecc1bd03590e2e1ec838a887710ec0f44439887207a22d2c3cd07a21692239c3f308e5120e1e683d10b7910461f6848287e30ce4208849108d903261f880c8856b0ce415a846d08cb1244232449b83d20f2c21cc4390933126c24c45df858e023a244c5df0bba080a23cc2c3011d0fc620981e907e2110222dc6230c4a080a227c1db03590fe611e845b024d02ae07d80aa80ab0154227848107f1115616182aa87bf085422683df08aa08f21e5c3cd0795115e0f4847908f610fa094c3e702510f861f080008863041c08081ff08450fae1f5843087cf10bc1f2c00107ce0f9210cc427043210b61f584508857120422b43e3885a03fc1f1841a88430fac2104419820607fc21543d780021ce408143d5818e002c04341ff891210620fcc3d707aa07fc0fc83970e7e060a1fac48907e91cfe1eb83d505860e52219c4770865116e217846b08b51cf610c873508a91cee11f820b08a6111624484448e73106424483da8e6f0934105473589161132399c4810859) (ReplayFast.packedGroup 6 0xde12b81030bb20a6c01b8039825e181201bc2570c060a6c12d85eb028a17fc12b81030bb208dc0fe80fd03ee08040f880fb07ca00041ee842507ea173401c803701e2031c30485f7058e0884118844d08760144224414584ae0514136860a84b7095c0a2860b04fe18aa11bc257001a18020a2c237000e07a40a2825b04ae17ac11b80070c0a03f407b820103e2180c0a781490b22110c2da414584b6051214dc2570c01051612b860501fa03dc0a283b905da08fc22e83eb081604920a2c0fd01ee06940a283f884b7095c2ec8605025e1802081c25701fa03e408181e904b6181a136c0f701f20bec060425b84b6001a085c427021508b607e80f701f208b423e826d0b7e00b42d8426d809a01442dc410381fa03e40f48103008509960fb81f105f20ee40ff81ac84c7001c024425981f203ec2ef425781ee03ec169809e845b03f407b822d04ae0964019858d00a6164212cc0fd01ee03e42c480530b0d095e07b80f90062013c01785a6845b095c017822c84af03f407c85950066162a116c0f701f216cc02685aa83ff03dc07c85ac800f001c10081f70e9204fa010c1a507cd001e117820103ee050409f82630492001c2e8863503fa03f410080fb00460084110811d045a18cc2c783df0be209cc3154007845e08040fb8141027e098c30f8007045e04ac12481f70402050409f82630c6a18a41f483e508ba10bc0ff423b818206b2117c1f70402040c09f420b835a0ee2081c103049207dc100814104be0da411741ff847e049c17681a50771040e1a08345040a08dc133836906d604ac12481f104760f6c1bd82730206186c30e87530bd9040e0958015047a114c0ff844502060994105423b81fa03dc02e8249025609cc1408259028e10dc30e823b04ad096607e80f700b5095e0fe81f7040207c42e7845b081a10aa11dc12b01fd08be0958621045e03fe07e80fb01fd08be2e9862103fa080408d86270856088411483590c7508ae176845480f305ac03c421585c20c541a3415b86460f340ad849a81430284073420984720c0421f81f988d20bba0f0c3c3072d048e26684c50246131a0e4c1e1083506160e081ac816b00f405a4179853e00f418c826c82eb0afc15540c5800e043c21840878626021a05ac31901ad022604480d4811707840b18202810f0b8412340858e06021417680b5055e03140ba871f002a05e41c9808704e60a4c14b836d0e4e09e43918737049a08ea043c08b0e0605d438f8015018a0d0c19e80b5055e021c311824304b2095c12486b90e4e122c09b8420811705e405a8391030a0e8c0cc82c30ea21bbc1c9808b0e461c0c0ba871f002a0abc043808505da0bf438083d50d72166439d4185810a0a9c05a4179810a02d4043818502f21c840e482a70a9507260c281790e42021c2a381750e3e03141a1833d010a188c22b82a10546090c2a2854f095a1c8c126824f04ea04820bcc179018906160ba871f018a021c14a82970a861d5439282230e4205e6168821c82eb0b0405a40c5810a0bcc04280b50616188c15e8346816f0c2c1708329068d02d60ba82a9016a02141768623018a1d7423587390e3e0f0c05b87230e4e0fa4126840082eb0aa416480b5010a188c39280c505a211ac38f8721016e08aa086c3950392060a062c33f041d02de3818015045e083c38f40b585960aa2051c24f047d021e381871d02fa1bbc31182c3010e07e438f40878c46021c39c8722810f1c7404387010e0605ec0be86ef05860e6c1e187270126031404282ed049a08fc22c840f02ea02da043c20502f61c0c38e817d0dde0b0c1cd83c30e4e0e6404282ff0b2e1c8c135824d0411021615582ad010a1c74381817d010e100c21a83b9034a0432043c70300221c740be82ab055e021404380b501461074219810d830a05e2051c2ab0e061c740be80c50022028c086839302061c0c095804706e60852086c70300221c740be80850146091439183970a8a0f0c3938251070102d6062829b034a02d4086429b85561c0c38e84550dde05f42a683930765021615580a30e3a1c0c1c880850a8a05f415640858722021414d82ad85861bba14dc0a3048a1c8c311871d0e0605f42a682390a8e0ab415f843c810b028c12287230c461c74381820d0e3e0ab417282ab08aa021415f838d07221bbc126817d0e4e15341b682390a8e0cbc14b834684131c0c1c783c30b2e1c9c35c81370e95028e05182ac838f0d6c1aa816d0235022e1cb83950746071c0cc808a821b030c38040a388da092414d80858e3a1c0c1558455055e0b04377871f002605f424582090896043420280850146009c33e8115003e1c942a1839106b50a6e311829b05c60b3c1a3433f84220cfc155438182060e0435c4769833e06841ad454b8a86151c109854a84df083c10682e104dd08be3818015000e1c7c117867c87ab002c1ea409783ae025a148c3d305211d9e0df81ac8ecb0f0c1d9476387860dca1c1c38306a91d860cf83988ebf003c1f4475d87520e523adc3c306d91d66013802302d60472132c2af04c91d3e1e1839a8e83059c1b143f3801e0fca20cc3a9073d09960bd839a84c3098413243d5849e0f520bbc177083111fe0f78140888f07840a7442383be039a1eac3d50e82082a084c00d025e0f5a080c1090222108c0ff81008783051c1e043f384a6)) (q (ReplayFast.packedGroup 6 0x9b4104418187860ed4242808903de1d9a067c327034502d61868329002102263b280f701120b243b183c306de0a741ca874f03420ed40de8183016a113c1d240b585ee02f400882eb011d02261e183950e9e068404483b5037a060a044c76503720cd419982d70e9e060403d876307860dbc14e835d061a004419683290112170c2dd85c5077a123424c849081130a7416b830d00220bd4194832d05ee05fc19b833505b615f41de8493092a125c23383ef08260ae410282690052033c2788089016a16842ce85a30b0a013c0aa8068837301ec0dc876307860dbc14e83950eca0c3412f41b98eca0f0c19485750afa14bc0dc823e8223007c12c869302221a02137c69b026a1b62136c10f022a1bc2132c31706ca099a131c01903fd098603e807f0a91097e1d5801084bb05b408e425b871a0aa2114c25903fa08a4112871484b319d438881130e0907fe33181ff0cb1095e103830500110946320864b0222190a0d1c28b060a068a119c2d905ba167a10ac10f02221a3a0bbc6c50d9a04c435a417382e605da02cc2e305ca0e0a009c29d0021003e34682050ce20214347811f04660444111851080170ec410a400985b60aea002c29900b1000e0018013001e002431f4003800a198400186a8800b002c0028648835709440d5417f86560a4c008413d875e0b140bf405980b204f2127c253026e0972069c0d3011d091e173808e82b305b40cd8006822f056400e834f022d068e16c8207056902ae0d182eb0155091612382450e5e04dc36142478e2e1acc09a8708848b04c409786ca847f0c1c1df82b709250206040828f0326164a11ec1bd03ba001a105c01904161282082c105099508de24f84170e8d08be1c38376845b0a6414a84a70457006c28842218a26147425380450a0e0dc401883610c9908663358667022219a210bc1150dfd0856153839a8417007426742098dca044c3754203822219e2100c1110d02088c34141ff8222196a0fec677088219d20fbc1f70ce5006600c801f096507de33f81110d2107c627484f1042613b20f4c08100fa13ba082c4c3020a131a0e7c2c30551072615e82a88353057c0a740838106020425f41a78a3a147c1a58510834b0d8c0a081cd072d05d637681350d4104ee0a181bf027505161ae813704a21d2a09dc04302ce050209cc1bf027d04a60e68367024f05a40a04125850e08e413b40f788da03da084c10902621b0412686c482131ac412686b4820f1b240d386c681ef041c07b810905e20c72084c0f706220aaa083c30f02e9040e2b4807f09a100be016802f0a5103fe00a825c81fb050c1b68169027d03ee1908287041103e60218741008d03de185817481e303c40978731049e1cb2078c713049e1c62076c1df07b1035618d81cf01a903761f18126810f021c122803d011d036e10c8106816f0a541508376800300040e440b3800209ba058c0010429022e000808a810f000404340a58002091a051c001016d0256000826080c3000439c4049800204ea01cc0010e8900de000846a806b00040d44021800210f2008c001068d001e101800183fe099412b81fd03e2062c00080210422083c1248221000e0b441d2400783ee07c40d683b905da001c1f4845108ba00441648217047e18e2008c25703fa07c43ab4007800e0042010c2c1000100460008021001a004412c85d4804307f40fb820103e2122400580370bf100060008035045e0d141a0802103d209c2010c0210002097c01a8039002a003c2ee4039806a000412483f7055e008417c82aa8043000407e80f9068a0d040108268806b00d42f2800784ca001c0f4403781f203ec23c403586820d14000802904ca09a2010c007008100062e08007000200842f2863101fa03dc07c81f703e218a401a81ff0c2a06b40d3848f016100d60008629026a1d8c31b40018002005400782650bba008607e80f904c5000613280fd01f200d4000802104c6176a010c00101fa03e400380490bce03f407c8049090a0abc3b184750bd10006000824f04a618f40038762800300d407e80f70002001c1f483e108ba1ccc0ff86130c2e08f43b182730c320f040304001806a00841f483e108ba1ccc00380370ec6001c1f0873300020fd404a862d0c7a04d40928471009a00e204ac00707d2117404a862f047a08fc13982ed045a0ee40a381a5025102561f4844b0e6e0abc2424037800e184c30b823d0ec609cc30c83c1045900862f980070bde0fa422e823f0ec60bb42fa83b9026a008201ac0f10ebe117407b80f9000e1d8c01a80370c5a18bc30e824f026e02cc11f40378ebe117401b822b014500de07c80fb0c7a18841f98095021100d600380f9006a00dc2fe863d018e094c09a85ae806f1d7c22e80af03ee07c405182ed041500d6003803700020fd43af845d01ee03b407c80fb0b8e18b42fd862f049e031c1f985af0b5200d42cd82b1056608f40aa813901ba036c14480a481e307f407e80f903ee08040f880ff000e03c402483e10e66049c24481310ec617a207fc0f101fa03e40d380070092178a078c0fd01f2098c2f0403981fa03dc07c85b70b4e00bc2c640378072095c01b8249000e182c07e80f90092176412887630c2100e601b82490b8100de12b81030bb2096c2f580370c0e00e41ee85cd01fe0a6a01cc2570c02095c08180390bb1) (ReplayFast.packedGroup 6 0x196432e85cb036a00ac0c38171032a0372034c00301ee0f0c044876306de0b84009405f828604fc09c83c7076900b600d80470046033401b80030662132c26784a1097e00b4262814306ba017c264818d036a01a409f813903e60f1c266811b09ba074c26183cf0612055c216406982a205940ae81690986041408b84d880bf050c001833101ee0714240813f03de0574232816901d202243a6875b00be0b140bf402d899e128414784bf0046033401680690106130c105818f00d5020e07b819f01d6046c232839101a501a625084bf005a055409584cf051e008c066808d0992043c10584c30106046c0f681f3075a03a424084db009613341e8806907de06ba041c1f502be120409184cd02e21afa00dc047004600dc0578061075a01f4046801b0996128425f84c9031a06d404e812b02aa00b4087820b098608f408d811f02be13641a484c707a60754064829100320e34041409d803613140a183c30375006e023806100fa02340018023006e006c0dd838d00320f0c1d48143023e098c283407d871e06ea00dc33101ee0b940088285075a008c066801b0a86150427284ad01c60644016806b8b9201aa00dc3ad015e008c07e801b09d200b4259401b866203dc1728011025600bc149829d0366064c0468285019a038416e807d003600b404e80b709da13cc0c3815b09e901f60d980af094612f425b807d07a603ec10880bf09760c0c19083f1019503f60d98193011a008c08080e1021e007c00d84a70946046c03e815101f9043e04e864102fa18fa080c1b30326154427484b300fa055407ec5d701f61a8c0c380c881f71a9c374812f0de5038626584af09ce150403e81fa816f0214337812f0c8502763398689025e191a035c1b702aa00b4035864301c2191a030c037074100360118355023e050c00685110986141c25381a709c2006c016864a801b050c1aa8023041607dc128828b0d1e1a6409a85250cf604d4006817280ab0e4c047401980320154272403180620424019404780060cc407b8046806f000c19880f7006e011e17180b7002100de001821f013a02640f1818b033a06640468331033603dc01c81f3073a02bc1bf835b006e004403082fd090a0784160814101fa011c07d829705320484017810081f7094c023835b005e040428a848301f50406089820b037207dc32586430202190207ec29f008209aa01bc2e10731000e00180f7006e072400840f5835a07040de808c81d7046c08f816d06a9038e00b801f0036142c256816b02350366094875a819b03d407984a08173059c0ae805e815b052c2394055803209842644037821e00dc19680550766077c0e181ad01c61d5a050c20b094e08ac261408389b213141af84dc80ab0cb41dc4019810607a426a4003806e0cf402a8297053a0a9415080eb015a000c0f681f3075a049c02280b9005e00640ac80a08033008c10e820504b6082c128400380aa0e2414b803700060f1400381e506f9000e02a8389054a0a840568023023603ac14e820d052e087401b83b50766077c04f80fd045e010c01781f1039e0364134825b00060064066803304c61914323864100fa0622056c10f00aa0a5c11782a904ba073c10c80ac83d70e3c049410f875a0e7a075c38500a9036610984d280ab015401b40d783d611fa017c10f005e14a205dc1750d4902e607b809901ae0f140e083b4813302ec05c83b880ab087419e80d906f20ddc13e8279028e07941398293052a0a640a783db01d601141b8815f06b200941d280990242082c10180550cf6192c0a2869880ab082c1b8820d00aa07f42af4121852a0a64012822d09850156022834f0966156c293824500aa0482145c28b0b020d3c2b0428b869a0d442af42038d2e080c342422d852608b4110421389ae133c10984c481f7147c25384c30a26146c16f80fa8513138c291807d0989041e3568033020e143a017c10f005e138a087c289005a043a144c4a3006213aa0bac175025e04c43554211895e05c425840fb81ea03ea05ec211096a12cc05e84b884b302ec12c410f805e12d2019c6bd0d6e043c326402f805e00cc25440a188f60282134c14304d215c213bc4a900361312136c3a9023907c627181f1048909a62be85350426158a12fc69902621a3a12dc5190a0e14541098510824300c41b0812084b302e41db4253854a094a109c2130489094e14c825300ae0dea129c29902c20dea070c18701c108fe09283010671014e13e805f054a0dea028c05309f20144252405380a6013c255423d875a0d4c12e4219854a0a84012421780b60a64031420985260a5c1b6416182c2053a089c2190226043c10b411384321bec08986fc840b0d6c1508356822b081408981150d9d081636b810f0db506161528376806f0e7c12d8036817b081c0c04093871a024a04fc0bd030900de1da83a503b60ecc17e81ad03ea0e7c1d6818b013e0bac01b8419039e047430680b70e8603dc1bc8377029e0cac0dfc27d002103f63b381bf017a03f4024813a8403094c0848251003a12a20d0c3d307a216020c0c229030204540878728830307f4349408987860e540c0876501120cac14b80f704bd022604481810e9e07141e18395034205a4003837d03ff07741da41fd840207f2063c64b018e19b20c0c3c30e9e0e540d08181076a08f41bc41b983fe))) (q (q (ReplayFast.packedGroup 6 0xde40af85bd023a00843aa40358016000c07b837d06ee057c11e805500220c7c1948015004e00643b2803503ba06b4003873f0096010c0578119007601e401e803e80ab0ddc1be80f7009a08bc2de825c80a303bc07984c0809b09f40c28042806b07740d4401980060cbc0138035003101261708246808300ec01fc4fd0ade08dc174403b807e00ec06f8415082e118c24f83cb0ae604942bf403f89fe140c1808125047207e4230403b81de079c0ec81d70ae6160c2bf8555050e08fc0ce82df09bd00de19783768033002c0018329003100d60ee837c804f011c0e18014803308ec00ac00306520ee2007c2e50741003600180f7006a003c01f803b001a0b8c1518018801b00d4007803b02ce0054038800d006e01043ac802703e6067c0f08140808300d4007803b002a01c400680370016000c07b82e700220ca402383b90182073422783a0806f000c07b83ad05ca1d6400882d5008e07ac214400d806a003c00a8071007e00ec00180f7001a0d54172801980220ca402383b9078604ea006c035001e0054038800301ee04a4023800c802b006408f8625002a07cc1d68383024d006601a800f0032001402a806d000603dc01b835906b604a41728047002100de00c800f000a01540a6803500da059c001803702520e2c02483b3075a028c1ca40378c1e003a00cc00f006e00d4007803b007e002c00180f7042e018c197801105c20b94173808f00820d6c02681b900320e5406c80f8809b023c10684e10a2e130c288851300fe081c37c8661044e0a0437b403782ce08d403b829906f5005608f8625075a0d52007c00b001e051c02d8003006e0b8c173802305ca0b84020835b0142013402880150059014634781490ca50136001803705ce0b8c011804101420b941ad8687005a000c01b82e505c200560948394801f000c01b82e305ce008c172800b001e0104028835b01420054343402d8516069a007c003006e0b8c173802305ca002c0208051001e0056026805305160dd402e8054801f0144001803705ce0b8c011804101420b941ad800f06760d0c05982e105ae00d4014812b00160b2433d8693002a015c02c804b00ba09fc14083750d2e1a5421b80db0492092c126802d017901660ae8003006e0b9422383a080af0d6c05080230cf612ac29b853d098e14240ab808107ad0146001803705c60b94173802300820d6c005827300ba0154284805100a6004a02ac3db03fe04a41bb40538a6e14fc1a88508801f0b8c173802306760d0c05982e50082014c1ad80a104e61a2c10d800e80a70b8c173802305ca01041ad80a10d1e013410a8670809b14542848375034d010617182e5023e189402c835503e6049a01bc0370252002c07b804100860f6c1bc404380ba0a0c0df4041806e0f0c06b4037806a03dc0238011006e0a740b7804303960e140a0403781ee011c0088035001600dc06b8041052601741ed837a808300d4023803701ae010c1d9809f076900de04a836c806b002c07b8143006a0da41b58047008200dc008820900ba0dec0ff83da808f000c19483b28083050c01a836b02ce04e41da4037828601ac0014035828600d4094816902720edc00182a7011100d63ad8142805f014427f84b7009a14ea009c1150ca5002e001801300160bf416980e48017004c0058003066203dc020829900220b8417282e7005e023c01a807708ca0e62017c099005d00d607b80030662002c0098041053200dc037801105ce00e417282e1005e030c3b08034801b0034008403780220b9c01b40418772002c00981df02c20df201bc07500e605ac01c402f8026000c19880e903be0ee2006c2e10019004e001801305ca0182009c00b00ae000c19880f700a60042005c06100060cc4005809b008e0eb405580250026039c0f7826c805b019c20f83fb0abe15dc2b5845f04a9004e001800b0136004c1c780a90132024a009c1bb00060cc421183b48017002c030807d071e004a015c769038d006e347867b0d261a6400a824f0312192c068866c8017002c04c801b001603540488037071a0e8200dc00b04b20ed407b81df01ea1cd2005c01b00160e6c00182a70765002e00d800b0082010c0148047006e000c1988129039a0dac0a0815102ca057401580b105260dea015c359011a008c00c81b90986143428e8511094e08cc0c8828d0b25006e00580410086006c1c7836b034a0154232401b8376004a006c2e50729002e00d800b01da011c0118083005604ac01b8003066201a4016838f072600341ad820f011e119423b838b005e0a5c05d81070486042408184ea805b006c005801381da0ed2005c02b011a002c00c8089017605d437a81370dcd002e0018331002600ac0958047006e01a4006838d076a002c1d940138036000c00982a7005a0e5c1e28481077100b600182a7071a0eca009c08d005604ac001833101ee0064044839901760b94009802e8057006c00183310056050c02f81ef02d203a405c802d00d70b84044402d81ee0044149875a805700b400d8047004600dc001833101ee149429384a909c609dc0c882dd051e01a403580830a0e055c015807b01a60ff4170802f00220a741c8800c8057141c0bd8527005601fc296839106b614cc1a880c68057195c31f865f0cb21974332802b031101ae271808d0512148c31f865b0cbe) (ReplayFast.packedGroup 5 0x65c0d88438804300842828501004b065c12b4021879a0c9c17481a3093a15e42088408803b014426084cf09aa169426f80cf09a1006601e8270802b0054053840707fe126424383c9074e160a00ac191032e154a009c25f0cf5003e001801105ca0b8c1ad800d067601a41a1837907160e84001801105ca0b341bf400186fa000c008800b001a0cec03482e505c20e641ca83bb078a0054009804b0b7a000400740138006002c0068011067601a417282e107320e541dd83c5002a0b8c1a182e700260d543b4837d0116003a009c17b01660b2407b80130072067c3ac40138436047c0098063028e1cf40d0802d00321a6439580c50e35006608f821b0032141c293852d030208a410380fe8033086c00c87150cf61c1c3868711026604b411284fb0aba133c0858325012d00660988085018a1a3a009c11f046a004c01686df0dc604c436b401585c6086c19d834301660b9c172805d004600ac08f80a1002a00bc00986550ca204c4327401585c60b94015811f02f60cec1a180b30e7a16f401681830d22006c0244011801a002c00182c9006a006400e8021004a090c3b18011054a08641508045043608340138245002a00c40788177006609d428a40318ace13f402784b4802b09141218015026e04d40d5870a804f13dc295804f095100561218245021205dc13a85668023008400c804b000603dc008805900290096010801d0032012c01a800b000603dc14e80b50022029402380150eca099439f8025046a015c017402588de08c41c6835a80430ddc00ec019009a00d40068003059203dc010832f002201a4149820d052e0d6414c8025008a09cc13d8279004e141c29384a90a6214a40c0801d069e080434c402786b2009402282450062009c04282150e1e1c2c0d586ae80630d6401280450a22129c11080db00ca089c35d4027848a0834013855b006212ca013c18104520894111812f0c95006601a800d000603dc00c8021065e00440348299052e0a4c022802506b2083413d827904fa00ea00cc00b000603dc0138377053a004405a8015003200fc052876503ba05e40b18043029d009e1bb800b006e018c0a680f7008602b400182a500220c7c1948015004e06b400380af075a010201bc035000603dc02a8011002a00dc02cc03f00af07741f64055801a1d8c1bb824304320a84152838704360834022803b80aa015c009803b02621a7a009c5070a4e004c08a81fc809b051c1be8147000603dc197804d0021015e369826f0daa193c112852680ab1b4436e86e1028a1a72026c29706f100fe197837c807704bc09b86e0806b002c00180f7006a0cbc008804d052e)) (q (ReplayFast.packedGroup 3 0xa4005818300f6021c255828f02aa164a005c537098e03dc0cf876900721424029801f00250026001801105c6001c29b82e7098e0b8429e82e507320cec1a180b301ee081c004810d033e1da401c81110a110026001801105c2001c29e830505c614dc10382e7098e0b9429f819700f604f40048017003e03ac28440078006004417282e1072a0f1400582e700a20e64006833b00d20b8c1a180b305ae03dc007819f030603ac03d8049002e008c3ac816b0692001c0e88019003a00540ed80210a5213f42b6856f0ab2054c17483d1004d008601085650b0600942bd4021879a008427d85270ac2155c1748153004f) (q (ReplayFast.packedGroup 2 0x1c000800300220b94170839507760e64006833b00d20b8c1a180b305ce04f4024800b000a03ac050800880171d641ba8354801305ec01580eb0e7a00b400d8690800f0004001801105ca0b841ca83c50732003419d806905c60d0c05982e705ae03dc00385210a7e131c29b8197001214e413382710482) (ReplayFast.packedGroup 0 0x300220b841728399000204340cc83a08003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11877 : (runProg 5 (evenMask 217) (s11877,get4 s11877 0) p11877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h55 h57 h66 h85 h89 h105 h114 h119 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u125 (R u123 (R u119 Z3248 119) 123) 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u81 := (R (R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117) u121 121)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have good : Claims4 f s11877 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u96 Z1655 96),Z3397,(R Z6238 u82 82)⟩,⟨Z475,(R u119 Z2022 119),Z3854,(R Z6808 u83 83)⟩,⟨(R (R Z907 u17 17) u50 50),(R u48 Z2350 48),(R u81 Z4226 81),(R (R Z7411 u83 83) u85 85)⟩,⟨(R u122 Z1352 122),Z2866,(R u81 Z4710 81),(R u122 Z1352 122)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1818,Z3496,(R Z6370 u82 82)⟩,⟨(R (R Z562 u67 67) u73 73),(R u112 Z2073 112),(R u81 Z3974 81),(R Z6903 u82 82)⟩,⟨(R (R Z1039 u82 82) u83 83),(R u48 Z2403 48),(R u81 Z4314 81),(R (R Z7569 u83 83) u85 85)⟩,⟨(R u96 Z1452 96),(R (R u123 (R (R Z3047 u115 115) u121 121) 123) u127 127),Z4960,(R u96 Z1452 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1899,Z3618,(R Z6717 u82 82)⟩,⟨(R (R Z666 u69 69) u73 73),(R u122 (R u105 Z2170 105) 122),(R u81 Z4054 81),(R Z6972 u85 85)⟩,⟨(R (R Z1143 u82 82) u85 85),(R u112 Z2480 112),(R u81 Z4422 81),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u96 Z1548 96),(R Z3182 u61 61),Z5455,(R u96 Z1548 96)⟩⟩,⟨⟨(R Z350 u69 69),Z1966,Z3682,Z6754⟩,⟨Z749,(R u112 Z2269 112),(R u81 Z4126 81),(R Z7113 u85 85)⟩,⟨(R u96 Z1235 96),Z2750,(R u81 Z4578 81),(R u96 Z1235 96)⟩,⟨(R u96 Z1603 96),Z3321,(R Z6054 u85 85),(R u96 Z1603 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1735 u33 33) u50 50),Z3433,Z6258⟩,⟨Z497,(R u48 Z2039 48),Z3866,(R (R Z6818 u85 85) u89 89)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 Z2364 48),(R u81 Z4258 81),(R (R Z7503 u82 82) u85 85)⟩,⟨Z1374,(R u119 Z2876 119),Z4754,Z1374⟩⟩,⟨⟨Z247,Z1834,Z3515,(R Z6454 u85 85)⟩,⟨Z614,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R u81 Z3990 81),Z6907⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u112 Z2428 112),(R u81 Z4334 81),(R Z7591 u83 83)⟩,⟨(R u125 Z1502 125),(R u123 (R u122 Z3080 122) 123),Z5064,(R u125 Z1502 125)⟩⟩,⟨⟨(R Z299 u66 66),Z1924,Z3639,Z6721⟩,⟨Z692,Z2189,(R u81 Z4070 81),(R Z6987 u89 89)⟩,⟨Z1160,Z2628,(R u81 Z4442 81),Z1160⟩,⟨(R u96 Z1558 96),(R (R (R Z3233 u55 55) u59 59) u61 61),Z5955,(R u96 Z1558 96)⟩⟩,⟨⟨Z377,Z1972,Z3735,(R Z6766 u83 83)⟩,⟨Z774,(R u112 Z2281 112),(R u81 Z4150 81),(R (R Z7204 u82 82) u89 89)⟩,⟨(R u96 Z1242 96),Z2776,(R u81 Z4594 81),(R u96 Z1242 96)⟩,⟨(R u32 Z1642 32),Z3327,Z6082,(R u32 Z1642 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3452,Z6274⟩,⟨(R (R Z509 u66 66) u73 73),(R u48 Z2050 48),Z3875,(R Z6833 u89 89)⟩,⟨Z993,(R u112 Z2378 112),(R u81 Z4274 81),(R Z7525 u82 82)⟩,⟨(R u32 Z1419 32),(R u122 Z2988 122),Z4799,(R u32 Z1419 32)⟩⟩,⟨⟨Z263,Z1860,Z3525,(R Z6494 u89 89)⟩,⟨Z621,Z2151,(R u81 Z4006 81),(R Z6949 u82 82)⟩,⟨Z1102,(R u112 Z2434 112),(R u81 Z4354 81),(R Z7662 u85 85)⟩,⟨(R u32 Z1521 32),(R u125 Z3141 125),Z5106,(R u32 Z1521 32)⟩⟩,⟨⟨Z310,Z1934,Z3651,(R Z6736 u85 85)⟩,⟨Z702,(R u123 (R u105 Z2229 105) 123),(R u81 Z4086 81),(R (R Z7083 u82 82) u85 85)⟩,⟨Z1201,Z2648,(R u81 Z4474 81),Z1201⟩,⟨Z1572,(R u48 (R u32 Z3283 32) 48),Z5990,Z1572⟩⟩,⟨⟨Z392,Z1976,Z3763,(R (R Z6794 u82 82) u85 85)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u125 (R u105 Z2327 105) 125),(R u81 Z4166 81),(R Z7221 u83 83)⟩,⟨Z1255,(R (R Z2783 u114 114) u117 117),(R u81 Z4642 81),Z1255⟩,⟨(R u96 Z1646 96),Z3337,Z6130,(R u96 Z1646 96)⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3488,Z6330⟩,⟨Z544,(R u112 Z2065 112),Z3880,Z6869⟩,⟨Z1035,(R u112 Z2389 112),(R u81 Z4290 81),(R Z7541 u82 82)⟩,⟨(R u96 Z1440 96),(R u122 (R (R Z2996 u114 114) u121 121) 122),Z4868,(R u96 Z1440 96)⟩⟩,⟨⟨(R Z272 u5 5),Z1873,Z3614,Z6570⟩,⟨Z647,(R (R Z2161 u41 41) u58 58),(R u81 Z4022 81),(R (R Z6959 u83 83) u85 85)⟩,⟨Z1115,(R u48 Z2471 48),(R u81 Z4386 81),Z1115⟩,⟨(R u32 Z1534 32),(R (R u125 (R (R Z3157 u117 117) u121 121) 125) u127 127),Z5277,(R u32 Z1534 32)⟩⟩,⟨⟨Z336,Z1954,Z3666,(R Z6750 u82 82)⟩,⟨Z724,(R u48 Z2253 48),(R u81 Z4106 81),(R Z7090 u82 82)⟩,⟨(R u32 Z1219 32),(R (R Z2677 u114 114) u115 115),(R u81 Z4518 81),(R u32 Z1219 32)⟩,⟨(R u32 Z1582 32),(R u112 (R u96 Z3310 96) 112),Z6038,(R u32 Z1582 32)⟩⟩,⟨⟨Z405,(R u119 Z2006 119),Z3829,(R Z6798 u82 82)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u125 (R u105 Z2338 105) 125),(R u81 Z4198 81),Z7251⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127),(R u81 Z4662 81),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u96 Z1651 96),Z3385,(R Z6178 u82 82),(R u96 Z1651 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u96 Z1658 96),Z3418,(R Z6242 u83 83)⟩,⟨Z478,(R u119 Z2023 119),Z3860,(R Z6809 u83 83)⟩,⟨(R (R Z908 u17 17) u50 50),(R u48 Z2352 48),(R u81 Z4234 81),(R (R (R Z7489 u82 82) u83 83) u85 85)⟩,⟨(R (R Z1354 u82 82) u89 89),(R u119 Z2867 119),(R (R u81 Z4726 81) u127 127),(R (R Z1354 u82 82) u89 89)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1821,Z3498,(R (R Z6402 u83 83) u85 85)⟩,⟨Z565,(R u112 Z2074 112),(R u81 Z3978 81),(R Z6904 u83 83)⟩,⟨Z1044,(R u48 Z2409 48),(R u81 Z4318 81),(R (R Z7570 u83 83) u85 85)⟩,⟨(R u96 Z1458 96),(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5030,(R u96 Z1458 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z1920 u69 69) u97 97) u117 117),Z3619,(R Z6718 u83 83)⟩,⟨(R (R Z669 u69 69) u73 73),(R u122 (R u105 Z2172 105) 122),(R u81 Z4058 81),(R Z6973 u85 85)⟩,⟨(R (R Z1144 u82 82) u85 85),(R u112 Z2481 112),(R u81 Z4430 81),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u96 Z1549 96),(R u125 (R u122 Z3189 122) 125),Z5841,(R u96 Z1549 96)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1969,Z3684,Z6758⟩,⟨Z763,(R u112 Z2273 112),(R u81 Z4130 81),Z7158⟩,⟨(R u96 Z1236 96),(R (R Z2759 u50 50) u53 53),(R u81 Z4582 81),(R u96 Z1236 96)⟩,⟨(R u96 Z1604 96),Z3322,(R Z6058 u89 89),(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1737 u33 33) u50 50),Z3434,Z6262⟩,⟨Z504,(R u48 Z2041 48),Z3868,(R Z6819 u85 85)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2375 112),(R u81 Z4262 81),(R (R Z7504 u82 82) u85 85)⟩,⟨(R (R Z1407 u83 83) u89 89),Z2892,Z4760,(R (R Z1407 u83 83) u89 89)⟩⟩,⟨⟨Z258,Z1848,Z3517,(R Z6458 u85 85)⟩,⟨Z616,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R u81 Z3994 81),Z6912⟩,⟨Z1095,(R u112 Z2429 112),(R u81 Z4338 81),(R Z7618 u83 83)⟩,⟨(R u125 Z1508 125),(R u123 (R u122 Z3081 122) 123),Z5065,(R u125 Z1508 125)⟩⟩,⟨⟨Z300,Z1925,Z3641,Z6725⟩,⟨Z694,(R u123 (R u105 Z2218 105) 123),(R u81 Z4074 81),Z7004⟩,⟨(R u119 Z1184 119),Z2645,(R u81 Z4446 81),(R u119 Z1184 119)⟩,⟨(R u96 Z1559 96),(R (R Z3236 u55 55) u59 59),Z5963,(R u96 Z1559 96)⟩⟩,⟨⟨Z379,Z1973,Z3756,Z6773⟩,⟨Z775,(R u112 Z2287 112),(R u81 Z4154 81),(R Z7209 u82 82)⟩,⟨(R u96 Z1244 96),Z2780,(R u81 Z4606 81),(R u96 Z1244 96)⟩,⟨(R u96 Z1643 96),Z3328,Z6106,(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1770,Z3456,(R Z6302 u85 85)⟩,⟨(R (R Z510 u66 66) u73 73),(R u112 Z2058 112),Z3876,Z6842⟩,⟨Z999,(R u112 Z2385 112),(R u81 Z4278 81),(R Z7526 u82 82)⟩,⟨(R u32 Z1425 32),(R u122 Z2991 122),Z4802,(R u32 Z1425 32)⟩⟩,⟨⟨Z267,Z1867,Z3559,Z6534⟩,⟨Z622,Z2154,(R u81 Z4010 81),(R Z6950 u82 82)⟩,⟨Z1104,(R u48 Z2457 48),(R u81 Z4358 81),Z1104⟩,⟨(R u32 Z1530 32),(R (R u125 (R (R Z3152 u117 117) u121 121) 125) u127 127),Z5107,(R u32 Z1530 32)⟩⟩,⟨⟨Z320,Z1943,Z3661,Z6742⟩,⟨Z719,(R u123 (R u105 Z2231 105) 123),(R u81 Z4090 81),(R Z7085 u82 82)⟩,⟨(R u32 Z1203 32),Z2672,(R u81 Z4502 81),(R u32 Z1203 32)⟩,⟨(R u32 Z1573 32),(R u48 (R u32 Z3284 32) 48),Z5998,(R u32 Z1573 32)⟩⟩,⟨⟨Z401,Z1977,Z3764,(R (R Z6795 u82 82) u89 89)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u125 (R u105 Z2333 105) 125),(R u81 Z4174 81),(R (R Z7227 u85 85) u89 89)⟩,⟨(R u57 Z1258 57),(R (R Z2785 u114 114) u117 117),(R (R u81 Z4646 81) u127 127),(R u57 Z1258 57)⟩,⟨(R u96 Z1648 96),Z3339,Z6138,(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3491,(R (R Z6350 u82 82) u83 83)⟩,⟨Z545,(R u112 Z2067 112),Z3881,(R Z6887 u82 82)⟩,⟨(R (R Z1036 u82 82) u83 83),(R u112 Z2390 112),(R u81 Z4294 81),(R Z7552 u82 82)⟩,⟨(R u96 Z1444 96),(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4912,(R u96 Z1444 96)⟩⟩,⟨⟨Z287,(R (R Z1892 u33 33) u53 53),Z3615,Z6606⟩,⟨Z648,(R Z2162 u58 58),(R u81 Z4030 81),(R Z6965 u83 83)⟩,⟨Z1137,(R u112 Z2473 112),(R u81 Z4390 81),Z1137⟩,⟨(R u32 Z1535 32),Z3158,Z5292,(R u32 Z1535 32)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1957,Z3668,(R Z6751 u83 83)⟩,⟨Z736,(R u48 Z2255 48),(R u81 Z4110 81),(R Z7101 u83 83)⟩,⟨(R u32 Z1221 32),(R (R Z2678 u114 114) u115 115),(R u81 Z4554 81),(R u32 Z1221 32)⟩,⟨(R u96 Z1599 96),Z3317,Z6042,(R u96 Z1599 96)⟩⟩,⟨⟨Z459,(R u119 Z2009 119),Z3830,(R Z6800 u82 82)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u105 Z2339 105),(R u81 Z4214 81),(R (R Z7307 u82 82) u83 83)⟩,⟨Z1307,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R u81 Z4670 81) u127 127),Z1307⟩,⟨(R u96 Z1652 96),Z3393,(R Z6186 u85 85),(R u96 Z1652 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1712,Z3420,(R Z6246 u85 85)⟩,⟨(R Z483 u9 9),Z2030,Z3861,(R Z6810 u83 83)⟩,⟨Z941,(R u48 Z2359 48),(R u81 Z4242 81),(R (R Z7491 u82 82) u83 83)⟩,⟨Z1360,(R u119 Z2869 119),Z4745,Z1360⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1822,Z3505,(R (R Z6404 u83 83) u85 85)⟩,⟨Z568,(R u112 Z2076 112),(R u81 Z3982 81),(R Z6905 u85 85)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u48 Z2410 48),(R u81 Z4322 81),(R (R Z7572 u83 83) u85 85)⟩,⟨Z1466,(R (R u123 (R (R Z3051 u115 115) u121 121) 123) u127 127),(R Z5055 u127 127),Z1466⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z1922 u69 69) u97 97) u117 117),Z3632,(R Z6719 u85 85)⟩,⟨Z671,(R u122 Z2178 122),(R u81 Z4062 81),(R Z6974 u85 85)⟩,⟨(R (R Z1146 u82 82) u85 85),(R u112 Z2485 112),(R u81 Z4434 81),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u96 Z1556 96),(R u125 (R u122 Z3191 122) 125),(R Z5842 u127 127),(R u96 Z1556 96)⟩⟩,⟨⟨Z354,Z1970,Z3708,Z6759⟩,⟨Z772,(R u112 Z2274 112),(R u81 Z4138 81),(R (R Z7202 u82 82) u83 83)⟩,⟨(R u96 Z1238 96),Z2774,(R (R u81 Z4586 81) u127 127),(R u96 Z1238 96)⟩,⟨(R u96 Z1606 96),Z3325,Z6062,(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z1761 u66 66) u97 97) u114 114),Z3437,Z6270⟩,⟨(R (R Z506 u66 66) u73 73),(R u48 Z2047 48),Z3873,(R Z6820 u85 85)⟩,⟨Z989,(R u112 Z2376 112),(R u81 Z4266 81),(R (R Z7506 u82 82) u85 85)⟩,⟨(R u32 Z1414 32),(R u122 Z2984 122),Z4769,(R u32 Z1414 32)⟩⟩,⟨⟨Z261,Z1854,Z3521,(R Z6462 u85 85)⟩,⟨Z617,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R u81 Z3998 81),Z6941⟩,⟨Z1099,(R u112 Z2431 112),(R u81 Z4342 81),(R Z7647 u85 85)⟩,⟨(R (R Z1513 u85 85) u89 89),(R u123 (R u122 Z3082 122) 123),Z5091,(R (R Z1513 u85 85) u89 89)⟩⟩,⟨⟨Z308,Z1930,Z3644,Z6726⟩,⟨Z695,(R u123 Z2225 123),(R u81 Z4078 81),Z7011⟩,⟨(R u119 Z1194 119),Z2646,(R u81 Z4450 81),(R u119 Z1194 119)⟩,⟨(R u96 Z1560 96),(R u48 (R u32 Z3274 32) 48),Z5966,(R u96 Z1560 96)⟩⟩,⟨⟨Z383,Z1974,Z3759,Z6787⟩,⟨Z777,Z2295,(R u81 Z4158 81),(R Z7210 u82 82)⟩,⟨(R u96 Z1245 96),(R (R Z2781 u114 114) u117 117),(R u81 Z4610 81),(R u96 Z1245 96)⟩,⟨(R u96 Z1644 96),Z3333,(R Z6114 u82 82),(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3464,Z6310⟩,⟨(R Z511 u66 66),(R u112 Z2061 112),Z3877,Z6850⟩,⟨Z1005,(R u112 Z2386 112),(R u81 Z4282 81),(R Z7533 u82 82)⟩,⟨(R u32 Z1430 32),(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4805,(R u32 Z1430 32)⟩⟩,⟨⟨(R Z269 u5 5),Z1868,Z3560,Z6538⟩,⟨Z628,(R Z2158 u41 41),(R u81 Z4014 81),(R Z6951 u82 82)⟩,⟨Z1105,(R u48 Z2461 48),(R u81 Z4362 81),Z1105⟩,⟨(R u32 Z1531 32),(R (R u125 (R (R Z3153 u117 117) u121 121) 125) u127 127),Z5208,(R u32 Z1531 32)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1950,Z3663,Z6743⟩,⟨Z720,(R u123 Z2234 123),(R u81 Z4094 81),(R Z7086 u82 82)⟩,⟨(R u32 Z1215 32),(R (R Z2675 u114 114) u115 115),(R (R u81 Z4510 81) u127 127),(R u32 Z1215 32)⟩,⟨(R u32 Z1577 32),(R u112 (R u96 Z3306 96) 112),Z6034,(R u32 Z1577 32)⟩⟩,⟨⟨Z403,Z1990,Z3813,(R Z6796 u82 82)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u125 Z2335 125),(R (R u81 Z4186 81) u127 127),(R Z7233 u85 85)⟩,⟨(R u57 Z1261 57),(R u119 Z2823 119),(R u81 Z4650 81),(R u57 Z1261 57)⟩,⟨(R u96 Z1649 96),Z3372,Z6150,(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3493,(R (R Z6354 u82 82) u85 85)⟩,⟨Z557,(R u112 Z2070 112),Z3883,(R Z6889 u85 85)⟩,⟨(R (R Z1037 u82 82) u83 83),Z2399,(R u81 Z4298 81),(R (R (R Z7567 u83 83) u85 85) u89 89)⟩,⟨(R u96 Z1445 96),(R u123 Z3035 123),Z4931,(R u96 Z1445 96)⟩⟩,⟨⟨Z288,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3616,Z6610⟩,⟨Z654,(R u122 (R u105 Z2165 105) 122),(R u81 Z4034 81),(R Z6966 u83 83)⟩,⟨Z1141,(R u112 Z2474 112),(R u81 Z4394 81),Z1141⟩,⟨(R u96 Z1546 96),(R (R Z3179 u58 58) u61 61),(R Z5416 u127 127),(R u96 Z1546 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1959,Z3670,(R Z6752 u85 85)⟩,⟨Z737,(R u48 Z2260 48),(R u81 Z4114 81),(R Z7110 u85 85)⟩,⟨(R u96 Z1229 96),Z2734,(R u81 Z4558 81),(R u96 Z1229 96)⟩,⟨(R u96 Z1600 96),Z3319,(R Z6046 u82 82),(R u96 Z1600 96)⟩⟩,⟨⟨Z471,(R u119 Z2013 119),Z3831,(R (R Z6806 u83 83) u85 85)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u125 (R u105 Z2340 105) 125),(R u81 Z4218 81),(R Z7314 u82 82)⟩,⟨Z1315,(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127),(R u81 Z4686 81),Z1315⟩,⟨(R u96 Z1653 96),Z3394,Z6202,(R u96 Z1653 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1723,Z3432,Z6254⟩,⟨(R Z484 u9 9),(R u48 Z2032 48),Z3863,(R Z6812 u83 83)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2360 48),(R u81 Z4254 81),(R (R Z7495 u82 82) u83 83)⟩,⟨Z1371,(R u119 Z2872 119),Z4751,Z1371⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1828,Z3506,(R Z6418 u83 83)⟩,⟨Z591,(R u105 Z2110 105),(R u81 Z3986 81),(R Z6906 u89 89)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u48 Z2411 48),(R u81 Z4330 81),(R (R Z7573 u83 83) u85 85)⟩,⟨Z1483,(R Z3077 u59 59),Z5058,Z1483⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z1923 u69 69) u97 97) u117 117),Z3635,(R Z6720 u89 89)⟩,⟨Z676,(R u122 Z2182 122),(R u81 Z4066 81),(R Z6977 u85 85)⟩,⟨Z1148,(R u112 Z2487 112),(R u81 Z4438 81),Z1148⟩,⟨(R u96 Z1557 96),(R u125 Z3193 125),(R Z5907 u85 85),(R u96 Z1557 96)⟩⟩,⟨⟨Z375,Z1971,Z3710,(R Z6765 u82 82)⟩,⟨Z773,(R u112 Z2275 112),(R u81 Z4142 81),(R (R Z7203 u82 82) u85 85)⟩,⟨(R u96 Z1241 96),Z2775,(R u81 Z4590 81),(R u96 Z1241 96)⟩,⟨(R u32 Z1631 32),Z3326,Z6070,(R u32 Z1631 32)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z1762 u66 66) u97 97) u114 114),Z3446,Z6272⟩,⟨(R (R Z507 u66 66) u73 73),(R u48 Z2048 48),Z3874,(R Z6823 u85 85)⟩,⟨Z992,(R u112 Z2377 112),(R u81 Z4270 81),(R (R Z7507 u82 82) u85 85)⟩,⟨(R u32 Z1418 32),(R u122 Z2985 122),Z4775,(R u32 Z1418 32)⟩⟩,⟨⟨Z262,Z1857,Z3524,(R Z6474 u85 85)⟩,⟨Z618,Z2136,(R u81 Z4002 81),(R (R Z6947 u82 82) u85 85)⟩,⟨Z1101,(R u112 Z2432 112),(R u81 Z4346 81),(R Z7655 u85 85)⟩,⟨(R u32 Z1520 32),(R u122 Z3094 122),Z5093,(R u32 Z1520 32)⟩⟩,⟨⟨Z309,Z1931,Z3645,(R Z6734 u82 82)⟩,⟨Z697,(R u123 (R u105 Z2227 105) 123),(R u81 Z4082 81),(R (R Z7082 u82 82) u83 83)⟩,⟨(R (R Z1195 u83 83) u85 85),Z2647,(R u81 Z4454 81),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u96 Z1561 96),(R u48 (R u32 Z3280 32) 48),(R Z5982 u85 85),(R u96 Z1561 96)⟩⟩,⟨⟨Z391,Z1975,Z3761,(R (R Z6793 u82 82) u83 83)⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2319 u61 61),(R u81 Z4162 81),(R (R Z7215 u83 83) u85 85)⟩,⟨(R u96 Z1247 96),(R (R Z2782 u114 114) u117 117),(R (R u81 Z4618 81) u127 127),(R u96 Z1247 96)⟩,⟨(R u96 Z1645 96),Z3335,(R Z6122 u85 85),(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3465,Z6318⟩,⟨Z518,(R u112 Z2064 112),Z3878,Z6857⟩,⟨Z1014,(R u112 Z2388 112),(R u81 Z4286 81),(R Z7534 u82 82)⟩,⟨(R u32 Z1432 32),(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4817,(R u32 Z1432 32)⟩⟩,⟨⟨(R Z270 u5 5),Z1871,Z3613,Z6550⟩,⟨(R (R Z643 u5 5) u9 9),(R (R Z2159 u41 41) u58 58),(R u81 Z4018 81),(R Z6954 u82 82)⟩,⟨Z1114,(R u48 Z2465 48),(R u81 Z4382 81),Z1114⟩,⟨(R u32 Z1533 32),(R u125 (R (R Z3156 u117 117) u121 121) 125),Z5213,(R u32 Z1533 32)⟩⟩,⟨⟨Z334,Z1953,Z3665,Z6749⟩,⟨Z721,Z2242,(R u81 Z4098 81),(R Z7089 u82 82)⟩,⟨(R u32 Z1218 32),(R (R Z2676 u114 114) u115 115),(R u81 Z4514 81),(R u32 Z1218 32)⟩,⟨(R u32 Z1578 32),(R u112 (R u96 Z3309 96) 112),Z6035,(R u32 Z1578 32)⟩⟩,⟨⟨Z404,(R Z2001 u55 55),Z3823,(R Z6797 u82 82)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u125 Z2337 125),(R u81 Z4194 81),Z7248⟩,⟨(R u57 Z1267 57),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127),(R u81 Z4658 81),(R u57 Z1267 57)⟩,⟨(R u96 Z1650 96),Z3375,Z6170,(R u96 Z1650 96)⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3495,(R Z6362 u82 82)⟩,⟨(R (R Z560 u67 67) u73 73),(R u112 Z2071 112),Z3885,Z6896⟩,⟨(R (R Z1038 u82 82) u83 83),Z2401,(R u81 Z4302 81),(R (R Z7568 u83 83) u85 85)⟩,⟨(R u96 Z1450 96),(R (R u123 (R (R Z3046 u115 115) u121 121) 123) u127 127),Z4945,(R u96 Z1450 96)⟩⟩,⟨⟨Z289,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3617,Z6714⟩,⟨Z660,(R u122 (R u105 Z2168 105) 122),(R u81 Z4050 81),(R (R Z6971 u85 85) u89 89)⟩,⟨(R (R Z1142 u82 82) u85 85),(R u112 Z2478 112),(R u81 Z4410 81),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u96 Z1547 96),(R (R Z3181 u58 58) u61 61),Z5422,(R u96 Z1547 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1960,Z3672,(R Z6753 u89 89)⟩,⟨Z748,(R u48 Z2261 48),(R (R u81 Z4118 81) u127 127),(R Z7112 u85 85)⟩,⟨(R u96 Z1232 96),Z2749,(R u81 Z4574 81),(R u96 Z1232 96)⟩,⟨(R u96 Z1601 96),Z3320,(R Z6048 u82 82),(R u96 Z1601 96)⟩⟩,⟨⟨Z472,(R u119 Z2019 119),Z3832,(R (R Z6807 u83 83) u89 89)⟩,⟨(R (R Z906 u17 17) u50 50),(R u125 Z2341 125),(R u81 Z4222 81),(R Z7326 u83 83)⟩,⟨(R u122 Z1349 122),(R Z2864 u55 55),(R (R u81 Z4706 81) u127 127),(R u122 Z1349 122)⟩,⟨(R u96 Z1654 96),Z3395,Z6234,(R u96 Z1654 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11877 ok11877)
