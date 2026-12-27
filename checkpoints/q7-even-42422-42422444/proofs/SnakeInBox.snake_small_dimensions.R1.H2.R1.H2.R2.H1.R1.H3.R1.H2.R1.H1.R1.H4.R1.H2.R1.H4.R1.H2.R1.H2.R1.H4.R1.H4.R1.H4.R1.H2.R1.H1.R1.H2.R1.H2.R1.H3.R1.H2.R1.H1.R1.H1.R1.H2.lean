import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s12106 : Store4 := (node (node (node (node (node (lf 1204363) (lf 42336231399437) (lf 107762944606228) (lf 7748542346939895201862)) (node (lf 963870386017198226) (lf 14564384981) (lf 9224065665972369047560) (lf 963870386017198226)) (node (lf 1062952877965025420) (lf 1974481) (lf 882790193923571732) (lf 1062952877965025420)) (node (lf 12685107357) (lf 3277107) (lf 945840589646364698) (lf 12685107357))) (node (node (lf 109961364504713) (lf 14966972619) (lf 141303753916466) (lf 109961364504713)) (node (lf 8043618171440365453450) (lf 138003407790235) (lf 9002758780282980319240) (lf 8043618171440365453450)) (node (lf 11879686313) (lf 1135041812513849524) (lf 909818389160312852) (lf 11879686313)) (node (lf 1564833) (lf 3342675) (lf 1062940778772611108) (lf 1564833))) (node (node (lf 774704907479523466) (lf 8929188018558074372242) (lf 9224002615577585745928) (lf 774704907479523466)) (node (lf 7010483411371519295630) (lf 2105567) (lf 6124994649384040972300) (lf 7010483411371519295630)) (node (lf 31339772796951) (lf 138005018534075) (lf 1062958370958917652) (lf 31339772796951)) (node (lf 1459212463857270853) (lf 3309947) (lf 1062958370958917668) (lf 1459212463857270853))) (node (node (lf 10403111059) (lf 65426780905495) (lf 1107960283042840584) (lf 10403111059)) (node (lf 97318121824393) (lf 16644964552) (lf 882783596853755918) (lf 97318121824393)) (node (lf 16711622837) (lf 1056889) (lf 7748380190965030502422) (lf 16711622837)) (node (lf 114912455598217) (lf 1117009268907638868) (lf 891820483057057842) (lf 114912455598217)))) (node (node (node (lf 106505) (lf 130305886822541) (lf 107762944606244) (lf 9076743949046417866822)) (node (lf 828750302635278472) (lf 14564368585) (lf 891787497707962376) (lf 828750302635278472)) (node (lf 11745419407) (lf 16846348531) (lf 3355738132) (lf 11745419407)) (node (lf 12684992669) (lf 3178821) (lf 7305658335394219212826) (lf 12684992669))) (node (node (lf 10403029131) (lf 13893165199) (lf 1157562556476244038) (lf 10403029131)) (node (lf 103914386186381) (lf 1126020317460381850) (lf 7305793433487435923464) (lf 103914386186381)) (node (lf 168228903354419) (lf 136356019716310) (lf 1107976775717404692) (lf 168228903354419)) (node (lf 2105533) (lf 3514795) (lf 107756703334436) (lf 2105533))) (node (node (lf 1171471) (lf 46734814781461) (lf 639585916293333000) (lf 1171471)) (node (lf 270365) (lf 1777825) (lf 891789696731217932) (lf 270365)) (node (lf 65424633159703) (lf 138004951417018) (lf 1098989367538040852) (lf 65424633159703)) (node (lf 5839118407) (lf 954870333050617872) (lf 945866977925742628) (lf 5839118407))) (node (node (lf 3557007381) (lf 135804116164807) (lf 7231799291609604079624) (lf 3557007381)) (node (lf 11342766217) (lf 1941613) (lf 882783596853886990) (lf 11342766217)) (node (lf 1531963) (lf 2105585) (lf 1107967979624480790) (lf 1531963)) (node (lf 1663051) (lf 7896017197248293535772) (lf 1098987168514752562) (lf 1663051)))) (node (node (node (lf 172045) (lf 43435743043599) (lf 141303753916452) (lf 172045)) (node (lf 50031738724379) (lf 16711884953) (lf 1107960283042971656) (lf 50031738724379)) (node (lf 1433743) (lf 68727597867093) (lf 115454224138260) (lf 1433743)) (node (lf 12819325087) (lf 3260747) (lf 7748524308352129875994) (lf 12819325087))) (node (node (lf 1171595) (lf 14027448525) (lf 5239505895649074839560) (lf 1171595)) (node (lf 52228882915351) (lf 14967070927) (lf 9076689871766028861448) (lf 52228882915351)) (node (lf 29140480991253) (lf 13872528070710259286072) (lf 137447141163028) (lf 29140480991253)) (node (lf 1450145) (lf 3506545) (lf 891820483057057828) (lf 1450145))) (node (node (lf 783713206245908618) (lf 134704470319301) (lf 74769206771720) (lf 783713206245908618)) (node (lf 1319065) (lf 1990851) (lf 7231871351402665394188) (lf 1319065)) (node (lf 855785096552431766) (lf 139105067245757) (lf 1108019656671526932) (lf 855785096552431766)) (node (lf 117661570228418) (lf 981891933230809140) (lf 7748515307749944885286) (lf 117661570228418))) (node (node (lf 47832447049751) (lf 135804116066455) (lf 9076473698983914684424) (lf 47832447049751)) (node (lf 12483657866) (lf 138554371571884) (lf 9002902898769591320590) (lf 12483657866)) (node (lf 138001394393243) (lf 3490065) (lf 9076689879462610255894) (lf 138001394393243)) (node (lf 120410416455883) (lf 9298122882434240004148) (lf 1108000964973576242) (lf 120410416455883)))) (node (node (node (lf 565269) (lf 14027448463) (lf 1157559255793827878) (lf 565269)) (node (lf 102815008776339) (lf 67626072694811) (lf 7305658325498614562824) (lf 102815008776339)) (node (lf 11879702701) (lf 136905641320661) (lf 137447141048340) (lf 11879702701)) (node (lf 860289795624386718) (lf 3195219) (lf 882796790993436708) (lf 860289795624386718))) (node (node (lf 1663115) (lf 1728595) (lf 6124949611188743929864) (lf 1663115)) (node (lf 122606218076303) (lf 14966972575) (lf 76968230027276) (lf 122606218076303)) (node (lf 12617973941) (lf 9445854497302812229816) (lf 1107993268392067092) (lf 12617973941)) (node (lf 1663171) (lf 3449251) (lf 1107993268392067108) (lf 1663171))) (node (node (lf 82209907429036952849072140) (lf 1761367) (lf 891787497707831304) (lf 82209907429036952849072140)) (node (lf 100067236446375) (lf 581671) (lf 909804095509250060) (lf 100067236446375)) (node (lf 1107989974220062870) (lf 1153060609606910140) (lf 891795194289356822) (lf 1107989974220062870)) (node (lf 13490512069) (lf 963877534855512118) (lf 9076689888258703278118) (lf 13490512069))) (node (node (lf 118209782161559) (lf 9076770979996205891734) (lf 7231817306008113594376) (lf 118209782161559)) (node (lf 12684992653) (lf 1687726) (lf 891795194289242132) (lf 12684992653)) (node (lf 1126004373065261210) (lf 3391773) (lf 747682203089272858) (lf 1126004373065261210)) (node (lf 1679437) (lf 88519813136392) (lf 9224263857341322543172) (lf 1679437))))) (node (node (node (node (lf 1597579) (lf 114912724082885) (lf 1157516374034399258) (lf 9002920943954426413126)) (node (lf 963870386419851410) (lf 14564384969) (lf 747672307484622856) (lf 963870386419851410)) (node (lf 11879702671) (lf 16577896691) (lf 891797393312530452) (lf 11879702671)) (node (lf 16980091067) (lf 3309875) (lf 1107970178647621658) (lf 16980091067))) (node (node (lf 109962438246537) (lf 122609439694991) (lf 1157540566243360838) (lf 109962438246537)) (node (lf 8043618172539877081226) (lf 1126021967331868874) (lf 9076545756577952743432) (lf 8043618172539877081226)) (node (lf 11879686289) (lf 2023543) (lf 945847186716147732) (lf 11879686289)) (node (lf 2105535) (lf 3178841) (lf 1098969576328445988) (lf 2105535))) (node (node (lf 918820095555379338) (lf 8929206034056095482002) (lf 639585915219591176) (lf 918820095555379338)) (node (lf 8191075032088930599054) (lf 1826977) (lf 6125012663782550487052) (lf 8191075032088930599054)) (node (lf 30239992635415) (lf 138555311407322) (lf 1098987168514752532) (lf 30239992635415)) (node (lf 112163609419970) (lf 3342715) (lf 1098987168514752548) (lf 112163609419970))) (node (node (lf 14161207443) (lf 119311441748167) (lf 1125974681820758024) (lf 14161207443)) (node (lf 11879653543) (lf 16644964520) (lf 9076473702282449567758) (lf 11879653543)) (node (lf 12416524441) (lf 1056881) (lf 9076545764274534137878) (lf 12416524441)) (node (lf 14564270277) (lf 119859854688346) (lf 909834881834975282) (lf 14564270277)))) (node (node (node (lf 172041) (lf 1062963875027697860) (lf 141300398063652) (lf 9224317901636362715206)) (node (lf 972878685320454294) (lf 16711885013) (lf 909801896485879816) (lf 972878685320454294)) (node (lf 1433767) (lf 16577880275) (lf 107756703219732) (lf 1433767)) (node (lf 4228243487) (lf 3227973) (lf 9076545766473557393434) (lf 4228243487))) (node (node (lf 1155211) (lf 14966972559) (lf 1157560357721391178) (lf 1155211)) (node (lf 103364831715482) (lf 6241869853) (lf 7453367386077380771848) (lf 103364831715482)) (node (lf 168229171789875) (lf 136356019716278) (lf 1125991174495322132) (lf 168229171789875)) (node (lf 1515697) (lf 3424615) (lf 108856349179940) (lf 1515697))) (node (node (lf 43433863667727) (lf 64327135158293) (lf 6124958618387998687240) (lf 43433863667727)) (node (lf 270353) (lf 2105553) (lf 909804095509135372) (lf 270353)) (node (lf 135802102669479) (lf 2072701) (lf 1107996566926999572) (lf 135802102669479)) (node (lf 963883583378350274) (lf 981891931754414110) (lf 1098993765584617508) (lf 963883583378350274))) (node (node (lf 1237015) (lf 118211661586583) (lf 7748308125674411048968) (lf 1237015)) (node (lf 12416524425) (lf 1639371844329504812) (lf 891790796242845710) (lf 12416524425)) (node (lf 67623924949019) (lf 3252619) (lf 7305793441184017317910) (lf 67623924949019)) (node (lf 181424653697099) (lf 7896017198347805163550) (lf 1107994367903711282) (lf 181424653697099)))) (node (node (node (lf 303117) (lf 114912858300615) (lf 141298384650278) (lf 303117)) (node (lf 1270064576834273307) (lf 1794139) (lf 1125974681820889096) (lf 1270064576834273307)) (node (lf 11745419407) (lf 68727597867061) (lf 129749620129812) (lf 11745419407)) (node (lf 12819292335) (lf 3293515) (lf 9076689881661633511450) (lf 12819292335))) (node (node (lf 13624270987) (lf 14027448521) (lf 630578715964833800) (lf 13624270987)) (node (lf 86441664369572614550765582) (lf 14967070879) (lf 9002920909869565952008) (lf 86441664369572614550765582)) (node (lf 64324987412517) (lf 16712130805) (lf 891820483057057812) (lf 64324987412517)) (node (lf 9445588753034933305504) (lf 3309941) (lf 909834881834975268) (lf 9445588753034933305504))) (node (node (lf 927828394321764490) (lf 134704738771141) (lf 747672307484491784) (lf 927828394321764490)) (node (lf 1319057) (lf 1982658) (lf 7748380185467472363532) (lf 1319057)) (node (lf 1107989974287311014) (lf 139105067180221) (lf 693636808403271702) (lf 1107989974287311014)) (node (lf 1646665) (lf 1116999922052169780) (lf 9076680881059448520742) (lf 1646665))) (node (node (lf 1252047979033067543) (lf 9076798002144061571270) (lf 9224047651573859532808) (lf 1252047979033067543)) (node (lf 12483674250) (lf 16174932143) (lf 9076689875064563744782) (lf 12483674250)) (node (lf 12819325083) (lf 3211543) (lf 9076707893861119770646) (lf 12819325083)) (node (lf 927853687049044106) (lf 9150566947541339553850) (lf 1126015363751493682) (lf 927853687049044106)))) (node (node (node (lf 565285) (lf 122609439695047) (lf 1157560355305472038) (lf 565285)) (node (lf 120407194820755) (lf 67626072629275) (lf 7453232278088559411208) (lf 120407194820755)) (node (lf 11879702697) (lf 1135043461982863572) (lf 91262820859924) (lf 11879702697)) (node (lf 1564861) (lf 3227987) (lf 891803990382395428) (lf 1564861))) (node (node (lf 1155085) (lf 185823237144659) (lf 7231754255613330292744) (lf 1155085)) (node (lf 105014031999119) (lf 106390194915959185433296928) (lf 747674506507747340) (lf 105014031999119)) (node (lf 16376070325) (lf 2056315) (lf 1126007667169984532) (lf 16376070325)) (node (lf 1728707) (lf 3187075) (lf 1126007667169984548) (lf 1728707))) (node (node (lf 79724190736521) (lf 65426781003847) (lf 909801896485748744) (lf 79724190736521)) (node (lf 11678318759) (lf 196820500791334) (lf 7453367388276404027404) (lf 11678318759)) (node (lf 12416639157) (lf 14093889002893308837950) (lf 1107967979624366102) (lf 12416639157)) (node (lf 110514274869385) (lf 981891933365026870) (lf 9224263840848648126502) (lf 110514274869385))) (node (node (lf 118208171532435) (lf 9076798001593970114710) (lf 7305604282303086018568) (lf 118208171532435)) (node (lf 15906218125) (lf 1974385) (lf 84664811470868) (lf 15906218125)) (node (lf 4094124061) (lf 3522847) (lf 882790193923653658) (lf 4094124061)) (node (lf 44535388921925) (lf 1157532865501102088) (lf 7748542345840383574084) (lf 44535388921925))))) (node (node (node (node (lf 1597587) (lf 130305886871749) (lf 1157533966220705818) (lf 9076707920249398837318)) (node (lf 13745439023113) (lf 16711885015) (lf 74770146426888) (lf 13745439023113)) (node (lf 1450159) (lf 16846332147) (lf 909811792090447892) (lf 1450159)) (node (lf 12685058221) (lf 3326259) (lf 1125984577425539098) (lf 12685058221))) (node (node (lf 109962438312073) (lf 13893197967) (lf 1157559257941311558) (lf 109962438312073)) (node (lf 85837127663781805736280084) (lf 999919527894007962) (lf 882780298319118344) (lf 85837127663781805736280084)) (node (lf 11879653521) (lf 136905775538391) (lf 1062940778772611092) (lf 11879653521)) (node (lf 1548473) (lf 3318163) (lf 1107976775717404708) (lf 1548473))) (node (node (lf 918828891648401546) (lf 1744981) (lf 5534662808028219293704) (lf 918828891648401546)) (node (lf 8191210140627843104918) (lf 1777873) (lf 747674506507878412) (lf 8191210140627843104918)) (node (lf 65424633258023) (lf 138555311407290) (lf 1107994367903711252) (lf 65424633258023)) (node (lf 116561655931074) (lf 3416479) (lf 1107994367903711268) (lf 116561655931074))) (node (node (lf 14161240211) (lf 135804250415303) (lf 675614713312362504) (lf 14161240211)) (node (lf 101716168335497) (lf 16107765928) (lf 693632410356760590) (lf 101716168335497)) (node (lf 16711622825) (lf 2105597) (lf 891795194289471510) (lf 16711622825)) (node (lf 119310502109321) (lf 6641539518842936737816) (lf 945863679390810162) (lf 119310502109321)))) (node (node (node (lf 303113) (lf 1062963875027697804) (lf 108862456250404) (lf 9224471024023693590598)) (node (lf 972878685320454280) (lf 14564368537) (lf 945830694041714696) (lf 972878685320454280)) (node (lf 12819226767) (lf 16846315731) (lf 108856349065236) (lf 12819226767)) (node (lf 12819325111) (lf 3162443) (lf 9076680874462378754074) (lf 12819325111))) (node (node (lf 13624254603) (lf 8191291231262545068174) (lf 1157560358258262098) (lf 13624254603)) (node (lf 846764701413228684) (lf 8523603999) (lf 7748515291257270468616) (lf 846764701413228684)) (node (lf 168229171806259) (lf 136356019486902) (lf 107756703334420) (lf 168229171806259)) (node (lf 1515681) (lf 3178861) (lf 111055640870948) (lf 1515681))) (node (node (lf 96216999387275) (lf 64327135043605) (lf 675614712372822024) (lf 96216999387275)) (node (lf 1319071) (lf 1712289) (lf 1125976880844144652) (lf 1319071)) (node (lf 135802505322663) (lf 68727732084845) (lf 1126010965704917012) (lf 135802505322663)) (node (lf 113263121064130) (lf 981891932828155950) (lf 891803990382493734) (lf 113263121064130))) (node (node (lf 30238650343447) (lf 135804116164759) (lf 8707538817509052563464) (lf 30238650343447)) (node (lf 12483674284) (lf 138554573168812) (lf 7305658328797149446158) (lf 12483674284)) (node (lf 12685107355) (lf 3318163) (lf 7453367393773962166294) (lf 12685107355)) (node (lf 181425459003467) (lf 8043744285419708792884) (lf 945866977925742642) (lf 181425459003467)))) (node (node (node (lf 565261) (lf 114912858300559) (lf 1157533967026012198) (lf 565261)) (node (lf 1270064576834289691) (lf 67626072694859) (lf 747672308289945608) (lf 1270064576834289691)) (node (lf 12819226767) (lf 68727329169461) (lf 134148203511828) (lf 12819226767)) (node (lf 12819292319) (lf 3342667) (lf 9224263834251578359834) (lf 12819292319))) (node (node (lf 1269899) (lf 14027432137) (lf 5534653800828964536328) (lf 1269899)) (node (lf 87421577519247) (lf 14967038159) (lf 9076707886164538376200) (lf 87421577519247)) (node (lf 64324987412501) (lf 16712130777) (lf 909834881834975252) (lf 64324987412501)) (node (lf 1614019) (lf 3252619) (lf 945863679390810148) (lf 1614019))) (node (node (lf 927837190414786698) (lf 118761551708356) (lf 74770146295816) (lf 927837190414786698)) (node (lf 1368103) (lf 974919) (lf 8707610877302113878028) (lf 1368103)) (node (lf 1107989974287310998) (lf 1153060609606975724) (lf 747680004066017302) (lf 1107989974287310998)) (node (lf 114912455614661) (lf 1135014320561684532) (lf 7748524314949199642662) (lf 114912455614661))) (node (node (lf 1252047979033116695) (lf 8191327264458147414166) (lf 693629111821877256) (lf 1252047979033116695)) (node (lf 1417261) (lf 1966286) (lf 82465788182548) (lf 1417261)) (node (lf 16845889723) (lf 3244315) (lf 9076743922658138800150) (lf 16845889723)) (node (lf 981896882577490058) (lf 9298140900131284402234) (lf 7748524331441874059332) (lf 981896882577490058)))) (node (node (node (lf 1122313) (lf 13893198023) (lf 1157562554328760358) (lf 1122313)) (node (lf 120409073901723) (lf 138003676356811) (lf 7748380183268449107976) (lf 120409073901723)) (node (lf 11879702673) (lf 1135043461982863540) (lf 882796790993436692) (lf 11879702673)) (node (lf 1564857) (lf 3277139) (lf 909818389160312868) (lf 1564857))) (node (node (lf 112709673787531) (lf 185823505580115) (lf 7453115184498247565320) (lf 112709673787531)) (node (lf 122606218043535) (lf 1827033) (lf 882782497342128140) (lf 122606218043535)) (node (lf 16376103093) (lf 69827377979483) (lf 909835981346619412) (lf 16376103093)) (node (lf 1613893) (lf 3219847) (lf 909835981346619428) (lf 1613893))) (node (node (lf 114908697043081) (lf 47834326425623) (lf 945830694041583624) (lf 114908697043081)) (node (lf 12215189671) (lf 16174882985) (lf 78067741655054) (lf 12215189671)) (node (lf 12416639145) (lf 1056895) (lf 7231871356900223533078) (lf 12416639145)) (node (lf 14027399367) (lf 981897981551394894) (lf 9002920926362240368678) (lf 14027399367))) (node (node (lf 118209782145171) (lf 1777753) (lf 7748326140072920563720) (lf 118209782145171)) (node (lf 130304007577741) (lf 13577380161132188794928) (lf 747682203089190932) (lf 130304007577741)) (node (lf 12685107381) (lf 3195187) (lf 891797393312612378) (lf 12685107381)) (node (lf 51132458688581) (lf 10804822036) (lf 9076707919149887209540) (lf 51132458688581))))) (node (node (node (node (lf 13020315786) (lf 112713566560397) (lf 1157560354500165658) (lf 9224281872839343685702)) (node (lf 101715094462601) (lf 14564384921) (lf 882780298319003656) (lf 101715094462601)) (node (lf 11879702695) (lf 16443662547) (lf 91262015537172) (lf 11879702695)) (node (lf 16980091061) (lf 3350935) (lf 7231871359099246788634) (lf 16980091061))) (node (node (lf 9597722763) (lf 14966972615) (lf 1157560357452955718) (lf 9597722763)) (node (lf 85837127663781805736280076) (lf 1126021967331868826) (lf 891787497708077064) (lf 85837127663781805736280076)) (node (lf 16174686377) (lf 135805995245751) (lf 1098969576328445972) (lf 16174686377)) (node (lf 1548449) (lf 3440993) (lf 1125991174495322148) (lf 1548449))) (node (node (lf 918828892453707914) (lf 64327135158341) (lf 5682236760618164142088) (lf 918828892453707914)) (node (lf 270367) (lf 2105561) (lf 882782497342259212) (lf 270367)) (node (lf 65424633258007) (lf 138555311210682) (lf 1126008766681628692) (lf 65424633258007)) (node (lf 116561924366530) (lf 3539327) (lf 1126008766681628708) (lf 116561924366530))) (node (node (lf 115459056910483) (lf 122609976631495) (lf 6124994647185017716744) (lf 115459056910483)) (node (lf 12416524455) (lf 16644636840) (lf 747675606019506190) (lf 12416524455)) (node (lf 16711622809) (lf 2105593) (lf 945838390623223830) (lf 16711622809)) (node (lf 13490495625) (lf 7896017195049270280216) (lf 1126007667169984562) (lf 13490495625)))) (node (node (node (lf 565257) (lf 1695823) (lf 111061479538724) (lf 9224480031222948347974)) (node (lf 1269787) (lf 14564270233) (lf 1062924286098178056) (lf 1269787)) (node (lf 1564847) (lf 2007157) (lf 111055640756244) (lf 1564847)) (node (lf 12819325103) (lf 3244363) (lf 7453376403172240179226) (lf 12819325103))) (node (node (lf 10403045515) (lf 7583965201) (lf 1157560360539963508) (lf 10403045515)) (node (lf 17044242358287) (lf 14967070935) (lf 9224254817156718952456) (lf 17044242358287)) (node (lf 1482805) (lf 135805928128694) (lf 108856349179924) (lf 1482805)) (node (lf 2105529) (lf 3285391) (lf 115454224252964) (lf 2105529))) (node (node (lf 113811198828687) (lf 119311307530437) (lf 693629111150739464) (lf 113811198828687)) (node (lf 1319069) (lf 1153043564894748832) (lf 747674507313201164) (lf 1319069)) (node (lf 135801968320663) (lf 139105067245805) (lf 1108000964973576212) (lf 135801968320663)) (node (lf 117661167575234) (lf 954870335466537012) (lf 7453367402570055188518) (lf 117661167575234))) (node (node (lf 47832447000599) (lf 135804653068487) (lf 9002686722688942260232) (lf 47832447000599)) (node (lf 11678351498) (lf 131957301805228) (lf 7453232281387094294542) (lf 11678351498)) (node (lf 16845873339) (lf 3547567) (lf 9076680872263355498518) (lf 16845873339)) (node (lf 181425459019851) (lf 9150548929844295155764) (lf 1126010965704917042) (lf 181425459019851)))) (node (node (node (lf 303125) (lf 14027448519) (lf 1157540564095877158) (lf 303125)) (node (lf 87421711769747) (lf 50033349713947) (lf 7231871349203642138632) (lf 87421711769747)) (node (lf 7583703057) (lf 1675407238955171892) (lf 135247849357332) (lf 7583703057)) (node (lf 12819226783) (lf 3162451) (lf 91262820859940) (lf 12819226783))) (node (node (lf 13624369291) (lf 14027432081) (lf 630578717038575624) (lf 13624369291)) (node (lf 105014032031887) (lf 14967038111) (lf 9224470989938833129480) (lf 105014032031887)) (node (lf 64324987297813) (lf 16712130745) (lf 945863679390810132) (lf 64324987297813)) (node (lf 1630403) (lf 3408249) (lf 1098986069003108388) (lf 1630403))) (node (node (lf 927837191354310794) (lf 134154915848402) (lf 882780298318872584) (lf 927837191354310794)) (node (lf 3691372583) (lf 974887) (lf 9076545758776975998988) (lf 3691372583)) (node (lf 1107986675685179542) (lf 1153060609606975676) (lf 882787994900398102) (lf 1107986675685179542)) (node (lf 119310502125765) (lf 107214464335924) (lf 9002902911963730853926) (lf 119310502125765))) (node (node (lf 100615582834835) (lf 9076798002144061571222) (lf 6125012661583527231496) (lf 100615582834835)) (node (lf 11879686285) (lf 1966254) (lf 747680004065902612) (lf 11879686285)) (node (lf 16845856923) (lf 3277083) (lf 9224480004834669281302) (lf 16845856923)) (node (lf 981897982089117834) (lf 88519813005320) (lf 9076689904751377694788) (lf 981897982089117834)))) (node (node (node (lf 92369178460297) (lf 113813078204559) (lf 141300532297778) (lf 92369178460297)) (node (lf 8043492070650799079562) (lf 122610245001371) (lf 8707610875103090622472) (lf 8043492070650799079562)) (node (lf 16174686383) (lf 1117027414004367540) (lf 891803990382395412) (lf 16174686383)) (node (lf 1564849) (lf 3293523) (lf 945847186716147748) (lf 1564849))) (node (node (lf 112711552966797) (lf 185823505596499) (lf 9076428662987640897544) (lf 112711552966797)) (node (lf 122608365592719) (lf 1827025) (lf 891789696731086860) (lf 122608365592719)) (node (lf 1499191) (lf 1702428837122097210) (lf 945864778902454292) (lf 1499191)) (node (lf 5167980613) (lf 3244411) (lf 945864778902454308) (lf 5167980613))) (node (node (lf 7674638256168252850316) (lf 65426781003799) (lf 1098953083653881864) (lf 7674638256168252850316)) (node (lf 12215238823) (lf 16711753897) (lf 747675606019375118) (lf 12215238823)) (node (lf 12416639129) (lf 1056893) (lf 7305658333195195957270) (lf 12416639129)) (node (lf 13490512009) (lf 1080980471888609364) (lf 9076743931454231822374) (lf 13490512009))) (node (node (lf 963857191877664914) (lf 103972048106303450790821912) (lf 9076491713382424199176) (lf 963857191877664914)) (node (lf 130304812884109) (lf 1974509) (lf 84665750994964) (lf 130304812884109)) (node (lf 12685107373) (lf 3227955) (lf 909811792090529818) (lf 12685107373)) (node (lf 59928551710789) (lf 17247272980) (lf 9224281871739832057924) (lf 59928551710789))))))
set_option maxRecDepth 524288 in
private def p12106 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa241588233036502960e681d1055e029218bc34d062d041e14a81068227044c06f464b807207ca116c2950ca1042601881090c9608b232bc25b06e51956079817f01dd194e07480da814b0a0c052465183de0dfc11f464f8216188a323c0db0c8e03ca326c1d70365192e06d864781de06340ae86468c9300ac0804647824205fc09e40cd81a6033408480508857042c06f40c3856e030a04ec191056602740624413840a07ca148c2910115045e085811685df0bfc17743bd81ce052c06e407d80fa104a052c07d014907c603e81f0876701f421542cf80fa0ef20d9c07d059d04f603e81b2827704f40d2813a86d30e941d94367840e0b1a17ec05b004108be0bb80f080fb0d9c1b482e100fa077c11782fd06ce0da4170807d03be0e2a1c6c14302510d0e1a1838c8c7b0a5c11e440b853218f21fdc02d040e07ca17ec40b001a0fea08bc0fb005603ba02cc2fd022e0162322c295047d188e01a817701e50e2e0de801b083d0d8e3118128838307041c5862b03d6083c1b181d08943003c2504643851a022a320c25903a118ce005851e838307040e981cf06c709641b1462f83f2071a313c5b1091b0064286441f883e003c005850a883f121c00c8450842f03a401241dd8036107a0cec21703ba07320acc147025901e60ac848d039e03a406e8079004905660ef848c82af05640ce81568c230064284448d801e123219cc0eb06710e2607380da86c708ec1cd83970c560e240f58363038110a609781288357003c23a419f801e1192083c1ef06fe08f2071c19f0356041c071815501b10a1e08380e301b509de07481df039a073c0128227050e09da1b9c29706e5109e1bf81ee884b006c211c0170a65107e00b800d08ad10760f38406883707540e6441983b2073220bc1d9039d105600684988827101c14082ce880b1664201c0190a0d0fd6142833887e704cc29343bb802e14721dcc59b0763005c28f43af875e006c0068496875f120c007859887570e941c983a7852e07b411e81f9048a071a1d1c38903810e1e232800f0aad0e1619881ef04b20de610781d086ef0a5c0e681cf041e09641b9c1ef06fe0cc21b8c22903990d9612581350c690d8e0e9820f03990d860da842080e704a41b9807286b304b41ab839486630a5c11f40c986c20cc2053c0c9014d0d5e1c3838485b70ee416d4355875e0dda13fc3bb04fd0b6e1d582da85770e9c15d427f874609fa091c1b50c2502ce06380b28197034c091405981960162048c2ab01210bf61b182fc838706d40e1405f81a6017a0f9c1b903e5031606680c4838f06d40e34241837609020e7c1b7039d07360db81cc848706ec121408d81a20232045c0d1011507d60dc81f486730d9c19c40c3819a030a196c36506b10c361b2835685970d941aa41af805606ba163c1b50c6501e60688078815b062405642c1807207da136c22903a10116013805b008908d60178234845b00c41b841af81f603c20d1c03100ad01f6308836905ee044416582f5058208b403e83b104da068c03081a980720de20d1c367058e0b040d781a302a209d4196407d85960da417a82c105ee04441168039037218441b383650352068c1d8826d0c7e0c342098403082e106403e830902f2107415383f280fb0d9c0d781a306560ca40a8807d000d0c361b3836505820c3431782a705b210a420f8405084a108c1f9c16b05320fcc31383f4876318441d8841b05b2109a1d8c2d705aa10521d4c29b03dd08d605a80568247048c02f40a5846a0b3a03cc07902be0ea2048c0c902f602440524137826604dc29743a9850e022a1b8c10901e508be1b483670c41045e1d883a906e1016608b822f00b118fe18182d286f706dc169436f86de0dea31ec16b0c3d07160db81d9038918ee01880068c73018420846378066001a31ac23b0c3a04a2319c1e7038518c6016800685fb045c11782fc860f0c1c169462f8352068c1868178885f09ac0e8442d852a08f2055c0cf015510ae0678181031a06ca210c30505a51046014800683e306d411982b1077a0b3c0f88289038d0b0e16082c303650ffe1ff83fd03650ef611983bd059d101e0da81c4877b075c11643b585ae14e21bec30906510dce1be8372815b033c01f80ac86eb0ef41b94095847a02541cd83b506e90f160158006877f0c24169408981a20222060c0cd01810eb60db8006873f08f41c7c1ed06ff18ac1cd43798372001a1aec1b505a507de0dc81f6839706dc0e5435b86ba0d6a1b6c3c506f10dae1cd83b5077d07460db81d0868f08f41cf831706da0eca1a1c3bb075909b6185826c861b03541b4836706ca0b04186830906860d1413682f506520cac1498169054a096409f821d068e187c16c8422868f0b6420f430d86d20bd42108365041e18bc1a3834302d20c1418682d905ae10b42038427085e0874215829703de0e3c1b5837f0c321042317c62f043a0b6416b84268c5f0b04152862d83760c34169442185ae1082315c3b5071d18a60dc8207038d189e18983110c4b04ac311c61d04790e961d2839e873b0ebc1ce462183b20b8230fc23f025a18761cf83a507050df61de837c84db0d9c0d781a306520cac13681508c3705140964619826604aa1c0c3af07010e4e1d283928c2f07fc0f6438987760e2230ac02700b60152309c027000d18461b4810b05ed) (ReplayFast.packedGroup 6 0x6c114840f033a089a11ec09901ce006c2de422984ca0cd41be41d380320ff20e5c0150991039e0dc83be8133026407380190a99039e0dc863f0d86087409280e7048e072a073c21d011e039a0e5c00f096d039e11c80390582192c073829303f2072c11e81d307460e5a04cc16b05320264114828f851e0b76199830302d6196c1d08357025a04fc195428f848a0d2a114c28f04520b7412482470a910b760b5865b07420d5c096813f085508a611482470bba050c20582590cfe003c259422982d6196c31b83a106ae04b40a184ef04520494007849a851f180c123864d026a14f204cc099022706e431f40998226087404c837b039a074419380dd05ba0bd204cc21d024a08e40478099051e091c1e3814309410f1e10e864108150a3e0b5865b0c6e0e841ab812d0286003c22541138bae0a3c0b5865b0c6e0e841ab812d027e044c27583c709e1175e0b585d7028604b41c183a5051e196a04cc033043e039c04c45d78b360f1c2eb463782d60a64332434b860609c4360812f06960f0e095833f87860cfa2edc1b90c6d01c614c816b0cb60e841ab812d00e202521c6c5db0b8e0e343064279860609e2365c0790036006428682d905aa145c000850701fe10ac14383bd029a0ffa364c57d00c21562363c50300c213e2362c0190a311b0e00c85468d830c0c199831a8d7f0b5c2f542bb828e0aea303c2990c0d1af616b82d90a8919e628f854f85aa14a2190c2d70af10b9617f82e480f3006400d832100f2143a289c00f0921143e16b8516864300641908019003600041fe80de89e7051c12f86348643006c2834255869e0c8203cc01900f10566181825480f30014169801b00f20e2c0ef867f05fe056203cc0790a250f1e1238678864b04d432642cd8286051c2ef425584aa09c204cc21f03a101e600d8019013201e20acc32505c1034e00c84f6819f097c279815880f3006403c82e9000206f428380df021606c416681a7019e034c077820b008604021b7c5a50606168a1adc0190a1d037e08580de863f0c0c138429182d604b2059c35b01660dbc1e3427186660c7a0e0c0050c7d01e600c8079013307a404c4079803201e428781ff05ae145c00281bd0c7e14540e0407984e20a4403c859e85e704940ef80e901b60bcc172427184e20064148854e8d77003c22e454f8d621602138c08f00320a4400782d708ba19fc138854e852300640de841f0cfe077c13482910a2e0b5c2834317826a0c5a04cc00107fa0294287407b80f60262138c27104d2019a136c4f900c614fa0d1c1350b8501ee114811104da01ec0d141918016122204cc09903210e5600b8522870b0a5c1d083950709089e0d9826f044e0742150c2a103e91ae600b857c8133061408882290132068a332c0af012906460008229030a09b4088805703221992346c001044a1a3204ec09d0345185e13281ce86930a5c30b42a5854a0d2235bc24b04791ad60ff838e818b06440624535802e14d2198c4f700c6148a0e4c331039207ba359c25d06611ac60328510871f0a5c1c7863d848e18f2357c01b002a132a356c16903091a8e00a86a28d5704d409546a985720312263c6a5098d1a9e009801709791a9600980110a151a8e00c84b88d43092c175414f8216053a34fc57b002e1402159c2b30b691a76144828d05f916be00d85ae832f00040cb81f68d37006400d85108d33006c30844038036100a34bc2d90b3d1a561b281450b711a4e16c855c8d23050c096468d8d1a07da347c05b003d010602d80408d1b0614088809d00ad0f0e1ab83c2895312a400c84588d17005c29e445b802e003422d44f5801613d2270c05b09c10dce12e837289c30bf40b1c16300450226044801e8567005c29b41978002016c0cb82b300a5065e0008196851f091c1248542832f016c30a8053032e0312045c01709c10226044808b051e008a164c28104a902ae0558040858704f416182c904e91a2600584488d0f09ac0e7468584b219fa073c1f7055e0a9a06cc0e701b11a0e14b839e8c3b0d3419f44f38c3a08ea1f5c2d909e50f9e07480dc87cb0604055406f80de0fac03683e680df01c403783e481ff042c32a40fd81fe03f409e46818216194a33fc1df039d19f600d867c871b04cc1c6467d8032137233dc12d027e0cba33cc1330c9b05ac14c8624814b08740f980a503ed191e07b810501dd07560ea864c81bf191c06f46598cb207ca33ac2310ce9187e102861e8213042408940cd806203320c2c031030908be01a822e82c7058c0454677807207d2171c2ff05c519d611981c284a30944203414f829e037a339c271039d19c601681f48cdf0bfc170466d84ae101a335c2ff05ed19a611281f685cf0ccc17140d181a60344010429180c603a406e802505ce057c14841198232040228ac6690a2a09242db4669848e092c285466783be0dda332c2b70189198e12981b28cc308140fa4185822203ca09cc1cf04660742086c1850271040e08681030279197e0b480f08cbb092411e436b847a0dac19f461f88260ac40fa431d8222188a15ec1d905c90aee12f861e84f704c4095427986660c72092c1df0399046e001812502360152139c27b057a09e20fec1bb036e0a0c13941fb83f607f415d465b853208f21a1c2890502073a175c25d047507ae0f5834305d519660e381f50386)) (q (ReplayFast.packedGroup 6 0x7641284033806602d210ec24b026a0d1a0cfc01b033d069e0088013001211420c4c507002612ea04cc21d0132069c0928076823b0b5c2c340eb866e03ac171411983b20dc2021c05b008502b61028229038e047412b403f831200fc08c80ac80af00cc0e98225046a015c05e82a6862300e406f40e181f200ac07840db81c2036a111c629025a0fec1448223036509be188826f0365075e0eb8263039d0c560058482862705ac1a6829b07850c460eb861685330a642f9829b0bd90a6614b82990bdd0c16006846885eb109c35b42ed802e14e2173c2d70b710b76005848685b7003425642bf83f21a0a0c7c18f01e10ade0da83be830f0ccc181831b030e0c7a158c0010222015a0e6c32f0656073415b828503650ab600080de851f00340058001051e0b541438517085603fc0a5428f80160b640068506829b005c00c84c6826f05342f481370b55099e248800b0a2d09862f5825d0be1096e00d85f6847b0a3c11e85d904ba177a11ec25f04c217520a4c1450292096a0d1c24d0ac506762ad801b0add05862ba81450acd05360a681310266150a0a6c1a30a1904360ce814d060a0d3c18d8161021905361a7823c829705340a5813c845308141148289038d034e069855c84ab05d409e4243880609061dd8598825f009c02d812e846f074c1a0818480fb076403e4215869e0bb20f9c1bb035901b616c806c82e305c41a240bf800608ac05f811500ad062e15882f88097062c02541cd857e0b1413a41c9840606ca0cec30504a904e6109841a823b06740198271042a104a049c267036501a60b5829b03de0e441aa8381012601a409540b5842a07ca03ec1cf00fa0732016c02d016903a614b8393074a0722059c1b90c6101de03b8019002a003c219407780ee115c00484bc80ef0044005843a80bf006435d402381d2008a026c269048609040e8813905620d0c0d9403d8cfe10740928281056a19d40d9402381b606d40f3841d058e01dc0118237000e013401e805e80970ab402580b280bf047402f418f82f2063c07742bd8c420af40b283f5082d0b3e14181b280ff001415c82b500fd046608c862285870b0c1e7831307c10b0e18a831107a5078e0f184068087009c022818900850b0601a80de848f104c33081f1045102d61038246809f00c405d80b5009e03cc32a817884df09bc0e8425b8aca096c2b342a1828e050c251429185b21222036c5330a7e13e4297806d0a050a3e2af856304b6158213fc2d90c1109de10481c6849b0b642b841df8a2a16d42e5824d0a2106fe0ef867281cb0b640df40e181c2039409e4231806200ac218407d856a070c118807c81a3084411640cf81a2033a06fc0d101bd0266068809881fb034407e427181a2198a081c0d10205075606881d4848f034432c407d81a201f20f8c0d103e1085e06882ce836703440d9413d81a204f20edc247073d01de1f3821700ee057c32141d3806619a20cec0330c3d032e02f80cb0339023603f815f011906c60ed8686835b0c2c16941a7843a10620d0c29503d903460e980d103420fe400b83f6834306b40d381b10342003400583fe84cb09a420b423d85fe0bb20e9c1d30802005c204423b821603ba068c1e701a108a610281c283f709a41bc41d38036074a0dfc1bf0b1e181c30041bf837a182c14d8590837b0a5c14a8594833b0474077410f84960c9203dc03100f6001a067c10f019d04be02886a900a904b610381c2823f005435241178056191a084c0370541041616b85c4819f041409e40cd819a0422052c21106e501b6007801b002a029403680c7019e122c21b86b3073618ac1a48117091d033e34080a4818f1b2c0d440b185aa128a057c2d50b490296036807185b2100a036c06b0d9608e40368071002a006c00780a5036e001c13b802b086d0296007801b00e21a04244407180da01c400d8019014a06dc00c801b0842145c12f814708161462052c06b02ae08e413985c504be051c1ec840b0842151a03ac357052101c603680710036006403a4099805a029203ac2470a2e097c0a380cf047605a41cc837500ea02bc16b818509cd01c603680190aa20b5c293406d80d602640368071018e003c06e8297037a02c425440dd836e1082058c333047203a406d80dd05ce0ef409f814d023e02c41be83510585031e038806d0612026400a801b001e0dec063830905a6000c1de85c30c7a0e841ab848901d2103426480dd027e053409680fd0cbd031e2e086b50b8501c60368099003201c404a80c70286147a063c309052e02c41a7854103fe0d243418391048a0e04214827081631b0413c8245025e0d8a038c06d00e202560db83be80e3006c2cd81430036005403680990b861ad431e83a106ae04b40b483bf000603c426480fb0b8101b604c86cb00e206dc00d8015000e01b404a80b080db01c40db86cb000e005400d806d016300ac266406d813201c40078019064601b41bb81df08bd025614b819c80db18f41d0835702d61a44036407181320a5c191801b045203542e3816b00da0a3c2e1406d852e05ac123863d071e0dac038864d012a0e5c0df835f0626102c06380b100da09fc16d81fa84530a5c00c82290a8e067616e8245033908a62e1863d07420d5c114812d02d60e32114c1430b3506760b5834a81330264073819d0479089e007848a833b) (ReplayFast.packedGroup 6 0x17c2e441878d82061c1964191832214320e7c1cf092507b627a846483c30c5428340f781ee03ba0ecc0090995074616a85b8839f002c28c41c584960c5a056c001015a091a0e0c613099106fe31781ec81bb01f406e407782ea01da06ec1e901ba077202fc07d03d201340d8805f009a16d402682db0363047c0d881c1023e06c42d681bf05c606dc208801309b10706365803d0bc506c601e811f0362070433f812504b2083c0e28611066600641168530838b16a4199822d0bcd070602685af0bc906c601e81d0823f00f40df80dd05c606c400d811e836316cc03c826a823f14d406ec03d01ba06fc07681b700f210440ec40dd81ba07840e881b1023e073c0db86390822071428585570cfe050c12c8365038216da0e2c1cf0cfe049412c820f045a005c29d41b183a20b5c0d840dd83a20ccc06a804d036e071433f80dd077e09642db86950a15074617981d103c200540db80790822006425d41e1837e03b20e8c2f3048106fe01e81bf03a20af42d641bf83a206fc03c821a837f09940f081d104d206dc1df85ff037e050c342840a84d30744190826584ca0744179859c84cb006c0e882f30b9d086e0db821a837f06fc2b6421b878a088a0f0c03d009a07442fd801b0b91074601e81d10cce013434d41d5803214420b0c2cd02c215820e8c667039f013415941758056037a06dc1750216036a0e2c5d1066616d209ac01b002a1312026c07b009903060e281310269024e0608195065d013613481cf012609a40268265007a12d4005854a839f07840e781d104360752049c323012609a2176c5bb002a1332173c00d09550af600d85e284d70ce4111426981320134134835b0b6509a602680990695088e35784db002616ca10bc21708aa00342844217802e0d7a0fdc4bb0012114a0d3c223034e003400b8432826b04d42d141c587e6141a026c62d009906c60e2801b0032145a0a6c59900261342041c305070d013604182690cfe020c132830b04d20534127804d036207ec10b41b187160c6a0a6c38b036102d60ee841e811719f404584e8810702d4041411f823e05340ec84bc816b02d4135867e810702d40f48083036e02d40318007005601da0d8c1b10b750ae615c8449002e110a15cc00d00161372127c38b094a002c29640e38a2616e205ac0e3012702d404940e381c6093c17380170769093e07180190036143a071c0e30485071617685b8810710bc041868681270af40e284170602024a10bc3a902d60e441c0867a811b02340e14093849e024a0ecc01b0d45075e0b583590751013618580650099038e156810b03b219ac07141b1801a12ba041c1b103ae020c15c821680f706dc03d435f801612121aac35500fa14fa1aac53f00f214da1a8c69d09c10d3e00b852e8697006c29a4349800a10821a3c02f06810d1616c86be86670b640068017068a06d416b833300fa0efc2584333836a00f41994345802e006c16b8539077e06dc2994343802e006c16c8532846f06d411b4341836a001a19cc02907590cce1df8544853b0b1c14e841c864b00ac1d6432185ae17f215fc0f702790a7612282be83e30b642df412d83e204b2128c017002612fa11bc061000d058e16c816305ae06e404c83bf0b89088e0d38437001612e20d5c4c9002214320cbc1b9032e184a0b1c2d90132005c00684590036004c00b84bf0a66081c338829d02c604b2019c2070066088a0cdc20707f619c40f881c282ab06e411b82d2823b00c408880ee81db0d0c0d5811d05c6008c076833902aa01f4066819b06820c94190833301a20974006825086430034223419b8b0a16042a9857d064e13920aac1ab03ca0c82076c11d029e0c82071c10b01c610ac1c4815503360634079864901d90ce619c801709fd0d0e0d582b706410d06006847a867306ac08e84fb0016008c23a433585fe0af2190c1ab023a0ce419a83210046003416a847a867301f40d543358b060034011847e864f097406840db82de036a18fc10b0ca60e2a0d5c69f023a006c34081aa863711e40058500860f06ec183411d823a15e400b84fc84a706d431f41bd880e094c270411d823a0c6c18f82d905c60adc1938335037a1654006847b0627107418982c6866b0c6c16c8327007a003400b844e8667003424043278afa00f423a800b09f50c7e18d811d05b20c7c2c08591007a0c96006847c863f09942be80170a050c6e34f801b0af6006427d411d863e162c08e832508ee00f418d4325863e00342bc431f864a047416b831f007a003423f42e585ca0ce4337432585ae160a190c2d50af90c7e16c859286370b542c4411d823a160c00d858c823b047400d8320821b091408642e38afe005c28241e586160d720ecc30b0099058e0f281d88043058c0104289851a0a2401042cf828a050c2b942af855e0cba131c2af059d02e605c805284a30b642338251019a1112128c211020e09141c58469036a071c169826308da0824128426385c6098c23342e385ae0b8a189c1f9048a07b4181c37f08590b8e238830b06120c0c235847308de0a541a6821d08990a9e099831284c7037c015825188ca004c21a4235882e106412c820f0459020e1358063010508a60b5812a811b192c0f886768107023404142138a82151c1a6854283c3078413182130125078620d8263012507660f081b2816b))) (q (q (ReplayFast.packedGroup 6 0x12c03681730331012e0368093021a012a049c1bb05a206dc001805b025e01440b781cc809701b405782d1012606dc0dc81bb05520c8c077832b065e0a1413a82b501ca0f341e583db07c60f740a1804a815f06e40dd82a901da0a641e680ef01ad01b6078810d00da02bc06740f18006040c07c813501e101b603680f9019d01b600180f1031e05f40c181b7007206e40dd82a901da01b414c83d105b209e409b406d837206ec15481b5036e03cc1e8813100d903ce0dd81b703720392077c00301e61954077818d057d05fe0bf818182be0574347417f831a0ecc09e817f004d05be001816e828f008c0a3416f832606540284147836a090a090c121011101ce12f814700e505560a584de821b0ccc01c40f5803a002c0fd40d388a6004421c40cb82de095202ac41d03ce19bc14582e4805f00bc02a407b867601ec07a80cb01a60ccc01c81e9023a044407d8623099203b4100862d0b7e0e3c086868281970ccc06540f58666055203dc33300720cec03d811d0222060407a818901a607fc17b82f905f6083c0f54189866600e403d80ca830300e403d85c082ab01ec01c414f8c360aec1c183ab0d9100de1108037053e07da069c5b1066617e204ec01b029d015e088818502aa08940e98057013900f6069855f007a119c00584f682eb05d401684c082eb004427b416b853605ac127416d802e062208cc039009a04642da414f807200540e0414b802e00e209fc333002e0acc05a854682730aa401482a2826b0604013412d802e1af2092c225032d02e61018271029500a6014805b045602e2020c1f30249009e0138040824b0b5c16c85f68157009c02d811500a202dc055408b843e022a08fc24902270c0c0d040d781ae0f6a085c0990bf5041616b83ea82031a3431d40e781aa0b5c05285c48107067c04140e3826a0532066c2510355022e09c826e806700cc09640778046167a03ac04900e9008e0668022807300e401184e705b200e426e84eb011600e401e8688807301dc03a80390b7e026410d40758072008c03a80c38186090a070c0110989030e2cd803d03c101d601c80750186189c1298104818702640db80750362030c16b863f01c5030e03a8253013206c416b826680eb00e406180750c4e032e15b8104818701f403a8163059902ce180820c80eb00e403a80b30b86171c14a80c30b62005426481db03f207fc2e080fb05dd030e03a80390166171c0c880b5852a0c4a059c07500ee02cc0ef80c3020e083c09280b481871b142dd40b3816601d2049c0c3012502ce01e8235039d01d601c80750b5602642d64075807202cc03a85bd019616ca03ac09900e9032e08f8226816700e4059807d0b7902ce04c8039033606aa01cc07700461a5c01182d9007202cc063c361048502ce16c80390046169c0598211052a07bc1c8839d018e166432e8506818f0b54187836f06b902ce01182d900720294089859c815f05b4070403985b2008c1218023014a0adc01180af00720b642cc86cb0166008c09a4039815e00e403b819b01ce0b1c20e82030196031a073c02305b2066c26280090905031e1448256815f008c06382d9015e169c2ce829504220bd4283402b805608240d780fb008e0bc40c0830c818f01dc0118696815f0b642d14077815e0c2c1ae8076815f02bc011807703ca0292057c04d004602ba03bc07705b2008c20240af820a166a052c2d9015d01de026862680eb16c436580b30395008e03a807705e601d4011821680eb01d433e807700ea13a401182b900eb0294080807500ee0c4421582c102ea04fc076822305da08440eb40a58c5a01dc08080a503aa16d2052c31f00ea01dc08080c70b66029432780ec814b0b542dc810b029e194c0528386818f031c07381d08203008c0ba81a681ff08840e4407780ee05d400d86a680ef008c03b40d9806a08da03bc2b900ee01d40f980fe80ef07740d380d9036a01dc03a86390202003400b82bd08c60c9c22641018c9e01da06cc07701b2076422d40d980ee036403a40ff85aa0b8a06cc00d006a042c07f823b01e605cc08582d50202066c08b80d909690406143810083b300dc123414b83c6072206cc14b01b204f203bc077042d037e0dc82d281b704cc11440778026003406f80db00ed037e11880de81b701d418880ed001a004c06f802b087a084421582d5027e10fc0eb82b7088101d603a82050a1a00440ba84c880eb081c0ba8305040a036c04c807503b1036e10280db099a0024249407580be07a421582c1027e01d407642e7836a0f12102c175040a094212cc6cb0a65093e19f8618840b02640d8820500fa093a102c01b0132047c03e825882130814084425981ba0b9a06dc0db062e09642f0801b0b55096606d831704b216aa18bc0db040f01f40fac0990362093a06dc2ad01b504b600083fb040e04b40fa40db81b60c543138315036a143400883c509910c5603e8099062907660ec848a81b7036c04c80db00fa036c18ac11f0169036e159810b01b603cc0158250860b02640d842f38d3216a2171c017001a118216dc34f0b550b360d880b4857b005c006845c8567005c135c00d08b109a634585bc82e30d4c0b8407580ea0e12132c4230b6109660068023094d06fe0958625070609141c981be84970184076422d802e151a044c05b0111043608685c28437) (ReplayFast.packedGroup 6 0x11431f825d004600f4068829502aa06140b4827b057614a202dc023008e01f402283b0809f008c02280170a55011e365802304820116022804705b21b2c2858259060a0772023c2d9008a005c36585b1060a0b72022c03b047201f416c8047009e12240f380570089011e00b8046809f002c023c07d05b214340238245083a01f41354047807601f416c8047009e0e0c1d2842d0a7a014e01680cc809f009416c82d70a8a00f40a18005025218fc09b404585b201f4134807d008a070c0fc8407048a00ec08982d9008f14341998546808b101c03e802500d60b6400b8191019a0d4401c4043807a001409881370842171a01ec6cb007a0b6402181f50bc1010e01e82d900fa0b6a01ec2ad008900ee021803d008e01341a2803b0079011e01e8043009a011c0f980e6808f010c16c8017007a013402183330a8e01942818001084a033418380470066084c2a1816b0a79010e01180430a0e013c01e804300ca002c24180530c5a169a029c0390af200940358053004204940704053807201a41078011098a044430a404f80fe010e011803d009a07cc00b8678807b010c01e801700860d5201ec04f007a01e42df403d804600f402d85d4809f009403586b100cd010e16c807700460e5201ec017007a005c16c8052807b0134073803b800a06b2012c03d00c6009401d8043009e17d402f810a8087010c012803d00c6006c03c81f0809f0b64021c03b004a008c01e8063009e0cc201dc07d004a00f4031803b03e200ec012803d00c601da01dc025004600ec00b83308077009403e801705b209b2012c02500fa00941668099004b008c03d824300ea005c03d8023007a01d40308001004a1494023816c804b01d403d804300da008c04080210076001416a8529077e094c29582a70049020603d8075004600cc0b6407580f6008c0418021010201b401d86cb007a018400280010a0e00e42cc8075022206141c182d30caa05a4355802706de0d8432b8179041e02ec1584083807a018c02b408180f601fe011859680f70b6401d406d80760b64011803d00c21b2c2c38023007a018427e807b006601b203dc24b007901d60118393074a0e9c121406d8022130a01dc03d00c200ec35c86c680771b2c132803b0066033201dc26900da001414b803b027e00e42d5850d00f606142e38169021e053c2e1863f0b8900ee011859b0b9a00ec27686ad037d01b603a868b0046005c09f851e807b01b403f803d0d9615ac0d8808280ff01b403f803d0ab206c40f6407f80da01f403f406d80460b642aa801709ed00f6011806d01020b5c01e408180460b54036c09903460204036831102e9020603680810072022c16c855881030b6404c807f802e13e2036c6cb00da02642b5406d8d96008c349405d84ee061a02bc0570071016602c8522808f08240d780fb07ca011a02dc07d0ba1016600b8076809f00642e8400f804601641998163001e0b5c02781b703620efc248404f801e0ccc148810d0666039c17f830905ee03ac0b88102801f003c027833305b20b5c2d880950b710166027824280ab0044028c0150a39013e02c8051056e008c1b0804f066a1732027c04f00b2008c1b081090042014415b80dd00aa1052027c04f00b30adc1b0833300a20b5c19a85c480a704642df405185b2008c0288361004d0146011830f056e0b54028800b0a51014602a84a2809f008c15b836100aa0782025c0f501a501162cb80170087008c28d403b8a3e04c42e6402f800a0efa014c3bf0bb1000e00183c4804f168c012c0170a4d00862ce80170a41007e3098003828e007c0108003030a045c065817f010e009c01240038222016c0018615009e0142013c68f05fa0b4416f832a804b016c01180050d1e0bf401381fd010200940b78152804f000c05e807f00a50096002808702ba0202010c039036a06dc1a1401f85a2008401383370652008401380290076057c0ae8025003e017419b815b021a069414182d9005d00ee19b82d1065500be13181bb036a06dc1648159061a04dc1ea83d107ae0b0c19e860c80530b440148181065500a60b281670d1d009e16b81b7049a06ec0118157036e09cc16c85eb0b8a050c01783d8804306ec01181b70096055c010802705ae00a413f81bb036e06e416c85eb0c1e18140a1829502720f6a013c1bb009600840118157036e09cc01c802707b20b5c017c1b7037600a413f81b5036e097412d4029836e0932013c1bb036e06e40138029028a0b3c0a181610ae2138c0688576805306dc1a24027837606d40db8149004e050c0ce4027837606dc130856880430434010802701e204ba013c021021a016c0dd82d1000606e408a80bf00a203141524021821a016c0018021016e04540284021821a016c01080f1005d0086086805b004e0b141198020804f0434199802701fa00a40da81b90416010a014c10d0666009c090813c804f016c02481bb036a06e401d8045004e02a404480ab027a046c0938029043206cc105869d05d208540ef83c900b20f7a025c1bb00460b440db800300da012c049803900b6014405b81510399024e199804b00da06ec0118005000606e40498151031a0654051818b0545024e199804b00da06ec16881b700060734049809f01ee04f204fc1bb000a0b4400181b90152027c15782a2812706ec16881b7039a)) (q (ReplayFast.packedGroup 5 0x84007805b0065003e0da8297014a03a41df83c10c3a004a005c03b00420e3c00a805e800f002c0da80068017003c028800a801f0044005c035004e001401d8021007a002c00c84d1036a003c26a82d509ae00ac1df801280570a541a6821d099d002e01e8035001600ec01080390b32047418e805f023e004a007c00f0056131201ec507006b001401d8021001a005c03080350486114c06c804909ee055412e821101a219440098293001e08bc0bb803d007e0b1a030c00d004e00ec07680630026001401d80ed004203a41c180db00c1018e002803b0042003400d82d500c6005c00d82b70a39018e251829d0ba5018624a829d048500161dc8061000a006c061406180fa0ee2023c04d008e0ee202fc03b004207fc262805b81f61682023c05b0376011c071405b85aa016c0f2852880b707940274007806a001a027c01701490006000809c809300041a3404780020f12022c0010681010e00085da803f000400f40078002001a01ec001014100ee00081a8806f0acc0c8402f884a189a001c001000500a60248038804b000409140138a56005c2d3400b80020b9a002c14d064a0006002804700fa0114011803d007608e4012806b0026009c000823d00520d9400582a0805300040148023008a153a000c02f000100a6012804500460014023807d0932147c0428001067600ec01e85d9008601ca002c001000a108401d8025007a011c20e824500520bac1d0835704ba079c0228023047201ac033866d018204ec047827d05160a3414084f30c6a04ac1f7806f0282032404b809b076e0fa41f6836d055605ec0538011012100a6023841d048a000403e8045004600f401d8025000a166c0098027026613cc014401386920006023807d008a008c000859b0046011401b802700260004023803d007608e4012825d00b60084056804f03ce107433685a1018204ec1658281069a0fc2027c03b0472011c022802300b60084056804f006e009c009803d004a114c24f86a106d2071202dc013008e00ec05a804f000201140118482809f0a3c0118045008e01f43194037808e01f40228023006e18cc14780378002011c0228023004a01ac01c848303ce06f4019c0e10a0d004e00080450046169a000c04f00b601140118037004e00f4012803b04ba011c022802300020e841ab80170c32004c0b484bb030a00cc0aa80d100410006012803b04ba011c02280230002017a01bc0250076016c12e8047008a008c000803700bf0bac322823f048a008414981c703c603fc0fb4037808a00940238023007608e4035800500be0084080808d017200dc033405f87420d5c01d8025000a) (ReplayFast.packedGroup 4 0x3000e035400082068007001416d80230003001418a80090002002c29e8053084900060008005062a000c29f800b802e0022001c00300120ccc0028315045a0c54002802f062a001400640098002001418a80030b7e039c00485b1036a0efc2e3800b0b7a003605a80368017000402b4009800a0c54246400585b2008c004802305b20014025800100460b640028453093a006424b81b5001a0efc009802d00420a5401281550422041c17a824500ba009a002c00100460b6402c802300e2008c00682d9001614740da83bf0a0e14ac0b683670009002e0a582d90022008c0058055001d002e000800b0a4500460118011001d002e00f800a801f000400f82d90976134c00c84d100170b1c0f3800b008619bc05982e0801b008c16a82d9009e14a2005c001083a079c145866d06c20c6400980df0009000600382d905ae01340dd800b0b8a0c2c1ae80010b61002e003800b009a06ec00681ad02090036018801b008a001c02680408017001c16c804d005e07940038029009a04b2003c0230007000c00980c7000d001605a8020800700240058007000a00ec010800d000602d4071400d875e094c0584009803a003400483af007200942624007800e002e0238058800f001c01a8027007215e40c2811d02d2002c2cc80050076))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12106 : (runProg 5 (evenMask 217) (s12106,get4 s12106 0) p12106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h74 h82 h85 h89 h110 h114 h116 h119 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s12106 := ⟨⟨⟨⟨⟨(R u65 Z28 65),Z1931,(R Z6194 u74 74),Z7769⟩,⟨(R Z562 u67 67),(R u112 Z2269 112),Z6792,(R Z562 u67 67)⟩,⟨(R Z1147 u82 82),(R u119 (R u116 Z2872 116) 119),(R Z7192 u74 74),(R Z1147 u82 82)⟩,⟨(R u96 Z1548 96),Z3559,(R Z7404 u82 82),(R u96 Z1548 96)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u119 Z2017 119),(R Z6528 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨Z669,Z2341,Z6815,Z669⟩,⟨(R u96 Z1238 96),(R Z2997 u114 114),(R Z7219 u74 74),(R u96 Z1238 96)⟩,⟨(R u96 Z1646 96),Z3706,(R Z7496 u82 82),(R u96 Z1646 96)⟩⟩,⟨⟨(R Z294 u66 66),Z2133,Z6730,(R Z294 u66 66)⟩,⟨Z771,(R u112 Z2475 112),Z6919,Z771⟩,⟨Z1363,Z3150,(R Z7260 u74 74),Z1363⟩,⟨(R (R Z1733 u33 33) u50 50),Z3871,(R Z7534 u82 82),(R (R Z1733 u33 33) u50 50)⟩⟩,⟨⟨(R u65 Z443 65),Z2209,(R Z6762 u74 74),(R u65 Z443 65)⟩,⟨Z1021,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7043 u74 74),Z1021⟩,⟨(R u96 Z1452 96),(R u48 (R u32 Z3283 32) 48),Z7325,(R u96 Z1452 96)⟩,⟨Z1857,Z4664,(R Z7688 u89 89),Z1857⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z1969,(R Z6362 u82 82),Z7780⟩,⟨(R Z612 u74 74),(R u112 Z2279 112),(R Z6797 u82 82),(R Z612 u74 74)⟩,⟨(R u85 Z1186 85),(R u113 Z2930 113),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u85 Z1186 85)⟩,⟨(R u96 Z1559 96),Z3632,Z7414,(R u96 Z1559 96)⟩⟩,⟨⟨(R u65 Z225 65),(R u119 Z2022 119),Z6600,(R u65 Z225 65)⟩,⟨Z705,(R Z2346 u110 110),Z6839,Z705⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z3046 u115 115) u127 127),(R Z7225 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1651 96),Z3763,(R (R Z7512 u82 82) u89 89),(R u96 Z1651 96)⟩⟩,⟨⟨Z300,Z2145,(R Z6734 u82 82),Z300⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2483 112),(R Z6950 u82 82),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1380,(R (R Z3157 u117 117) u127 127),(R Z7269 u74 74),Z1380⟩,⟨(R u51 Z1782 51),Z4024,(R Z7539 u82 82),(R u51 Z1782 51)⟩⟩,⟨⟨(R u2 Z476 2),Z2229,Z6769,(R u2 Z476 2)⟩,⟨(R u116 Z1025 116),Z2734,(R Z7085 u82 82),(R u116 Z1025 116)⟩,⟨Z1466,(R u112 (R u96 Z3310 96) 112),(R Z7351 u89 89),Z1466⟩,⟨Z1871,Z5121,(R Z7702 u89 89),Z1871⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z1990,(R Z6396 u82 82),(R u2 (R u1 Z40 1) 2)⟩,⟨Z628,(R u112 Z2287 112),(R Z6804 u82 82),Z628⟩,⟨(R u119 (R u85 Z1190 85) 119),Z2958,(R (R Z7208 u74 74) u82 82),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u96 Z1601 96),Z3666,Z7454,(R u96 Z1601 96)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R u112 Z2058 112),Z6713,(R u85 (R u65 Z232 65) 85)⟩,⟨Z737,(R u112 Z2429 112),Z6854,Z737⟩,⟨Z1315,(R Z3077 u52 52),(R (R Z7247 u74 74) u89 89),Z1315⟩,⟨(R u96 Z1655 96),Z3831,(R Z7522 u82 82),(R u96 Z1655 96)⟩⟩,⟨⟨(R Z347 u67 67),Z2170,(R (R Z6750 u74 74) u82 82),(R Z347 u67 67)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u113 Z2518 113),Z6961,(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1407 u89 89),Z3191,(R Z7290 u74 74),(R Z1407 u89 89)⟩,⟨(R (R Z1817 u67 67) u115 115),Z4452,Z7590,(R (R Z1817 u67 67) u115 115)⟩⟩,⟨⟨Z531,Z2235,Z6777,Z531⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R Z2785 u114 114) u117 117),Z7142,(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z1502,Z3397,Z7368,Z1502⟩,⟨Z1899,Z5641,(R Z7716 u89 89),Z1899⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R u119 Z2013 119),Z6440,(R u2 (R u1 Z44 1) 2)⟩,⟨Z656,Z2314,Z6809,Z656⟩,⟨(R u96 Z1229 96),Z2975,(R (R Z7214 u74 74) u82 82),(R u96 Z1229 96)⟩,⟨(R Z1624 u127 127),Z3699,(R Z7491 u82 82),(R Z1624 u127 127)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z2083,Z6718,(R u85 (R u65 Z239 65) 85)⟩,⟨Z765,(R u112 Z2436 112),(R (R Z6903 u74 74) u82 82),Z765⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z3101,(R Z7255 u74 74),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3861,(R Z7529 u82 82),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨Z377,Z2189,(R Z6755 u74 74),Z377⟩,⟨(R (R Z984 u81 81) u115 115),(R u51 (R u49 Z2591 49) 51),(R Z6984 u89 89),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1412 u89 89),(R Z3208 u110 110),(R Z7311 u82 82),(R Z1412 u89 89)⟩,⟨(R u116 Z1847 116),Z4492,Z7603,(R u116 Z1847 116)⟩⟩,⟨⟨Z548,Z2239,Z6783,Z548⟩,⟨(R u85 Z1129 85),(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127),(R Z7179 u74 74),(R u85 Z1129 85)⟩,⟨(R Z1515 u89 89),Z3452,(R Z7398 u82 82),(R Z1515 u89 89)⟩,⟨Z1924,(R Z5974 u82 82),Z7740,Z1924⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z1951,Z6300,Z7773⟩,⟨(R Z564 u67 67),(R u112 Z2273 112),(R Z6793 u82 82),(R Z564 u67 67)⟩,⟨(R u85 Z1177 85),(R u113 Z2921 113),(R Z7193 u74 74),(R u85 Z1177 85)⟩,⟨(R u96 Z1549 96),Z3560,(R Z7409 u82 82),(R u96 Z1549 96)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z2018,Z6576,(R (R Z190 u66 66) u67 67)⟩,⟨Z670,(R Z2342 u110 110),Z6816,Z670⟩,⟨(R u96 Z1241 96),Z2999,(R Z7220 u74 74),(R u96 Z1241 96)⟩,⟨(R u96 Z1647 96),Z3725,(R Z7498 u82 82),(R u96 Z1647 96)⟩⟩,⟨⟨(R Z295 u66 66),Z2135,(R Z6731 u74 74),(R Z295 u66 66)⟩,⟨Z772,(R u112 Z2476 112),Z6933,Z772⟩,⟨Z1374,(R (R Z3152 u117 117) u127 127),(R Z7262 u74 74),Z1374⟩,⟨(R (R Z1761 u66 66) u114 114),Z3872,(R Z7536 u82 82),(R (R Z1761 u66 66) u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z2217,(R Z6763 u74 74),(R u65 Z447 65)⟩,⟨(R u116 Z1022 116),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7066,(R u116 Z1022 116)⟩,⟨(R u96 Z1456 96),(R u48 (R u32 Z3284 32) 48),Z7330,(R u96 Z1456 96)⟩,⟨(R u116 Z1858 116),(R Z4708 u127 127),(R Z7689 u89 89),(R u116 Z1858 116)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R Z1971 u110 110),(R Z6364 u82 82),Z7781⟩,⟨(R Z614 u74 74),(R u112 Z2280 112),(R Z6798 u82 82),(R Z614 u74 74)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R u113 Z2933 113),(R (R Z7205 u74 74) u82 82),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u32 Z1580 32),Z3635,Z7421,(R u32 Z1580 32)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R u119 Z2023 119),Z6624,(R u85 (R u65 Z226 65) 85)⟩,⟨(R (R Z720 u74 74) u110 110),(R u48 Z2352 48),Z6840,(R (R Z720 u74 74) u110 110)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z3047 u115 115) u127 127),(R Z7226 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1652 96),Z3787,(R (R Z7513 u82 82) u89 89),(R u96 Z1652 96)⟩⟩,⟨⟨Z320,Z2146,Z6735,Z320⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2484 112),(R Z6951 u82 82),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1395,Z3158,(R Z7270 u74 74),Z1395⟩,⟨(R Z1812 u115 115),Z4236,(R Z7549 u82 82),(R Z1812 u115 115)⟩⟩,⟨⟨Z512,Z2230,Z6772,Z512⟩,⟨(R u116 Z1035 116),(R (R Z2757 u50 50) u53 53),(R Z7086 u82 82),(R u116 Z1035 116)⟩,⟨Z1485,Z3322,Z7353,Z1485⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5241,(R Z7703 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z2004,(R Z6408 u89 89),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z643 u5 5) u9 9),Z2295,(R Z6805 u82 82),(R (R Z643 u5 5) u9 9)⟩,⟨(R u119 Z1193 119),Z2959,(R (R Z7210 u74 74) u82 82),(R u119 Z1193 119)⟩,⟨(R u96 Z1603 96),Z3668,Z7459,(R u96 Z1603 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z2061 112),(R Z6714 u74 74),(R u65 Z233 65)⟩,⟨Z749,(R u112 Z2431 112),Z6860,Z749⟩,⟨Z1316,(R u116 Z3080 116),(R Z7248 u74 74),Z1316⟩,⟨(R u96 Z1658 96),Z3848,(R Z7523 u82 82),(R u96 Z1658 96)⟩⟩,⟨⟨(R Z348 u67 67),Z2176,(R Z6751 u74 74),(R Z348 u67 67)⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z6964,(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1408 u89 89),Z3193,(R Z7293 u82 82),(R Z1408 u89 89)⟩,⟨Z1818,Z4460,Z7595,Z1818⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z2236,Z6778,(R (R Z536 u3 3) u9 9)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R u119 Z2823 119),Z7143,(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R u85 Z1506 85),Z3424,Z7375,(R u85 Z1506 85)⟩,⟨(R Z1920 u117 117),Z5744,(R Z7717 u89 89),(R Z1920 u117 117)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z2014,Z6444,(R u2 (R u1 Z45 1) 2)⟩,⟨Z657,Z2315,Z6810,Z657⟩,⟨(R u96 Z1232 96),(R Z2993 u114 114),(R (R Z7216 u74 74) u89 89),(R u96 Z1232 96)⟩,⟨(R u96 Z1643 96),Z3701,(R Z7492 u82 82),(R u96 Z1643 96)⟩⟩,⟨⟨Z247,(R (R (R Z2107 u9 9) u33 33) u57 57),Z6721,Z247⟩,⟨Z767,(R u48 Z2471 48),(R Z6904 u74 74),Z767⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z3105,(R Z7256 u74 74),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3866,(R Z7530 u82 82),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨Z380,Z2203,(R Z6756 u74 74),Z380⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R u51 Z2600 51) u52 52) u55 55),Z6993,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1440 96),(R Z3236 u55 55),(R Z7318 u82 82),(R u96 Z1440 96)⟩,⟨Z1848,Z4496,Z7604,Z1848⟩⟩,⟨⟨Z551,Z2241,Z6784,Z551⟩,⟨(R u85 Z1131 85),Z2840,(R (R Z7188 u74 74) u82 82),(R u85 Z1131 85)⟩,⟨(R u32 Z1522 32),Z3467,(R Z7401 u82 82),(R u32 Z1522 32)⟩,⟨Z1925,Z5992,Z7741,Z1925⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1956,Z6316,Z7774⟩,⟨Z567,(R u112 Z2274 112),(R (R Z6795 u82 82) u89 89),Z567⟩,⟨(R u119 (R u85 Z1178 85) 119),(R u113 Z2924 113),(R Z7194 u74 74),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u96 Z1556 96),Z3561,(R Z7410 u82 82),(R u96 Z1556 96)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u119 Z2019 119),Z6592,(R (R Z191 u66 66) u67 67)⟩,⟨Z694,(R Z2343 u110 110),(R Z6829 u89 89),Z694⟩,⟨(R u96 Z1244 96),Z3028,(R Z7222 u74 74),(R u96 Z1244 96)⟩,⟨(R u96 Z1648 96),Z3756,(R Z7499 u82 82),(R u96 Z1648 96)⟩⟩,⟨⟨(R Z296 u66 66),Z2136,Z6732,(R Z296 u66 66)⟩,⟨Z773,(R u112 Z2481 112),(R Z6946 u82 82),Z773⟩,⟨Z1375,(R (R Z3153 u117 117) u127 127),(R Z7263 u74 74),Z1375⟩,⟨(R (R Z1762 u66 66) u114 114),Z3875,(R Z7537 u82 82),(R (R Z1762 u66 66) u114 114)⟩⟩,⟨⟨(R u65 Z450 65),Z2223,(R Z6765 u82 82),(R u65 Z450 65)⟩,⟨Z1023,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7068 u82 82),Z1023⟩,⟨(R u96 Z1457 96),(R u112 (R u96 Z3306 96) 112),(R Z7344 u89 89),(R u96 Z1457 96)⟩,⟨Z1859,Z4924,(R Z7690 u89 89),Z1859⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z1974 u110 110),(R Z6366 u82 82),Z7795⟩,⟨(R Z617 u74 74),(R u112 Z2281 112),(R Z6799 u82 82),(R Z617 u74 74)⟩,⟨(R u85 Z1188 85),(R u113 Z2936 113),(R (R Z7206 u74 74) u82 82),(R u85 Z1188 85)⟩,⟨(R u96 Z1599 96),Z3661,Z7451,(R u96 Z1599 96)⟩⟩,⟨⟨(R u65 Z227 65),Z2025,Z6648,(R u65 Z227 65)⟩,⟨(R Z721 u110 110),(R u48 Z2411 48),Z6841,(R Z721 u110 110)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z3050 u115 115) u127 127),(R (R Z7238 u74 74) u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1653 96),Z3810,(R (R Z7514 u82 82) u89 89),(R u96 Z1653 96)⟩⟩,⟨⟨Z329,Z2156,(R Z6748 u74 74),Z329⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2485 112),(R Z6958 u82 82),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1404,Z3163,(R Z7271 u74 74),Z1404⟩,⟨(R (R Z1814 u67 67) u115 115),Z4404,(R Z7579 u89 89),(R (R Z1814 u67 67) u115 115)⟩⟩,⟨⟨Z518,Z2231,Z6774,Z518⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z2782 u114 114) u117 117),Z7098,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u85 Z1500 85),Z3326,Z7354,(R u85 Z1500 85)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5638,(R Z7705 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z2007,Z6416,(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z644 u5 5) u9 9),Z2312,(R Z6807 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u119 Z1194 119),Z2965,(R (R Z7212 u74 74) u82 82),(R u119 Z1194 119)⟩,⟨(R u96 Z1604 96),Z3670,Z7460,(R u96 Z1604 96)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),(R u112 Z2067 112),Z6715,(R u85 (R u65 Z237 65) 85)⟩,⟨Z761,(R u112 Z2432 112),Z6861,Z761⟩,⟨Z1317,(R u116 Z3086 116),(R Z7249 u74 74),Z1317⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3854,(R Z7524 u82 82),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R Z349 u67 67),(R (R Z2184 u74 74) u110 110),(R (R Z6753 u74 74) u89 89),(R Z349 u67 67)⟩,⟨Z936,(R u51 (R u49 Z2589 49) 51),Z6966,Z936⟩,⟨(R Z1409 u89 89),(R Z3205 u110 110),(R Z7307 u82 82),(R Z1409 u89 89)⟩,⟨Z1845,Z4464,Z7598,Z1845⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z2237,(R Z6779 u82 82),(R (R Z538 u3 3) u9 9)⟩,⟨Z1095,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127),(R (R Z7174 u74 74) u82 82),Z1095⟩,⟨(R u85 Z1507 85),Z3445,Z7381,(R u85 Z1507 85)⟩,⟨(R Z1922 u117 117),Z5745,Z7734,(R Z1922 u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R u119 Z2015 119),Z6448,Z141⟩,⟨Z660,Z2335,Z6811,Z660⟩,⟨(R u96 Z1235 96),(R Z2994 u114 114),(R Z7217 u74 74),(R u96 Z1235 96)⟩,⟨(R u96 Z1644 96),Z3703,(R Z7493 u82 82),(R u96 Z1644 96)⟩⟩,⟨⟨Z277,(R (R (R Z2108 u9 9) u33 33) u57 57),Z6723,Z277⟩,⟨Z768,(R u112 Z2473 112),(R Z6907 u74 74),Z768⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z3108,(R Z7257 u74 74),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z1712,Z3868,(R Z7531 u82 82),Z1712⟩⟩,⟨⟨Z392,Z2204,(R Z6757 u74 74),Z392⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u116 Z2673 116),(R (R Z7039 u74 74) u82 82),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1444 96),(R u48 (R u32 Z3274 32) 48),Z7322,(R u96 Z1444 96)⟩,⟨(R u116 Z1850 116),Z4632,Z7609,(R u116 Z1850 116)⟩⟩,⟨⟨Z554,Z2242,Z6786,Z554⟩,⟨Z1137,(R Z2866 u52 52),(R Z7189 u74 74),Z1137⟩,⟨(R u96 Z1546 96),Z3555,(R Z7402 u82 82),(R u96 Z1546 96)⟩,⟨Z1929,(R (R Z6178 u74 74) u82 82),Z7746,Z1929⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z1957,Z6344,Z7775⟩,⟨Z599,(R u112 Z2275 112),(R Z6796 u82 82),Z599⟩,⟨(R u119 Z1181 119),(R u113 Z2927 113),(R (R Z7202 u74 74) u82 82),(R u119 Z1181 119)⟩,⟨(R u96 Z1558 96),Z3613,Z7413,(R u96 Z1558 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u119 Z2020 119),Z6596,(R u65 Z221 65)⟩,⟨Z695,(R Z2344 u110 110),(R Z6830 u89 89),Z695⟩,⟨(R u96 Z1245 96),Z3041,(R Z7224 u74 74),(R u96 Z1245 96)⟩,⟨(R u96 Z1650 96),Z3760,(R Z7500 u82 82),(R u96 Z1650 96)⟩⟩,⟨⟨(R Z298 u66 66),Z2144,Z6733,(R Z298 u66 66)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2482 112),(R Z6949 u82 82),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1376,(R (R Z3155 u117 117) u127 127),(R Z7264 u74 74),Z1376⟩,⟨(R (R Z1763 u66 66) u114 114),Z3886,(R Z7538 u82 82),(R (R Z1763 u66 66) u114 114)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z2226,Z6766,(R (R Z455 u74 74) u89 89)⟩,⟨(R u116 Z1024 116),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7082 u82 82),(R u116 Z1024 116)⟩,⟨(R u96 Z1458 96),(R u112 (R u96 Z3309 96) 112),(R Z7346 u89 89),(R u96 Z1458 96)⟩,⟨(R u116 Z1860 116),Z4985,(R Z7696 u89 89),(R u116 Z1860 116)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z1977,(R Z6370 u82 82),Z7796⟩,⟨Z618,(R u112 Z2286 112),(R Z6801 u82 82),Z618⟩,⟨(R u119 (R u85 Z1189 85) 119),Z2946,(R (R Z7207 u74 74) u82 82),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u96 Z1600 96),Z3665,Z7453,(R u96 Z1600 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u48 Z2050 48),Z6704,(R u65 Z231 65)⟩,⟨Z735,(R u112 Z2428 112),Z6847,Z735⟩,⟨Z1307,(R (R Z3051 u115 115) u127 127),(R (R Z7239 u74 74) u89 89),Z1307⟩,⟨(R u96 Z1654 96),Z3823,(R (R Z7515 u82 82) u89 89),(R u96 Z1654 96)⟩⟩,⟨⟨Z346,Z2164,(R Z6749 u74 74),Z346⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 (R Z2487 u110 110) 112),(R Z6960 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1406,Z3189,(R Z7276 u74 74),Z1406⟩,⟨(R (R Z1815 u67 67) u115 115),Z4444,Z7589,(R (R Z1815 u67 67) u115 115)⟩⟩,⟨⟨Z522,Z2232,Z6776,Z522⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R Z2783 u114 114) u117 117),Z7099,(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R u85 Z1501 85),Z3339,Z7360,(R u85 Z1501 85)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5640,(R Z7711 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R u119 Z2009 119),Z6424,(R u2 (R u1 Z43 1) 2)⟩,⟨Z645,Z2313,Z6808,Z645⟩,⟨(R u32 Z1221 32),(R (R Z2971 u50 50) u57 57),(R (R Z7213 u74 74) u82 82),(R u32 Z1221 32)⟩,⟨(R u96 Z1606 96),Z3697,(R (R Z7490 u82 82) u89 89),(R u96 Z1606 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u112 Z2071 112),(R Z6717 u82 82),(R u65 Z238 65)⟩,⟨Z764,(R u112 Z2434 112),Z6882,Z764⟩,⟨Z1327,(R u116 Z3087 116),(R Z7250 u74 74),Z1327⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3859,(R Z7528 u82 82),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R Z352 u67 67),(R (R Z2185 u74 74) u110 110),(R Z6754 u74 74),(R Z352 u67 67)⟩,⟨(R u51 Z954 51),(R u51 (R u49 Z2590 49) 51),Z6969,(R u51 Z954 51)⟩,⟨(R Z1410 u89 89),(R Z3207 u110 110),(R Z7310 u82 82),(R Z1410 u89 89)⟩,⟨Z1846,(R Z4468 u127 127),Z7602,Z1846⟩⟩,⟨⟨Z541,Z2238,Z6780,Z541⟩,⟨(R u85 Z1124 85),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127),(R Z7175 u74 74),(R u85 Z1124 85)⟩,⟨(R u85 Z1512 85),Z3446,Z7397,(R u85 Z1512 85)⟩,⟨(R Z1923 u117 117),(R Z5962 u74 74),Z7739,(R Z1923 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z2016,(R Z6500 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨Z666,Z2336,Z6813,Z666⟩,⟨(R u96 Z1236 96),(R Z2996 u114 114),(R Z7218 u74 74),(R u96 Z1236 96)⟩,⟨(R u96 Z1645 96),Z3704,(R Z7494 u82 82),(R u96 Z1645 96)⟩⟩,⟨⟨Z293,(R (R (R Z2109 u9 9) u33 33) u57 57),Z6729,Z293⟩,⟨Z770,(R u112 Z2474 112),(R Z6908 u74 74),Z770⟩,⟨Z1360,(R (R Z3130 u53 53) u57 57),(R Z7258 u74 74),Z1360⟩,⟨(R u2 Z1725 2),Z3869,(R Z7532 u82 82),(R u2 Z1725 2)⟩⟩,⟨⟨Z403,Z2205,(R Z6761 u74 74),Z403⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u116 Z2674 116),(R Z7040 u74 74),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1445 96),(R u48 (R u32 Z3280 32) 48),Z7323,(R u96 Z1445 96)⟩,⟨(R u116 Z1854 116),Z4660,Z7616,(R u116 Z1854 116)⟩⟩,⟨⟨(R Z560 u67 67),Z2266,Z6791,(R Z560 u67 67)⟩,⟨Z1141,(R u119 (R u116 Z2867 116) 119),(R (R Z7191 u74 74) u89 89),Z1141⟩,⟨(R u96 Z1547 96),Z3557,(R Z7403 u82 82),(R u96 Z1547 96)⟩,⟨Z1930,(R (R Z6180 u74 74) u82 82),Z7747,Z1930⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12106 ok12106)
