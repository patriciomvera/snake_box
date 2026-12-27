import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s32002 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3309935) (lf 1099005860212703252) (lf 2113602)) (node (lf 3825655833) (lf 7822131141761518780444) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568621101266) (lf 9298140915524447191126) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9298276040563618382004) (lf 135247849177096) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 84626873552489231146975240) (lf 711654507528044572) (lf 7748515301152875118618) (lf 84626873552489231146975240)) (node (lf 8523341871) (lf 6715398556030482104350) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 17247158286) (lf 14832853197) (lf 14832853197)) (node (lf 2072701) (lf 945832893064790028) (lf 2072701) (lf 2072701))) (node (node (lf 1315079681447624741) (lf 5829855753602429288464) (lf 1071967769371164710) (lf 1315079681447624741)) (node (lf 99135754527527676485861384) (lf 9150539916047970631720) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 909811792090505242) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 8560235083095773691916) (lf 3457297) (lf 3457297))) (node (node (lf 3288670225) (lf 9371927853336512643088) (lf 9224416983027188301898) (lf 3288670225)) (node (lf 5436448785) (lf 9298239972726016966702) (lf 5436448785) (lf 5436448785)) (node (lf 69826438324303) (lf 1098986072023400516) (lf 69826438324303) (lf 69826438324303)) (node (lf 3440961) (lf 1125997771565187086) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1207006484530069517) (lf 3252619) (lf 97859890626582) (lf 1207006484530069517)) (node (lf 1531963) (lf 6862972507520915324956) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 134151224172660) (lf 16711885013) (lf 16711885013)) (node (lf 140204444672183) (lf 945840589646282760) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270064576834289691) (lf 981871586225709086) (lf 9003056027753991962650) (lf 1270064576834289691)) (node (lf 466993) (lf 9150404802561591132190) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 141303619682318) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711701987074490430) (lf 76968364261388) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727112241189) (lf 7822122127965194256400) (lf 7453367409167124955186) (lf 57727112241189)) (node (lf 12175328519692063694914) (lf 8855364991469339918380) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789159081) (lf 945846092506480676) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473689) (lf 127550328307726) (lf 3473689) (lf 3473689))) (node (node (lf 168229171806259) (lf 7526983234382605828120) (lf 9224471046013926146158) (lf 168229171806259)) (node (lf 1522263958689046594) (lf 9371783759039157452854) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1144046262788145326) (lf 1107996569813041226) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3342667) (lf 1098993765584617486) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1216014783430770703) (lf 3441021) (lf 1107993268392067094) (lf 1216014783430770703)) (node (lf 138001260109979) (lf 7600896313666168111132) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357961290) (lf 130852689133576) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554793) (lf 909824986230177800) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736230924) (lf 900815587818102830) (lf 9224173767756588924964) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 8043708244528061857822) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 141301337702420) (lf 761937) (lf 761937)) (node (lf 3162371) (lf 7453223273088327909388) (lf 3162371) (lf 3162371))) (node (node (lf 7181131821) (lf 9371720687753653223440) (lf 9003056040948131495986) (lf 7181131821)) (node (lf 12249052440094493409292) (lf 7600896323561772761134) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2056427) (lf 127554154201126) (lf 2056427) (lf 2056427)) (node (lf 3260709) (lf 801725399422943246) (lf 3260709) (lf 3260709))) (node (node (lf 64324987297813) (lf 7379481339386699038744) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 9372026953419035902006) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 1157562558757945448) (lf 16443662547) (lf 16443662547)) (node (lf 3539285) (lf 90162503909396) (lf 3539285) (lf 3539285)))) (node (node (node (lf 46732801187861) (lf 918813493921603600) (lf 738675003834531866) (lf 46732801187861)) (node (lf 8389107741) (lf 8855419025868775440412) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 801717708143345676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13946306040904549089338) (lf 1107996566926999560) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 86441664369572614550765582) (lf 1080973869248479299) (lf 9076870031144286797860) (lf 86441664369572614550765582)) (node (lf 116561924391109) (lf 8043564134837543878696) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105553) (lf 115459526115350) (lf 2105553) (lf 2105553)) (node (lf 3547567) (lf 7748434228663000907788) (lf 3547567) (lf 3547567))) (node (node (lf 1433647) (lf 9371765723749927010320) (lf 8781695121958818873412) (lf 1433647)) (node (lf 61028197556239) (lf 9150512897748741242926) (lf 61028197556239) (lf 61028197556239)) (node (lf 16174915757) (lf 1157555958064201778) (lf 16174915757) (lf 16174915757)) (node (lf 3326251) (lf 97859890626574) (lf 3326251) (lf 3326251))) (node (node (lf 30239992635415) (lf 7822347312344609701912) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854716100) (lf 9372080998813587701818) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1675405039931916340) (lf 909804095508938760) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3539297) (lf 1071954575231434772) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 40134926082057) (lf 3441009) (lf 84664945688598) (lf 40134926082057)) (node (lf 8120639529) (lf 9150296715071022415900) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 9298239996915272777818) (lf 5973401625) (lf 5973401625)) (node (lf 69827109511255) (lf 97859890479112) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12349341849) (lf 981870486714081308) (lf 9076680874462378754074) (lf 12349341849)) (node (lf 12819325087) (lf 8855220868584682405918) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 17247289358) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658288700) (lf 1107962482066046988) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413531813) (lf 6715299469142098378768) (lf 1044950569250865190) (lf 99517413531813)) (node (lf 15638077641) (lf 9372026945722454507560) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 1044923634571608090) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195157) (lf 8781695091172493295628) (lf 3195157) (lf 3195157))) (node (node (lf 11879702697) (lf 6198808653873847435288) (lf 9076897073632771997770) (lf 11879702697)) (node (lf 14027448525) (lf 7896026217641687826484) (lf 14027448525) (lf 14027448525)) (node (lf 110621361578709332567638062) (lf 1107993269130674244) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3547567) (lf 1071964470836232206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552966797) (lf 3408249) (lf 130849265991702) (lf 112711552966797)) (node (lf 8254890043) (lf 8043564128240474112028) (lf 8254890043) (lf 8254890043)) (node (lf 16711884953) (lf 76974471086088) (lf 16711884953) (lf 16711884953)) (node (lf 140204310192311) (lf 882795691481792520) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119857371906203) (lf 783718698635870248) (lf 801730896981180452) (lf 119857371906203)) (node (lf 1564861) (lf 7600896314765679738910) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 141304022384654) (lf 14967070879) (lf 14967070879)) (node (lf 9445881521099733975230) (lf 1044912086343401484) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112224777) (lf 6346391609265000529936) (lf 9076680887656518287410) (lf 57727112224777)) (node (lf 1053962173398221003) (lf 7822230230848925761582) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1080992018976014504) (lf 1157555957124677668) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3277083) (lf 137447140917262) (lf 3277083) (lf 3277083))) (node (node (lf 133603213631667) (lf 8043492068447412797464) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092925651) (lf 8855364996966898057270) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323012656) (lf 1044950573076250706) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3457357) (lf 1108013059601661966) (lf 3457357) (lf 3457357)))) (node (node (node (lf 44531361882121) (lf 3359103) (lf 1071967769371164694) (lf 44531361882121)) (node (lf 1126004373065261210) (lf 9150422815860589019164) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733439131) (lf 137449758998536) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302006923448) (lf 1098976173398310920) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8117414157133615939724) (lf 1080959575597277230) (lf 8781532974780047196196) (lf 8117414157133615939724)) (node (lf 565315) (lf 8043744273325080887326) (lf 565315) (lf 565315)) (node (lf 1827037) (lf 141303619682324) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 9002749775282748817420) (lf 3227907) (lf 3227907))) (node (node (lf 163834346455084) (lf 7527055287578597376016) (lf 9224480020227832070194) (lf 163834346455084)) (node (lf 121509793849541) (lf 9150422825756193669166) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 134151224066086) (lf 16846250187) (lf 16846250187)) (node (lf 3211559) (lf 1071941381091704846) (lf 3211559) (lf 3211559))) (node (node (lf 103915996995749) (lf 6862999526919656341528) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135043605) (lf 8043681238323460374586) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1126030759531855982) (lf 16577880243) (lf 16577880243)) (node (lf 3539287) (lf 1044925280483049492) (lf 3539287) (lf 3539287)))) (node (node (node (lf 30238650343447) (lf 1116971880478695440) (lf 8781388854094412939290) (lf 30238650343447)) (node (lf 12685058221) (lf 9298275991627431346204) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1157540562351046668) (lf 1810525) (lf 1810525)) (node (lf 139105067032763) (lf 1108000964973576200) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122058542678175) (lf 963883575726948419) (lf 1044932977064558630) (lf 122058542678175)) (node (lf 14430101705) (lf 9371729708147047514152) (lf 14430101705) (lf 14430101705)) (node (lf 23757406274) (lf 130852689133590) (lf 23757406274) (lf 23757406274)) (node (lf 3260681) (lf 9224173754562449391628) (lf 3260681) (lf 3260681))) (node (node (lf 61026049777679) (lf 9297996761853464100880) (lf 9003083072441500418116) (lf 61026049777679)) (node (lf 12322920488879407095822) (lf 8855392014166615818286) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16980222125) (lf 1157560356110778418) (lf 16980222125) (lf 16980222125)) (node (lf 3162419) (lf 127550328455182) (lf 3162419) (lf 3162419))) (node (node (lf 65425170161687) (lf 9371927857734559154200) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426781003799) (lf 8855392028460266979400) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576213) (lf 1107962482066030600) (lf 139104664576213) (lf 139104664576213)) (node (lf 3260771) (lf 1044942872669356052) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1188989886728962057) (lf 3539313) (lf 1107970178647539734) (lf 1188989886728962057)) (node (lf 12416639129) (lf 6862945485923151052828) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 9372063014101892137072) (lf 8120901705) (lf 8120901705)) (node (lf 1684415537923154006) (lf 127550328307720) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 118759605141657) (lf 756691603313459230) (lf 8781559990880253329434) (lf 118759605141657)) (node (lf 17114325175) (lf 7822230222052832739358) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 141300398063630) (lf 6376087639) (lf 6376087639)) (node (lf 16980598973) (lf 801717702841499660) (lf 16980598973) (lf 16980598973))) (node (node (lf 30239724216359) (lf 7822104113566684741648) (lf 1099005860212703270) (lf 30239724216359)) (node (lf 1044953874766045380) (lf 7600842279266732589100) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1621361844068098088) (lf 1107974029354909722) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3326229) (lf 9076897039547911536652) (lf 3326229) (lf 3326229))) (node (node (lf 16174686381) (lf 7526974227183351070744) (lf 9076843034835289964626) (lf 16174686381)) (node (lf 14027432137) (lf 7822338320538517733428) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735759) (lf 945866983227408458) (lf 140203907735759) (lf 140203907735759)) (node (lf 3260741) (lf 945866977925742606) (lf 3260741) (lf 3260741)))) (node (node (node (lf 112161730035853) (lf 3539321) (lf 909824986230177814) (lf 112161730035853)) (node (lf 67624193450011) (lf 9150395794262824747036) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978075) (lf 10804707336) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144050661371592886) (lf 1125990074983677960) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1286173) (lf 963862685005930536) (lf 1107975676205776932) (lf 1286173)) (node (lf 2105535) (lf 8855274911780210950174) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 141298250317844) (lf 17114587343) (lf 17114587343)) (node (lf 1056895) (lf 6567734521552385032204) (lf 1056895) (lf 1056895))) (node (node (lf 101166882300068) (lf 7822131135164449013776) (lf 8781560004074392862770) (lf 101166882300068)) (node (lf 128657491869899) (lf 7600878309163263246382) (lf 128657491869899) (lf 128657491869899)) (node (lf 1925227) (lf 1125990077601628196) (lf 1925227) (lf 1925227)) (node (lf 3473693) (lf 107756703105038) (lf 3473693) (lf 3473693))) (node (node (lf 133053390700723) (lf 6641584554839210524696) (lf 133053390700723) (lf 133053390700723)) (node (lf 119861130461395) (lf 9150539923744552026166) (lf 119861130461395) (lf 119861130461395)) (node (lf 16175194321) (lf 1098993768604794962) (lf 16175194321) (lf 16175194321)) (node (lf 3457359) (lf 1108019656671526926) (lf 3457359) (lf 3457359)))) (node (node (node (lf 96767761850508) (lf 3539327) (lf 1044950569250865174) (lf 96767761850508)) (node (lf 4094124077) (lf 7600977378459460927516) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356819) (lf 88520081440780) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827377979483) (lf 1044942872669356040) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870935) (lf 954862082686738484) (lf 8781559996377811468324) (lf 34636696870935)) (node (lf 46734412161093) (lf 9371927861033094037534) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 88521021014038) (lf 1826977) (lf 1826977)) (node (lf 3293443) (lf 909804095509151756) (lf 3293443) (lf 3293443))) (node (node (lf 3288702989) (lf 9371729694952907980816) (lf 9002920942854914785348) (lf 3288702989)) (node (lf 121509793849485) (lf 7822320302841473335342) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980467917) (lf 141304022384678) (lf 16980467917) (lf 16980467917)) (node (lf 3326247) (lf 801730896981164046) (lf 3326247) (lf 3326247))) (node (node (lf 1098981675520925874) (lf 9297969744653746339864) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134704738771155) (lf 8855419042361449857082) (lf 134704738771155) (lf 134704738771155)) (node (lf 9224480056519836713138) (lf 1126035157578367094) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539291) (lf 127550328455188) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1252047977422454807) (lf 711652308504789016) (lf 1107970178647638042) (lf 1252047977422454807)) (node (lf 16980091053) (lf 6862945487022662680606) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 1157555955514064908) (lf 6241869853) (lf 6241869853)) (node (lf 140204578660539) (lf 1108013059601661960) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270361) (lf 1117010363385823299) (lf 909834881834975270) (lf 270361)) (node (lf 14362984648) (lf 8043618178033072422952) (lf 14362984648) (lf 14362984648)) (node (lf 16242262244) (lf 135250735710230) (lf 16242262244) (lf 16242262244)) (node (lf 3244301) (lf 8781532961585907662860) (lf 3244301) (lf 3244301))) (node (node (lf 130854635831471) (lf 7822338300747308433424) (lf 8560235117180634153034) (lf 130854635831471)) (node (lf 16040714443) (lf 8855401021365870575662) (lf 16040714443) (lf 16040714443)) (node (lf 1135039063197843628) (lf 1157536168062566468) (lf 1135039063197843628) (lf 1135039063197843628)) (node (lf 3309875) (lf 137447141064718) (lf 3309875) (lf 3309875))) (node (node (lf 135802102669491) (lf 6346391615862070296604) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856315822102) (lf 9371927886321861476428) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 139104933028053) (lf 2550251528) (lf 139104933028053) (lf 139104933028053)) (node (lf 3211625) (lf 1044946171204288532) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 42334217707533) (lf 3342709) (lf 882795691481792534) (lf 42334217707533)) (node (lf 16711622837) (lf 7822194192156302082076) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 10805583886) (lf 14564384969) (lf 14564384969)) (node (lf 140204444672243) (lf 115454224023560) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 50031738724379) (lf 918821190502998046) (lf 8560235090792355086362) (lf 50031738724379)) (node (lf 516153) (lf 7600878300367170224158) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 127554154201102) (lf 6376054863) (lf 6376054863)) (node (lf 69827243728991) (lf 1071933684510261260) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 161631833538599) (lf 6420169578360718196752) (lf 1126030756914511910) (lf 161631833538599)) (node (lf 58829979639883) (lf 9371765739143089799212) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899593) (lf 801730904430362660) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326231) (lf 97859890479118) (lf 3326231) (lf 3326231))) (node (node (lf 1466419) (lf 6198817661073102192664) (lf 9076870068527682142312) (lf 1466419)) (node (lf 14027399313) (lf 9371927873127721943092) (lf 14027399313) (lf 14027399313)) (node (lf 140203773255855) (lf 1071967772794011722) (lf 140203773255855) (lf 140203773255855)) (node (lf 3457353) (lf 1107996566926999566) (lf 3457353) (lf 3457353)))) (node (node (node (lf 43433863553039) (lf 3342715) (lf 945863679390810134) (lf 43433863553039)) (node (lf 8254873627) (lf 8043600157037493141532) (lf 8254873627) (lf 8254873627)) (node (lf 67626072694859) (lf 111061479538696) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440393817) (lf 130849265991688) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 33537051025421) (lf 963864884029186092) (lf 7748434241857140441124) (lf 33537051025421)) (node (lf 2105533) (lf 8043681222930297585694) (lf 2105533) (lf 2105533)) (node (lf 778333) (lf 107762944606228) (lf 778333) (lf 778333)) (node (lf 2105599) (lf 8781343810401557757964) (lf 2105599) (lf 2105599))) (node (node (lf 127555698294953) (lf 6420241635954756255760) (lf 8560235103986494619698) (lf 127555698294953)) (node (lf 51132458639373) (lf 8855256906177794457646) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255266891) (lf 111061479538726) (lf 8255266891) (lf 8255266891)) (node (lf 3490079) (lf 134148203397134) (lf 3490079) (lf 3490079))) (node (node (lf 64324987412501) (lf 7527046284777389129752) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 9298140897932261146678) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 1157562557281550418) (lf 16175145169) (lf 16175145169)) (node (lf 3277139) (lf 115454224023572) (lf 3277139) (lf 3277139)))) (node (node (node (lf 936845490254913676) (lf 756683906732064784) (lf 1099009158747635734) (lf 936845490254913676)) (node (lf 4094074909) (lf 8043735265026314502172) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 1157515273583230988) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243630651) (lf 945866977925742600) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 52231030431771) (lf 1144014369366499382) (lf 8781596025174830497828) (lf 52231030431771)) (node (lf 117111747322053) (lf 6715398561528040243240) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 97867339808790) (lf 1810593) (lf 1810593)) (node (lf 3416479) (lf 1098955282677284876) (lf 3416479) (lf 3416479))) (node (node (lf 11068316686594672459788) (lf 8043591143241168617488) (lf 8781596042767016542276) (lf 11068316686594672459788)) (node (lf 13758931085) (lf 9371846805035894243374) (lf 13758931085) (lf 13758931085)) (node (lf 16175112397) (lf 1157536166854606898) (lf 16175112397) (lf 16175112397)) (node (lf 3195179) (lf 1044925280483049486) (lf 3195179) (lf 3195179))) (node (node (lf 1499191) (lf 8043618169236979400728) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 9150666026733141884986) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528305913909) (lf 738667307118723080) (lf 66528305913909) (lf 66528305913909)) (node (lf 3440993) (lf 882803388063301652) (lf 3440993) (lf 3440993)))) (node (node (node (lf 31337759301653) (lf 819738699561877528) (lf 7748434236359582302234) (lf 31337759301653)) (node (lf 8523341883) (lf 9371702681051725103134) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 1125988426924900364) (lf 8389369933) (lf 8389369933)) (node (lf 9372081034555501134010) (lf 76968364195852) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1319065) (lf 1144034160575987779) (lf 1107993268392067110) (lf 1319065)) (node (lf 48933166948361) (lf 9150512894450206359592) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 738678859909857306) (lf 15638241445) (lf 15638241445)) (node (lf 3326223) (lf 8560199054298754662412) (lf 3326223) (lf 3326223))) (node (node (lf 3288719377) (lf 9371873810140984098832) (lf 9224317903835385970762) (lf 3288719377)) (node (lf 7583965263) (lf 9150566940944269787182) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574827) (lf 1157540566109143108) (lf 69826572574827) (lf 69826572574827)) (node (lf 3522871) (lf 1044932977064558606) (lf 3522871) (lf 3522871))) (node (node (lf 135252279746738) (lf 6862900449926877265948) (lf 135252279746738) (lf 135252279746738)) (node (lf 16577667287) (lf 9372026966613175435342) (lf 16577667287) (lf 16577667287)) (node (lf 139104664461525) (lf 115454223958024) (lf 139104664461525) (lf 139104664461525)) (node (lf 3342697) (lf 1126010965704917012) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 22541666230281) (lf 3342703) (lf 1126030756914511892) (lf 22541666230281)) (node (lf 3825639449) (lf 7895918118056491204636) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 9150666042126304673878) (lf 1777753) (lf 1777753)) (node (lf 9298262528114529304756) (lf 137447140868104) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84628054252200188107210772) (lf 810733699330375708) (lf 8560172040397571784730) (lf 84628054252200188107210772)) (node (lf 8523341855) (lf 6862972508620426952734) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 88521021014030) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084797) (lf 1044912086343335948) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 160531650773029) (lf 6198790635077291409424) (lf 1098989367538040870) (lf 160531650773029)) (node (lf 14027399365) (lf 9298113868637915480104) (lf 14027399365) (lf 14027399365)) (node (lf 16443547813) (lf 909815645750247450) (lf 16443547813) (lf 16443547813)) (node (lf 3490065) (lf 8781596011980690964492) (lf 3490065) (lf 3490065))) (node (node (lf 7583703081) (lf 9372026932528314974224) (lf 9003083075740035301450) (lf 7583703081)) (node (lf 7583965257) (lf 9298276001523035996206) (lf 7583965257) (lf 7583965257)) (node (lf 69826438324271) (lf 1157559257807093828) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473729) (lf 909834881834975246) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1207006484530167821) (lf 3277175) (lf 107756703236118) (lf 1207006484530167821)) (node (lf 4094124083) (lf 7527055294175667142684) (lf 4094124083) (lf 4094124083)) (node (lf 14564368537) (lf 137449759055994) (lf 14564368537) (lf 14564368537)) (node (lf 136905775308983) (lf 1044919782924828680) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008792731) (lf 1080950779504255006) (lf 9076870025646728658970) (lf 102815008792731)) (node (lf 1056825) (lf 9371765731446508404766) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 135250735710222) (lf 14967070935) (lf 14967070935)) (node (lf 140204578889967) (lf 801717702841516044) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 26940786663433) (lf 8043483056850111528976) (lf 7748515314347014651954) (lf 26940786663433)) (node (lf 120410416455883) (lf 9371873825534146887724) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835670185) (lf 1157540563961659428) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490073) (lf 130849265844238) (lf 3490073) (lf 3490073))) (node (node (lf 102816619602099) (lf 7600770210677578252312) (lf 9224480053213180903534) (lf 102816619602099)) (node (lf 1522266157712302146) (lf 9371846809433940754486) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1144045712696787118) (lf 1157560357721391178) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3375437) (lf 1108000964973576206) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187857) (lf 3473789) (lf 1126007667169984534) (lf 1187857)) (node (lf 855787295844221082) (lf 7822257242551085383708) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357895706) (lf 134151224066056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456473) (lf 945853783786012680) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506572230797) (lf 918829986596020270) (lf 7453367401470543560740) (lf 121506572230797)) (node (lf 2105521) (lf 9150512888952648220702) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 127554154201108) (lf 1056857) (lf 1056857)) (node (lf 3187075) (lf 7748371178268217606156) (lf 3187075) (lf 3187075))) (node (node (lf 7181131823) (lf 6715398548333900709904) (lf 9003083062545895768114) (lf 7181131823)) (node (lf 114912724082885) (lf 7896044228741662457902) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925323) (lf 141302814277670) (lf 1925323) (lf 1925323)) (node (lf 3309861) (lf 882790193923571726) (lf 3309861) (lf 3309861))) (node (node (lf 93091568025198314593337364) (lf 7600842268271616311320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 9298276005921082507318) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 1157559260625666158) (lf 16443662515) (lf 16443662515)) (node (lf 3359063) (lf 801730896981164052) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1243039678521868309) (lf 954842291477438480) (lf 6567779565245240213530) (lf 1243039678521868309)) (node (lf 12685107373) (lf 9150566931048665137180) (lf 12685107373) (lf 12685107373)) (node (lf 8191345281055680184474) (lf 882794047046451212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204713140467) (lf 1126010965704917000) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 104464343359642) (lf 1117002666804314179) (lf 9224443983734231646244) (lf 104464343359642)) (node (lf 125358017413317) (lf 8855220874082240544808) (lf 125358017413317) (lf 125358017413317)) (node (lf 1712289) (lf 141301337702422) (lf 1712289) (lf 1712289)) (node (lf 3178761) (lf 8781451896792614846476) (lf 3178761) (lf 3178761))) (node (node (lf 3154436111) (lf 7527109330774125920272) (lf 9003056050843736145988) (lf 3154436111)) (node (lf 61029271330831) (lf 9298086850338686091310) (lf 61029271330831) (lf 61029271330831)) (node (lf 16980418765) (lf 1098976176418750514) (lf 16980418765) (lf 16980418765)) (node (lf 3391789) (lf 107756703236110) (lf 3391789) (lf 3391789))) (node (node (lf 65424633258023) (lf 7896134288639582126104) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 8855365006862502707272) (lf 1761367) (lf 1761367)) (node (lf 1675407238955171892) (lf 945832893064773640) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3162467) (lf 1098976173398310932) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1188972293469110281) (lf 3457393) (lf 801725399422943254) (lf 1188972293469110281)) (node (lf 8120639513) (lf 9297870667660967264284) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 9298276025712291807322) (lf 5973385289) (lf 5973385289)) (node (lf 69827109511223) (lf 107756703088648) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14496825497) (lf 1116978477548462108) (lf 9224254827052323602458) (lf 14496825497)) (node (lf 17114325179) (lf 9371729702649489375262) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 97867339808782) (lf 14832803997) (lf 14832803997)) (node (lf 14020102025499227422780) (lf 76967290503180) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 125355869667493) (lf 6862873421732043227152) (lf 1071972167417741350) (lf 125355869667493)) (node (lf 15638143177) (lf 9372062974519473537064) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 1071945232335880218) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227925) (lf 9076842996352382992396) (lf 3227925) (lf 3227925))) (node (node (lf 16174686383) (lf 6420169582758764707864) (lf 9224471026222716846154) (lf 16174686383)) (node (lf 14027448521) (lf 9371765743541136310324) (lf 14027448521) (lf 14027448521)) (node (lf 13503584176538449985582) (lf 1157560357318737988) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3178821) (lf 1098986069003108366) (lf 3178821) (lf 3178821)))) (node (node (node (lf 94568470151309) (lf 3424633) (lf 135247849373718) (lf 94568470151309)) (node (lf 67624059232283) (lf 6862999529118679597084) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 10804641800) (lf 1794139) (lf 1794139)) (node (lf 1144050661371822294) (lf 909817289648668680) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 981886983952629915) (lf 900812289283219496) (lf 882795691481808932) (lf 981886983952629915)) (node (lf 1564857) (lf 7822257243650597011486) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 10804707348) (lf 14967038159) (lf 14967038159)) (node (lf 9445881521099197104318) (lf 1098955282677153804) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 89464347826477860678582280) (lf 6715326490739862650896) (lf 9224254840246463135794) (lf 89464347826477860678582280)) (node (lf 119860593524939) (lf 9371756733043346669614) (lf 119860593524939) (lf 119860593524939)) (node (lf 1117020815994978472) (lf 1098968479837356068) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3375389) (lf 84664140349454) (lf 3375389) (lf 3375389))) (node (node (lf 1089973376620331187) (lf 9371657641756916432920) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 133605361361107) (lf 9150512902146787754038) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991730552880) (lf 1157552661676752978) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490125) (lf 1099009158747635726) (lf 3490125) (lf 3490125)))) (node (node (node (lf 82209907429036952849072140) (lf 3383707) (lf 1098989367538040854) (lf 82209907429036952849072140)) (node (lf 1126003273486450842) (lf 9297996768450533867548) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003542139083) (lf 76968028651532) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854496202495295672) (lf 1125997771565187080) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 990895282853224588) (lf 1116988373153112110) (lf 9076680879959936892964) (lf 990895282853224588)) (node (lf 614467) (lf 8855419026968287068190) (lf 614467) (lf 614467)) (node (lf 1827033) (lf 135250735710228) (lf 1827033) (lf 1827033)) (node (lf 3252619) (lf 9076536751577721241612) (lf 3252619) (lf 3252619))) (node (node (lf 163834346553388) (lf 7822203192758487072784) (lf 7748542345840383574084) (lf 163834346553388)) (node (lf 13758980293) (lf 9297996778346138517550) (lf 13758980293) (lf 13758980293)) (node (lf 16980517099) (lf 141303619682342) (lf 16980517099) (lf 16980517099)) (node (lf 3227943) (lf 1098962979258581006) (lf 3227943) (lf 3227943))) (node (node (lf 134702322573477) (lf 7822230218754297856024) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 8043699252721969889338) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315731) (lf 1157562559160598638) (lf 16846315731) (lf 16846315731)) (node (lf 3359067) (lf 107756703236116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 47830836387863) (lf 1134986279256612880) (lf 801725399423041562) (lf 47830836387863)) (node (lf 12685058205) (lf 6346436652957855711262) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 1044923633632083980) (lf 6241869909) (lf 6241869909)) (node (lf 140204578857179) (lf 1126015363751493640) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1318945) (lf 1144027563506122819) (lf 1071954575231434790) (lf 1318945)) (node (lf 1695945) (lf 7822230227550390878248) (lf 1695945) (lf 1695945)) (node (lf 1925349) (lf 141303216979990) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 7453367388276404027404) (lf 3293449) (lf 3293449))) (node (node (lf 12752126127) (lf 9371783738148436525072) (lf 9076870048736472842308) (lf 12752126127)) (node (lf 14027448523) (lf 9150539919346505515054) (lf 14027448523) (lf 14027448523)) (node (lf 1135039063198040268) (lf 1125997774183022642) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3195187) (lf 130849265991694) (lf 3195187) (lf 3195187))) (node (node (lf 65424633159703) (lf 9372026936926361485336) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907479) (lf 9372026963314640552008) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664576181) (lf 1342291976) (lf 139104664576181) (lf 139104664576181)) (node (lf 3309923) (lf 1071964470836232212) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1155085) (lf 3178869) (lf 1125984577425457174) (lf 1155085)) (node (lf 16711622839) (lf 8043537106642709839900) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 9372081032898448162936) (lf 5973286937) (lf 5973286937)) (node (lf 1684415537923153974) (lf 134148203380744) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1269787) (lf 783713201077731358) (lf 9002920919765170602010) (lf 1269787)) (node (lf 12819226783) (lf 7896017198347805163550) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 111061479538702) (lf 6376087631) (lf 6376087631)) (node (lf 9445872513900345000124) (lf 882782497342128140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1324087980348211239) (lf 7895891089861657165840) (lf 1126027458379579430) (lf 1324087980348211239)) (node (lf 1663051) (lf 8855220876281263800364) (lf 1663051) (lf 1663051)) (node (lf 1621357445551554600) (lf 1157560354500165658) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211543) (lf 1476558862) (lf 3211543) (lf 3211543))) (node (node (lf 11879653521) (lf 7895909108658213191704) (lf 9003083080138081812562) (lf 11879653521)) (node (lf 16174948557) (lf 9150539922645040398388) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 1157540566511796298) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293509) (lf 1044946171204288526) (lf 3293509) (lf 3293509)))) (node (node (node (lf 918828892453732493) (lf 3187075) (lf 1071954575231434774) (lf 918828892453732493)) (node (lf 3959840795) (lf 9297969746852769595420) (lf 3959840795) (lf 3959840795)) (node (lf 52232909905947) (lf 88521021014024) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144050111280234678) (lf 97859890626568) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 15944730714125) (lf 1080956277062393896) (lf 1125990074983694372) (lf 15944730714125)) (node (lf 1548473) (lf 9150422816960100646942) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 10804838420) (lf 14966972575) (lf 14966972575)) (node (lf 1056893) (lf 7231817308207136849932) (lf 1056893) (lf 1056893))) (node (node (lf 1044936280432255140) (lf 8043492064049366286352) (lf 9002920932959310135346) (lf 1044936280432255140)) (node (lf 1679437) (lf 7822239238048180518958) (lf 1679437) (lf 1679437)) (node (lf 8255299691) (lf 1157562554194542628) (lf 8255299691) (lf 8255299691)) (node (lf 3490077) (lf 111055640641550) (lf 3490077) (lf 3490077))) (node (node (lf 1482805) (lf 6715371531134182948888) (lf 1482805) (lf 1482805)) (node (lf 133055269994707) (lf 9371900852629469298742) (lf 133055269994707) (lf 133055269994707)) (node (lf 16175194289) (lf 1157559258746617938) (lf 16175194289) (lf 16175194289)) (node (lf 3162451) (lf 1126034055449444366) (lf 3162451) (lf 3162451)))) (node (node (node (lf 114359947894924) (lf 684626312694005776) (lf 1098993765584617494) (lf 114359947894924)) (node (lf 4094124061) (lf 7822338307344378200092) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066907) (lf 88520081457164) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827377979451) (lf 1071964470836232200) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915351) (lf 1116991671687995444) (lf 9002920925262728740900) (lf 52228882915351)) (node (lf 1459208065542299714) (lf 9372026940224896368670) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1810649) (lf 90170758299670) (lf 1810649) (lf 1810649)) (node (lf 3318163) (lf 945832893064986636) (lf 3318163) (lf 3318163))) (node (node (lf 4094009381) (lf 6862999522521609830416) (lf 9076707919149887209540) (lf 4094009381)) (node (lf 13758980237) (lf 8855337970971087274030) (lf 13758980237) (lf 13758980237)) (node (lf 16980467885) (lf 882803394304573490) (lf 16980467885) (lf 16980467885)) (node (lf 3506473) (lf 882795691481792526) (lf 3506473) (lf 3506473))) (node (node (lf 1098979476296319140) (lf 7527091320773662916632) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510330785989) (lf 9150566947541339553850) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 1157562559697469558) (lf 2007157) (lf 2007157)) (node (lf 3318163) (lf 130849265991700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1252047979033067543) (lf 756688304778575896) (lf 1125984577425555482) (lf 1252047979033067543)) (node (lf 16980091037) (lf 7895963155152276619294) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1098966829160628236) (lf 6241820749) (lf 6241820749)) (node (lf 138005018534075) (lf 1126030756914511880) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 270353) (lf 1135024762163740739) (lf 945863679390810150) (lf 270353)) (node (lf 1646665) (lf 7600959370658021179432) (lf 1646665) (lf 1646665)) (node (lf 1908965) (lf 141303753916438) (lf 1908965) (lf 1908965)) (node (lf 3211535) (lf 9002893890470824935436) (lf 3211535) (lf 3211535))) (node (node (lf 130854635831471) (lf 9371864802941729341456) (lf 8781596046065551425610) (lf 130854635831471)) (node (lf 16040845519) (lf 9150548926545760272430) (lf 16040845519) (lf 16040845519)) (node (lf 1135035764260307116) (lf 945863679390810145) (lf 1135035764260307116) (lf 1135035764260307116)) (node (lf 3326259) (lf 882803388063301646) (lf 3326259) (lf 3326259))) (node (node (lf 104465954169010) (lf 6420178592157042720796) (lf 104465954169010) (lf 104465954169010)) (node (lf 12618104422856248672278) (lf 9150548944137946316878) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028021) (lf 97859890429960) (lf 139104933028021) (lf 139104933028021)) (node (lf 3228009) (lf 1071967769371164692) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 42334217805837) (lf 3162487) (lf 909817289648668694) (lf 42334217805837)) (node (lf 12416524441) (lf 8043555121041219354652) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 88521021857818) (lf 16711885015) (lf 16711885015)) (node (lf 136905775538391) (lf 127550328324104) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 50031738740763) (lf 927828389891956766) (lf 8781596019677272358938) (lf 50031738740763)) (node (lf 516145) (lf 7896026205547059920926) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 130852689133582) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227999) (lf 1098955282677137420) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1384489) (lf 6641530507245635469328) (lf 1108019656671526950) (lf 1384489)) (node (lf 12175256455500821782594) (lf 8043618180232095678508) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 128108474212521) (lf 882795697723179044) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375385) (lf 107756703088654) (lf 3375385) (lf 3375385))) (node (node (lf 32439284441139) (lf 6420178589958019465240) (lf 9224444021117626990696) (lf 32439284441139)) (node (lf 16174948497) (lf 8043618185729653817398) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788374734) (lf 1157555959674814538) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3490121) (lf 1126010965704917006) (lf 3490121) (lf 3490121)))) (node (node (node (lf 43433863667727) (lf 3375485) (lf 1044942872669356054) (lf 43433863667727)) (node (lf 138001394393267) (lf 9371765730346996776988) (lf 138001394393267) (lf 138001394393267)) (node (lf 50033349713947) (lf 115459526115336) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445950812216) (lf 134148203528200) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237069837) (lf 810743594935025710) (lf 8560090981101837107236) (lf 51129237069837)) (node (lf 1515697) (lf 7600977379558972555294) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 111055640731668) (lf 778329) (lf 778329)) (node (lf 2105597) (lf 738667307253137420) (lf 2105597) (lf 2105597))) (node (node (lf 1044936280432255140) (lf 7600833256674315042832) (lf 8781596032871411892274) (lf 1044936280432255140)) (node (lf 12249052440094493458500) (lf 9150404811357684154414) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1007723) (lf 141300800765990) (lf 1007723) (lf 1007723)) (node (lf 3178789) (lf 135247849242638) (lf 3178789) (lf 3178789))) (node (node (lf 64325255864357) (lf 7895981166252251250712) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972369477) (lf 9371927874227233570870) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464106941382832) (lf 1157555961688080488) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3293523) (lf 134148203397140) (lf 3293523) (lf 3293523)))) (node (node (node (lf 29139004497941) (lf 783705504496336912) (lf 1108016358136594454) (lf 29139004497941)) (node (lf 8389107765) (lf 9150539909450900865052) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 88520081588236) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243499579) (lf 1044946171204288520) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882882575) (lf 981886979388497978) (lf 8781695104366632828964) (lf 52228882882575)) (node (lf 125907840344261) (lf 7379481348182792060968) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777873) (lf 141299189956630) (lf 1777873) (lf 1777873)) (node (lf 3449251) (lf 1107962482066243596) (lf 3449251) (lf 3449251))) (node (node (lf 11879686309) (lf 7600878292670588829712) (lf 9002956971651933814852) (lf 11879686309)) (node (lf 8117504253868195217548) (lf 7822347324439237607470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175112365) (lf 945853789087875122) (lf 16175112365) (lf 16175112365)) (node (lf 3244331) (lf 1071946878649925646) (lf 3244331) (lf 3244331))) (node (node (lf 31339772796967) (lf 9297996766251510611992) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854716114) (lf 9298239979323086733370) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727329169461) (lf 76968364179464) (lf 68727329169461) (lf 68727329169461)) (node (lf 3473761) (lf 909824986230177812) (lf 3473761) (lf 3473761)))) (node (node (node (lf 31337759301641) (lf 963853888912908312) (lf 8781451904489196240922) (lf 31337759301641)) (node (lf 4228309023) (lf 6862963501421172195358) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1157562552583929868) (lf 6241755165) (lf 6241755165)) (node (lf 9372081034554964132026) (lf 801717702841450508) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319057) (lf 1117024657037197379) (lf 1126007667169984550) (lf 1319057)) (node (lf 57729259970569) (lf 9371873823335123632168) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007269) (lf 88521021112346) (lf 2007269) (lf 2007269)) (node (lf 3375377) (lf 8781559983183671934988) (lf 3375377) (lf 3375377))) (node (node (lf 7583703087) (lf 8043735258429244735504) (lf 8781695125257353756746) (lf 7583703087)) (node (lf 5436465169) (lf 9298140893534214635566) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574799) (lf 1157552660737228868) (lf 69826572574799) (lf 69826572574799)) (node (lf 3350935) (lf 1071954575231434766) (lf 3350935) (lf 3350935))) (node (node (lf 135252682408119) (lf 7379409283991684235292) (lf 135252682408119) (lf 135252682408119)) (node (lf 14967038163) (lf 9372062995410194464846) (lf 14967038163) (lf 14967038163)) (node (lf 139104664330421) (lf 127550328258568) (lf 139104664330421) (lf 139104664330421)) (node (lf 3211631) (lf 1044950569250865172) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 40133852274697) (lf 3375473) (lf 1108019656671526932) (lf 40133852274697)) (node (lf 8120639541) (lf 8043492070646436053020) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 9372026971011221946454) (lf 5973401685) (lf 5973401685)) (node (lf 9298276040562678857908) (lf 90162369560584) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84628054252200188107210760) (lf 837755297094647836) (lf 8781532969282489057306) (lf 84628054252200188107210760)) (node (lf 12819325111) (lf 7600842271570151194654) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 141298250317838) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025499227619420) (lf 1071933684510212108) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 160532187643941) (lf 6346364587667236257808) (lf 1107996566926999590) (lf 160532187643941)) (node (lf 14564270277) (lf 9150548923247225389096) (lf 14564270277) (lf 14564270277)) (node (lf 15369543845) (lf 945844442769276954) (lf 15369543845) (lf 15369543845)) (node (lf 3522833) (lf 9002956940865608237068) (lf 3522833) (lf 3522833))) (node (node (lf 7583703057) (lf 9372080975723843518480) (lf 9076870052035007725642) (lf 7583703057)) (node (lf 5436416017) (lf 9372062977818008420398) (lf 5436416017) (lf 5436416017)) (node (lf 69826438094895) (lf 1107993268392067105) (lf 69826438094895) (lf 69826438094895)) (node (lf 3506497) (lf 945863679390810126) (lf 3506497) (lf 3506497)))) (node (node (node (lf 95118293082253) (lf 3309943) (lf 111055640772630) (lf 95118293082253)) (node (lf 33539064487963) (lf 7600842270470639566876) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885001) (lf 76968028635144) (lf 16711885001) (lf 16711885001)) (node (lf 140204310421719) (lf 90162503909384) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 120409073885339) (lf 1116979577060089886) (lf 9076897047244492931098) (lf 120409073885339)) (node (lf 1056817) (lf 7379535385880762466334) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 141303753916430) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099734106334) (lf 882782497342144524) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31338833174537) (lf 9371648630159615164432) (lf 8560172053591711318066) (lf 31338833174537)) (node (lf 129207314784459) (lf 8855419034664868462636) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621449416) (lf 1044925284308811812) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522841) (lf 134148203380750) (lf 3522841) (lf 3522841))) (node (node (lf 133602945179827) (lf 7822131139562495524888) (lf 133602945179827) (lf 133602945179827)) (node (lf 1522266157846519874) (lf 9371864823832450269238) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1974385) (lf 1126010968322555978) (lf 1974385) (lf 1974385)) (node (lf 3391821) (lf 1071984262045827086) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9346855575561) (lf 3506557) (lf 945866977925742614) (lf 9346855575561)) (node (lf 1126004373065261234) (lf 8043618171436002656284) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510733439179) (lf 135250735710216) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360920) (lf 1044932977064558600) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 990879889489084556) (lf 927837185984978990) (lf 7748515306650433257508) (lf 990879889489084556)) (node (lf 2105505) (lf 9371873817837565493278) (lf 2105505) (lf 2105505)) (node (lf 1056849) (lf 141303216979988) (lf 1056849) (lf 1056849)) (node (lf 3195139) (lf 8560027917512914272268) (lf 3195139) (lf 3195139))) (node (node (lf 163831125229612) (lf 6862972500923845558288) (lf 9076870038840868192306) (lf 163831125229612)) (node (lf 14027432139) (lf 8043618181331607306286) (lf 14027432139) (lf 14027432139)) (node (lf 16846282987) (lf 130852689133606) (lf 16846282987) (lf 16846282987)) (node (lf 3326245) (lf 909811792090447886) (lf 3326245) (lf 3326245))) (node (node (lf 101716973740197) (lf 9371729699350954491928) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 9372062982216054931510) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846348531) (lf 1108016361022341230) (lf 16846348531) (lf 16846348531)) (node (lf 3424599) (lf 909817289648668692) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1243039680132481045) (lf 963849490866397200) (lf 7231862351899992031258) (lf 1243039680132481045)) (node (lf 12685107357) (lf 9298140883638609985564) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675162) (lf 909815644810723340) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204713140459) (lf 1044950569250865160) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 122056529404058) (lf 1144024264971190339) (lf 9224480012531250675748) (lf 122056529404058)) (node (lf 125358554284229) (lf 9150368779262130241576) (lf 125358554284229) (lf 125358554284229)) (node (lf 9445732885817342951584) (lf 127554154201110) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211529) (lf 9002812825677532119052) (lf 3211529) (lf 3211529))) (node (node (lf 7449468967) (lf 7822257235954015617040) (lf 9076843027138708570180) (lf 7449468967)) (node (lf 12322920488879407095882) (lf 9371873826633658515502) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16980418733) (lf 1157559256599134258) (lf 16980418733) (lf 16980418733)) (node (lf 3457325) (lf 111055640772622) (lf 3457325) (lf 3457325))) (node (node (lf 65424633258007) (lf 9150539907251877609496) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587159) (lf 9150512912042392404040) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028083) (lf 1044912086343319560) (lf 139104933028083) (lf 139104933028083)) (node (lf 3195235) (lf 909834881834975252) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1188989885655154697) (lf 3482023) (lf 909811792090447894) (lf 1188989885655154697)) (node (lf 12416639157) (lf 9371657643955939688476) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 9372063002007264231514) (lf 8120901717) (lf 8120901717)) (node (lf 66528440148023) (lf 111055640625160) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118759605141657) (lf 1134992876326379548) (lf 7748542322750639390746) (lf 118759605141657)) (node (lf 12819292335) (lf 6715425577628246376478) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 141299189956622) (lf 16980353229) (lf 16980353229)) (node (lf 14020102025498824769596) (lf 738667307118788620) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 125356406538405) (lf 7526956208386795044880) (lf 1098993765584617510) (lf 125356406538405)) (node (lf 128107132035269) (lf 9372080988917983051816) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 1098966830100152346) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 9224416948942327840780) (lf 3277077) (lf 3277077))) (node (node (lf 11879686313) (lf 6715317487938654404632) (lf 9224480033421971603530) (lf 11879686313)) (node (lf 16174948559) (lf 7822257255745224917044) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735787) (lf 1126007669787672644) (lf 140203907735787) (lf 140203907735787)) (node (lf 3195205) (lf 1107993268392067086) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112160656195725) (lf 3449251) (lf 137447141064726) (lf 112160656195725)) (node (lf 4228341787) (lf 7822230220953321111580) (lf 4228341787) (lf 4228341787)) (node (lf 51133398278171) (lf 17247092744) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144050661371822262) (lf 945846087204503560) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 119859250954395) (lf 918826688061136936) (lf 909817289648685092) (lf 119859250954395)) (node (lf 1564849) (lf 7896044219945569435678) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 88521021014036) (lf 17114587351) (lf 17114587351)) (node (lf 9445881518900173848766) (lf 1107962482066112524) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 89464347826477860678565896) (lf 6862900443329807499280) (lf 7748542335944778924082) (lf 89464347826477860678565896)) (node (lf 128656686547147) (lf 6863008546213539004462) (lf 128656686547147) (lf 128656686547147)) (node (lf 1117024664621220008) (lf 1157559255659610148) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3391773) (lf 2550317070) (lf 3391773) (lf 3391773))) (node (node (lf 133053122248883) (lf 6346436649659320827928) (lf 133053122248883) (lf 133053122248883)) (node (lf 133605361377491) (lf 9371873831031705026614) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161131920359472) (lf 1071972170840522834) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539277) (lf 1108016358136594446) (lf 3539277) (lf 3539277)))) (node (node (node (lf 82209907429036952849072136) (lf 3473791) (lf 1107996566926999574) (lf 82209907429036952849072136)) (node (lf 1126004372998078618) (lf 9371783744745506291740) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733373595) (lf 88520081391628) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 909834881834975240) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 1135002771931029550) (lf 7748542328248197529636) (lf 1302559)) (node (lf 680003) (lf 9150566932148176764958) (lf 680003) (lf 680003)) (node (lf 1827025) (lf 141303753916436) (lf 1827025) (lf 1827025)) (node (lf 3260675) (lf 9224110704167666089996) (lf 3260675) (lf 3260675))) (node (node (lf 163834346553390) (lf 8855220860888101011472) (lf 8560199085085080240196) (lf 163834346553390)) (node (lf 112713566560397) (lf 9371783754641110941742) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175161549) (lf 141303753916454) (lf 16175161549) (lf 16175161549)) (node (lf 3260711) (lf 1125984577425457166) (lf 3260711) (lf 3260711))) (node (node (lf 846777897163571364) (lf 7896017195049270280216) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 102762974726248130400518164) (lf 8043708259921224646714) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846315699) (lf 1157560360539963508) (lf 16846315699) (lf 16846315699)) (node (lf 3391835) (lf 111055640772628) (lf 3391835) (lf 3391835)))) (node (node (node (lf 47832447000599) (lf 1143993478645571600) (lf 909811792090546202) (lf 47832447000599)) (node (lf 16980091061) (lf 6420223629252828135454) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 1157552656979132428) (lf 6241869901) (lf 6241869901)) (node (lf 140204578791643) (lf 1071984262045827080) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 270367) (lf 1144030862041055299) (lf 1107983372787269670) (lf 270367)) (node (lf 1761481) (lf 7896026211044618059816) (lf 1761481) (lf 1761481)) (node (lf 1990885) (lf 134151224066070) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 7748515293456293724172) (lf 3326217) (lf 3326217))) (node (node (lf 130854635831471) (lf 8043681215233716191248) (lf 9224444001326417690692) (lf 130854635831471)) (node (lf 16040730831) (lf 9298113871936450363438) (lf 16040730831) (lf 16040730831)) (node (lf 1135039063198040236) (lf 1157562555134066738) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3227955) (lf 134148203528206) (lf 3227955) (lf 3227955))) (node (node (lf 93696104730989123407855638) (lf 9372080980121890029592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996333166656897046) (lf 9372062992111659581512) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 134706483601589) (lf 1476509704) (lf 134706483601589) (lf 134706483601589)) (node (lf 3342691) (lf 1107993268392067092) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 24740957921293) (lf 3277173) (lf 90162503909398) (lf 24740957921293)) (node (lf 12416622761) (lf 6641602571436743295004) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 10805583880) (lf 8120901657) (lf 8120901657)) (node (lf 1684412239320891446) (lf 107756703105032) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 32437673631771) (lf 819741998096760862) (lf 9076707896060143026202) (lf 32437673631771)) (node (lf 17114325167) (lf 8043591150937750011934) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 115459526115342) (lf 8523604059) (lf 8523604059)) (node (lf 2089087) (lf 909804095509004300) (lf 2089087) (lf 2089087))) (node (node (lf 161631296618535) (lf 8043465042451602014224) (lf 1099009158747635750) (lf 161631296618535)) (node (lf 50033081294923) (lf 9371729710346070769708) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361843598065704) (lf 1125988427864424474) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3277079) (lf 90162369560590) (lf 3277079) (lf 3277079))) (node (node (lf 16174686377) (lf 8043483061248158040088) (lf 9076870056433054236754) (lf 16174686377)) (node (lf 14027432081) (lf 9298113875234985246772) (lf 14027432081) (lf 14027432081)) (node (lf 132507191861423) (lf 1044946175029739594) (lf 132507191861423) (lf 132507191861423)) (node (lf 3342661) (lf 1071967769371164686) (lf 3342661) (lf 3342661)))) (node (node (node (lf 25840603766799) (lf 3219847) (lf 1125997771565187094) (lf 25840603766799)) (node (lf 8254873651) (lf 6863008536317934354460) (lf 8254873651) (lf 8254873651)) (node (lf 52232909840411) (lf 90170758299656) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 111055640772616) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025429) (lf 1116985074618228776) (lf 7231925407792333471780) (lf 33537051025429)) (node (lf 1548465) (lf 9297996769550045495326) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 17247289364) (lf 17114587295) (lf 17114587295)) (node (lf 1056889) (lf 7748326142271943819276) (lf 1056889) (lf 1056889))) (node (node (lf 127555161366692) (lf 6420223621556246741008) (lf 9076707909254282559538) (lf 127555161366692)) (node (lf 42336231399437) (lf 7896026214343152943150) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960523) (lf 141299189956646) (lf 7449960523) (lf 7449960523)) (node (lf 3359007) (lf 127550328324110) (lf 3359007) (lf 3359007))) (node (node (lf 29140480991253) (lf 7895963151853741735960) (lf 29140480991253) (lf 29140480991253)) (node (lf 133055538430163) (lf 8855401025763917086774) (lf 133055538430163) (lf 133055538430163)) (node (lf 132507192074449) (lf 1157560358258262098) (lf 132507192074449) (lf 132507192074449)) (node (lf 3195219) (lf 107756703105044) (lf 3195219) (lf 3195219)))) (node (node (node (lf 936845490254913676) (lf 702640711203520528) (lf 1071984262045827094) (lf 936845490254913676)) (node (lf 8389107771) (lf 8043699236229295472668) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356811) (lf 725164211797442572) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727731871803) (lf 1098986069003108360) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696870927) (lf 963870381587324982) (lf 9076707901557701165092) (lf 34636696870927)) (node (lf 1459212463588810818) (lf 9372080983420424912926) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1810641) (lf 10804838422) (lf 1810641) (lf 1810641)) (node (lf 3326211) (lf 1044912086343532556) (lf 3326211) (lf 3326211))) (node (node (lf 3020201997) (lf 7822230214356251344912) (lf 9224281871739832057924) (lf 3020201997)) (node (lf 14027432133) (lf 9150485876150976970798) (lf 14027432133) (lf 14027432133)) (node (lf 15772262573) (lf 1157532868319674418) (lf 15772262573) (lf 15772262573)) (node (lf 3522857) (lf 909817289648668686) (lf 3522857) (lf 3522857))) (node (node (lf 1098981675319574692) (lf 8855256894083166552088) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134704470319301) (lf 9298140900131284402234) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 76967156219912) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375457) (lf 134148203528212) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1252047979033116695) (lf 783709902542848024) (lf 7231925402294775332890) (lf 1252047979033116695)) (node (lf 4228341815) (lf 8043537107742221467678) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 1157559254048997388) (lf 8389369941) (lf 8389369941)) (node (lf 138004481663163) (lf 76967156236300) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319071) (lf 1144031961552699459) (lf 1071964470836232230) (lf 1319071)) (node (lf 57729796874309) (lf 9371846801737359360040) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 137449758998550) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 9076680866765797359628) (lf 3244303) (lf 3244303))) (node (node (lf 15973466287) (lf 7822347307946563190800) (lf 9002956974950468698186) (lf 15973466287)) (node (lf 1071978771065200842) (lf 9371909855430677545006) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1135039062795190444) (lf 945863684692525124) (lf 1135039062795190444) (lf 1135039062795190444)) (node (lf 3375413) (lf 909824986230177806) (lf 3375413) (lf 3375413))) (node (node (lf 1107989974287311026) (lf 6641539521041959993372) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564384979) (lf 9371909873022863589454) (lf 14564384979) (lf 14564384979)) (node (lf 136905641205973) (lf 107756703039496) (lf 136905641205973) (lf 136905641205973)) (node (lf 3260777) (lf 1098989367538040852) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1206988891270283277) (lf 3211639) (lf 1071946878649925654) (lf 1206988891270283277)) (node (lf 16711622825) (lf 9297933718055750565916) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 111061479989322) (lf 14564384921) (lf 14564384921)) (node (lf 136905775538359) (lf 882790193923571720) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1270046982769180699) (lf 954849988058832926) (lf 9002956948562189631514) (lf 1270046982769180699)) (node (lf 499769) (lf 8043600158137004769310) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 141303216979982) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634616894) (lf 1107962482066096140) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 31338833174565) (lf 6862891436130552741904) (lf 1126034055449444390) (lf 31338833174565)) (node (lf 12175328513094859710530) (lf 9371783753541599313964) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 136905372803273) (lf 1157532867380150308) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408153) (lf 111055640625166) (lf 3408153) (lf 3408153))) (node (node (lf 168228903354419) (lf 6641539518842936737816) (lf 9076897090125446414440) (lf 168228903354419)) (node (lf 1728595) (lf 9150422830154240180278) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374702) (lf 1098989370558283850) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3244363) (lf 1044950569250865166) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1215997190170869775) (lf 3391869) (lf 1071964470836232214) (lf 1215997190170869775)) (node (lf 138001528610995) (lf 7379535384781250838556) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694811) (lf 127554154201096) (lf 67626072694811) (lf 67626072694811)) (node (lf 113643749955258445145505848) (lf 137447141064712) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280084) (lf 819750794189783086) (lf 8781451909986754379812) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 8043699237328807100446) (lf 1515681) (lf 1515681)) (node (lf 778321) (lf 111061479538708) (lf 778321) (lf 778321)) (node (lf 2105593) (lf 6567779557548658819084) (lf 2105593) (lf 2105593))) (node (node (lf 3959808045) (lf 7822194185559232315408) (lf 9002956961756329164850) (lf 3959808045)) (node (lf 12248998395249496195084) (lf 9297978763947629002798) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 876619) (lf 115459526115366) (lf 876619) (lf 876619)) (node (lf 3195173) (lf 738675003700232206) (lf 3195173) (lf 3195173))) (node (node (lf 33538661720085) (lf 8043555118842196099096) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995625029) (lf 9150666024534118629430) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 1157559260223012968) (lf 16577896691) (lf 16577896691)) (node (lf 3342675) (lf 882790193923571732) (lf 3342675) (lf 3342675)))) (node (node (node (lf 46731190542357) (lf 810727102260609040) (lf 1126030756914511894) (lf 46731190542357)) (node (lf 4094009373) (lf 9298113862040845713436) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 801717702841606156) (lf 138003407855771) (lf 138003407855771)) (node (lf 13946306041455445885018) (lf 1071967769371164680) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 86441664369572614550798358) (lf 1144016568389754938) (lf 9003056033251550101540) (lf 86441664369572614550798358)) (node (lf 125908377215173) (lf 7600842277067709333544) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105561) (lf 107762944606230) (lf 2105561) (lf 2105561)) (node (lf 3482023) (lf 7231925394598193938444) (lf 3482023) (lf 3482023))) (node (node (lf 11611185293) (lf 7896026197850478526480) (lf 9076743947946906239044) (lf 11611185293)) (node (lf 1695823) (lf 8043708253324154880046) (lf 1695823) (lf 1695823)) (node (lf 16980517069) (lf 1157540564901183538) (lf 16980517069) (lf 16980517069)) (node (lf 3260715) (lf 1098968476816801806) (lf 3260715) (lf 3260715))) (node (node (lf 65424767508519) (lf 9371783742546483036184) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098997070630109380) (lf 9298276008120105762874) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1675407239156768852) (lf 801717702841434120) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3490145) (lf 945853783786012692) (lf 3490145) (lf 3490145)))) (node (node (node (lf 31337759285257) (lf 1116976278525206552) (lf 9076599809669085937690) (lf 31337759285257)) (node (lf 8523341879) (lf 7527046288075924013086) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 10804690958) (lf 8389369885) (lf 8389369885)) (node (lf 9298289549712696230074) (lf 882782497342078988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1351717) (lf 1144050653250650179) (lf 945866977925742630) (lf 1351717)) (node (lf 12101532535098593321028) (lf 8043735271623384268840) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1876165) (lf 801729254693158938) (lf 1876165) (lf 1876165)) (node (lf 3408145) (lf 9002920912068589207564) (lf 3408145) (lf 3408145))) (node (node (lf 3288702993) (lf 9150566924451595370512) (lf 9003056054142271029322) (lf 3288702993)) (node (lf 5436448841) (lf 9371927869829187059758) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 1071964474259128388) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375425) (lf 1098976173398310926) (lf 3375425) (lf 3375425))) (node (node (lf 135252682399922) (lf 7526983236581629083676) (lf 135252682399922) (lf 135252682399922)) (node (lf 16577650899) (lf 9372081009808703979598) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040563618513108) (lf 130849265795080) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3244399) (lf 1071972167417741332) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 40134926016521) (lf 3408241) (lf 738675003700232214) (lf 40134926016521)) (node (lf 3825541145) (lf 8855148809891132719132) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 9150666044325327929434) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 2550300680) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107194376) (lf 963856087936163868) (lf 9002893898167406329882) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 8043564129339985739806) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 10804838414) (lf 14832804045) (lf 14832804045)) (node (lf 14020102025499227619388) (lf 1098955282677088268) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 160532187676709) (lf 6420151563962208682000) (lf 1126010965704917030) (lf 160532187676709)) (node (lf 15638012101) (lf 9150666016837537234984) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 1157540563290570778) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 9076743917160580661260) (lf 3178773) (lf 3178773))) (node (node (lf 11879702701) (lf 5829873772398985314328) (lf 9224444004624952574026) (lf 11879702701)) (node (lf 7583965201) (lf 9372080992216517935150) (lf 7583965201) (lf 7583965201)) (node (lf 13503521126143666798638) (lf 1107993271278157892) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3522881) (lf 1044942872669356046) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112711552868493) (lf 3342711) (lf 115454224154646) (lf 112711552868493)) (node (lf 4094124059) (lf 7822203199355556839452) (lf 4094124059) (lf 4094124059)) (node (lf 14564270233) (lf 88520081375240) (lf 14564270233) (lf 14564270233)) (node (lf 135805995245751) (lf 801730896981164040) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 102265185861787) (lf 1144001175226966046) (lf 9224480007033692536858) (lf 102265185861787)) (node (lf 96718788214909369626001440) (lf 7527109338470707314718) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 137449758998542) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106302) (lf 945832893064855564) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 57727112241161) (lf 6198817656675055681552) (lf 8781532982476628590642) (lf 57727112241161)) (node (lf 129207314800843) (lf 9371927868729675431980) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621449384) (lf 1157552658589745188) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3244315) (lf 135247849226254) (lf 3244315) (lf 3244315))) (node (node (lf 133603213615283) (lf 7895918115857467949080) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410953392339) (lf 7896134305132256542774) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323209264) (lf 1157562556744679498) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3440973) (lf 1099005860212703246) (lf 3440973) (lf 3440973)))) (node (node (node (lf 44531361898505) (lf 3539325) (lf 1044946171204288534) (lf 44531361898505)) (node (lf 9224227824150620029082) (lf 8855274910680699322396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139091) (lf 141303753916424) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812229816) (lf 1071954575231434760) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 990895282853224602) (lf 963865983540813870) (lf 8560172045895129923620) (lf 990895282853224602)) (node (lf 9445588753034933305504) (lf 8043735266125826129950) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 134151224066068) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3219847) (lf 8781388846397831544844) (lf 3219847) (lf 3219847))) (node (node (lf 1342130966965370924) (lf 7379481334988652527632) (lf 9224443991430813040690) (lf 1342130966965370924)) (node (lf 114912724082829) (lf 8855274920576303972398) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 141303216980006) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 945840589646282766) (lf 3162407) (lf 3162407))) (node (node (lf 134702591025331) (lf 6715425574329711493144) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327672045637) (lf 9372080996614564446262) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 1157560360137310318) (lf 16577880275) (lf 16577880275)) (node (lf 3473751) (lf 945846087204503572) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1243039680132513813) (lf 1080943082922860560) (lf 7453223280784909303834) (lf 1243039680132513813)) (node (lf 16980091067) (lf 9371927859933582409756) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 945844441829752844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067229403) (lf 1071972167417741320) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 999903581619609754) (lf 1144026463994478659) (lf 909824986230177830) (lf 999903581619609754)) (node (lf 125358554316997) (lf 9297942731852075089960) (lf 125358554316997) (lf 125358554316997)) (node (lf 876611) (lf 141302814277654) (lf 876611) (lf 876611)) (node (lf 3227913) (lf 9076599801972504543244) (lf 3227913) (lf 3227913))) (node (node (lf 7449468943) (lf 8043618164838932889616) (lf 9224416979728653418564) (lf 7449468943)) (node (lf 12322848423588720623630) (lf 8043735274921919152174) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 15369609389) (lf 1107983375673507890) (lf 15369609389) (lf 15369609389)) (node (lf 3506477) (lf 115454224154638) (lf 3506477) (lf 3506477))) (node (node (lf 65425170161703) (lf 9298113859841822457880) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254295) (lf 9371873840927309676616) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641320629) (lf 1098955282677071880) (lf 136905641320629) (lf 136905641320629)) (node (lf 3228003) (lf 945863679390810132) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1188989886728896521) (lf 3506545) (lf 1071941381091704854) (lf 1188989886728896521)) (node (lf 12416639145) (lf 6641584557038233780252) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 9372081016405773746266) (lf 5973385241) (lf 5973385241)) (node (lf 69826975031351) (lf 115454224007176) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118759605141657) (lf 1144000075715338268) (lf 8560199061995336056858) (lf 118759605141657)) (node (lf 12819292319) (lf 6862999530218191224862) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 107762944606222) (lf 14832738461) (lf 14832738461)) (node (lf 16980599029) (lf 76968364245004) (lf 16980599029) (lf 16980599029))) (node (node (lf 125356406571173) (lf 7600743184681767469072) (lf 1071984262045827110) (lf 125356406571173)) (node (lf 128107668906181) (lf 7527055302971760164908) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 1157559254988521498) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293461) (lf 9224443970540092112908) (lf 3293461) (lf 3293461))) (node (node (lf 11879686289) (lf 6862891440528599253016) (lf 8781695129655400267858) (lf 11879686289)) (node (lf 14027448465) (lf 8043618184630142189620) (lf 14027448465) (lf 14027448465)) (node (lf 132507192090831) (lf 1157562556342026308) (lf 132507192090831) (lf 132507192090831)) (node (lf 3227973) (lf 1126007667169984526) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112161729937549) (lf 3506553) (lf 882803388063301654) (lf 112161729937549)) (node (lf 8254906427) (lf 8043591149838238384156) (lf 8254906427) (lf 8254906427)) (node (lf 51133398212635) (lf 10804690952) (lf 51133398212635) (lf 51133398212635)) (node (lf 1117028513516011702) (lf 1071946878649925640) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 119859250970779) (lf 927833887450095656) (lf 1071946878649942052) (lf 119859250970779)) (node (lf 1564833) (lf 8043618172535514284062) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 90170758299668) (lf 14967038111) (lf 14967038111)) (node (lf 2105473) (lf 693631310979350540) (lf 2105473) (lf 2105473))) (node (node (lf 128104984289445) (lf 7526983229984559317008) (lf 8560199075189475590194) (lf 128104984289445)) (node (lf 128657491853515) (lf 7379517380278345973806) (lf 128657491853515) (lf 128657491853515)) (node (lf 9150666052578913616040) (lf 1157560355171254308) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440925) (lf 97859890495502) (lf 3440925) (lf 3440925))) (node (node (lf 133053390684339) (lf 6420223625954293252120) (lf 133053390684339) (lf 133053390684339)) (node (lf 1089990970954121427) (lf 8855392018564662329398) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16175194345) (lf 1157555960211685458) (lf 16175194345) (lf 16175194345)) (node (lf 3359055) (lf 1126030756914511886) (lf 3359055) (lf 3359055)))) (node (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 1126010965704917014) (lf 82209907429036952849055752)) (node (lf 4094124085) (lf 8043681221830785957916) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066955) (lf 76974471102476) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827377979499) (lf 945863679390810120) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 17044242358287) (lf 1144009971319988270) (lf 8560199067492894195748) (lf 17044242358287)) (node (lf 1613893) (lf 9298140884738121613342) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 137449758998548) (lf 2105567) (lf 2105567)) (node (lf 3285391) (lf 882782497342275596) (lf 3285391) (lf 3285391))) (node (node (lf 1417261) (lf 9297942718657935556624) (lf 8781560013969997512772) (lf 1417261)) (node (lf 14832738507) (lf 7600959373956556062766) (lf 14832738507) (lf 14832738507)) (node (lf 16175161517) (lf 137449758998566) (lf 16175161517) (lf 16175161517)) (node (lf 3309863) (lf 90162503909390) (lf 3309863) (lf 3309863))) (node (node (lf 9002857885867424759972) (lf 9150395792063801491480) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 8043735281518988918842) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309182643) (lf 1157562559563251828) (lf 16309182643) (lf 16309182643)) (node (lf 3490139) (lf 115454224154644) (lf 3490139) (lf 3490139)))) (node (node (node (lf 47832447049751) (lf 702645109250031640) (lf 1071941381091803162) (lf 47832447049751)) (node (lf 12684992669) (lf 6715371534432717832222) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1071945231396356108) (lf 8389369947) (lf 8389369947)) (node (lf 140204578791611) (lf 1099005860212703240) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 270365) (lf 981902372551442499) (lf 1125997771565187110) (lf 270365)) (node (lf 1761487) (lf 9371765736944066543656) (lf 1761487) (lf 1761487)) (node (lf 1990891) (lf 141303619682326) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 8560172032700990390284) (lf 3178765) (lf 3178765))) (node (node (lf 15973351599) (lf 7600977371862391160848) (lf 9076897070334237114436) (lf 15973351599)) (node (lf 14966972619) (lf 9371900848231422787630) (lf 14966972619) (lf 14966972619)) (node (lf 1080992568731861164) (lf 909834887673495620) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 3277107) (lf 135247849373710) (lf 3277107) (lf 3277107))) (node (node (lf 93696104730989123407757334) (lf 6198817663272125448220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 9372081006510169096264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028069) (lf 90162369511432) (lf 139104933028069) (lf 139104933028069)) (node (lf 3178857) (lf 945866977925742612) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 42333143965709) (lf 3309941) (lf 801730896981164054) (lf 42333143965709)) (node (lf 12416622745) (lf 6862963500321660567580) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 88520082333708) (lf 14564384981) (lf 14564384981)) (node (lf 1684415537855774774) (lf 111055640641544) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50029859676187) (lf 837756396606275614) (lf 9224281848650087874586) (lf 50029859676187)) (node (lf 17114325151) (lf 6863008537417445982238) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 141301337702414) (lf 6376087583) (lf 6376087583)) (node (lf 69827243729007) (lf 945832893064839180) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 161631833489447) (lf 5829873768000938803216) (lf 1108016358136594470) (lf 161631833489447)) (node (lf 58829979623499) (lf 7822230229749414133804) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789388489) (lf 90170758316068) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293463) (lf 2550300686) (lf 3293463) (lf 3293463))) (node (node (lf 16174686353) (lf 9371648634557661675544) (lf 9224444009022999085138) (lf 16174686353)) (node (lf 16174948553) (lf 9371900851529957670964) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485263) (lf 1157552661139882058) (lf 140203773485263) (lf 140203773485263)) (node (lf 3424585) (lf 1098989367538040846) (lf 3424585) (lf 3424585)))) (node (node (node (lf 43432789811215) (lf 3244411) (lf 909834881834975254) (lf 43432789811215)) (node (lf 67623924949019) (lf 7896026204447548293148) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195803) (lf 10804838408) (lf 67626341195803) (lf 67626341195803)) (node (lf 66528440393833) (lf 115454224154632) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129237069845) (lf 837764093187670060) (lf 7453286336677250744356) (lf 51129237069845)) (node (lf 1548449) (lf 9371783745845017919518) (lf 1548449) (lf 1548449)) (node (lf 9371950412022486253726) (lf 97867339808788) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1056881) (lf 8559982881516640485388) (lf 1056881) (lf 1056881))) (node (node (lf 127555698237604) (lf 7379454313390888255504) (lf 9224281861844227407922) (lf 127555698237604)) (node (lf 44535388872717) (lf 8043600166933097791534) (lf 44535388872717) (lf 44535388872717)) (node (lf 909419) (lf 141300398063654) (lf 909419) (lf 909419)) (node (lf 3440927) (lf 130849265860622) (lf 3440927) (lf 3440927))) (node (node (lf 64324987412517) (lf 6641602569237720039448) (lf 64324987412517) (lf 64324987412517)) (node (lf 133055538446547) (lf 8855419040162426601526) (lf 133055538446547) (lf 133055538446547)) (node (lf 132507191877809) (lf 1126015366369067090) (lf 132507191877809) (lf 132507191877809)) (node (lf 3227987) (lf 111055640641556) (lf 3227987) (lf 3227987)))) (node (node (node (lf 114361021759633) (lf 711647910458277904) (lf 1108013059601661974) (lf 114361021759633)) (node (lf 4094074925) (lf 8043708243428550230044) (lf 4094074925) (lf 4094074925)) (node (lf 122610245001371) (lf 738678858970333196) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243630683) (lf 1107993268392067080) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 52228882915343) (lf 1116992771199623222) (lf 9224281854147646013476) (lf 52228882915343)) (node (lf 1459212463857246274) (lf 8043555127638289121320) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2105565) (lf 17247289366) (lf 2105565) (lf 2105565)) (node (lf 3350935) (lf 1071933684510408716) (lf 3350935) (lf 3350935))) (node (node (lf 4094009357) (lf 7896017190651223769104) (lf 8560235113882099269700) (lf 4094009357)) (node (lf 14832738501) (lf 9298059828740921819182) (lf 14832738501) (lf 14832738501)) (node (lf 16980517093) (lf 909824992068845618) (lf 16980517093) (lf 16980517093)) (node (lf 3162411) (lf 945846087204503566) (lf 3162411) (lf 3162411))) (node (node (lf 1098981675520925860) (lf 9371765728147973521432) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9003002018649834406084) (lf 9371927876426256826426) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867061) (lf 76967290437640) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408225) (lf 135247849373716) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13745439023113) (lf 810731500307120152) (lf 7453286331179692605466) (lf 13745439023113)) (node (lf 4228341791) (lf 8855193846986918133790) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 1157560353560641548) (lf 6241820701) (lf 6241820701)) (node (lf 9372081034555501134042) (lf 693631310173945868) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319069) (lf 1117012562409111619) (lf 1098986069003108390) (lf 1319069)) (node (lf 44535120437257) (lf 8855364989270316662824) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 141304022384662) (lf 15638241477) (lf 15638241477)) (node (lf 3293455) (lf 7748542315054057996300) (lf 3293455) (lf 3293455))) (node (node (lf 3288719401) (lf 9150512881256066826256) (lf 9076743951245441122378) (lf 3288719401)) (node (lf 5436465225) (lf 8855419035764380090414) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 945863682545041476) (lf 1957999) (lf 1957999)) (node (lf 3391797) (lf 945853783786012686) (lf 3391797) (lf 3391797))) (node (node (lf 1107989974287311026) (lf 6715326497336932417564) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804250415315) (lf 9150666037728258162766) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641074869) (lf 111055640576008) (lf 136905641074869) (lf 136905641074869)) (node (lf 3309929) (lf 1107996566926999572) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1207006483456327693) (lf 3228023) (lf 1125990074983677974) (lf 1207006483456327693)) (node (lf 16711622809) (lf 9371720694350722990108) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 141303216980001) (lf 14564368585) (lf 14564368585)) (node (lf 140204444672215) (lf 909811792090447880) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1270064574955225115) (lf 963857187447791646) (lf 8781695098869074690074) (lf 1270064574955225115)) (node (lf 499761) (lf 8855256897381701435422) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 134151224066062) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186097745982) (lf 738667307118805004) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 22542605918217) (lf 7600761199080276983824) (lf 1126035154961088550) (lf 22542605918217)) (node (lf 12175328519691929477186) (lf 7600977387255553949740) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 136905372803241) (lf 909817295487451172) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424537) (lf 115454224007182) (lf 3424537) (lf 3424537))) (node (node (lf 168229171789875) (lf 6862900447727854010392) (lf 9076897093423981297774) (lf 168229171789875)) (node (lf 12470404365078758056002) (lf 9297996782744185028662) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1080995317913600174) (lf 1157559258209747018) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3293515) (lf 1071972167417741326) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1216014783430656015) (lf 3416479) (lf 1098986069003108374) (lf 1216014783430656015)) (node (lf 138001528610971) (lf 7527109337371195686940) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 141302814277640) (lf 67626072629275) (lf 67626072629275)) (node (lf 113643749955257345633878072) (lf 882803388063301640) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280076) (lf 837765192699297838) (lf 9076599815166644076580) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 7896134291938117009438) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 115459526115348) (lf 761945) (lf 761945)) (node (lf 2105585) (lf 7231862344203410636812) (lf 2105585) (lf 2105585))) (node (node (lf 7181033517) (lf 8043555114444149587984) (lf 8781695112063214223410) (lf 7181033517)) (node (lf 12249052440094493458444) (lf 9371765740242601426990) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1958123) (lf 141301337702438) (lf 1958123) (lf 1958123)) (node (lf 3227941) (lf 84664945688590) (lf 3227941) (lf 3227941))) (node (node (lf 64325524299813) (lf 6862972505321892069400) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158341) (lf 9298239977124063477814) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 1157560359734657128) (lf 16846332147) (lf 16846332147)) (node (lf 3391829) (lf 909811792090447892) (lf 3391829) (lf 3391829)))) (node (node (node (lf 46732801155093) (lf 900799095143686160) (lf 1126035154961088534) (lf 46732801155093)) (node (lf 8389107757) (lf 8043744272225569259548) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 801729253753634828) (lf 138003407790235) (lf 138003407790235)) (node (lf 13946297033705294348346) (lf 1098989367538040840) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 86441664369572614550798350) (lf 963880277192015939) (lf 9224416962136467374116) (lf 86441664369572614550798350)) (node (lf 1026937276964864197) (lf 7895990182247599030312) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1777825) (lf 111061479538710) (lf 1777825) (lf 1777825)) (node (lf 3514795) (lf 7453286323483111211020) (lf 3514795) (lf 3514795))) (node (node (lf 846773498580074636) (lf 8043600150440423374864) (lf 9224317900536851087428) (lf 846773498580074636)) (node (lf 61029271330891) (lf 8855364992568851546158) (lf 61029271330891) (lf 61029271330891)) (node (lf 16980517037) (lf 1157552659529269298) (lf 16980517037) (lf 16980517037)) (node (lf 3309867) (lf 1125990074983677966) (lf 3309867) (lf 3309867))) (node (node (lf 34638307680295) (lf 7822338305145354944536) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269653364932) (lf 9372062984415078187066) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1675407239156768820) (lf 882782497342062600) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3514795) (lf 1044932977064558612) (lf 3514795) (lf 3514795)))) (node (node (node (lf 48929945329673) (lf 1143997876692082712) (lf 7453367395972985421850) (lf 48929945329673)) (node (lf 4228243487) (lf 8043555122140730982430) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 10804707342) (lf 14832853205) (lf 14832853205)) (node (lf 9372076526007534436538) (lf 909804095508955148) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 29140078370853) (lf 5756068777307456864272) (lf 1044946171204288550) (lf 29140078370853)) (node (lf 12101532535098593320968) (lf 8855392010868080934952) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1876133) (lf 882794047985975322) (lf 1876133) (lf 1876133)) (node (lf 3440913) (lf 9076707888363561631756) (lf 3440913) (lf 3440913))) (node (node (lf 7583703085) (lf 9298140877041540218896) (lf 9076843030437243453514) (lf 7583703085)) (node (lf 7583965261) (lf 9150666020136072118318) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 1157555959272161348) (lf 62129856700463) (lf 62129856700463)) (node (lf 3408193) (lf 1107983372787269646) (lf 3408193) (lf 3408193))) (node (node (lf 3825655849) (lf 7600770212876601507868) (lf 3825655849) (lf 3825655849)) (node (lf 16577716439) (lf 9150666041026793046100) (lf 16577716439) (lf 16577716439)) (node (lf 9298276040563618513076) (lf 134148203331592) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3285391) (lf 1098993765584617492) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p32002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x285c12f8a4aa50f2a6401c8a80a50b03dc063499b807200dc4cd527f894a32c493f528385b2121c1ad4cb188fe12041734caf996232bc1635281934600d44e1477f8efe0a9a8dac4e9236a052293fc38b060a139293ec3b10766172c2335273a4e60a9a93dc5c50c5549e637087e0a4ef1b6c41547bf907e1efa3eec6df0fba131a93ac25f08f205641a087670f571f7c3d552738efa212642588488e2720d4389527181421edc393c8210e4d347668e8d1b058d49be27b82e4a4db15042b9526b8a46192a934c5410add316662c8c57058d34c66988d33058d499e2e284f0a4cb042413481cea4c713cc278408981f20222071c0f501c5498620f839124bf0b64188525d8a8213c265accb3196a0b1a92dc0f501f2266292cc72924af1ffc3ae525585b613c2929c31d23d6052a928c5cd09e1493e07c808ea49b03d414480e2a4971e743db524980821d2c923c8210de949163518632a487151427846a18d621a82920c83f0e5948fe153880b101a1e0a91ec821106d48ee18382f0a473140c27852378b9213c23e1c84b0f8548d62e4862e8f5f212c3d752338e9204523f2c7e509d148c63a687158ffe1c5202ac4e1058a0b0c013805487471afc35c82c305620e8c2a2816b0b3948be0b1814ca45b480c3a3522ba3f21c9a36bc6d70ec147ce0a291cd0ebd344e19091eb02991d4636b87508de720d437946c78d8e0462367c76f0d9e2ec636680008f3b20843ce43a38d761ae415c82b10a820e8c33d86770b9a090a3f4c2d70d871e2c36186c18d8200023f3c3db17651b4e6d782cd1b861af435c84dd09ae0f5c6bf83bf07422ec43048bb28747150435d86b908561f9c3f486d309da19e468983a296071d6c08186cb0e7d2c0616683bf19990e8e6d782cd1afe1af435d84dd09ae0b0c15f84fb09fe13cc1eb8dc31a5204cc6dd83bf02422c0c58083a30bae1ef48d2c1050e8b1b5c3a24d138442344c6bc82c9234a46e629b91c09a27088429b82cd23711b4e3f486d309ae1f9c21585410d7a1ae426e82c3057e0ac40b684f10b7e17142e683d71ad207d46ae8d611aca35540b283bf1a262dbc3058b6a8fd31b4c3f3842b0a820b0c158922b09fa05b427885cd1ac214dc16686bd0d720afc15885c50b9a35a40fa84e902ca1fa468986cf0f7247cc1d2522b9aba1734914c4fd09e12f6635f86bb17b1489e16683a28eaf480c3ab52258a6e46e2911d1d90f65471e00091c7020d1c1e4198706975316142be8ba8a43f0b342eb85d5033e486c1d147bb8fa61eea64bcc9709d1333627483a3192f1fa4596c7ff0f711b4e3f38541243e16fc2e286730da6341c6da81e31b5e066415882bf03ea0b0c0b98c9702d208cc5964bc388020bc2369c42b0da62f0c6878dcd199a08cc90e4ccd87d233ba5e1c4d7099e118c36982cd03320ac415f81f517863332910c16502912f0e2158bc30d9e1e442769221059a1afc35d856b06660d2c6bf83bf05ad488621582c3056205b46894bc3859a1af435d876f0f7206745e183a29a270b3435e86b90a6e05942748b3f16761fa430486cf0f720e92666cdc71a2614dc11991fc8e9313a43a488350fc91b4e0f18d1304661b4a5ecc34b0ad51b4e0f18dcd1b8e0b3421586bf0d7a1ae466683a30f721eec36786d30fd21dc40cf922117be2f642bc84e8a4431afc35d86b90bae13a45f0857917b533361e18ccca43f06642a086bb0d720ae415882430cf1487616683a50342486e3dd87d30ee148660b481188fcf150435d86b90b9611643f38678a42f048408b521583c647f627491fd0341484e19991e2978717642ed8bc28d8f1d24363876b034148460598066a41f46b43b5520d833a482e3b592098d8e1d2408b4cf383c233ca903c1e3034148163f484e8a40720cc39d5201a3fe47f427451ff836e067a377c8330ddd46ce8d9879ca3fb1fa48fdc7ff0edd47e641086c8a3ef053c8fad1b7029547ce30691f18c1e2e1218fc2cb063d47be3068bfaa3db1af435d81cb0bfd47968ee83208fcf088427887e723c947ae3af879f8fa61e7a8f3c7590d8e1d2408a47e785620b0c0b686bd0d7213ec27e84ff09e61f9c31681d9236305948d4d1b123551f9e8d4853702ca46ac3ad86cb0fce47a48f38d2f024236fa8f3c6bd23ce232c27451e99a5a04846de51e78c6e479c1658d96a3530afc1618133160e46a46b88d8b1b060b2c8f351a9857e0b0c0998b070d7e1aec16491e91b9a36fc29b816523522b8c57387570a121754361878b05a947a658386b90a6e05948d48ae90eb2182c36387490225479e31b8d970a6a46e2583c6bf0d7a1ae45858b070afa2b928f2c4f108561afc35d8d9b059614f427f84f31a5236ec09084e90fc61f9c36186cb0e761e74081831f029e0ccc2b851e3863e47863ce86cb23bf1b2400051dda37a1e728edc1d902314766419878aa3af1af435c83fd0c55475608c91c3a3861d228e9c6bd0d7222f4467860b1195474616586bf0d722ddc5be857b0641473e27487eb239b1b4c3688000a39704148e4c001238f1cec41986c0a38b02cc01151c38d8e1b163628000a38313a48da814ca37f20843ad51bd8d9646ee3f384e8a37346a48dbc4e9236b1d6c8d9c8210fcd46c608c91af8eb246b641a8748a357059429b814ca35305940a651a782ca36ea8d2cdaf02ca34fa1cfc2cd073d) (ReplayFast.packedGroup 6 0x30fa3b1cd6919e635323aac777107e20a2396cd9f0872373a392c2bf05720732382c1cf02091b7e37087048db7078c01246d98f160b5a302c7e309d10c7627491b306391806396883f0e3915d636e880a8ae315d4275857088231af435c862c881b20343cc40918c0a13b4300405986020b3c1f040278dc21d52012c6b90d7a2f1435d8bc709ba135c02c802509fa13cc27d8dbd0baa0f845d94025804a1ae435e8bc50d7e1aec26e84d70ad6009c048840d08222ecc5d182d907b11b2e0c283870b5914be12d868c8123009c35f86bb004a15ac2b686b909ae0b1415c852f012228ec01480ca8123016435c86bd178a1aec5e386af09ba0b1415f8209041602444eb452f8d721af45e286bb178e137426b85d30baa1f9a104c26108fa18fc3468829014720fc41e40278d7e1aec012856b0ada016435c86bd178a2f045e386af09ae0b1415c80a315de08240c1852f0d9618fc414882b0db21b6c41e88090b5a13041c3868d12c2098401392aa8d971ae435e8bc5082a02344eb452f8146009435f86bb0ada053c2b580590d721af45e28bc711b2137426b82bf0572174c2ea85d717662e2c1f081d106960b642e781b10a5e08846cb853d23e90de63ca8745020d073e3a180c78fa61e4a051c6bf0d7600942b686b90d7a2f145e382bf05720ac406384f10b9e172c9328b8b0bae1b7c5514059804a016405184fb018f170427840a380b21ae435f8bc10d7a2f142858aef004a1aec5e382bf0146031c2b692651716175c27892a50b961b7c5d040c781461ae435e8bc50d762f1c15f82b909fe073c5c585d71aca4a9c69640a380b21ae435f8bc10d7a2f142858aef0a0e009415f82b90b9e06b405184ff03ad028e35f86bb05860afc2b681090275016635c86bf17821af45e285091746009435d80a306f215b42b580c706b20b6435d86b9178e1af45e28bb30baa0162063c6b90d7e2f0435e8bc50a162bbc15f82b9018e1b2608481d686f3028c35c86bd178a1aec5e384dd09ae13f41eb8bb30baa36cc0528d8284bf1b8439240c78d721af45e286bb178e2e2c2eb8db309ba135c1eb8d83176602961e08cc881471afc01286bb09f615b405284f10b86137426b83d90d721af45e286bf1782142c57786bb057e0ae40518604814b1afc35d802509f615ac2b686b917821af45e285091746142c57782bf05720b642fe86050b86028e08481cc804b1ae435e8bc50d7e2f0416182bf018e0094283850b02762bba012c25f0572031c15f84eb0d7a13bc35d8541014617fc0e685fd0ba61ae42a1853f0d7e137426b86c90a4a02941ec83590aea00945d240a58026174c15c82b10362092404986b90d7a2f1435d8bc70d5e137416282bf0122275c078820b082a18fc414882b0db21b6c396883d10120de40528a3b08fa098405f43798d721afc5e086bb178e1abc5dd83b708de0ba43468bad053e0de42d6425f89d61af427786bb0a82031c05185fd0a861ae45e286bf1782138426b84cf05860ae40af86cb0aea0d6c94183d5174611842848bbb02ff37046cb84391b55031e35c86bd0a8614fc5e286bb178e4ab40bf85d30baa031c5d9876304be1b263648dba84bf1ae435d8bc70d7a2f140bf85d51766174c06392ad0a8613ac35f8bc109c2142c2848aef04be2e8a3b1c54309d61afc35e86bb09c2149c292825f82124a0c2ba417fa55203f42a186b90d7e2f0435d8bc70d5e004c0ae8b1902fe097c0ac87630eca1b6436e880710861a342608d0ea5534ab42a0854309de13ac35c86bd178a1afc5e086bb178e1abc27084d7058a0ae40658a3b08fa0984346883d0db2201c02c91ed0bfa4aa49418575174a04241bf8aef0306142c2d652ad89de13ac35c86bd178a1aec5e38b8b0bfe175c0638058a5531ae415882b9048a2e8435e8bc50d7e2f045d185250a12357c11a8dc0954709145d046df9b9e08d46b240c789de13ac00986b90d7a2f1435f8bc10d762f1c35784dd09ae028c07e815d163215d40bf825f02b20d643b283e10dba2ecc42185d508ea1a32051c6b90d7a2f1435d8bc7057e0ae40eb8b8b0bae34b466481b5035a3592012c6b90d7e2f041bf86bb178e11e400986bd178a1abc26b82c5057e0ae42ff81cd0dbe28ec01280c712c203cc0c281b1014a028c0468bbb1546275c24b8415098e1f6c36e880b1a1f1b242d446df88f21abc15c82b101de098434688450dbe1ccc05f8093049206c23c5c4e90f161d6e41987e28d971ae435e8bc50d762f1c35f84e109ae0b0c15c815f0ada15d427785430a4a0d6c16c85fd1766175495446c98d721afc5e084e1099e0b0c158857702e20dd459f857f1759016666486b90572135c16280cb147631d40598d0f11b2138426e82c3057e02344eb805b00ba2e2c5d9800103a20f6c36492a30b9e1b2c6e781b10eb614ec110814b002a01644b0408d89ba0b1415f808ca557032c51d52a998ea1ae416182b91a5a057c0aa8b18a54f06d466452a585720ac42e58244a52b172c94a52a38b9a09040d852a185960c728f6c5030b8647b294fc23524391ee61d286cd80021ee43ff86cca53b0904053529b801e4a663a386e390661b8a94bc74902314a5635d86b90cee11741d1529385860ac40b5529183c21b1a947c1c1020d4a360a791b4a5171ae425884e4a513147c3254a1da51209541288a1ca513)) (q (ReplayFast.packedGroup 6 0x19442378cea87430b341d043a5859a0e9206ec0ed01b9037e07680de809b03cc02640e181da038239ac6b90e69344e35d92ac980b03cc60246cb8d6e1b2a66dc391250532a610a926480a703ec029405181f6014202bc0fb00ad031607b80c4819303dc06440e981ea03a22ddc6bf0b75300e29e831e811703e40454bd98a862f62325c6bd0c951ab635c86ac8c931af432446478d7a191a322c6bd0c89039607a80e481cf03d407346ab8d721aaa354c6b90d511a9e35c86a68d4b1ae435246938d761a4a0cbc0fb032d1dbe0d0876f02952fde340867c8f0f0a9c26392790f0d1f8e2748cdb0fc51df63be82a68f130a9c3c4878697eb06840a6876fa4ae1dba5d5c4e90fd61b463e986d1059600020bac2cb239d05be0b782ad02e92cd62998b3495e72bcc2bf839a95e72eac35e86b915e5198629986970cc12f9629985391b352b1692481188df31dec37c46f78fa61bda561cc031aa125e6562803512f125de561803512ed2eae35e86b9175647bc0124bab8c12183c5d54af79b462bdc6e94be38c6e1852572c6bf15ca2f94287850b17c52f9635f86bd17ee14345f24ba788b60cc25afcb5f16612dce2ea8b6e96bf1af435c8b650c162d82411c7ff10452b7635f86bd15ba2d842858b5e8747117c1d14b5592a200dc5454af3974e2fd251dc6bd14752b9635f86bd15e52a6e8db922e94772dcc5aa8ae50a122b6a4aec16314751d6e4ae803515351cee08384e90eb61cea5b8cb7119512e7e5cf92bb0d7600945cf8653177133ae220869d0f9e1f7c4274b4f8d7e1ae45a747fd90421ff266dc8330e76040a41bd1ad0f19198633091bd106d2dce35f86bd16e532366a38d6103c233aa601cd6d03c233da5fdc6530d8d2fce11b86c697db2fec5b0857d17ed2e9e5d3860b17e52c2e35f86bd1806182c5da476399b6335c3b181e51a691e2e35e86b9011a1e2c585850d17d92b7e35f86bd15bd2d56285850d16a92b9e35d86b915d22b9c3288ae096e72dfc571850f16a52dc615882bf03ea32746448ca5191a1a5c36d4adf96e62b7c2858b708ec31d84330877b1071325e64b83a499b71d8c0f181eb19b52be63a4811695ef14f416586bb0d722d945b186530ca2344a579caf715f214245794b0b8d7a1ae43c58b0a96eb07848fe4b358d2e162a1cdc6bd0d720e6c5ba860b0c122cd25bac6b90d7a0e6c012860d16e91fee41a87fa974b0afc15881f5174a009295fc1651a994af611091c08fdb1fb42744b9f8d7600945cd8651173d4aee32d8655011d4a36946856ca4a714f418e4ad782422b5a589c53d24a52a2635c808f16fa19545a6494d8af6253401b8a8896232c4c2bd8b10a5730b248db457f8b0a15fc04651dd8596477295bc94912de00ec49752b58036248a5f3c03700722a1a5a7cb4f17ce15f45f151f9819e010437ac00123f21bd2959c0ef00ba081c04351f1800a05f400a8aee8bf317a42fc84f08e6b129c356439b967647c45b941978736065c02b472b81be1cd442586fb0e56012c14f80bea5630e4424084e48b571adc2d552af82f616a2956c5fb09121a4a955c6bb043217cc32340cb81ee032a954c5c9076d4a9e130868aa54b13f4171523f89fa0b9a915c41909560e2c27251d78a7e168a8d9c2d106fa0d028d3c0f3002e11ec0604d0f81de097400a80c099e70004915809c8e03082c20a84c70e02020a664c4fd05c930fe35f86bd13d70c1c4f54c118b8e475a5fec34d00592fbe35f86bd09e6149a569c05d08ee1802162c7df0f360bfa047c08d0d761ae435e8c1317fa2fbc28482c509c2137416182bf00ae261404789ed000a30fc35f86bd15a614b25fec2eb0d761ae45fe8c110eee261435f82c5099e0ac40748ad5006e327494985a08e071f7c3814c118d761ae404682c3056215dc2bf8173170d30160c2838700952fe60b28b8697d716f45e3c4f509e11e6623e8799178a1a3258cc501163102f623e82610d1a02f45e2c8450e671f7c3994bc18b7a13c25ddc6bf0d7a149a5d9c4fb09e1287e28084f0941b287c5338a4d0136283250fca1f156e025c5eb4bada47e16b250fc099012a2b424a0c2390295249650f89250036250250fc0170032287a5d2cd431b7e078c6af467b8a8219ea5d1c54309e12e8628282e4971703c423e805b0f311806078860096331af435d83d50b8217f23c0c2a7010a1e0438fc82d0e3d2c261ec809095eb1e0415349eb89ee14924c1c53f0b351de629f859c811b02343bbc4e1058a0b0c02b408d8eee1ae435f8983011a1de44f54ad38d7e1af416182bf0a4a13e409847798d7e1ae435e84cf058a0b0c15f82b101d204e40988ad309f21de42928c0505d601ac5fc803719011dde35c86bf130602344f58b090eee000c35f86b9099e0b1415882eb17f230b4074803715a52bbe0788087009e2a8e38f882d0dfd1de635f86b909c20b1416182ef05da2fe402b8beb1306001401b8c2c83df20c40f786e18dc21de251dc1671a8d1c8e3ef872293af469c6a149619afe059469b479984c20302297c5d70a5d1e2e35f86b90f1614243cc478b8d7e1ae43c58bea907b131c380c71f105a1f6236ec6dd0e0120ae42587348c03021c30080c0903b1dac405c83510391f9e15f82b103e51e662878b088f27140c086478b8a162bd23bbc6bf0d7a14b435c8c1113d62c245f5850f0012) (ReplayFast.packedGroup 6 0x15ac0bd8d9b17b235fc1648333191a17342e185cf1b96370c6d783bf05ae031c0eec53b09d105ee3bc8c1f0d7a1ae435784d7099e0c4c16586271a8e32342e485cd0b86371c6e58dc303ba14e42e784611b5e10e40f38383011a023c5be8c0d02f61a0c31b87891022169a1c1c1dd0c1609f435f86bd0d761abc5bc8c0b180e04440bd86830f12204440985a707064db2313c3130ef21afc35e84d7099e256c3038c110b8a17242de8daf1b9611846b08dc30872487c4be93710502189c3298b5f243a301c24d8387109a1a82313c2810c0e1afc35d8bb91812189c1c38c011026126c40288490d414dc635e86b9011e30342eb85d5033a4a1e90d922692fb1de44ad8c111b5e17146e5843909ae0c4c26784610d7e1aec27684ef0ada15ac35c897d00aa26024bec4ed0d761afc277856b0ada0c4c4ad8779182236bc2e28dcb08724a1c2e48d610b7a370c26b84cf08c21af45af805512f94a1e26b8c11099e171423086bb00aa25fa90fc6bd0d761ae45be8b7916f62d7e329921e92b713b435d86bf09de15ac2b680550ef232742708313099e0dd46e382bf056203a40fd895b250e00dc01a8b5e92b7250c4ad803b12554dbe0819209a4121cf29b6c7e50fc214529b5d1c3022d4da60b3816519114d9e2ea8dce96231afc35c8b10a6cb470c08a536382ca46d29b0c1a3021d4a361998570909b204c2ba884c96b31afc35d854125192c8e2bf86bf0d7a1ae45bf857b17092c862a08b0a962b04846a34b1196422c4458a4b218afe1afc35c8b210afa2c8a5a9c54306a60cb2572ca3b0afe2b925a7c6bf0d722d3c2bf8b530af62d623f1c1550fc52f6627e8bd88ef31afc35c8778a6bf150c196535d8b321ab29adc2130c914d6623f84668437086c9275357883e105c1784c91991e324427253558b9611741da51a9835e06b411081d923514b8e11992e299cb339c67282c6a6a70fa4959523982ca48e29a8c5bf26454d3e051877ea69b0fa41d0534b8de2477a9a4c1e3022d4d1e0f58116a68b0f8c1dc83b2a687117498252c5829e4b129a0c2b50576074299fc1e503414cf65d88729013d4cee34085de98d331a463382c69a0f341c68282c6a67316fc2fd867ca66f078c089533583c606722efc6370bbd4cce0a4814f2663042c08d8114a47314140f181130e961d348df91fb029248e40ce532f877e3f52996c1b302194cae411874ca653053c0a552f587d24bd2993c79d063d4c9610a8138a647072c0d653218856489a98fc33305cd4bce97987a0a63b07640d6531b859610ac8f15319a392040a98bc67d0cf20a4439a531588d60b5a39fc2130c8d073e16981cf020507f639f91bf029507e60fe82ab03f14c4e1199206a62310ac1998c02a61f049c08b530d89ee0c1c171530b87aa0b9a984c1eb03c63cba228c21d0c8d111e223845109c94c1e1ea83b2a60b172c1db53038d860b4a980c2cb23bd47768ee92a0a4970c849259226a10f421c1e18fbca5ff02a407b80c309c94bf61e183a0a5f716fc5e352f98dee1d7a97bc1e525a14bd60f58074a5e71b5c0a452f184161e1a977c11f02054bb60b391b4a5d70e2417152e982c64b9e0f58118a5cb1c4c03a52e383c62fd2970c739054d4b7e09e8118904b34d441252dd8b9a4b4a96dc16302314b6619983b905cd4b5e2948525043a4b5620d8646a5a713dc27852d1836e0672967c11f24654b36110922ea59708840ec81b0a593058c0a452c78366043a962c11b02154b0e31b85e0a58334d427452b380ee01cc38a8bb0a55f47343b8819ca55b06e40ce52a78a0a043a944c66309e14a0e3b9819ca5030a3c07452798252040a935d1df0d8246fc901814b020e08844cd52658f761d0a010c04523be1bc401052578b7e287a91cc1b3029e043a911c6370fca202c30a51f1877e0e828f7c2210299474628282e6a37b0b3400051b38b9a09040d74d358f760e82589d22305ad2c2e2df923895a70b3439d499b836606ba4a6c43b0749212e3cf8320907f0b348e748358b521cae2ba87d681df03bc39548338a6a4742380c38523e116162c2894c81e303c4380479981de1e62104c6b3041120b62078ad2817b03bc05e482193364a0240ac40f2565204e35b92ae901b0b2c58947ff961602323f8c47323651fbe35992a68a5f1ad429747df8d7a4a223e9c20f03e51f3e35e926a85af0b2416b463f8d6a18fa31ec6b50c7902fe07780be818303bc060469d8d621a7234fc6b10d3d0b5616482d485a70b24169463b8d6a18ea343c6b30d0d013e079804e809703cc02545a78d6e169a2d6c6b70b59021e0788086810703c4041408181e20202042c0f101091a2635986888d1b1acc34646858d661a12345c6b30d150c6e165831a86430b2c19045a98d6e16a23cdc7df0f9d1dee3ef879a8e731f7c39c40018ef600023b9c77b0ee51c663bd87188e231dec38846ed8ef61bb238bc7d30e2d1c3e3e9870e8dd71f4c37547b1901a1ec23d4c80d0f511d9640687648f8b20b43e24797905a1e5a3e6c83f0f991e9641f87a48f97212c3e547eb8ffe2052394c7ff0e511c363ff870c8de3208437847e1906a1fc2372c8350dc91f6e41988128fb320cc3f744e98fd613a2263c7e1098d1f5e3ed84c68fab1f6426347858fae131a3c1c7d5098d0a9e3c282a68dab1e0c15340018daa0002675c6b3092a))) (q (q (ReplayFast.packedGroup 6 0x160c02a84fd09e2150461f82c3057e1cb43f3808d0d2e373c6a891ed1a6604cc0908b070c162b623f3c5a700aa13f427887738a8214c42bf81650ee51cb63bc86370e591dce6a8876382fe34ea3adcb230d7e1af435c8bec8e5b2c8c35e84e1099e0dd49b48b608b4f1de402a858309fa13c42988d9b1a8e0b2c3f686d703624b3464e458380aa13f427885410a621de435e86b9063a304431583e303b2160c2d38d931a760b3439645a78596169c6a8872d82ca4a5a2d3c2cb0fda48143a88b2d0b4e34fc36dc1650231169e21c83a48b07366c6e58daf059610e464b431d857e0ac40fd417f859613a43cf87ed0dae1afc35d91dd06420ccc95d93290ae105ee30980a590464812047c2cd26a5015604780550ef22584052817b09da1aec35f84ef0ad61af435c84d7099e0d2c61f817f0b9217342e784610b4e35346a18d3b1aa234fc31b8697087230320bfc4ed0d761afc277856b069605ec047857f06661de40bf85c5063a169c8ee8d3a863b14d45f28da682ff13b435d86bf09de15ac61f834b014a05ec047857f06661af415f82b103ea0c742be858302fe1b6c6ac8d3b1b2e078c31b8bbc8db705ec27686bb0d7e13bc2b58333011e0c742bf858323b9169e0bd8165011d0c7615f82b103ea18c20bfd1dd1b45029602a817b02fe0c742de85c3014a169c6c5431d82fe170c3f385bd0b8216fc047817b0d7e1aec27684ef0ad60d2c18e86318ec6009218ec4d7099e118435f86bb09ba15f43b9831d177e2edc32884011ba633dc1f487fe863b0e6c34b92be82ff13b435d86bf09de15ac02a8d830696367c0bd808f0afe0ccc29a91dc814b16fc2de8d8f0d2e362a047c05509da1aec35f84ef0ad61af435c84dd09ae02940478b85063a1b6c60885bd0c621ae426b84cf069630fc2308b7d02fe023661f86bd0d722e1404682c3057e1d6a36dc6bd0d7202945c2808d00aa0b0c15f86db1b1630fc3ad8dbe8db70c7435e86b9014a2e14046805509da1aec35f84ef0ad60b0c15f86db069630fc3968ba50eb7142c09c8ae88e5b1ae426b84cf0b86173c2308b7d0eb61cb46d9475b8d7a1ae45c2808f0bae18dc5958dc1034e2a2236dc6bd0d722e1404784dd09ae169c2e185cf0c63360c1eb8b728b4f34dc15f82b103ea1b6c6aa431d8d7202944678055057e0ac42e285cd063a07d469b8d550db6362a052c05502f61afc35e86bb09ba135c15f82b1014a16fc2e585c50b9a07d42d3831d1a6e35546c583d71b06078c4be8b3b0baa2cf22d3c2cd23a636d218ec4ed0d761afc277856b187e0d2c2e685c50b7e05ec199856d063a367c29a8b58863b0afc15881f50b4e35346a1831d1a75169e0a786bd0b4e35646d18d9703c618dc59d45a78a6a46d2052c05502f613b435d86bf09de15ac19980a50b92170c2e78773059a169c6c78dd31b9e0d2c61f8da71b820c7629a863716460c722d3c17b014a17242e78773059a015427686bb0d7e13bc2b584d7099e14cc34b8d8b0696368c230843909d21e7c41940a5857e0ac40f980a4873735446e981e31ad9029602a817b09da1aec35f84ef0ad61af435c84d7099e029460885bd0c620e6c4ea8ac30eb62e045bf86510b4e2ddc6aa834b08c11d6e56183e30d7e1af435d857b0eb62e0c5b182e90a4a2d5c2848d4319ce07846af475b8af61af426b84cf0ca21d6c5bc8b61064611824eacd6519de07846a5475b8ca217542d38d5d059a0e7c3dd81e68b4f19445af8ce303c234fa1cdc6bf0d7a1aec59d8b39167a15ec59882e90a4a2cbc2848dc11b5636f46af865116bd029635f86bd0d761374267876316762cf405286970736363c20083a916324d9c4be40a58ec6374c6b48bfb1a9901560bd86bf0d7613b4277856d0ad61de427084dd099e0afc158805501d2493c05285cb1822173c0fb876316e200942c285a70eb62cc41ba832305de0ec23adc02509ba0afc92784cf056203a435f8169175215f466b82ef13aa2ed22d3c5cf05620afc0fb8763004a172c35f83a90756169c3ad81690afa335c4eac9d500d62a7a2d3c0250d762cf459b839b0ca2374a052c5a7059e05ec35f86bb09da13bc2b587790d7a1ae427084dd09ae133c1eb8ae7014a4da45b48b6b16da256c5b7837506460bac5b3852516a219442848dc08f171afc35e878b0afa2ffc57f850f17d102962d380a4966736ac1df8dbc95cf135c16784dd0b4e0f5c15f817b0d7e0ac42e285cd03ee1d8c01280a512fb2ebc2be8b32814b25f40528db292fb0efc1e48cc092b71afc35c8b6f16d215ec5ad46278d7e1ae43138b4c909b0744086481396d62db42eb8b288ee736d434b8db88da7373c8f48ae68d5f059c65046278af62d1a2d3c4ed0d761afc27785bd0b8616fc164817b0ada053c3bc87630d7e1f9c01285a7167215e48da45a792ba2dc20f3c57909d1077611a876e82f71de427686bb0d7e13bc2b5817b1b362f646bf81e703ba351c6b082c906660afc15886271b8e07d42d38daf0b96372c11a853b2429169e6bf85a7078233122d3c39d1afe0b5c2d387911b962cb42df86d28c4f30442e285bd1b5e372c6e183bf0b4f0b5c3ca87910ee62cb40d092bb244d07763bc817b1b362f646bf85c31b8613b435d86bf09de15ac19985cf1b5e0efc16b80c70b9a372c16481dc87072fbc6dd41e78ef213b435d86bf09de) (ReplayFast.packedGroup 6 0x373a15cc08d0afe13ec02a80250a86169c69687791b860b0c15c8b5302be1d6c63a42bf86ba1abc59a42b1982236cc35c86bd0c560f8c29b86bb05860afc9028b2d074a10ac33b8d4b02660594369408d8afe13cc0128bd900aa1de435e86b907060e8c208808d1b8e0c74608862b1b5e0f8c1df83a10f66480c8ec82b10205023626b85370119135e02a802507461de45ec857f09e60e0c20882c90ba61afc35e86b909ba135c6df872d182218ac1eb8dab16660f8c5b78b691a6a079a267c3e323e102361c1877900aa00945ec857f09e60e8c20882c90c0a480c8ec82b10e7649e408181b30236048462385d309ba135c60883d71a7e0efc04682d505e61e2a158c3830ef201540128bd90afe13cc1d184110d7e1aec16182bf05720ac40a781550ae20ccc1a982d718ee0efc6088c68882335fc6bd8d8b0a6e30442088d7903b20b343f68751242e34da1d1c57f09e600945ec854300aa1de435e86bb0d72138426e84d7099e0e8c6bf8d7b0a6e18dc6488167170a232c34b87ed1b1e1b5c39243a3870600942a180550ef21afc35d82c90c620c741d187ed0e8a040c0a781550ae20d4c63843a38d761ae429d8dcb0cee0e8c6a346318a6e4da4318472d8afe13cc3bc89d68c6315fc164838323761ff43f686d709e6015401285430b4e0b0c15c86310e5a2d4c0af8c6d0eb70554588472d8d761ae41ae8b351b821c968f786788c630b241c191bb0ffa1fb436b80250d7e1aec31b8b230eb62cd43188149029e05542b8835318f518c635d86bd17060e0c16485d3004a2f642a180550d7e1ae426e84d70cee116419183d70ae22dac0a785db0e750e0e2bf84f300aa00942a185a717b21de435d86b905860afc15c82b11a5234741648537070634bc3f691bb0dae1ff46938637164632140b3814d166a088433c8d308aff00942a1805509e10e0e3bc8055004a150c2d38d290a6e0afc15c8bd905860ac468e82c90d7a1ae4608862b1a460f8c1df92c082ff05a408a408d8d7a1aec409402580aa1de427084dd09ae133c16182bf011a0e0c2bf80250a8205fc0988bef062213c427d83d706ea4da4572895b166635ea0bfc6b90d7600942a080550cee10ac1c18537011a4a5469b8d3b059205fc8dd40258afe0b0c15f802509e604c45dd40258afe0094699838300aa1afc35e86b905860afc6e08d51026605940908a3b15c62c1c574857b15ba0ba43158adf0c12374a2bfc025070613fc02a84f10a8214dc0468d8f05921fb43a886310afe46fc16182bf1aa205940a4814f0272042a318cbbb02363544313c165022915fe012838300aa13fc2788541011a363c1648537237505fe35f86bb237e1e741908c030afe05fa1c1c02500aa1de435d86b91b36372c2a086790cee088421583831a52169e27f84f0870714f418e8383029e2c0c0a5438385961afc35d92130ae10c763bc811b162a0e0a012c31d0ef200944ae8c9c863b009418e439b8b4e053218ec7791b362f9418e82cb0d7e1aec27487ed0f3e1b5c601817f82fe052218ec2cb25764702012c64d0ef21afc35d84e109ae133c15880250d2e0dd43bb80e926d20c742bd8585170232943288c1108c22dda18ec64d0d76135c2678af716c63044328846116b905fe0a7928c804b05fc02a8779063a0e6c60882b109c2133c1ba80e90c62068c01287770c4e322465281eb190118c615882bf03f606b2313c6b90c4e2d545b246278d7215fc4bc439b856201543bc86bd0d72138426e84cf05860afc1cd837501d2493c02b81fb26d218ac5b28a8b138a25441768037169e0014616458381461e121cdc4cf00aa1af435c84dd0c5a100402a86bd0d7218b43bc84d70c9a133c23086b909c20dd49b48af316fa368c21c8db4863b05fc02a81b1063a1de45f2864d09ae133c6088461151215fc0b2876282ff193415c82b1048a1de45f2808d00aa135c267839b02fe3044208846103b2160a0bfc77917ca05fa2d3c84b0ebd160e3b78d591ae208d416491fc8737181c15f82b103ea181c34b8630811b0afc15885a70c4e181c0fa839b0c4e1f9c02a84fd09e2150415c82b10b4e09143bc86bd09ae133c0468c8d1ac22e7c11a8461173a2c6431b8dc2811b189c1cd87e700aa13f427886970ee602321cdc6270c0e1f9c2d3805509fa13c42a085310ef21afc35e86bb1b9635b42c1872d073635446e781650bfe2cec59c87250a1648e2313c05509fa13c42a085310c4e05d46d3462780aa13f4278854105720ac42d382450a621de43db8dc702ff35a46d182351a9a0594313817e8f6f169c02a84fd09e2150429884d7099e3044230805508220764608876f1ab2364c11a82cd23f91dbe02a84110d721af431583e303b230443bc86bf0d761edc6d78d5d046a2fd43b781a10afe053c3b885710f3e0ccc95047b788724a7c6b083a50f6e1e74190857f10651f9e02a84fd09e2150415c82b10b4e09142988c3f0d7a1ae46cb8d5f1b821f9c6df8c11082218ac6d581d907c610e494f47e7987e357c6e082351b2e1de46dd86b90d2e2d342bf817e8b4f015427e84f10a8230fc3bc86bd0d720b0c15f82b90562160c31685a71b7636fc6e08d430d2e00940f58ce48b4f160c35e86b900aa18b427e84f10a8214c435f86bb0b4e1f9c6d18dd31a9a0b2c0b2808d02fe1fb42bd86d71702194c0a647e78b4e)) (q (ReplayFast.packedGroup 6 0x3dc141827b141a18845cd4d238e461c0c2098d5c97ff137c07a8207040629d454a85f70f9d1cfe26f82bd01ea2144423869d0c0e191c2e985f11abd187e26f84d1057a0abc30f86491a46191a34dc62114191a26103818100060a9c5ff87031aa916ae07a80f7012a188450680fb12660e1c12984df057a03ac95586490e7e34fc567867b0a0e174c6e88689108621142ba87dd0d3616aa310c4df09a20af415786210c92348c39f4d5f8d122b3a6aec005070a35660438d558166013a5ffc00303022ffc0434d518b9235360d8862925511f162fb8a5887df1f543e283ee9a9703d407b809b013219545054d4781f603d449681851561350e07a80f71566025c5244a3b81ea03dc51d4a6581f603d4496838706f62ac42c88aa894c703d407b80f9131e025c4cf4231980a02cc041422b81f603ac07b80f9148a29945318923132a298411582310d66082c0c283870f1220442d44acd94c602545664d3f812a11f456749a981ea03dc07c89a9012a265269dc06904024b840704d3781ea03dc32d86530ff934d607a80f70ca228ee51d8ab49a6717d43254d3182ca4b8a697c20d03f51b3636692269a5b0b341648e4e9a5305540814d2782ce14dc2c34d238d522bac356402980522e0a68ec2190bee192a67bc34b065d328629a8ca099df1714673c5410cfd1d863b0814c99c70cbc1c4833099af15042df868f0cf907263498267039206ba666c7e10e7933161c685ba998317042d34cb397621c348fd8067194b02640cf4ca185960d848f24c9d8a6e13a264bc1cb0b86180a648cba708b62d6e27783b696670a140878b5b0f252a7e1c485cb153e172c9828b33076932361e7926e99130f049134c858a8e0cc2640c1552422041c63dc70d0e811b6616486d8835707c40e381aa98ef0b346664a15860e13dc29449b781ee03e44db805d142931d607d80f7005931c6351859a98db072c3c94abf85f6309a4d1c0f501f2268c0368abe988f03d407b82b7055e278a61fc4df09b20f6c16f41cf823e073a616c0fb01ee00aa60fc1b5033d3046618811f19a5302e32085fe980f171c2784c01857a0b0409d4bff8e3e2bd2371c6e30d812fee2e181ac97df1b3c0d04bed8006309a5f4c05d00b61c125f2c03518992f6616491cc976f0bec31b82d5176e14522f3c15d021d121605384850195149e2938529084a08642f386470b9207425dfcd3903d6337a2d5c185070e16aa551c20b082a0214551804c977b083c0c4813896b312d407440e78b9e039c92681b081cf173c1478b5901ce12a41db4bbb8c6618b41fc864a97730a4425686290d5909b61368d12976f031c3fb418f831e042a5dac353175f05740174ba98a0a04325d2c297096a039a5cfc4a70ce21aa25cec42508422e825cac50523a20cbc171841f094a11fc1c5824c96cf128c5b34b858872489a5c1c48f01952e06087821502152dfe17d82d2872f0e5c2dd4b79890e0932134c10b04d204325bbc38906e92dce25886aa96e31bb43ca4b6f89624d725b6c0770021086e213821a96d7129425583b696d311649824ae78ce22b9a5b3c41914fd2d8e109935b0c9618745d94b5fa16a0f047e14b5d86920c141264b5b841e092a5acc28f095e03a2131c4b3096a168a125c18d04c6092a5abc3c905a92d5691387110f792d4667d80b319652d3e0598c2e969b1ef41d04b3d86660b5a4f1c245014d269e07d80f501f2278c4898037134d2cee2e783b296730e342ca818b0b752cde25780e49667105c597c4ab04991b4e29d86d296571a8c3154b238b9a06ba58cc2cb23c92c562e681ac962307849b54b078a920cba581c2130e7e192c30e8a8895ff188c39f4af788361922579c417074e1002575c54525f51f3e10e87ce95d311f405192410d1608e405f4ae7895a0a4431486a895cb0d2c9af44dd824e145426e81168a37146c2784ae38ab6153c2784a0f93622bac02e8a0e95bf11641974add86b20b8a56cc5af15860a542cd4ac38b5e167a54fc481090e0ed2018c031005a063c02b4a8b8b5e15ba544c54124c5009601292fe888f00942234a7f804a4ac2272c02524550b1e012927e849b0094272424b804a0b1a0eac24b055209320e9c1d50566074a519c16516991ff63fe8ace93a32e544e8805d146528ee04b8a4a93af2d2c5a6865116891c1638282d493ab0b248e7498d83721de24beca0300d2264a4bcc9f700d626324b0ca55157a02545e5495d88ba02a24adc9f114fe026453d431d806e00d418e4951824e0452425c239029920ce29e8174902707840ce47ffa3924bba3fecbd5012a29923f3c6f3007d1ede09092328f3f10ec913478b877e0b523bcd2050eef47ec0ce4773818e0b523b7c74924311d8e22d832e8ec34be4020475b955a2a5c036899e8e77194455b472d869a0cb2392c3b905a91b4e11a91fc8d7f074408746bd8c0e1a7235dc7db0c09009694980248d73048408a46af83820412318c5bd17651846943819e863b14f418e457f8242040c270d22d022913763a887f889af0b2c8f1441183b206cc0d643a382364cb21c1c53f09e10c7697992a08587302c3298bd2857f18dc30842b9819e0102158c537029102363b0814c80ab0ccc16940258d761ae43bc8055004a150c5ec85a70afe13cc04684fb1b86360c1648537056237348dd91bf0ffa0ae415f86af0e4a) (ReplayFast.packedGroup 6 0x3dc055853f057a0b045a2823519fa17242d3926319f633e4684813302422b82077c2b709b203bc349822881df258c29f84d1055e03bc32ac6310d5108a607a80f7015634541cd80fb045225cc4a28655129d08a64b1839b01ea03dc0558d1509a20abc11486a912e6320c60d87b70b92186467e823512d11ede29f85a719f214ec93184f11a1213f467f82c90f6e33ea4b4c57701ea03ac07b80f9150626fc5108497006e11c45a0859112d125ce07a80f70156320c0b18cfa8a9700d464142298aee152c07a80f70156343429f8c1b09be0af44b982290c9608be2d7859c845305e407a80eb01f2260411782290caa27b456a8c13092e00d44bf80de930305e407a80eb01f22adc4ee8be117be125c01a827f01be1a0c4bfc20b25c1152e07a80f70156343426f82bd0d2a196c24a865113ae2ad4140803501be1ce442786a10c0e191c2a54963873603d407b80ab1a2a134415b84d9055e1aac05e869312c625644eb865b12e525ee2e383fd076d25ce4eb8655170d25664ac8d0a92c703d407b80ab1a16258c4ac8b7c92c703d407b80ab1a16258c4ac89d692c703d407b80ab1a16194c5bd895982ca33ea4a9c53f24c5152e07a80f70156342c60d80eb01f22f5452589db17ba11c431b84151a1220d42d78bda87370b04157816a817f15dc0b640bd921603d407b80ab1a2a14ec07c85d301de02f427785c30b7a33f46888235155e27645eb80bf0506128434b8bd11a160e1c0ee859d100a058441580dd00d22fd20eec1850b5102fe07b8a4503ba2c6c2af856117aa2f2c23e8261002e02fa0eec0f7148a03d4055895304ba00542ae8bd508fa02fe3468bc5017d02f607784fb121603d407b80ab1a2a14ec05e81dd09e215342a78953163502f607784fb121603d407b80ab1a2a0e0c11480f501ee02ac11a8cfd017a194c27d82c1055e342c1cd8cfb02da05945bd854b09e102f627d85d301ea03dc0558c1b056e0b0407c89e914ce13c44ac8c0f08fa02f4346805b108a2e6439981cb017e004c00a815f164d256607a80f7015603ec2a8855317e200cc4928c54873714ec0ee865309e203d407b80ab1a1625641cd813d0afa2c942a98c0892b303d407b80ab0a86340c07d8c0306420ccc2bd8c0914c2154c00b8d6087370b0415787a10dae05240b6814f01ea03dc05580fb16f628a42a880151ac1077607a80f701562f5c5e884f10a8614fc6818d0b0afa15ec1cd40ef89f6242c07a80f70156345415e82b705820abc0ee80ef19fa33ec4ac89630ca213c42a1853f1a06342c0b6843902ca2d2c4b58d0692d32d1c5a484151069258e1c18962906b06141c3883492c733ec16082af1a1605b4519495981ea03dc0558d151216077427d82bd056e0b04157895901ea03dc0558d150caa196c67d80ef19fa242c0ee82bd056e0b040d7896b039633e44b1853f24c6342409981211619258e67d82c1055e342c0b68bf892b3341c21c8ba31a0522de20a92f0863b1a5c30b40ef81ea03dc0558d151216077429d823512b203bc0a591bf063a4c04681431d846a14ec0a591bf0a86169c00982b70582057c45b91ba81df08d407a80f701563154077815d063a33e2406c5430ebb0d4c197431d846a14ec0a5875d23f6307c65640ef98aa03ec07a80f7163a285c53d803309420a0c238833306a6340c406831d06f603ba4acc0f501ee02ac68a82351216053c4ac8c2d18a9256607a80f70156254c0ee84fb002a29343288a4b0aa213c24a9c14f01f603dc0198c550032005451f41dd81ea03dc05582bd056e0b0415784ef0b8616f42e08cfd1a0e08d421c8d0303ba0cbc15782b7057a0b0468384df01ee13641a9834b18aa33fc00a83d9195a0f0452141dd81ea03dc0558d110a7607740f28cd0921703d407b80ab1a2a03ec15b84d912b225a434989530bd6170c4858cfc92a703d407b80ab1a2a258c48581af19f9242e07d80f501ee02ac07c8235121624746af895292c70adc07a80f70156345407d895912d203e4689896319fa08d4485891d1aca25924b1c1b3056e136407a80f70156345407d895912d21a4c4b1853b057a0b04157896b0396341c5698cf892b303d407b80ab1a2a03ec15b80f9124624544b389810ca625fc4ac8d131aca25ea4acc0f901f6245407b892301ea02ac6af895892c7053c07a80f70156345415e80fb056e136416082af12d21a4c4b18cf902aa315401983531a0610e468385c1195a25ac67e81cd046a06d44a9496b835e344c1da4963856e136407a80f70156345407d89690d26053c6168c5512d6258c00d89250cb624724b1c9630cb625ca4b5c0f501ee02ac65680fb12d20af415b82c1055e15444b58d03069633fc2d385e90b86170467e8d07046a0f044b2496b81ea03dc05582bd056e0b0415784391982341a4b4c9690caa19444b5496992d2196c4c24d6989ea19042924ad1857a0adc0e8473b8e7619543298ad08e771cec5574d6580ba32b26b0c03318a9357e02d8cac9abb03dc07a80f9130e102420a8a030c3e28226acc25f0dbe356206cc0f505d20dc455285091b2902de06c8387030a1e1c15380b701761c0c3918c05019e020a06cc18501b108c60c28415041609846ae80d981b2035c06982a70e061c8c1184d5d84c211f41c38185082a082c3c384c701aa034436f8c05016603c26aac0f5155e)))) (q (q (q (ReplayFast.packedGroup 6 0x348c3b347318ba603ec4b385eb163605f40608bd10d6602d407c89d9014a137c15e80eb0c9635543ef851d15e22f241038d23054d1be62e980fb12ce17ac58d817d01822f4400a80f913b2137c15e80f7179600cc37c80bd0fbe2fb457846f981f6259c1c085eb163600540be85d309be0af415b84d90bae17545c78bcf03ae0f8407e82cf24e917ae2e980fb12ce137c15e82b7017215b40808181030a2bc45e887df017a175c3648b8e820302e42b6847d01f6259c07a8aaf09a2138c0608bd10ac22f2c1c0801702021b743d4804b067e00d401b8313168a2f342cac59506e9040607d8967017215b40608bd10ac22f2c00b80b501f2276426f82bd056e136439891a7171601745c781d1179e0f6c2e78ae2818311f435980b501f6259c07c89d901ea2abc05284df057a03ac07b8231070e02f43258d550a0e1b2c40788110aea1c0c3c486f904022bc405587cf0c422f24506841309421f5a05cc0b501f6259c07c89d9056e13642af85530ad21a4c2b28bd11796005c23d80b90e620304080805b171d040615e82b724a2074205cc0fb12ce0e1c0c284d109c61b743d48575180a0cfc2d48361062615dc1ba8bcc816b029407d896701f2276415e82b709b20b0414e829f04ba02e412c80b504c22c6c5c78bd50abe154c5e885eb000600140808af11792174c0848ca90d2604ec2e6851a8bd703ec4b3838701f2276426f804f15de1c0c2078415101e2f3c05e85ad0a0e3472080cb1b0aa62e3c07d896701f2276446d82bd0582000c0028af11792473408487430276040428d85eb1a55253e34683810b0525160c2838717591f0607b80fb12462914052817d030a286c2af87e08bd303e407b89950b8617a42f58a59145e017c65b47a589a20abc35586a90b7a0e0a3aec55d1a691cae1c3872b0d951a0e1c080170f0a1e9419f425f81ea03dc0528cd712160f2c04b85df141a125435880fb125a11c453185d301d617c42f98aab151e103c02e820304bd0f2e052890b14c6335c2e980fb01ea03ac07b891d13f2177c24b8a0d0d621a0c2f885f3148628ac235840f0406017c12fcccf087e10f465e83cb0a861d743e087bf18a2097c3c28049010d1a0e07a80f713f20a0c24b80fb123a298c26f82bd147634d423786851076210c42485750d3a1a7c30385770c92141c3658a470a3e1a0c508490b99ae174c05284df057a03ec07a80f701f2026404d8917130e177c506865b092a09e44858a0b04aa1a1c41d8843109215d434e869f0c0e15dc32485070d96281c28f868313dd242e07a80f901ee261c2f885f3140227d43fec05f199d1f8607a80f714c2025456547b781ea03dc05284d1055e1aa450684df057a19244d480fb0b5e147c28e87b70d02000c004896c8f6f03d407b8a13012a29d2350c6550d411be60018207009e02e43c446a189be0af432480fb12ce03e44ec85af0a3e2bc4341c0030d03312462286971881195627182c10b7a19041c185ba8bbf134415786ab0d52167629f8630817b029405e8bd28adb029407a80f70ff9152e13c869c8a23137c15e82b709b2017402d81d107b62e32099d2110e0e1b0205ec0f501ee2b32055c0a501ea03dc5cd8a97012e28d2052c0f501ee02ac0998c55017a150405285c50cfa1a043ae8d0319ae152c15782b7057a0b0468385c50a7a0b2c68685410b4e33e42ce8cfd036e14442b6459d857a0adc0eb8b228a970ff498240a581ea03dc055813318aa02f42a0875d1a0614f41658cd71a1a34442a585cb0cfe1a5498283e324c6342405282be8adb18143ed85e28a970af405e8cd701ea03dc0558d11026631542a0875d1a0614f41658d0d056e0b041578d0719a20fa49608511878632b21cdc5410cfa19fc18ac5410ac64a22099c13301ea03dc05580bd19ae34342a0831519ee33fa18ac2c9062a0cbc19982d7018e3274685837119090c561e48cac858714dc9b1422fa37646fc964413d89e6150409e42298a8233da099c0f501ee02ac681853d0266477407a80f70156340c29e82cb19f602f466b8d0d0a8208a40a7815519f20b0c68487e5240a1f843f583151a2233bc351822e862b18dc18a85a50a22049c619431589fe15b434092c70bbd0b0e27f835d0a820b0415782c302da16bc2cd856d0cc6169a161c35d158608be64183611a1508a607a80f7015614f416591b7045104ce07a80f70156340c0998cfa827b16bc931813d0cc615aa099c0f501ee02ac29e82cb0fda1b5c099814f04534b24641413381ee14f416587ed01f604cc18a822900324ad2114c0fb01ee24fc00b8a1a826703d407b80ab19061b5c37c8163007e006496440ef8cc64b4a05ec4d1055e258c29f80ef0caa02f2077c0f501ee02ac1cd80ef12c6345426f84d1057a0adc26c82af0d2634340998d110d52191c09e8d090c6e0b0c606413d8a7e08ba099c9630c0e03d407b80ab1a1a0adc26c869301de34541cd853f0aee306c26f82bd058208a42a5890b0b3a05e42d78d090c961a0c11a813d19fa17242d384f119f604cc67c855b15ad1a0e07a80eb01f22abc4ec8bd517ae2f4c14184a10d061a8410592728a9703d407b80ab01f61edc67e8235155e152c4b347b781ea03dc0558d0d0a7e137c15e82b709b20b0415785c91a9a169c93184f119f6341c67c8d09026613f40908cff07ae0efc57e422981ea) (ReplayFast.packedGroup 6 0x11e44b084b9148a095435980c1140a09dc07c899501f6248c07580371a7628e431080bd04161b5436e87b1009a012c0028013149e336c1898366841303dc0418a45047202920acc0f7010629142b682550d66030407a8a0504ee03e44ca80fb1246029407581590ca6283405c8a57006e127c69d88b71472188405e40b98c9a134415780f501ee02942b68083148a194c50686a90d5615dc26f82bd0172165c318822b0c961864931415981ee020c52282550d66030407a8a0504ee03e44ca80a509be0af4075868b1076211442388490f1208041058203147202f45178621141a128434e87dd0c0e103c3e28646818303dc0418a4501ea281413b80f9132a03ec49180a509be03ac26284c107020e1c1bd89610fc2295c2b0854d0aba15b450e80b90d16211c3c482070402082c5098a39017a147c5b140b9814a134407a80f7055e193432980b5941a16443554083814a020c05c80c1045a02d2060c0fb01ea02940418095126603dc35b86b30fc22b3c2ae855f157a00cc00b8c16817303ec07a80a50106025449984d101ee0abc0be8179030a256c54387e10a9e157c05c85930d561ab405dc5c50cf902e607d80f5014a020c04a8933030a1f8407b817d12b6158455e80170abe34fc2b6855b0a9e26a415e82b70cf61cec3f78c79108a05743998b8b046613c454a8d6b0b86075a05ac0f5014a020c04a8253135203ac07b82b709b202d425d84bf0812103c20a841315922b1c05e8ab90c3e2ffc50687890e7e193469b85f10d2502d607a80a5010602544d480f7016a08041058203153a02f454a8621141a02dc2b68d3f0cf634dc3f788451076212405c849b1592188c3db85ab0fc102e607d80f5014a020c04a893301d61f741c3869d0fc2181c3db40b789be0adc26c92ab0be633bc34940b581f603d40528083012a24cc12989a909be03ac07b84e30daa1e243bf82a70eca1ea42ba88472482348c55c80b50d1202dc05c87871a7e11ec23b8961158e157416c87e10622141c4a240b9814a020c04a80f514ea2ae407d893304a6138c16084b9017216a43f085210b7602ec2b6868b0e7616442c98be7158102ee07d80f5014a020c04a893304a626a407b855f0aba256c55e801502b2343c5f48340817312e407a80a50106025407d893309a203dc27182af0aee0d8c56083750626150c1748ac90936283435586ad0b8a19f418a8abd002e0cfa05bc0eb0106094c3bf80b50f12211c36a85750dba03ec07a80a5012a24cc26880f7055e02ec02584b9002a005c4ad89610ad215842b687e10d160774326873b0aee1aaa05ac0fb01ea029404180951266094c07b8381070e25843f0855d0ac215b44ad801515d1020e05282bd01f603d407580f709c60b0415780f9155e27644b380b50106030415180bd0d6a105405c84fb19ae1e945068283094202dc5e882090a0e16ec29f8231179a2ce45a2863109e205e401a85c31a7607d4055423181d6029407a8aaf01f6259c07c89d9054602f435a8415018202d407b80b909f6335c3d28a0d050602dc5e884a101060dec01b80bb02fa2c6c2af856d08fa1f74422868c81771b543c386dd0176012a05cc0f913b20a8c05e84150d6a030405a80fb12ce03d455780a501d603dc15b84d901722f441188185070e02dc5ea828301aa034413f827b0d2628345518b45015615043318003000a2bc45e4851b177902e607a8aaf014a134407b84e305820abc05c828304fe28345a285930b76160e35586ad0203171454440b981f2276415180bd082a1ad40608083016a03ec4b380eb01ee138c16082090a0e16ec05c87890202211c58d801518e600cc2ae856d08fa1a3205cc0f913b20a8c05e84150d6a020c05a80fb12ce03d455780a501d603dc0be817916362d1405c85610b2615b45e58a0d08fa1a341c084a10b05082635a82090c7e2f54418855f0f1205f458d42a38182020c05a80fb12ce03e44ec80a509be0af40758d55054630843258507128a2f443ef8af10006310a151c0a51aaa030404180b501f6259c07c89d901ea2abc07580f709f6335c3d28a0d0d620a8c5e88185016e1e2425f840f108e2f3c34685f117a90a8e07a80f7014a13ec66b87a50d422832060c083016a03ec4b380f913b203d455780a501d603dc15182010416080c05580bd171e188450684a1018217cc2fb856d179e11f4207805d0d1a1e644228015002e1f7458d8961070e15845e840c181f2276410580bd040202ac1038af10542137c15e82b709b21f7c5818bd10d2603042b6408381f2276426f82b709b2174c37c8bd50d26020c100820b01562c0c05e4083856e13642e986f917aa1a4c2a080f913b2137c041805d179e0f841ed84fd0987172c278408381f6259c2f58b1b02fa02d407c89d9014a03ac04184c3097e105468780bd0e6635541534083856e13642e986f917aa1a4c2a080fb12ce17ac58d801502fa03e44ec80a509be03d407b84e30e022f2404184c108f611dc5778961179e000c16c8af106220f5c2e5851a810703ec4b380f913b217ac58d8701179200540be85d3016a03d455780a509be03ac68786010e5e1ccc001871f15e2020c3e780d1017a1ad415346f98e6202f42ea8bcf0bae2e3c07c89d904161be407d89670bd62c6c00a817d0ba602d405284df057a0adc26c81d707c203f416c81591792)) (q (ReplayFast.packedGroup 6 0x2a92011c04b014a137c15e80fb01ee02e41e5864b0106008c531891d004e02041c38385148e147451e408181f603dc48e8a1100060604043804c804f03ec07b891d1422000c0c0820701ea27e415e84df0c96141c07582b7019e00d406a8a21016e291c35b86cb128a203c4088723004e020409680fd037a075c51540b785820abc2d78172810f03ec07b891d1422000c0c080f513f2125c15e84df0c96141c07584d90dfe1c0c36f8797101e16b4523851d147a30542098301098e0b3c23583e11485008e15e84df00960f2c3258507016e181c05280fb01ea03dc15b80f90136245c4c380bd13de081c0c080030046281c28e85af13f631046218413070a03043a9812d025603f4069804d0dfe1c7c04381c103ae27d2069c0f501ee0b04157816902e627ca060c0f701f603d448b838501f2261c20982c4804703d407c80f7014a012c04d898701f6245c0018181040e220407586b7070e1b2c402880f102221243818027009e04b45d891df0e1a1bc40118d5d141a196c2a540238e46081c3ee808708da11ac90880ff0045020e052804b01720af426f83cb0c96141c04187cf018203ec07a80eb01ee298c48e888513f2291c51e84970d6e0e1c3658413000a203c3bd87dd060211b423587e881830af426f804b0796192c28380a501f603d407580f701f2026c48b8881130e281c4fd86b7070e1b2c2098005101e15d43bd830100021e5405e87d708da4c5205ec04b014a03d407b84950922283430f8a02817303d407b8d430136282205bc04b09be0af41e586468107012c26f82bd01ee020c52483cb0fbd020e02580a509be0af407a80f70136282448587de8097029426f82bd01f603dc0418a451246012c0be8181030a286c50987e10ab602dc05e87df0a3e195432440b78106012c05280f7148a03ec49181850fc202dc3e0856d02fa286c2b08a5508f20e042ad854f0302284c15082a501ea281407c899501d60abc20a80b9010a01a40698a390fba1f4c422852f041228ba05cc08300961f042b680f701f6248c0be8a1b014a29140c287e10ac2295423c8381053e0a9407a8a0501d61c7438f80a30faa1a2c24f80b914ad02fe06780d7107a021205bc0f701f6248c0c08a1301f2265415e82c1000a293c2908138809703d407b8083140a03e44ca80fb1246291405282bd056e0b0402580c1019e00d401b8a2914ae08ac0ac829d04a208941278a1b145e154c05b80bd082a02fc0428003000a284c52781090276075c2f4851a817f03dc04180c101ea281407d8923006a28a401b8a57045629140528a0d044e035c13b871b109202fa0acc0f501ee0294041804b0182281407d8923006a28a401b8a5704562834358822701ae033c522827701f2265426f82bd01d6080c11880bd02b21df457a88490e3e1a740428607081e191c2f88a5884631054105878084570b04157859902e1080e11380f7010603d450280fb1246030401a8a29014a035c0258a4504ee03e44ca8889057a03ac1608003000a284c52791cd040602f435a820b0efa2bd442492770456150405f8363141902fe16082af017e1a7a113c0f7010603d4052804b148a222415b84d9044d030602580f70106291405280f511120adc26c80c1044f193434984fb0f4a283432c91ce818303dc0418a45014a089c07c80f70106265402580fb124603040018a13000a293c10180bd04161ad452280f5140a22248e68277057a03ac160877d15ea212493b822b0a8208c41b1c6630a360a8e2d3813a8463150407b8083148a03d4502827701f2265405282bd01d60abc5068cef0cfe12842e68d3b03ee28e2115c0f901ee020c4ca8a13149e080c05e820b082a1fdc52280f5140a09dc44480a5056e136434985d309f61e9431f8a0d09421a7c0f38512840703e407b8083132a137c3e78cd70be617c451787fd14b1030602580c101ee020c52280f5140a09dc07d892309be0af4075804d0e06080c11580bd0c8e05649558cd7145e308c12782a6845703dc07d80831246030402687030096291407a8a0504ee03e44ca82bd01d60abc35a820b15460a9c0348251049e28e450d8a2f03ee154c2b28209834a13c2101c0f701f6020c49180c1009a1bec4248703148a03d4502827701f226540528607040602f4551806900d6034c51c8a5f0d3a18a45064203809603dc0418a4501ea281413b80eb02b2080c1538251049e286c51785530aca02dc30c84f0840703dc0418a45014a03d435b86b118461f8450685410cc6155c278415981f203dc04189950402080c51c8a2f0c4202da025c0c101ee020c52280a501ea281413b80fb124615b40ac84b908f211d44b08a590412012c506867b04560a8c02686fb0462212435e42a381f203dc4ca80fb124622240028a4f2606094e16c8d8c8463082407b8083148a15b412a86b301ea281413b80f9132a137c15e80eb0dfa1c0c05182a70d0e082c2e98647017908ae025867b01ea03dc0528209010628140678cf4809703dc07a80a50ada056423c89610106281407d892309a20abc0258a57045600d4514859916de1aac2e2839a8457020c07b804b14ae15b40ac80f50972291412a86b30182281413b80f9132a03ec49180eb1a7628e431080bd04161b5415386dd0e720134070800500d6293c1748a5e809703dc041856d02b211d452c80f5014a) (ReplayFast.packedGroup 6 0x13c041882f10621f743c48381070e28fc52385610aba2872041c7f70416105435a80eb0c7e144c0f38834809f03dc07d891d014a012c531804d000a28f40018a11030a291c2908058809b03d407b80a5004e13ec66b87a5141a012c4fc849701f624742e9802314c6082c20a86b501d601340278a4701060a7c0be8a170ac2157c51f894f1475020e07b80eb14c603ec48e80f513f2125c0278a47050602e41c080830eba28fa027c185070e02e2026c0f7014a009c66b804b110a11b4235842f086228fc6d2834b0fd23632013c0fb01ee012c0528027012e247453182b709b202d4237846d08d610b451d8a3f14861a4c2a8804d000602dc508404d814a012c05a8027012e03dc2368a3f08d6290c07d891d009e291c1c38185110a008c531820b082a03d402680cf006a00dc0428a2114821c841158575141a16a42bc91ce816f03dc51f888501f6247400280b7147a4c0c28d82d90b9635d2026c0fb01ee24741c3818509be13640268703101e1b2c28483e105b228f205bc0fb01ee247426f84e3000a497c51e40b581f603dc02580a5004e025c48e804f148e0e1c24b802314c6082c20a86b501d602f43958a110a0e016615e82c10271013e07d80f7009602940138097123a125c0118a630416105435a84d101ea03ac15780bf016a284402c84c70fae1f7436f87a9108a030450b817d009e28fc2ae80b71476287432686510f0e283413f86ab0b262882060c0bf01ee0af415b855f147614bc3648a2a809f03ec07b891d09be138c0be8019009e0d0400282cf147a148418840b7817e03dc2b0855d143a1a2c51d405980960294013809701ee02d450880fb123a008c531820b0d6a03d41c0837b070a28fc5208a3d0ac2148450b805902fa283414180b7010502d6052804b012e02fc07d80f7123a125c0118a630416105435a84d101ea03ac15780bd07020dec51f8a410aba28ec060864d0ca202d2060c09701ee03ec48e80eb14c6125c05f80bd070228fc2ae8a3b0ac22874001818101061a2c06888410e3e021205fc0f708de11b451d855d147d02f60018181017302fc26386df0099020e07d80f7123a03ac2608381147e15842ae8a1d14761e24423868a804f008c052804b14c6082c26f80fb01ea03dc26c892d13f2009c53880030106283405c80b707020e1c5538ab10ac215744ad867b04ba005463c882d06b20f84555408381ea009c53880fb125a008c02580a509a20abc0418381070e29945538ab10d5a1aac2a6855d0175020e53180f501f624b4001818101ee27e4238820b082a1ad407582b709b235644238811098e10dc24987ef155228ec349866301062ac454480588107142c365402781ea03ec49680a501ee138c16080271a8e05f40bc895b1506158455383810172020c2c985ba804f012c07a80f713f211c407d892d00460294531820b082a1ad40758027141a12540558aa5010e02dc05c8381070e0dec5538ab1155215842ae8b3912b628ec541825d0d160a049a740b9814a012c07a80f7141a02dc24a89f908e2008c53184150d6a137c26882bd01d60adc26c82af01f21f7442287ef14761a4c2a08cef0cfe17342e5851101e207dc200875a816f0adc26c864d0d2634d2043c0f501f624b407585070a42021a055c005070a02066ac84c6804f012c07a80f713f211c407d892d0046029453184150d6a03ac01380810a0e020c043c72b1561020e26882af0b5e160a040c0f501f624b407584e30582020455885bb00b215dc532859315521e0c54187af00720da2040c4d1057a03ac16082af106a15dc35686ab0a821714151402781ea0294025802309a20abc21a849309222aa4556802700b22ac406c86ad0d5618942a085a71801016627182c10b2216ea013c0f509222ab425e84d1055e141c01385ad156216bc35686ab0c4a2a22013c50701ea124c554843701ee27e42388a630416105426882b709b20abc4038809014649dc3f7863d1476181c349831516de04f435640238096029426f82bd01f603d407580f701f2008c04b8471013224b44cf8ab300b202043e7864b0fbe2a9428380271562351c20986b70d96203c69187dd0402125434d80aa8103016402580a50046025c07a8099156611c407b84e30582174c27d8cd70f4a097c5068a3b092a34d4130868d10762124040829b1a8e1a7c28f85770b7502062e98023014a012c04c809701ea2acc12f8a3b04c211c434688430aea20ec42480f709f6335c3d28a0d1a6a125402c80fb125a137c15e808105321a7430386490a0e147c01385ad156102062e98023014a012c04c809701ea2acc12f8a3b04c211c43468847108a03dc27d8cd70f4a283402c86b109f603d407c899f01f624b426f82bd01d60b041578d230f122a941408523150619242de838302d9016602580a50046025c07a8099156603e44cf80fb125a11c407b8a71000601642e984fb19ae1e9412f8a0d147634d4130868d10821c7c40a8aab0bee2a3c02d8cce80b302940258023013203e407a8097133e03ec496800303022acc26f82bd01ee191c325802700b2013c00a801712b62a9c2b4855524c628ec30c861d0c36171439d875b19e9016607a80fb125a0af426f864b004e141c07c899f0006060426c86ff0e061c7c3cb880f102a16b45558ab10a3a2a942098058804f0e1c1c28ab10a3a))) (q (q (ReplayFast.packedGroup 6 0xa7429b84f3086e3e9225ec1c11e3d12e67ab829d0a6e3d6a218cf6b09723d9429a82c909e610c47b444b99ece12e414e44bb88fe121c19744b98a6e3daa24bc12108f9124e00087bd1299124608f81211bf510c627480c7086111f60f5811726562f8a237c4eb08dd0a9615282531f410a961df82a488ef06dc99a446f8616145c12684a70b3511ae1648000887f10ac197443589e63e9a1b1c6ed0ff10a5e22c8159153e0cc209fc29709e60d8c09f8351086e3e9c1e48f2086a30d447b6413f89e610d41e582c91f26048421f878d0f2a031c8d6874509d21ae409f8102887f02ac6fb443782420b2421b91cf027e4c6221bd1c30d7110d627982c91ed21b0c218c0ab1be10d8e27982c91eaa3d747ac83630a7a13a4063842f815637ba209c3fd07650f7e0db881287bb0f7c26983dc881f04142ec8514881348b408243cd8a7a2eaa1e5c53d05922eaa18bc3170d990e6e21c853918ed0e1e11986cf23fd0e1611a853b24010dee1f181d906d318d4317436387923c521a8c3c91e2d0d061b8832c867f08dc21e921c862b0d44126430f88ca008a180c1b7058b08dc21e8610854b0f2478f42a38a762752150c53b239d0a7e20e82f0853b13ac14c429b88b2203214ccc770db209de2158276852f0dc45a9427980022d3213bc333065d097e199825585e6093a129c3bf07823c92128c165235103ce0798682849f0b24981423181e62512046c53b011908b655f8c6a8393173c0e4422b8a062cca113c30316b908965ca832c84130b248ef40a587120292103c5c1260d080e2a2926683bb0e1c0ee42018a8633da0f3c503192d04de2e783b6826b04dc15d8134837b151463841ab861e32320c3c5c30355061629f8ac28303128c57941798a7e2b620acc54915bd04ee2e29244825b1714595412b8a7a4a82026c4ff0099012e145804a805309bc01440f18842347206cc4ff0bcd034e14b8b5881a310943e740c188362bfa05fc4fd15b902f61458b9e8177173c0d840b98a0a0b8a05bc5cf035d02d62e1932281570bec16a40a589aa136c1c5809985c60b8428083da810f0ab415d81f281030f0c63b404f830e05aa026c15d0215012e3388027894e1aaa011c4d101ea03dc15780a50096009c04c809b009a2834055804f097212f424989ff0046282c12a868b108615d404086ab0d5a150405d408181ee03ec07a89170aee16440ee8a06804703d407b80a5009a2834025802701360264055804f086a12f425c802301f2261c10580fb122e1ad407580810a82198c18a84f113fa15944ad8019067e1eb4116808681030adc26c808081570adc26c864d1a9602062ef8692809f0294013822d01ea03dc052804d141a008c0258027013203e404d8987082a03ec48b86b509a20abc04088110156256c128817d009e1304237846d141627f42ae8a070b5215dc18a86aa809f211c07a80eb01ee131c345804f141502ae07b80fb01ea245c07580ab098e0e041c389fd0ac2281a055c0f501ee02aa040c023014a012c013809901ea03e407b809b130e082c07d89170d6a03ac043895b010202ae237846d141615a44fe4081814a03dc07a804b004e026c07580230d6a026407d891701f2261c105808712b60134506841509a20abc0408a0b0aa6157c2b28a07106a15dc94486aa810f09440be87888103008c052804b004e026407a80f901ee026c4c3820b082a03ec48b86b501d609543458789108a06140be87dd140e256c1c0856113f9013601180a50096009c04c80f501f203dc04d89870416105407d89170d6a03ac32d849504f20134505846f04aa1a2c42288470fba1e241c0838702fa27f4503856112b5013601382790096125432d8023014a026407a80f901ee026c4c3820b01f6245c35a80eb009a11b44fe855d0ad2281c4ad818504a225143c4850910a227ec34f869d0af618244ff82e914050136052804b004e026404d804f04f2125432d802301ea03e407b8987082a1ad4075804d13f61e0c424869f0d3a18240408a02810714d48e7408181ea03dc44082e913fe16048e7404f81ee03ec07a891707020e1c4fe855d140d013601382790096125432d86950046029404c80f501f203dc04d8987082a03ec48b86b509be134415e80eb056e0abc1c2878310921a74303860b0c1227dc501840103ee173c673896a804f008c35a804b014a03ec07a80eb01ee298c20a820b004e174c27d8cd7009a025c238892d0f4a283424a804f000a0e1405580810fba0a7c0be88450d1a256c2af8a3a809f012c07a80f7014a009c27d8cd7009a025c3d28a0d092a03ec49684710ba6008c53184150d6a03ac02783330702005c34187dd087e10ec4228c791b6e1a1401985c11476154c278404f80960294026809701ea03dc01384fb19ae1e94506849501f624b423885d30046298c10584150d6a2a9c02780810ac215344ad825d002a180402d8a8f105a13c42f68aaa810303d407d892d01d62ac46a383870101013e07a8aa7154a225c07d892d082a1ad426f84e3000629c48e69303010e020c188882905b21efc555805d079901360138cd7014a012c53180fb01ee2474442804d000a28f4027846d08d610c451f930304a6290a027c04b014a03d407b89f901f62474531804d110a47340028003004e13ec66b87a5141a0a0c24b85d30046082c20a86b501d6) (ReplayFast.packedGroup 6 0x26de4db8b16941b03640268a0b8366046c9064a098592210236dc5370db517b61f483bf0bda4bda4cfc6030bfe12ec4cf471587d207945d887b90e2a47ec03a809b267d281e2a1832e93ef0f041968331066610ac4fb4a058f1a46b490c477584661dd2501c5371a611f768e192188eeb078c3ee472b8e561dd24fdc537230927e629b910093ef2c4c64449f580ee01ca4f9c463004527b629d8e6293d314ec29b919693bb14ec29e91788143033c05049db865e008c1a7824c93b308dc21e8209859208245d887b903431c9c8fd81a093af059c0a647d38a7a3fe2226c36b06de09341a7844d065d00be0a7802e8f87078411a87d287e31f0c1f84301877e0c02162c1b507820b124e6c53b046a2a6a187c2af09b20adc123830e938f14dc29d9002937f26fc29c8533209126fe827853520b926a621c835d2495267e21083d8933b1ab433b491d83ca2472261c5450985147e28f86f89303033c4c08bb0930b10f411b8807819e201c5d847cf8f9e18aa4c0c71500e920161df880492ff1524198497382ce1d8226ac4d5099a0e44232832a92db0fa42f6933e92d744042a2910692d31524933496780ee06cc032496380ee0114488496185f6049c0558b7116d9256e0b29332929f1904315494d8b9a490a4a2c54924a1248e367933e8db71f940f591ad0db51d263a48922925b0a2c356492383c21de41d181168433180c2fe821915ed0c562a48314923b40440f0907080ab0bcc02a490b8a92130a46dd1bf041122de11981e1236122160f091d490a30d8437d4849878202ac8de879490530484414484785923272422c1e1255d210e300862e908308cc41ec1e117dd20ee0b191f8906b0bec127472585e61c92418c2c9070d20be03b8064905b0bec5b6443589f610d2414d1c302fd209622f880c8c7f0b2431f481582c61ae2310c62105ad204e3a492da9023117c1974611887a31da23dc4fb220503ce23d80f2862b184422a844b0629202616487e88343028403781a0900f1ca4050480587d207944128be28ffb08cc8d546118662184419747ef851a05aa3f0d271244d1f7e0f092188fbb058c36347d382ca1b1a3e7c62f05222dca3e5c1e506391f161e192268f83084c32547bf8372157a3dbc4fd09fe430a3d8c7a90fad16b629e85ac8f5b0c641d247a5877e0a923cfc4ff09f613cc86e4799846a05323c7c4fb09e644420a0c1070282067a3c0c4f3211d1dfe1df879e8e7713fc39d477d87921fa2260c3c909811dee27e8eec8eef05548e3476b89e63c023b4c4fb1e091d9e34681210e8e480c37c46c989fa1b223b2c6a30cfd1d760908d288eb7055494747538382320239fc7070ed11cee27e8ebe8e67084c0f946a187821a82398c7e900020ccc3de9321065d1cbe27e8ea48e571f2c221472387be483c3464721a41e067238ed0f303c240e238dc771033d16660dc85988e0706dc8e691c70ee247fc0a084e88e03058c94846ffa4121be237ec45f06611bee0b391f88df306d408246f1836a1bb60f086df823e1b7690481048dab491c02045e397ee178a365c12102091b2627d84f322c51b0e845823322551a36090868c8d7b4b943b546a1877e400234fc3bf0fd11a6e08d93488d1b078408b468983660412343d0bb024e42a2207c129081d19660e083c30cb11a160dc80648d07000465987bd244d19e609491ca8cc74994357465b80ee07041e181290cb3019463d86ae8cab1d143574653883a022a328c53d064118fe21d86cc8c530f0c366462587820046094807705f602ac5b880108c471b0c0554621a64e1e3a2f7c5ef0cf1123e015802f091e4a1230fc4a526b1187615b82bd03ad0c5618a824d06d60cb230dc331065a128c24084648c230dbc18a46018432192a2fbc197005d17c617d85f08be714f429d8f9a8be304a4382435189da0d422f6d21b07410de61bc82d68bd700042f4c5370fd90d1e40e8be2862b0d1c18a45e784ca4a122efc66904ce1a4a2d6c233240116ae0948bb68b5314f429b8f948b3308cc0cf45838662338c59745818992132c1f0457989aa136c1f0457597122a3403589c68adb12a4072456589da0eca2afc6cf033d152e2a58a9300d227322abcf2f04663caa108c211249d152e037806d133909be016826f005d14be1d9852f076d14462888f25036a3df2297c47f07c1147e3bb87408a37029c23345178fd61782288c1b703823c62262c53d1ee9130690191d90fb6041416a850f0bc109de16b8277244d0d46351862c854b10ec29e8c76853b0874325413f859204fc14e82a506a23eac0418f9686a30f244ea8f230a6a3c72152c351054a131426083c91f5614cc28844c185361302262c3b9059213b42628fab240a208c1d983e307fa3ec479c81eb063a144614d8fb2898b0ee416484ed07923c8c902882307660f8c1fe8f271e2607ac18e829b1e51130679185331e5110be0b286b8853b12e409f829d085e3dac7ca853d1f560b242798fa502421fb43a284c4885f0b247ad8f550a6a13a4063842e853b0a7409f84c113a9131e03b8062898b1abc79144c1853612f629b853b1f5d10c611c91aa885f13cc2178f58853b04fc14e8431097314dc4ea443187963e5214ec13f086212e414e8f9f1f4214dc164920509d21fb43f580c70e8a0b5425e85e1020a143c2798f9c897f047c08b429d827e)) (q (ReplayFast.packedGroup 6 0x161615e82af03f603ec07a83610b0a36845df8b3e9347033c07a89a3153115fe0b1857e91b7236c16082b718ea057a4edc2cd0596364246dc109029e0ccc15b82c102be0d646b782cb0a7a00048e687a10ebe2a1a418c24313e51df6164877c8acf04a40938d168aab236c40241e798be314c62a8233100d042615b82c1039e159c0af82bd03ce04e408682cf09be138c18884d906b615542b485610212192419882bd056e169c17883ad0a4e0742324c0f501ee0adc1578323004602a42d381a70485149e26f84d105e248dc20043d9a46e29520f3c333039e136427182cf06b60adc16085550ace15a42b0810902be095416784d909c60d6c26f82bd0b4e149432385c90b8e17144ed410985820adc0af82cf0c92149c26f84d9021233041ec883103ce276a324c2c1056e057c167864918da2c8466089db89be134407a80f7056e138c26c82af048a276c547c0a708c9192626f82bd09b204245e08cc10c922c22293c10d0a4e169a546c1630229073e0ae81ce94eb34f49128dac839f29d419983530ace15840e74a879806052c53dc42b0442008a339c4d101ea03dc26c846308c219cc0534a75829e0ccc29e92b90296088498d8022839f053c0e7463d8486008a0e7cc391a3e0af416081311a72073c17982fb0a5236520f7c1ef0c7919be2e481ac81a32e7406883070c022ea2145c62d0cde0a2c1244a71860e04e2533c4230115299624383da831f13dc295412f89f204bc0c74a63894e04da39ac6ad0e6a12b409b4217842e29323e6c41d08460eca39cc417091209322fec1d1039a170428185fc88871e143e684428927141408542a784fe037a111c2cd2399076e1e18b552421048e0b182cd008a08bc8e691df09261d3c3af924725b604540a2803f007a076c0ef81230466088c06ec49f054e1ce406e4a61a61e049c94c882c8aeb173c9598bb103b21c344b381ac8a97152c2ba4a5f88fe129c12644e1823e13840824a59994a489a52bc5cf0769276625d89d894ab02ec69780b6949f293c87990f707863f2a527ca4f265e3f3a527c3c907824432526c5cf0359292e24592848457170c0e581ad045606ba523c5c1076614044c24a3f8b820ed251cc4250c890e3e016838f006128362798a3e84e315bc2b58271141712243494a09825a080c09d821309ee192a4ecc4170b05267e23f8417094609324c2c2e505ce2d9c1da496d85ca0b8c20b8b7892d7058c0b3910a9283170c5d9484b87823f8227ac4f51435211e27c84f0906313ec4cf45ad859214b226ac2cb0b590e2e1c584d48f730b2c00046b7859a1ee2118c6b70461149e2768526852f152414b481d89ea291a402c53b12811f8629d884a8f4b059429b9296884f0884057429f884e0a7a398c3e305e60bc235ec6c5235a4b6a33bc30b14fd18fe11080cd015d18460b188848bdb14dc976452da39e124e41e814311090cfe0878a0b02150a360f286bc83430a340d042098b7e15045d941a18592068410482c90bda124c420910507d207944028233067e14b44b691070b7e0ee423d881c8bdb0b242f68001130a296442082330bd225ac88082030592261488385c5176247ec0cf847b0b4e06dc85645ef8a62169a2f6ca091ec9124e42090fe887b1a3c33b41a1846610ec24991df03422ec21bdd30f06a320dc05542c585921cc2146c28d14120b2438a82c9058a00043de8a5707823f5a162c2c90bd6445a150c12126dd0a3610482c9051a282415082c5050e13fc2f590ae858b0b2427f85ec854328241648969054200044c291cd0f7a211c88c85471782295c1df843c85430b241508f70851b082416482c50c22282414380010f7a206427682c9176247348fd837b09f6327488a428789d613b41b886a3037a168c0c5816b05560a341438bbb0bde0d42308c2c5054608cc41884fb14990b164b482c9058a210415191cd1472211c88c42c59062282488e82c51fa917b67a78985216517460f08a0c887b44744c28f6c86030d741944209860227641648715141208cc21e91050876082221ec233041210f488f843f8a924bea180c5d1077e0c044ec82c90c7e10fc2f68841220910fe1df85ed077e1524504823310120ccc7b780cf087e1f822f6c23312d917464ec82c90e2a292a180c39d13b206642e882c90602293c1df87a50bda13e427885310a86184452c45ed846625b442090b0860327641648a4f060217b4420911e949f27641648a4b07d2079419f8a4e9497210488d49d993b210ec119820893b304044ec452d9082440a1bdc3bf036e17841d0837b033907ce0f9820f0a5927664ec8a4b0592295452cc841220d29562a38beb14b20efc52a4a5994ae11ac3de4a5786e2489c2158c8494ab0b24527c84122392936164883d2239292e25c89d914124462524c8b71ee1291e2de8c0a948b1a3c9364a4183c64b6a51fc5af0a49267e2a4899e8d9f1b3c989466b866219ac2cd42778f7a1e541df82769023152440846fd8a921bf251ec7430ee205024cfc5bf133d1af635e933e903b1a3c30185fd036618d40ce881d0c2928ee20b862e9473151c5e04a358a6213c2519c3e908f9197634b865c945f10ec1904a29871e064e0c98056944312b4352444d8a86113250ec5370a76417250dc5c309e102360b386970119285e0e580d8942716bc294499f8d1e267a508c3c92585) (ReplayFast.packedGroup 6 0x270c6708cab01f603dc03081b90382336466980b7149a2ea4282810f010a08840ec811b029e314c04a8cd1016601f456a885480fb02cc8e686c119e61d3c377801d006a044c66a406180c20ee465580f700fa336403f8c53012a334490880b30e1a220c5d8409598a6270c67080b7044232ac8d98cf50a7602546698505021e146c070c45b040102563ad815503f901fe0428cd301ee03ec5fe8cdf0596471c0a78359006501f66188cab1386338407d807d18a6011448d885d19a247343b8819f0442008c22e823519e901f665580610772270c67080fb01ee2ff466f82cb0d824abc8e6870724061f6c3b88685033e01f403f822104ea008c1d3808519a61abc2f08c110252000c0f7860d12ad021607b80fb17fa141428d810e80c332ac4e18ce1010a02542e980f7016e293459d8a57018203840e485d900c2176c53441c981ee03e44e885d5139d038615b84d90cd21a4a04ac0851386338465580f919b206e404a87bf0392017407089c8839303dc51580e199b221341198cd0812b03dc07c888300ba21da042c1c911a2021466c855f01ea2a4407b8a2d171a02540538cd0810b32ac0e480f9139603d454888d1141e25544e18ce10ba6173c05b8a4d1676295c57380c108562e5c5c984a10506082c20a80e10e6e1c7c04280030d82000490187a10d5e334c28291d109e20ccc2988325063e337a0e4c9c319c232ac2e980f709b203e40dc81c119b2334c05b8a4d1676295c06081c914b6016c4f285d713cd296e52d85d714b9072633481c8941f32ac4e18ce1141e06e40e08cd919a62cec1768ba0941f32ac56b80f91862270c6708cdf05961b043ed85d309be0af44aa8a9d0c960b0415782b719ca03d407b8a9113964b0c01a800319e22ca450785c707fa2ef431747bf84421efc66c4ad781f603dc5fe8c531956255456ac0451861270e65585d309be13641ce83c307b631fc4aa89c318612af61798ba0938703ec07b8045157a314a4aac0fb01ee03e44aa892100b624424d1cbfd0a3524ae512892b138605a4685492b81f603d451289a3019e270c01c892a95a733fc647880719b924de07d82bd056e0b041578c3119aa33946298c7f15a6049c022893695a70af415b82c1055e30c467282fb19b92b3e6788cd503c63362566cc51008a31f2565d29b022d2aee08f8104945f0d8429a8a2e8acf2aec2b38d40926b2b6c49a8005135d2aee08f81271a49270e07d80f51385288e35b8c948d5b03ec07a80f70d5a4adc55d8b0f002a288a55dc03500722aea564c53d0856300c190835d0d5926a64d4922e958f058c0894ac3a3c2300a560c4fd0ae52afe22d845f1461188621580fb01ea03dc15b82af014e21341228d5b08be32dc28d8d57078200cc29e83330c41073e61681cf18e92af65fe8ab98a3630b255bc16b0b452ad62e58a889567146c0194ab181ea03dc054451f836a147a557c54124512ab61a592a48abf08842af4aab823e472a554c3e30d6d20c6187896910612a9e2a08630954b0f0461782fb19852a8e1118742953b0c1c93746cd88561b3248dc0fb01ee0114059891a9463311c187c4d1061d273e518805d139d2a6e16482cb1add24ee316858d8b1a149249ccd9d197a1df46b7491982c648ca356c0fb01ea1ab449d8919003624a401d8938923303ec07a80f7123200ec48b493b81ea03dc00c8037002e27c2356c93b002e1ab249dc0fb01ee24ec00d891e92bb17244ae4a998b8e27ca54bc5c50ab525762e385c512b9118626880f501ee1364291846101512a5629e8b18952730e403b8cbc950b31fc5428c2a950f14f40a44a85a56631f2512c1e103d6359a0d3c023034e27ca4ffc63709b9278e120845d004526a68d792da91b70adc26c82af0cd21a4c6368244916f14fc60340078012001c48346ad81ea03dc512803513fd146e28d852311b622dc3568830916f236c28d85230b0b17342ad452389a20adc26c82af0a45146e28d88db0b0a26a445b8c9a9353161428d88db055e013c4f18d391a8a14f415782b705820af465a84d109fe14fc4f9894d246e173c2e186a91a9e34f46a491d7078626a24f1c58511b6146c0a789e3116f27cc2e788b6950346b497449f38a7e169a4f1cd99059614f411749c39662250c01b8a808b0b21342c2495d89a20adc26c82af048a1184011458589a203d407b84d90152118433985849063134415b84d9055e20c245bc4d101ea03dc26c80a908c219cc2ad484d81ea03dc15b82af12ba278a356c5cb0ab5153e6438c8b190622dc63f45238492119c011451b829e146c2bb8c930b52321c16593628a37153c28d85c90b0a148a068c2bd058229c463680d08a47153c28d85c909a2138c2bb837511b603d407b84d9055e1aac42683fd05e218cc315813708ce1ab405384eb034604342918058909b13440b3814f09b2276c2308023044247ca28dc51b0a9e17142c246ad8b4e236a2c2c8db0ab715042d3454f89a2138c2bb837511b6137c15e82b7058216142dd855b0a9e169c305851b0b7e172c20082f10a42213228dc4d101ea03dc15b84d9055e091428d80228c17134407a80f7056e136415785cf0b9a118401180a90491161615784d10aee1ab40b384e306ea0b040b688db09be0af407a80f903f616144e18a8516ca2cc40348cf119aa182c34b81e316c233d466c93510c8d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201c215843b18ce0f8452b441589f629121d3c2c901f603dc019801f189a024c00e84df056e13641578851100e31bc215843b0a8a008c633824314ae2c2c1f042838c9618aa06fc2210046007c26884d90126118c07d80f70466146c0198c6518be14f411080bb03b2172c62d80df0ab6315a06fc2c90d8a46b496f926a80f30adc157805d8492016a00fc07904ea01e4647807901be35bc00f8d8d003a01744ae85cf1b0e35d421c81a787d21ada02ec0df153601e46c6853b00ba069a13fc0fb01ea03dc53e89f1002e24a20d3d1c102ce35f48fa815513e6346a0a6c03b2381037e03c805d003a03d415b82af191e037c1668d7500fe092467f80cf112d037e03c805d191e363429d91c102c2059c20a83711af901e602e814d074e0a0c64985550a46146c164833523ea01e40d3855e80f30cd404982c92382306400e80fb01ea03ac07c815102ae31f406f8015121a01e449740df803a03d407580f701f227f44c8807984fe127c06f807925c1157e07d80f712de2c7c00a8a5085070e9c2aa851b029a0b2402e828302c2058c356835d1a720cd492945558a7a14ec6d243a780ba0e9c1648341a38214c429b853b068237221d3c3a726bd10568fb86ac874f0dc41d3816702ca321a1d3cc9b02c63512141c2c9238105360a681cf18990536164800100ba03ec07b8283005a0b2463c853b239a1d7c0a6816718de0cfe2a3834085071e543d0801f01f603dc28d8523006631e4632853903fa0c841b08c6f0a7e182c4a984f1045a13ec16a8c7307923142105c3351805017611080f501ee029c02e809f99fe08e46c6405d8442007c07a80f7014e017402f4085819e4cf202fccfb0472353a02ecc7505920074110802301ea03dc02d80a723be1c9c05d81d90856017468a8ccf18f202cc04f80cf194d017616491cd0e9e08e496d8c8280b7008c26880f501ee13645474021800209da00fc4df057a0adc26c82af048a017400f81d107c2311c02d808501ee03e4010820b1a1a331c0598a43131e017c515420b8042082c1418cac841703dc1518ccf01660f24521408581ee360467f8cb9037200840598a2a80b709d4623805d09be13641f082b7057a074400f82af048a02140e7805b18e5021607d80f7195a31440428cce83cf079c626405b867e31e200fcd5300ba358c15b82af048a008c26f82bd09b207441f08cb70792016c00f81c90c42355c19a8c5e803f017426f84d907c20adc15e81d1196e354c6b183c900b635ac157824519fa082c11c801e867f08d4141c3c903722e3202eca31056e0abc12280f501ee029c02e427598ea318a105c0fb01ee354c6b58c5f19fa0216019814f0aa9017629185c109f62e8a010c233046a345200fc0fb01ee259400b8a42803b007400f8cdf00420ccc07d80f719ba0cd45598c52803b007c00e8ced0a020084199851b148a4c2c23040598492008a00fc01f00b2007467685011745016600e8ced0b8617042df8a30803f0084199805d18a633742a1832f0856007c1b8805919d20b2400e8ced01ea03dc2e185bd0b8216fc678830f19ea029c110866080b300745d98cec8043021466f854300ba314c63f820b19ba0b2402c80211861016602c8ce904ea334c00e8ced13e62c8466085c3146109d602e815518a5082e02e8c5304ea05541054275803a33b42808cd31782082c0a7801d19da043c0e58cd919aa2b3c19f420b98fe30c402e8c53010a337c07d804500420d2c430405998fe059c2bb8c7f00ba314c0428cdf01f60b041578059069630c402281711291016602e8c7f0416016400e8ced19aa1f745f584f5159d016626f84e30622016449b420b803a33b416682c919c233742e08a1e810b007467682090109069e1ae9252810b0c4c07a80f70a4602a4165842b1585018627d8382803b0074629805d81f603dc0e78c2d1346337200ec01d18fd007e19a935f19bd007656a80610ba60af407d80f7056e075c655801d07720f0c1e48ce119ba02148e88cd1066602cc42a934b003d00762e982bd00c20adc0eb81d1003a2b540d984df01f603d426c82c1055e01740428ce107b60b34498803b0002252c3de8171244e10ac0d340858ba60adc03082bd03a2173c0eb801d00fe337c1b089f319d1017665580fb01ee334404280b310a900760308ad5003a01742e982b7057a074426c84df07b6173c07d82c1055e33544f98ce902e605a442d86f5007d072607a80f7157e02a202ec0610ba6187200ec0610ba60af415b81d700ba32ac0a78ad501f603dc0e48cd1016621549a5801c839303d407b851b00fe338405482cd07861b3202ecad501f603dc07c8cab0392247c487805d12e9072656a8cab002603ec07a80f709c6136410581c90166218c49e8cd1003625c413a835b064602a213ac34b0002337c114c7a10255082e56a80fb01ee24840e4c0610ba60af415b81d119560f0c1e48ce119ba2cec1748ba0810b0214655413380322862030c5d309be03d407b84d905820abc03081c918fe082c0998c5307c208a400b8a01006a05ac513422989be136465583e112a9082e0e4806119ba0b5c3ca806108d6337202dc0f701f22e44529805b13bd07f62158ab083df092405b41c980c233741e48caa826701840e78cdc812b03d407b80a680c3018463f40858266334203fc45b156101f622c822880c3) (ReplayFast.packedGroup 6 0x4cc5fe83270a92151c192816f05ce060404f892b00bd04ce26884d90a82119a084c567187a30d40908c3681a313f44a64079803a35140f58dc480bb01740098079013b1734557405d80320adc157805d0492295202ec5cf155e004a02cc10909e1006600984df057a0adc04e85c9003201641fe8137040e01740eb80b70cea19c4969828280bb137c00983fd040e282409b805d0b9213442718505246e19b431580d106ea0bc202ec459160e0d2c009405980320274009805909fa251202cc0591a06006426884d908c6017468585350046088468282cd12b2470202cc01909a2136402c813313b6118c011805d044229d2099c0190a9204249334059813a006402c81091289016600c84d109b2118c02c805d802613f410140598046088416680591b32489469c4059859a007401182210876201c64d9225190d006615b82af00ba0adc1578059055e134404e813309b2119c00c86ab056e092405b85c900260abc1ec83fd064e2cec31582f1060e03c202fc2af056e092400e82bd01ee0b0407c8c5b196a30dc5a8805f00ee263a0f7c34b0a8615aa099c2b7055e016400985050a02027426882bd056e1364157846503ae07ba04ec09d021313f4009409f8a9e326a04ec8310b8e13c42a188310b8e13c42a08522803f07ac65140198a8e48da009c01f00320d4c04f81090266498c2e4809d0032007c07a80f701520c8c26884df00fe10040098229866607f612a82f08267004c00f801901ea03dc04e809f01520c8c084807f05920ccc8e6824f0fd21d0c179822d0a4e2a9427f8da91a421d7469e41098a86007a04fc01f0392027600f8019056e0abc2a1809d0266498c04f85cb0b9e091c0118323075a0bc204fc09d003e150c04f92fb0451027e08480fd02660274279809f09be0af41608647026214aa084c133013a13cc00f85430032004c08484df09a207f404f840105e2192408741fd83fa006400982c9066634ac34f8d2083fb02740fe801f0a86004c00e825f1a42068427a8d1884bf2c2c114c4f5061d02760fe801f00320d4c00982c9045231ac64c809d0166330a114c1fd003e00641a9801305920ccc41a8c2718562d3c04e41fd986632b40098019066620d4684801f0a861df4686926325f613d42e0830e8267004c12f801882572f643a1409f803e150c2799263246e171c418401f89c6136404f80188027004c21580f501ee02a400c84e309b2007c04fcab906b5007e00f835d002610ac01182b7055e25fc124401f8032007407a80f709c6136404f8c6306b604ac1668d7500fe323c67f80cf003d04ae09581fd002504ae647809f066e318a04fc019013e0d4c6b7409f80320ccc3dc82288027323c0098d75003a04ac03f8cff019e027a095c01906662a6c5618d6e813f04ac5698221013e1164011412b802635d403f80f5056e0abc4508459013e092444b401f82562202009c01f003a0b3400087bd09b2138c00c801306b6150c35b922707d2361c65c83c30c62360200fc01f1572318a00fc01f18c5037e0b191e72591007e1a98019803209d400e8019003e037c4088cff191e033c09982b70582004c1cf842b004608840af8339197235d405982cd19e50e7e00e8019003e037c4088cff191e033c07a839f059a228422c8d74873f0064647801f01be204419bc33719fd04ce00c801f01be204467f801d0266033c64740df8032323c00c80df19fe0074067851b02650cde095809c8267006407d80f7006604cc63140df803e037c121c0f501ee4a7206fc51b01bd04ae0598cb8813b00745d887290139037e00c80df18c604ac00f8243082a3602121c0191aa6137c26c85d3048632e41f081b9136d090e2e98ad08257006400f82bd056e055468d84ff082a1afa06fc0fb01ee2aca00cc2c9003e007415b82c1055e037c408812b00260cdc00c80cf0266057c19c839f0486008c21580850166007465b81a1197d0e7e06f833705820adc0958013003a0064067813302be13fc4a2801e867313fc485801e8033007c06f8159003e037c408833702561524164801d0d8a1bcc196832f06ba10ac19c83711a16059c2f6803f0082053c00c806b074d0ce616480010f7a0abc15b82bd0582341c1cf83c119590cde00f80df1022320c00f80df02b2325406f801f0a920cb400e82c903420dc46458c9b0b9a321c13fd22502ca1b1411091ad23b606c20e7c06f023104ae00f80df039e0b2415e82b705820abc00087bd160e10ac22c8c691912314206fc0df059203ec07b851b00660f3463240df81be0b2400f864d003a137c07584d902560cd419b8339183a340c65e851b0266105400083e11b3a1ef49aa83c91b220e84644849d07ca110a099c13304fd0e9e07b80f908d62642095c01f074e0b2400087a10a36105449c853d0256300c1ae842b0d5a008c0b092bc874f31f428d83a688d703ec07c89b9002a24321d3c77d082a327a04ec0cf013a29ec042413381f603d407b813313fa0054497413381f603d407b801b0032245a06fc01f0a36105428d80df09be13641f083a709be13641f080fb01ee32f46ce893901660f240998920874f11ac3d08093056e0abc19a820b085610ec011824314ae32fc3be8db081bf0074164801f09be0af407d80f7056e136416082af01be146c01991cd18ca1dc41d38c59082a31cc8ff8c4d18be)) (q (ReplayFast.packedGroup 6 0x4b5a18ac32d006a0cba0a6c3d502990c4e2798a12861f443c09490ae861b38cc71d81b71c490b1e825901b036e40c2160c687023e04a487442bd9f82049c7e442b78242381a157c36d00550a9e0aa91b4852f3fd40da913285070a0c0da81c122810a0e80081b71fbd09d6119907e82bf15ac0c8815e84bf4b9c126c0cf2491092e252847f079e00ac01a92ea848f02cc0424245895212bc09b4243823248c403a422d8a661dba115c22b1c920704704422b836e06d470942278b8a15143b2422587120c3417141f78766187c1db41c983920eca0f3c127176d004e009822a8393004c4c241a9802625b20c0c0130e7105b600989d882b7004c2c1414d8026291a084c01314bd03ee009899e81f3004c33b40f78026113207ac013062903ce009829681d7004c23740a780262a7a04cc01304950256009822680ff004c11240798026111a02dc01314fd012600984e4806b004c163403380264a2a015c01304990096009847f049a297c25286330c560bc410985191a65008e009801f065a0cc416c899f05e10076009801f003a48ea00fc343065900764cf833080370d2c27e8ae505d60b8a00cc34b247d005e0ad8195092500562808bc08027004c21580988027006c1f1801d002e01ac01180150026006426880f501ee138c28d8375247602a4053804b057a0b0409c82af02da004c07d80f70056124c0124015802603ec15e80f501ee0b04157851b02d6012409c8493005604244938a6d112227bc5358001002a1e846268039003d008e0f3801301ee007403583e3003203d416082af02e600cc01180a88067138c16085bb057a04e400980f701f62ff400c80f50152029c02580250a0a236c0f7402589c60b042dd82bd027203ec07a80f7056e04240af892714da29e44f78a77006629aa00bc4d109c6005c01283750092146c16082af02d600d2024c019002603d407b8a9d0152254c1d58672806b03e400980fb057a03dc16081390056124c0848989120626b44d7925b002a2f92012c51b00260f8c16082af02d630b491d8013057a03ec07a80f7058203e409c84930212262448189ad1042091a00bc01901ea03dc0f380a70442006403f801301ee03ec5fe80f90126007407a80eb05820abc0b8802508be012c00b886f132e261c47f898b0d62126c01a80011856325465382a7189a1ef441c804907ca14ec32f882b244e11d43c14017803207240258013003a03ec07c84fd0a860d2c02d806f002e025448440178032072422f822101f201e400b89d3012b06a42784079803201fc00980f701f62ff415e82b705820abc6268c69006a0b341a0405b803201fc00980f701f62ff4189801d057a03d415b82c1055e03e448089ab13421ac424d801701e60f946344033802a15f463740258402004a011c4f7060e0bc419182e2803f1944632401b8032007c03f801d0046009400d807700f1008e00c807f002603dc07d8bfd057a0adc16082af0d6e31a200dc01900fe288c02280fb01f2006448a845f0d6e006403f805b044203dc07c80fb11fe214c0098db70a7647dc482801b0696243200fc01f0066008c03cc6b7197d008e00c801d268611744f18cbd07fa008c65b82cb1996088449140338a36007c00c80790596276c22e803280f3007c03c8019003a02545428c8b0d6e079464a8ca302670ff49a140958a3604cc1108c2d012904ce00087a1003203ec07a814d08ba00cc29e81330642470401c8932806700745498032829b00743628713004a01dc03881330d6e3642099c0010f4214f40a68320812b00043d0851b00320b04157802308ba1adc6c8813318cd01e600f82430031009635b8c3a803f03e400980fb0032007426f84d1057a03d415b84e305820abc28d801f185e01e40118025048a31445668933127e2454034815509fa257c9b08cae80f3007c28d8c2d18a232f46678539003202541108c7d057a0adc16082af02d632d456491eb245d007e28d8461003a007c6498a93006601e46168c6480f303e400980fb18720074549804510a6244c48286c507fa06040aa86e51a3e2af400640338032137c26880fb01ea03dc27180f9004a265448a89bd002a319200fc01d0a36004c07d801908c2137c26880f501ee0adc27182af059600048e687a10e86007c0118025048a04dc52b85cf07fa0ee41ea86a90aea310c613875b1806249461a89f30d01007e00e82cb00021e8428d81f700ee4acc230851b01f60b2c00087a1003a03dc16082af0aaa300c190833306ba00cc0b5825f07fa08b403c8ca1003e321a12fc0fb01ee03e44c989131376269c123c015189908b626882af07fa1aa48eb41f781f603dc16082af1856300c1998033184e04ce0b58ac881332ac400c405f92fa28da02ec1b3254d01662e583ae8033017415b82af0c7a134426c801908ce118c2e5813300b1006602f84d109be006422c840103ce004c04c84ed0cce16fc0fb8307187e0c8c17841f78026138c16085bb03dd0266099805f09a2137c00c84590802004c0fb83230026137c26c82eb013107de17892550659079e009809f86e22b9202fc133055e006426882c10d52017c1b88ab680bf10ac009805d09a20abc00c86a901ee03ec5fe82bd03ee00741608171013e017c0b18a25117a250c59f81e7008a1a02099c2af00320af402e81f7002603ec00e80f709d6) (ReplayFast.packedGroup 6 0x208c25482d4924b0d14196492187963be248bc53b0fc91c0e0d991ca886f13f46ef412b922e04ac48984f30e0613f476787231d4904ae09584fb09e61c0c48b84371db104ae2798703122e04ac48fc1210252376a095c917036e04ac082491789da13ac2d384f30e061cec48b8dd8923b031c48dcb571d19245e27684eb0b4e13ec7648ebb05f6049c26c8ecb122e1d3c08b81e11d3d245e17d84ed018e02ac3c583b908263b0a48ac1eb0db9244e27d84fd1de5243e27d8de68b1b13ac2c6490d894e1cfc2c0467d8b9a06c433e867b0a8a2ee2484d22f25964b6a483c4fd1ddd241629d81e3046a26a2481c0cf048509360b4824d0fbd1e7e0b4811903b21dae0d882210e711c0e34584fd1dde0b243818434850f3aa476a8e8302c60b2421a8001239a1ef43ca874f0ebe32749738f091e160dc414383e51e1a1dac3f0816d1d6d1a2e27684eb09e6169c762425b8bc2177412d868a8d6b1acc35a85dc8f1f13b48e691c10e8608844cd8104886b10d448146c982aa1ffa21ac4350f3e1b24164878f023e21da481c4fb09e639ba47fc1630289068e0d9933b03450cc62a1833091b7083c10a8a4c91a30e54029489189da06cc98e84d08c0713ec301857307722cf2441c53f09e62a2a43bc16326c905ee31b817a90df0b242f4486199c60cbc1a7802a90bb176430a468387861a0a038c0cf00ee01c2428c2cd0c511a0e166868290571c3c417430d873e152c094812106191db6357926525f91cce0f1882a8bd704842f546638a7614f48aa45998b3208cc3b645eba3921be211fc6630f89089e16685ea8277089c09d812d047e1cca041c2cb0105213621d87c490732a8c357483183c60484415d20b25a120860f186de80cf296403347f197621c34417476d8eda46fc39c4007824e05fa001c935000e251c00189c08e4f1fc43938f628fe3058c0b390f48fd3111401540278c821cfc3178291004d1f5e2df80608bff17fc301842126b51efe20f81088f533a040aa8f568ee706bc04c866e8edf04a4082402589da00923b2c4eb12751a062e986808e33247438c43d98a920f6238ac2cd0e29188e16486228cbb14cc32e475b8a9213c206cc50501b11cfe2de894e8e7314dc4eb446b8b9611aa1d3c27d074d089627b822483df13f40f7455f8902157a1e6c41f0799177e24185de8cd714dc4ad431785960c5a1cbc5470cd503ae18480ea82bb18bc256862c81b302fc1ac815d009a03641cb92690e710e661cc81928e73124c282923f017209b42b885730a7e0e5a006c2c900ee0032231c5cd08c6267213cc2cd04f11cde08f86268e6314f4883472984664702393c1651f111a0634083c30792448a38fc16302ce443a38cd00903c64042389c2cd059645da34ec07926090fc61f88782857b12b449641f583464c5c14281f4856f0adc34e82bc832306442dd46f58902128c01546e39042243c480803b120d017e02f897900de01b44c346cd82ca090a35fc4a508960dac01546bb87fa0bc2310c6210ccb114c01545fb8b9e18ca2f2c45d26aa46cc12092a30bf64ce433d82910a8a354439a45518a921164194448d891a154434985e525a503be33280ee8d630dbc1b5802b08420fda356c5c7076d175e0ec85d68d4f116c3b1832b09de0dbc1b583b5076e0a2420b848b00551a7e18384f70a4a108454e469d823e04a47e8428382520a0a168c47306fa0b4419d46879c52431c09390aa856f384415b8e048933126424d8afa85031ac4140849b0f0d102e239840b0fae1ea43f84685823e048473646819fba3f8c1df8fd88cef3f1c7ff81b71fb919ce23987b08cab070496181210caa2062333c3430055197e51c8645079e0b92324c1210db918f621080f126b606b2098c64109d635a42958195026110f62df8541087918c61ea8a3e803f0dac00f4621876e0ed430fc3fb07a600aa30ec6bb2585178e27684eb236609040d985e28c170e4c0d4400d8dc600322edc11b17510abe1b982ae8baf06cc5fd40718d8a1c4c0384583835a06bc11081d9135101d65f180750afb1c6441345758a7e15d2121c1eb048515d627f835302ba2ed40cb856e8ad714cc27445678b8e0ff4297455f894a0e240154555859a1b12086c30709ee0ff42e382f1153a092c1db4099850a043c086820f0131153e2108a3a8a4f1084096419d833a1cfc41743f78b8e0ed41d9844507ee00aa132c0af015209945c140a5901a2d4c2528353155a13f4052923f083e32c40154523831205ac15581388a4318dc9b642b182ca0ac20d2c3610a6a0cd495041a38346069498b451b83c64c3a28cc34b20710a260548289015913962d8836d09c7167c226859a89bf0bec0948105199a145226cc1e313fd134698784dd0e9e17643b9416d89da116c0b683b689534d145f1446f87fa41320b6c4ed09d6116c0b683b488d711641da4467826e05b452b43a789360e9a231c23d0cfe0a440d8417185520ad40b842958aee05a434b88bd11b20a543534461894a0dd2226c2950d51111e1e9923e8887078c37f43e5877e0e8439882d487b30dc41984397832a14841cb4289851203a21e6c487072200aa10fc429043e191a1d3c60f0d390e7e1cf83a7136a01bc4d943a780d201ac576439f94e626640368a6e86b725ac7b3434189662dda19cc5c907050cde2d78982864b0f3c015432189d6))) (q (q (ReplayFast.packedGroup 6 0x393c8408f85008a02cc42a8246804700841b88547065a0ccc07980231f721f5c3be905280470b24010837112fe10ac07986fd004637e47108e0f048e2d4c6f1402380420dc44bf844b08aa03cc2a3832d050600ac14f833308561bf42b6802316a606143eb88d1072e04ac4b4855903790e5e41a8ffa825701dc1cb812b078a3e8a095c2c902560f247828247213900861e3802106e2151c4fb412b934a278401b891080430f1c01083710dfa03cc4bf844b08aa151c196828300560a7c215802316a61f5c1a588d1025621447c5412b8256387484389631d6504ae1668247034e04ac1018ef4878f006c1e3802106e21bf407982cd12fe112c22a8547065a0a0c015829f085615b47e58e0b1e363ef45a98185019e23447498fe90aaa00040228127235a1ef4480811700da0e921e3c2cd00020dc42a3832d066606143eb824f101209dc35082fb1c2500861b882cd0a8e0cb41e387d706963eec0108fb4878f0dc44bf8547065a0ccc21583d700360f1a1ebc3c110110f1e16680010fae1ef43e2903e878b3e740f58a60872f1df4886435183d60d44973438183d64d1c1a8d32b0c2d0a0e26d8393072206f45e1422b850608aa19bcdf302c638ca011c37126ae151c079802309761f5c1eb418586e213cc0c283370b5e0c5c1a8844d072e1d6a1a8c371066e0c5c2798547190a0cb41c180f90c32283218bc371094e321215fc1b50eed0a1e0b1895084b70b9453282e2837f0b34165914a835b13b45b5417d8976107c015412b81461cec27684eb0b4e1a2c09582fb1bb104ae27684eb0b4e028c39d817d059204ac0d6891d09d106b605184ed09d6169c0d6412b814613b427585a702563b0c39d817d077e10ac91387b323b2246a095c0a309da13ac2d3812b1d7506b629e853b0a6e3b0476683d91d8d04ae27684eb0b4e028c74f80a309da13ac2d3817d0e761a2c0958ecb035a0ee40f38dd8835b028c0be868b09da0ecc1f1847d024e3762095c4ed09d6169c051868b02563af439d83fd167637641dc89611d1905f605184fb09da13ac2d38ec8814704ac14384fb0146244c77284fb1db20484164817d03b24daa0bec4fb1db2048416484ed0e0606b2051c4fd050e06fc767812101461dec41c8e92814706fc27e82870a0e13ec051812b02fa3b3c27683fd167610dc3fa83510dbd06fe14380a3025605f412d81bf1d423a9c1fe8b3b1bae0ee41f541bf850e028c095817d04b613f415f8317037e1fe416982c905f602ac8e4840e862f13f412d82bf024213ec28384ed1bc60ff459d83170e7a46b490b835183b206b42a78842862f1abc6ea41bf8e8a1d440df42bf9da60ff459d83b90f09096e1df84eb04b6489c21582bf05a602ac16b8333065e378418b89d485a71e343ca91ad0e8a06fa15fc3bf0c46376a12dc7b50f6646b490191d9037e02ac6ed41e98a6e3b5a0dfc4ed0242485c0ddc411020905f66ee84fd1dba05f427e86231db905f627683b9077e104c77040a389fa13ec143812b09da028c6308c5d1dca3b74773863704b63b847518ddd05f604a416984df0b5612a428a881b037e06ec1dc83c7078a07a43fb87f9076a0ecc37580c70e8a1ee41f1800f16fe49e477482bf070205f434c878684b73b7477283bf0b563772051c287123e028c27d825b1e2213ec76c82cd1d56470c9a3425b814613f4143825b1dea3a941f483e684b7028c143825b1d5a37a432d8e9c84b70efc27e8287176e375c1f487db0c9d028e05182870ef61da4783825b1da50b4e3ec920305f604a42078bb684b7048412d81050e821fac5088e9684b7070474b40a3850e247c143890709fa13ec27680a303b206b40d9825b0c6e0b4c76784df1bb50b4e143863709da07640d681b303d61cbc26f8dd684b73aac0f58ed88147028c1438351120e13b41da83e309f624644898eab1db24d1c3a78747018e480c3ec890f05a60ccc12d490f92260bec487491997c6206c41392030ea21abc08b8e8e895318dc2548514920f13f477a82c91db6048443b8e8891230b2430287ed24061d4408281170366076452643e7892e3b3a1a8c3b901460f8c27e84fb050e0f9c09088910fb6244c7558de706a24d1a3edc287092e1cbc0f38dd687cf0ee427e828707ce3bd47568de900223a721f3c3b909f60a1c1f3828709fa193e4838ece814713f427d82870a0e13b459d83b90c7a193c3ed80a31db23b3c76d89078b56376a051c4fd09f60a1c05188919dea3c446f483eb85f622442f840a3850e141c07e813509f6028c1f3c9131d56379c0088e9a81470a1c09082cb09fa18dc58280a31d4a4d1c368874e814718dc09081e7185230946eb81eb268e0fac1f3874f0e8e1d348d680c710461f9416b80a30c251f6e7758efd1bc23b440f38efe8c9f13b41db8b3b08fe13f427d84eb089e193c015836b1249193e0b680e716d22cec1dc80fd09da1f3432787db1d563ab475086551d151f6e28380fd026a1e14090839f050a07ec15982488f0b3a3c76780111bb5193e27685df835e06c452a820d0552075a2eec44f088a0c9459d45718242246217ac3bf04f30fa413c428789e60bd4143892085eb13cc483425b89da041408185130366053c2d281af0bbe15c2051d1d90fb6177416a84790c9e0bd43c280a304b51fd60e08e928f7311643dc8ede895313b43fb87f5018e) (ReplayFast.packedGroup 6 0x2843b0842b060103de2a180f70659028611c87e124b20282046c2cd01f60b248ad915f017a00848ac808d00d2181c10040f98a860d3c1a286f502b502360de808d017a150c03483fb10c1023603480bd037a0fec11585430ec603e401080fb059210ac1d6926322c2459c7c39083047202320fec36b078d06f60de80f9817a150c07d82c9059a03e41fe915f22ae40e47c284f3246e448c16482cd004643ca07cc0bd0a8601a40e6822b01f60b24166915d22ca3e343b19041166e498c84483a9075a033c07c41cd81f60b2416683ff07f645720dec0bd0042181c510854301f601a416482cd22b2457c200869706de12bc0c288a716a623ac4688f85006e21b2060c1d5117d02f607d806905960b241f181bf07f60ff481b915305da07f40de9151039a4554114802b08d202f48a684f3018213c41c18321229e28842a6869711ce239443f837d0676087c3d388fd0f2e18e417e40bd87c603ec16482cb037e40dc1fe915303fa06f405e9150839b0b240df82cb156a453405ec637017a07ac87841bd84120b2407d81bf0b8213ec0fe82cb07fa454c0349155039a06f41c1914f14421a5c43f41bd8422085c92740c181f60b2c164915522a20bb40df83fd22a640dc1fd85cf2242079414180c125aa0aac10e86a9062606f2141c2c901f60b2c0df903707fa454c2e7912103ca0ea48aa82ed07c628348a78a210d2e1f2c47e88ed104e176494142558f620cea114c2cb01f60b240df83fd05da08a48a683fb04aa14fc272425581f60b2c164915522a206fc1fe915300d2453c100ca210d2e0802114c4f30b724b5a100c5070c6e191447e41fd859203ec16590371fca01dc72641cd81f60b2c1649155206e448487880231f0506f68a7869711b103ee03481cd06aa0d5c01583fb01f60d6416682cb1fde411472c865300a606a40de41cd89fa0bb417140039bc23bec73f8ed102d2000a0dec07710a506a616582cd1dee39640228f9081f7150c00c801f01f608020c2c4a309560ca2085c233051903e61648a5708d60754095889681b7111c01540d3868e4ab205ec0730afa1852034c419082e332403482cd05920fd4165914b0042456481c83f922ba0f8c36690f280d30b3416483f50596452c03482ef066101a616682c907ea0b2c8a5802122b240e46b98d7707f2457420b8419080601a41918f85019e036c840845f22be288434b88e711da23941be867305a101a621582cd05920fd4165914b0042456481c8d731aee0fe48ae841d082e106420183e321e602f437e915f14421a5c47588ed11ca21fc1a8837702d201a205ec2cd059242040678f8480d30b2c24f806906ce0c743d7881f0f0648f423a865c813f13f42e5925c812b072c281810e81230b2c35e40558ea21b5c484402186e232141b8854700aa008400f85010122128c0d48095065902461b8854705e20d2c18a402180aa00841b88547067e120406982f1017a0e4422b817d005603e403084fb0b3a10942e181bd0b6615842ae809f01220aa4155932502160732069c3e308561adc006405580aa034c1b88ae50179034e02a800d073a00842a383710c35015602a800d06e2151c22b832d069610ac16680d31f1618a478d40d388560e741668001239a1adc3de874f07c6489c1788a4f01f2034c3e28e0b050e3fa2069d163050e395202ac371190a10ac2a3832d001a0b34000879500aa2aa417840bd801a0e7401083710a8e0bc41c58c85065a1204232818500b500361b88c8506e2151c196800b059e06141a2805b045600341fc822880b7132c251831105e100361b88547065a2d4c240800b00b60084232800d23ae034c35480bd05521212006c3710a8e0cb40c283330016016c0b081fd001a409c70c905112a220dc5bf400d86e2151c196818516a60ccc005805b0592008412a800d1cd638dc73492e7235a245a006c2fb16fe1e348d689511ece3b4c022800d1f9d09561f182c91cca44248c881eb25663fea0fec37103fa002a0dec02106e2151c2cf859b062e113204fc6a9156d016e1b88547065a0ccc02d84db04aa0f1202dc371190a113c2a3832d00420f1c02d83930d76138a005c00b013e0a0c00c802106e2151c1cb84cd07b21aec0de832c87b30dc42a3839106590e5e1e283d9072e0f1c185903a87b30dc42a383b106520f5e1fd83f504550f1e22787e8878b0dc42a382f107ea321437a832c872f0bcc227844507ee00ac82083f516760ecc70a9023205e170426c903e813f0dc42a3809f0659091e3ab9278813f1464005c37116a6061404f833f06960d147c28eed22ae002c17890f305e6393c1888045024e109456581d903d607848ae92352245002e19f8371068a002c37a8c848017027c19f834b1f0a0dc45a98eed030a455c1fc915d21e607ac727930f008a049c3a786eb001601dc7f3422b869e091a04fc283013e151c1b88ba7030a0084642832d089e11142b6834507ee00ac1fa829f05e22cec1d9842503f213b42e083970b46166c2d985610aba05ac59d82a9055608aa1cbcb3b03f21134354859f05520aac15685610aba08ae2fe8139021e152c1cf822b0d0d0a0e1b8854726ae321419684bb089e091e1a2802a837b0e4c271412b8d8608e411a9074804708d4380402186e2151c37e80f312fe0cb4215844b0042008c28c8b53069623440628eed1fce)) (q (ReplayFast.packedGroup 6 0x140c98868800f001c1784059859601640e6ce6100ee3fda02cc059113e229404b860903f2229c148873480b30b2c067806b1c3e41b484788df001211f2003c0a924760bcc1c882db05b20c1402c8006830b07e40c281cd03d6225446a806b10f1073616590e720da07940e6418583f20b2c818904f209240940f18294812f01b40358894800f2cec05480370596081c07d83b3076249f427785c7094e07e432f835900a6001c8eb859b02c215740c28f992312398404b8efe830b00dc16580ad04ba18dc0c28f931cb6011477c425d859644cc825918b2206424c0f28bf2800f00dc1658007015a09d412e918b0c6e4602003c03705963e648bf8e61230a441477f8045000d09d68bd8e5d2262460c26c9100815300dc16582c9206e0b241658037015244840348f8321e2078416482cb059a452c273802322aa26a49a1827481530aa41c48069006e0b2416582cd2296173c09b8b3b094a157c23083cd08420e0c4a989f30ab202a48a642a980d20b2401b82cb1f060b348a590f1055240dc07d82e9268645540119121026e2cec229935700550ba6154803705920b2c166914b00d240dc8788f8305e20ba455a915505da008c89042ed859200dc16582a9059a452c0348f83206e41fc17882e9156a455427985cf026e0e0c215872701410ba607d831124c2132c93e42a980d20aa2172c4870649098699292a6845723c443e807980d6229202cc07900b103ee2408260811b01dc439403b8056106c210927c806f0d2c16482cd045600ec034808d01f632440738137089e2cec1e685cf051a2da41a582c9059a2314463889311821274203837705ca00dc42d8395078e1f342108875119601ac1f687c7081a0bf4284819711910b9616482cd1f1e002c35d8f890d4a3e34168c697119d00ee146808d00d203ec5b48c9106960b2409581d505a100e601d803910ad0b4616482cd045622fa154c39105e10a3616682c9001605ba07dc08d16a60b24166834b1f0a0b241a582cd1c9e0b241a582cd21e6002c8ac81691dda0a341c880fa800f001c093929a851b023403482f084fb0f3c1e3427390ca23a401b889e830702cc16582cd1102223c444888d01aa33aa085c3d50b820eba054c13503f9025e0228184811b0c8c034836f0306025c054808c812f0c8c0c18069026e025c326836f059a0b24005827309a60674352810b207a40bc820869703f2408c0f188d8833b171c35887ce821704dc16483b10842108c0859127033a394a139c32303060dbc1c480690056098624383b0833b0b241dc83d122d23fac87a81b903c20672085c64d05921a940fc825d21f2395c7f6912903c2042a12ec697015a23d430688d8849b02cc13e422b80161c9a0c1c2cd0592002c1c4834b06a60b241668eed1f0a456487981691a5a03ee0298045019705bc42d40c990ce217c2848868812f0d2c04b40ad91fa23c430788d681530f3c1d84097859a0b24005832306ba01a404b813701522da48b68f8f2256410c87d82c9049a07848458ac50c7e1b1a054cb6922da059c7c7409784560b34164800b22b2457c7c2809702ce134c054869505920b347c2800b22b20d74273858b10021bdc0569081057240e2056c35d05920b347c284e70016456405486950b16200437b8041019a0c8c05680ae81530b241668f850016456419180a9015a19ec1398353019502b616482cd09ce0884120912302ce2fd416482cd0e3902a619185e70cf609cc40680c8812f025c19182c9059a3e14005915906ba03ec27380ad01520884066897281f70b241668f8521022e9407d80cf207103ee19181831141025e191822b05920b347c2836f04c2025c2149039051234b47f380fb2101025e130806906460b24166915f24f609748ae818304fa025c05490808307060c440426186460dbc130427d910e223c304888a84c30a24072425d91f223bc16482cd11ee49ec304915c83070b241668f85001645641ae806921e611c416482cd1aee35cc16584e702d22b1402092470dee1d2c40081150b16161c0ff849504fa060c22087d10f361e24427825d04c20e9c45c856911e508ae1b7822a8507049c87e422987ea0fec0468283043e13ac114428387f60fd4046836b05d2187c170422987f60fd4046822906060b8a114c3fb07ea02341e3832a843f007c1e38328843305941ad421785963e5c72f8efd040201144294185830a218a108c5010b82086424186308403412c72f80771fe907f60fe88fb11c6143445a41fd83fa22ac28488b283fb143c28588e0839b033c44a41bd86da1514338859b0b4616dc0b5418590d21754435415b86060b92085c07710f103ee03b80cf10e102361a4866680d3042c04680bd00d212b4115815900d202f407b8ba5004203ec16482cd02b5042e0468069017a03dc01080fb05920b341f1818504560dbc25783fb039a45648408f852072033c08588a71136448c2bd89450ab2228a0c2c069017a03dc2a1818501ca02f4034808d01ee008407d82c9059a05640add15921023e140b39039019e05bc449408d80d202f407b808d07f603e6115854310c207f419640f781f203da046c0fb05920b348af80bd004245640ad86970c0e288404684fb0a86420411c88dd143607520adc2cd01f60b2405e802122b2150c03484e7039a08ac81c8f8502ce03dc8408239019e) (ReplayFast.packedGroup 6 0xc034930d22e20a0c45488ad116221640238045067a1e8c3d587af101e05bc00388a9059615dc0ee88b31672164c457849906c900be00582cb059a0b240df80070006139c08d80c5261a0bcc72c917101961694059851303521fcc8df802e8197032c00582cb059a000c16481bf02363e4427384fd0a7e15bc0a780df21f9032e00582c9037e001c07280d90352032a072c00b00060b240df930d026900be0178148818b000c00582c9037e4c3405c81348183150c5604039860600e400f40899c6e39940908e2c8017006c06082c9059a03948af8f85001645640038003207243cc0b78023224602248ae80ed0d2e0dbc46784a70655022669682c9059a40e400384e70b92160c06288a9042a0222062cd2d05920b3481c8007023e43140e280899fce022406240ed85920b348af9159000e457435282d081cb000c2a4832d01da00641b7835d01da000c4088069059a0b2400580c122b20b2416690811f0a35dc6b9800700060b2c27380e52072033c15c8899113e227437b8473080a20042c3858b06fe126c12a40ed859a0b24005816f0a92000c197832d0d7e108c003887500d2231c1b7881101820b2416680e5112601ac00d90388183000c0ac818d059a0b2400580ed091203040b886930a8617e2060c18d04da000c35380a9018202dc5268267050a0922076c0030d4e02a414680c1000e0a3416682c90016000c353818d119a064c1b5836f05de231c46184790d6604dc0738445064e0f1c449819d02fa100c210842301da127435288c1119621d40c188ce8183001c164812b0181064e001935e831b150c001832d00060634353815901520b241b583c707ea2cec095800302b2063416682c900160dac1e386a707ea2cec00381d502de22fa0c6c003140d06162e383f7089e0ed20c1c60900d60df41f74161871a2b92024c50107aa081c02482de821713f42a18270811b0b2c87f8ff1219e396c823811f0119036e2b282e6800f001c16580db0213059c0b28f6481b7036c0038003059a0424054c0bd015104262bb821881f7331457240db81b60b241658108800f0b2c164800701f604267c1816321e1016e266805a81f7001c06dc0db05921c9a06dc2cd0592002a02fc4c909960f6a01bc003247d001e00384fd01b60c0c1798003017a02a401b8161000a0b2c03482070272042c8e883d3005603ec084824b07561684315917b2306461472e910100be412207dc2cb0d5a03ea085c00302c2001406d8069027202f405480370596042c87f81631f2504e61038303017a28e432585c704260b9c31981090d59042e001800505e60c0c0348207017a02a4165810b07a600ac09c85c70c56129c356413987a600ac1dc80fb0212092c2d090d1230646147f98655220103ee09b80fb06e62d6c2cf410b80060b9a07dc2752309036e00192a481930f4c30f869d0c4207dc17840bd879e0c1417040a98152007c10f836f01b502a611484ef076600e4181827d076d00e627582e2806f001400182c9059a001c01b800b0a8608a4103801f032216ec27e80190ae60ad45b483d30d2500de0038005059600dc7ca8163220100de0b08003059605340cb80bd09fa16c4952923f070622dc179830505d628e41e985cf23ae299c01581f9096a00dc01c8f331bee3e5c7b28f9900bf07ac4ff403982c20b2c37182730072025c02c8976806f3e4c823806f0dc5001e16582cd000e3e440b190fc800f0b34164800b12d63e7a002d30d00070b2c166803700063e4487e8163006e0b2c1668003000e02a40348a9d090e411472c923b000a017c8b983730056108c34f8fef0b2a031603b887480bf00dc0018007015201a454e8487000a48ec2bb8375099612c402f87130e7e0f6a02fc069015200dc16582cd0006001c91d80050aee0d04230904521fa0d747c884e725ce097c3a5908d237e47bc057400781520d641658037059a000c72c9171015223440d4800700be06542b08261026902ce2898363001d001e01b82cb059a000c003405f80be046c001803705960b348b882f31cb206a400786eb0e9e3e4414390fc80bf234400180370352219c16582cd22e202a442f80c90a1a216409a821d0a0a2e8409c80f1031a043a003c28310b1000e00180a900d2001c00180a900be0014172845305e212cc1ac826480bf3324003c0fb07220b641828665076100161aa80a8800701a40548037000e0e24001897b03261182001c0370152001c1c482cb000a13dc1838207032603ec230834124de06ac0198137014e299c0fc80c50c8e0aac15d82b3043a05cc02b848d149614a42b0848f0006042c78e8f451e6602cc02f40c581520c1c9378a67006e0b2c4f583590aba03140858f1d1e8a3e641268e7e82170b2c0c290951fee060c77f4005806e02a40038389000a064c1ba84cb0115001601b80a9000e0b2c0028f330216064c5bb410b859600dc7cc8f930152132c25984a5021619147cb8637045502b6165904d00b202b2002c00705d6001203cc2cb00de01e431b81cc80f301e4478406f9cb601dc7f84059a09a411c31b904a800b001c1c4803701520b2c103819306ea11841a084cb096204dc32281f9000a21fc43c887110f6183c037904c800b02a410380370596080402c800483270e241b982e501f649f2002c0370596413482390251c2e049c31b88e3116a)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac7df86350102018c97e80650c2611b412c828081a707ac806407b80e6004c83340738006047c03991c3269101ce001811f007640341f481eb268e0e0436f936f0e9e46b412b87170f761f9497a89f500e64d348f883a5094201ec1de81c30cae1caa05dc003023e1f9430291ad2406045c2eb8aba809704dc59d80bb0bf6129c02586a326b102d62e7895281671f94298878109e1026627e9236812b000c3d2408d888641da01dd08d0076023483f906d211e387c0a690930132141404a9077016642542e384f1201a14c406c40b383c6146c3a691fb255a3efa04ac0030a0a02540a69093211e173c59d8137012e13c41dc83cf049606cc300853105e2187418180472129026601d908f20da419c09a8099016641da04cd08d011a41fc01d8095029a424c8478e1f024e2cec1dc83cf201a3efc0458077038202644d8409587fa425480683e3211e0254849847d024e387a04ac3fd07f60fd428083d50422056c015408d811a00ec846906d012a02d205cc0030fb902d684780b520ee02e4849900d03c2387c17d930f09a21c82065c0030da502e600180b520ee140c66085310e92403205acb3b0772403470f89611f7d0256846906d011a00ec04a9077211a40341fe909503d60f8c01d908f011a02d484980d31f7d02d60018503198214c43a4409580060ff484a906d201a07ac1f1908f0b9e025484985ef244502562e785031982072c05a80950aa617fa046c08d019641da059cfbf0ece4032055c0ab106e2542046c08d20cd02b629d9096811b423480685cf0076423c8368121112214c427882d3011a424c05683b3077202ac70f40ad87c60ff424b9094811b423401d908f20da04842e788910a622eca01dd08d019641dc2e7803b20fe043418392d3011a2a7405c83d5079e03241c9822506420bc2046d00d1f7e387c086909520ce41b408f93470e8e053490186af212500ee83682cf211a032c83b808d20ce02b42e784f909e20ff44bd83b30026243423f857900764d64336862a815b000c0469067211a032c83b85cf09f213c470f8531059e40342748fbf015a02cc84883b3076e004c4a6858126b102b6001900d0db64252046d08d019641dc80682cf011a42541fe80ad1c3d0236046909309ea14c4448811f1c3d036600181e1131a3efa065d06d018b000c296900c816f000c8e640b38e2e0f8c4fa81eb07fa4252056c0031f7e41b483f908d015a1c3405991c3097d02ce0ec81e120ee2cec52683b912cd02b6836811f01fa1d343a086e9268e1abc37c8abb16da20b484a909320ee06cc179908f0cde07c40988bea81333efc0d9900d105e1c343a08aba812f293404c80b6811b41b48068fbf03d6070436f8e1e80f3000c161406fa46e19b4007406d8d4604b4210800e80d7000c8dc406980061eb4274405982aa15fa024c1e303c2413201bd13500464632019c003246500be482904e804b000c0b391b88017000c8e040078a6e00168e7800380d2001416482cb0006002c00391210b9e139c59d90f107723e0c7268583036640dc7f2882f0e121c2c8d691bf1211001e164800b00060b2c878800709ce0b240058003059600945fa81e1206d0096164800b00060b2c0028233046a41fc8aa80692685005e3e6808a801f18ac3e0863280070014005800700060b2c05e800f002e04341fe82070116009426683030d7602e4170836d00f2192c078821305560aec33780e902e6023416388ba804b001400b85c707fa000c05e802f12f600941d9402f800a005c1fe810d00060b9c1718139008d005e0348033002e0c0c17840178006001400780bd01164c341038645006e005c0b7800b000e0b2c45488cb119221d402c850b00dd005e0028207000e16ec15682b50576062c00b81fb03ae231c43a88bd149a01b40174033800a000c22380690006001402480bd001600dc986864500f200ac0198461035a12cc09b8003000a02f498686450016003c0458037000e07e4056808d175209a49a081d1055605cc463887500d6224a046c39f00160b2c0e9808d056e0c342a590d3037242da03cc003261a001405e800b001e022c181838d017207f404640378006001405e8037055e01a406d8003000a02f4034930d040e1914045803705e20c0c16e869d00560e0c29f85cf075609c40fc81970b6601e40e9802f012e164c25b829302d5025e0038875118e098c04b4079800a0e0c2e7853f000602f4034930d040e1914005800f0116001c1658ba904d201340e88217055605ac465887504c601e402c4037800a0f4c01b400f80064c340078134805f002c16582c700b2234a007c005000602f4034930d040e0a7405c91d10606011c00783990436002c00382cb042e148c46388cb10ea0164036802f03f222f2023c5c70c561efc356402f800602e41818005017a47441e9802b043601a49868207053a002c00388db048a29c403c818910e9003e00180b907322eba002c00b00060b2c16482cd037e00bc0028047219a02e41cc82cb00160b3416481bf0006001402390cd017239641799171005e010c00384e709260a0c0a7800f029246fc37340058592002c00281be808f002c16582cd22e200bc02182c9037e001c72c8129008e055477b80bf05e6003c375874f12a243f2023c00709ce091c0a4402f8596002c16682c9037e00bc72c8f91000e) (ReplayFast.packedGroup 6 0x90c2a480350426152497d822722d209b40c391268427088c3a780010a924bec13b82bf1f561cdc6ff41fb8042090c15d8243044600842a492fb058e07ec96e822704263eac0c38f7a84270afc0c38ee30426391a0fdc22303f50b1e2a492fb04461d7c000802104ee0afc7d582b11d0d0b0e0b186b9086907ee39381fb030e060c136912683f73bcc8b4853703f50afe2a492fb0a0e10d44b489450306467c3ba91428577088c3a1874f0ebe0aec090875d085e089474242bb857608943138fa48577047c34282b11bc90ae60db80de806b0d34396832f09ee00d417142b7800209da159c1650a6e00ca158c15505610ab608f822485530484111821f0e9e06cc08b82a783b22c52150c23303750a760aa81aa852b34a474b40c98f520322149d1391dc201647bb428d9e0601647cf40c98a6e0322145c1210449090e0038242850b078c05c428387921d4a140c11f04ff092c0bf418192162da41fd845912f611ac2a484630302158c1b585508487090c13f80211f3e13cc4b48945232a1dd489d427f956a090e121802101e63e7c09081630d721d1c901820923261abc7fe427d83c607c2121c021231e3e9422c905516d2033c4bd83e323321c7c121410782aa052c083822103662c8a0d1c1a3234a206213cc11f269109d60b281d284e7079406542718b9e0392136c5cd151109a64a9909a84cf08d400542638a6a2752130c1e500c5009e2e38026825b0ecc2fa812c84af05341fe825704b1097e3a2815a84b305341fe85c712f60ecc1e7825926b109760b4803284b3129c00742578b9201b459d408d83b2023212ac0b70e3509368ec813880b70ff42e3897b03ee016c1d9424b816e1d3a02dc05b26b109260008794804f0ff4013897a8007000c30e424780060afa122c0030fc508be0018570845b000c3ff4071800601c2115c0030bd508960018876843f000c8e5417b800605ea10ec0031025086e001878e8433000c9674217800619e210ac0030fe1084e00186c88423000c394420f800615aa102c00312450806001852083fb000c11641fb80060a9a042c003010907e6001827e83e3000c9b541e780061b3a0eec003100d074e0018884839b000c42241cb80062dd20e3c0030c21071600185e88387000c41e41bf800621020ddc003244906b600186da8357000c11741a9800620a20cbc0031399065600189808327000c37d418f800617b20c6c0031075062e00191c68313000c3bb418780060e1a0c1c003193905f60018b1082ef000c330417380061b120b8c0030d8105ae00191de82bb000c5d8415b80061fb20acc003240904e600186048263000c274412980061f92000c003000103be00191f881db000c90a40c9885e46bc91040bda5a60c1c27b854d0b7202f406482de81d328544f5869f08a1039627e838281bf000c55540db80061fb43a2811f0376026206cc1b7104101862e1806081a720cc00440c5866a2022056d33501fe4cda04cc11f010102360d986de8077000c1c24009800a002401d8505011a14dc8488203015900ee833808d20da387c806803b211e02cc83b80c50a62023404c8008818b000c08f87ed01021d140ec876f017706cc33740b3800614b201dd00d20da419c70f808d001200ec83b80b30176424c0db86ec817716f43208beb0262063c155820f042a05743168765103a03bc35540b3860e002201dd00d20da419c70f811f011a002401d8fbf00ee196484983070c8213dc91b85c90262063c159820f0516061a046d095011a02cc8498e1f20da00ec05d908f024e28cc80640bb801200ec54e83b904f24032059d06d002601cc83b408da0da387c84a803b20ce047c7df80bb21260234004850120da047c0628003016503162e18a3481770f0c0e086af0eda1b743a0860d0a2d02ce04087ed03b21d143448bfa80f70fa40f593470dba1d3c3a687bb104621749a640738006078c95791cd03661d3c34d879280c7000c9574009a0fe41b401d8e1f001201cc05980c521260efc031908f00f60dea031c07b0176171403140bb89f213c429880ba818b02cc039800920da140c2de84f10a6201ec05dc00301020e8c3bc40b380e6387c83690670166424c0db86ed201902ce001906720da387c03980090166423c03d91c3261d02ce70f811f00f616f45e385310103000c57c407b83c24032039c00920fe387c836803b20ee17240399093077e01ec833808103b20dec806908f09f23efc278853100060efc2e487ed0e2220bc0d98772810300ec7df866f03660efc2e48e1f201a20bc386870f0e0e1e4440b87b307ca1784177836880f700ec1df85c900f60764001837b023e045c8d680b280f700ec1df85c90cde06cc55d87430e821eec3f585e10c6a133c3174073a0ee002483f80130ba641dc3038e1f20da00ec833807303b2403403d908f05f60dec15086250c9213741dd8257040a18ec3aa81c280f741b470f90670b922f1c29880ba80e741b470f9067023e172401d866f0366071c7df83c10be21c1484782f302622f1a004ce1f20da425400480c520ed018e84b8003139a3d12004d07f00e6419c01d807b21260efc0f3908f09f2034c004853109e217340564009800601ec849803b077e079c847807320ce13e468087e509d246b4405870f018e1eec08c811705aa0b5c0bb811b024a002417982f905ee)) (q (ReplayFast.packedGroup 6 0x29c23b81b700f245fa053d17d231204849a4405980b244ba051c54124ad020e27e854125f6499c07485af01060a04898918508ee460a041ce411cbe11dc7304069816e09b44a682d100b245ea00fc01f001a15040348eed1f0a020c8ad80a3224606dc10f80630242078c8ab82cb22b9028e136805922ad020e8a587d701064562034c01f001a01a47758e7d01461b443b880010f4228bc7788209129a080c7798edd08ee3bd2034c01f001a01a47c1843b014e3e1c09082091f1608fc78d40a78a8209b497d8f731f1606dc0ed8f1a80d3007c006806880f3048410f406980ce01a48908fe5036a073481b406984da01648a64041808244b2033c53d0539010602c826d22e100d61409130803f007c01a80411d2e3b840da80df1bc50106006806900021e84105800d00d20cd40b886ef00ce05cc37980b70ee23c7c7ee82091ffe19dc8ff92d1043e001404d811106320102034d12d048e3fba01ac035007f1734051925c806b007c01a80010f4205c437780b70e860cd401f806782aa471201fc5cd1e3e06947fe89531ff6048414a4035801a02dc3af874f1f223bdc7f7828322ea1f5c0c4401f801a0574596801f006a1dfc01f826319123a643eb8e9a807f00043d0815d165a02dc19a824f063601a4179835d07c60bc201ac15d165a00fc913401f801a057459681710e0e02dc3b8843b003e00d474a8edf078206d40334035885a10cc21d815d165a05c48ec8707016e205c3b8803f05ae0b541be8079041200d203cc75323e21ad465d8fdb080e068423b83f0806b3fd414b9210803f10ec006801f055209b477c401f887610ac006815d165a05c48ec8707016e205c3af8743007e0b5c16a8333006a3c7400f87531f2d00d61be842d086610ec215800d014e02bc3a991f10d6a32ec20387d50f2e01e401a40af9fea484403cc1b300f22c8a053c333003d01e6110815511fd007e2a08cd709f61a3c00f8414807f0f041df82091fe900d606f86cb05fd007e11d815e801b03cc006401b86ba064a006c01b003e0034018c00721b1006e01a829b006a006c00f8031104a3d1a018c01f003600d4412800d0062426a01ac01f006a1bf4408845f014e08b400f803f006a117c37e8811014e01e41a58eec80f3007c01f80350316117c37e8811014e02bc1a5912280d70d2c054403f803e00d401f881108be1bf4053806b0f52003403c8f9e80d71bf4408845f014e0d740c5800d00d63c0a01fc2cf1022117c05786fd014e0ccc1498ee1087e055489e8fdd0d0207041bc40358036007c01f80f3006a3d1a01fc01b003e03cc75a8f4720f2055402c85cd0356426429b8268806b062c75a40318502388200fc035104a00c401f8f3d006a007c010906520d2401c2d682d320c500fe01a803f073a029201fc031006a047401f822702a615240b1800102e609dc8d68a410d72082406690a0823b00fc07a8227023a054e0108f48823b17342a4800102e609dc8d682c309e100fe406842b16a60d7429b803f1e862c041048f4a807f14dc0b281ab054200041128173035202e40a9827b100604743798d27046200fa113c021210903d6010907a806b00d415880f4806b00d407a86fd08be20441ae833304ca3d4c16e8f1507820b22035c16300d618fc15040f5806a00c4010822720d102368d9808d254503362a482cb04124292057c45f0dfa15240574035806203d406682b1004200d40038eb8806b00840aa80350317055405b81630e9e1d7c08c81450336062a158c34b102103d606680f500421c9c15881d31e610ac60e380b71d4a40f43af82b081eb03342d680210a92000405b82770306082482c40cd81ea00842a486fd08be02bc1ae80cd1d4639ec0518ee312d202e40f58ee6819b055406680791ef502be2e68241015e12c433f40cd816e058c150875f019a109c0a240afa546090494080ae85b705540c740f58062008416d8eb101ea39da16dc155006a055407a81ab0a6e41ea132c2a1019a0992164c2d7018e060a150c1630daa05aa137c4e10366160a07ac5cd02c602dc3a782cd0d7209b484f40578a6e449a01ac0791e9100c61ce803501ea0a8200fc34d0a92007c01882b500ae09ba07ac01b04461d7c3fe82c905b900c601880f48593006c3ba84fd05bd0a8601a801b05423d4c01090c902d2074c80c42a1803600d42a482a105ba0004111874f0eea0b7c164828705b50a86150803485bf00844b490e085bb00847ad42db804238ba01ac01b006a42e47ab801b00424364169c0b705a31d3c3af82d2806b0b4400d80351ea208941608e26806b006c16d8f5900423d6c01a81271bdd0b6e00d802104461d3c3af82d321b60a1c71742d38b9a1e7a168c021003602dc136818321790b3629b827c831b0d740c642cb89e6499a164c27708690b1e1048f04857f078c03142bb8a6e0a9e05b827d8e9e1d7c4844243823e09f2116c7a9045a37e20f8c1e3024207c20c4d2db03b217344848b150a6e06cc0c48f0283cf088c3af821303ce089c7bd42139efe1ff47d641fb83660a9a018c4db09a60d349428030806b088c3a78626803700d4010824303f6084c113801b1f11084e0b182230e9e1ae4109828100364582109c01b1ca107ee010854903f6089c6fe8fa505f608b4000824f029e09dc19984151f5507ee112822303061a1201ac1fb0042) (ReplayFast.packedGroup 6 0x1d3c52086b900f2415a03dc00d00f5020e1258a4080f7058c0cc818b016e1d3c3af8a41010614f4543922f00f6037c1838079017e37a2041c0b70ee2020a00fc00d006a007c41980b31e65007e01a800d003e034c04683cb015a14f40b1822f0da206ac005874f00f6037c72840ad801a007c0698035011a0f2c29e81630da206ac005874f0ee202b403d80df0202395a046c0eb011a058c05b874f14821ae48bf813322e103ae04680b70e9e29042a084f3156a499c8bb408d816e1dc43af874f0e86058c41f8a8d0232050407f819b028901ee07f819b022500d601a800d00f602347bc8121098a091409881391cf6031c9018105020606cc0a785110a8216fc34784150c060d647b940a399ae4c4420a408d811a01ec01a828b02c614f410c8e4480f700d4046800d003e034c95181d9236606cc324807b014614f42e6894d0fae2abc7c3815b027e1d1436b81071d05028e006801f01a646cc95181d9036616a4051812104be0412051c0951f49023601a800d011a3dd4145912e811b003400f80d3254607648d981b30c92023472d4035906600d2048ccd7057a10f203dc01f001a034c95181d9012100d655a803480d34d0c22e85e523664a8c120867d041a1a440eb4035801a00d41368f74806b13cc006803504da44b201ac00d006a09b4898820315d644d4899903100f6047c7204035801a007c06980690aee00d2034d2a300cf076405c403f8a62499a00fc03f003e0034051811f156a01a405b87430e9e03ac37c80b70e86047c35781730dca3df40338f2f1ef20ff441682071ee503ae7898f190d1a3c82034c093023e172c03480b71e6a1d3c9a38fa9023a07e47d240a3807e007c6f580a31be62ad46fd87671bd9028e0348ab51bf5019e7bf8f791e5e04841259346808303ac35d403f808200fc1568173235a010405180670222045c72283370d71045e0b991ad0146007c049800d00d2045c08ec94d0b96095c1fe812d01d9045e70d92e91ce1044672380691cd90106051800d008205cc05b91ad0e86044408f86f91fe21a347db41119cb608ac7064041816e1d0c088811f020a05cc8d681b3008205cc8d68b1503b22b1a088ce5b00d2390201ac0351c8103b62e583fd0ace149c1d940d987fa25ec2b383b309b611849ab40cd831a0bc2064c42b12f502be824868d22f5018e0da8062814f2a040b9406786c2019a051cab5003d026e823883120950226090825c80cf058c29e8a950542026c0054041902a44ba00fc041003e00347c8853d00ce3ddc11984d501da3e845538fa280cf007c006804100ce3e74034c0b700d1019e7c8826d04123ddc26a8fa080b3058c02c4041801a007c020808900ce14f40b18211051644e2044c00d003e0104044806680b3048402c40898a7a1734368827c80d31d3c0344067851645c202cc5830d7206cc204404190660102027c16304dd01062a0826d25f644b40c39174803f20cc006801f009e010400682a91f25013e02c826d09e61504933843b00021e84601865103ce0ccc1ae8883027a05e4027405984da01067ba81bf1e6500fe119853d02c6002a00fc01f001a01640208359247e0ee415284fd04461d7c3a7808904461d3c01f8069129a45ea020c00d003e01640338041087600043d0815d165a088c3a7853d02c6300c10881ab0d720ccc0a79125082a1dfc8a04041801a019c111804080d30484034406784461d7c3a780670113058c35c912f0ffa061c8bd87d722f9019e0ae8b2d02e24764111874f007e058c35c914d22f61f5c8be83e506ba03bc823405984461dc41368059014e020a02cc54109e6499c97d826d00b210ec00087a10a7a300c0d58333029e17dc934405984461dc402c9313030e462202cd121226644d417a90308083173429e827c807f088c168401f803e13f402c803f00f23e8c0208fa100ce3e7409080890e663dda044c94d01923e7a033c0791f4609b46fc80d91eed01062a087d725f63e7c0648f9c807f016400f8079007e01047838ee103c6018c0db82c6808300fc03c800d04120224033804122ee07c48b8408980f203a42d285af0112028c89d91950486399a051c16906c214d42c386d1100102260209177050a45ca01fc4fd04da2534051803f04da066400680890081028e146918e8113173429a816901b602240194059803e003402c80af1cfe01e474480a31cf6029c7418121088639d2051c0791d12003473f843b189e312c27e826d129a3a0c74280a3024214d474384d71632080463b837d06be102a057c4fd00021e8403c80cd145e029c088820902ba2cb41118771015e21347488477036e3c2c10b8de8815f088c3a780af1dc904464a6828b1e11033603c82230ee213f477f80cd1dbe11dc0518efc819b25341688efa80b3007c006805900f2033421d81110412029c08b8491023a3dfc15c8e00823b1ccc0d38f2e822f3df47d38fb11bfe092c28d4111801a033421d84fd04da028c002894d0a6a3e947d58121047e3c8a066c07909fa3e640668f750e2a3cca066cf990a821734136894d1f263e5409080cd035e06c410481b303463e5a066c2210375016600f800d00ce0162057c0af024208ac9a49004815f467413c8e6e814f0a941dc8a9c80d3045c0fd821e80b301e405b877109fa01a404180a300b101e62e28aae80b302dc3b8874f00b2))) (q (q (ReplayFast.packedGroup 6 0x6c03485cf00ce02167ca8f651f3614cc06d8df680cf20cc065404b80b6461a00dc01f1066006c8688f55215a021486a83fd00ce012a042d01b010e42b200dc01f1066021400d8f951f063e6409a83fd1f360604299824c8037045c069801b209241342378195204a012c0c081d91409006e0008795003606041fe9185220a0a0473041818b9e060200dc0010f2a03f4880910507fa006c0af4117a29e43c41408e4c810b20cc08b8f951e6604d47b28f9b03d6021208bc833005a032e04880afa30e413c0439106805b20cc07e8023800e440200fc833003e00840118f7521ce4484016913507fa171c1d9804107723904096912e805b008c00f8021106640c485b90e701fa44dc0508f748047007c0108833004604d47cd802110663d9401088331e660784065402781963e6a011c833003e008c0168027106600840cb9024805b00840ca40278042413a011c027003e0084419802d015e435c01190ac815f20cc010813321aa02dc3a78a41215900b60e3802c8087047c28f8ff6805b007c0108833008600b41fe85c7076643c402083b9015d032687f801180223f32016c833004209cc8824027803e008441980d3004e42b4016819d21ad00b6419801f0042009c06990ad03121dd486a4027803e008406980c9033a03f40108833016e1d3c3b8868d07be46048c58027005a4632064c833003e008406980c9046e02dc3b8819f036a3f32064c01f0087008441991070312010a019c1690a6600ca050c1eb00b714ec10e401f803e016c0648117224e42f487580a1206506660b1853b02f902868a38f7b014203d429d81988143068c8a2897b0856058c05041a3816e1d3c9a3811f1c8d045e064805b003e068c7c08f511ec23cbc08b8f7f12f6116c7a081a7847206ea08bc533022d068e064805b003e068c86090a9202e069c831845b12f606a20d3c169034e06a607790be834f25ec21580a08347032400f81a2834b0c241e341a381be43bc1408e4a834308dc102419b97b21d3a064c05b003e001c0648f3701663daa064c19b032e03220cec23703850326064906f08b625ec88b82732051032611b9029040a07740649116833744640e3905c8333116c35383330db20ee41da83b109de0bbc5d341939e7e39e40aa81c50dae201204cc2330409021629980991bed016e00f8833010a434485b8f55215a435c02d901a810b007c419808521ce44dc8988f750a6605a441990e704323902077c1eb03f9021600f80851066024482740bfa202042413340859066007c04240af9f9a38d400890fe810b0214048c53b00090216059910680b707840fe402d816e1dc4130933f036a08dc7fc4025846a009200fc0f3005a20cc0ca801f21a242dc13a90ac803f04d400f910105b63b42021c0fd220a439c0318fcc805b016c14d813301a620cc0ca813512f610ac04280b10b960ff41d98ab502d6491c05b874f019e20cc057810901de00f41ae80430d764984016405b90660a6c09a805b26aa11749a180bf07ea02441f041359eca007c7aa405b8536034c419819503260f8c982842b03ba02dc3a780cf00b62ad40b78135015e04245368233058239020cad01b003e4092057d101226202bc8684193832a064c88281e521cd064e07e90d121aa406c0b48902831b173c2ef4189808201b2075c15b0dae05648fd8233267e084c7b7405b966e15b4982400f821a016c1fe814d021a171c4bd83b30892114c1e780eb001e0c0c35d82af0d561f3c155864a82fb08e4005415d8b9e07e20a5c5cf13e504763a7875f0cd501be1fe85cb026e2cec009811d156a14141e7806e823b004c0a9811c8273172c2a2884700d903c60be818903990366009815d01b100ae0a9805b02a6004c1fe8b3b0b9e48dc09c8579005603c40a5862a83170afc9a481898366176a0c3c1ab258a0892096c163015501b626185cb07fa04b403640ed8a8a4bec07640d987fa016c59d85cf01b200ac1e787cf001e192c1558b72830307dc0af41798b9e0a9a05ec0bd01d1009e0208026822f07ac04c8df2810f07ac05c4047800a14d429c90e28083171c02084f107fa25ec1d9847f008e0bac157858f0c861492023c97b0b8e0ff41d986bb06121efc02386330a3a021c3f785a080830ff42e3897b076611fc02082eb055e190c2a7862b052216440f9404192f6171c1fe83b308fe0102082c0e9153a04142da8116820b03a42da8104823b04742e780d8823b04cc08e402b8b9e04dc59d82f108fe114c9ab802b060614ba0afcb3b0e4a0bc202dc25900b5052e258859706e901b62e3806d076501763b8875f046a052c0cf814f00b9057608681538b8e211c1fe80130ace0364321830b0b1a18aa0a2c02520510506010819c80db1714036410b8696042a09fc23d037904f60e084c0827317243b941318042060208bc3cf0c3d044e29d879881830d2c0604039868600e207ec0fd003d044610681f4820f04340a680e907f60c1c27b860b2619041691d930d06e60b9454e406383ca018a081c5c70203009c06c40ff8b5e03a2075c02b08920ec4245828881bf02dc10740c387721b6205fc4c90186112414440ad98ee4b6426b408d836a095203dc84b227500d605b8a3c803f20cc01a800d003e01ec03c8f98806b01ec01a800d1066078c6fb811f0dfe3c7203dc01f006a01ec0b181c7016e) (ReplayFast.packedGroup 6 0x21bc8244049804620cc0248087226101260e380228087008c4199121050a453a011c0111066008c0218a992209010e0118011106600b48809107220a14cc06c804e80470044011814b106600b48739107106609cc81240239066008a019c53b0a6e461a016c5cb0037156c008c01100d6006c00888331eaa00b4086814d1f3237dc7cb8f331e3a07047b2811f122900b6419801b1eaa00447c98f65005a05347998f970e4609c47ba402d9066006c09a8f9b0022003c7cc8f551f263d940908f950a66056c3a893471e65006e008806b005a006c008883300664354007810d00da433c8688e2b024e09fa019c0110c0e00cc0a68105106600b480d801b03d602e48684033803600b40088833219e010c2e7804921ae00cc07290d0806700cc0938e2a8093010c2e78833005a433c303801b002201a40ca80e701a607ac067804921a618dc03a83e3026e2cec1e7863d031a1a7455086750cd204fc088825121a1012603480d3040e3f1471583e300e1010e419802d003642dc021890521ad010e00d802d10660044167819500861edc2614043835a4342016c01100d6006c07e80111066003c0168043226a173c01d85cf01fa46348bf8121006603948c2404381fa003c4198e610092010a016c01b01fa0044007802d0b9e00ec01685cf00220394419801b01fa012c8249047137e0222025c0fd03d602e4025402d803603f4008800f005a01644198011005a006c07e800f020e053491d80e906ba1694057800100c61a5c299880302d21622016c01b002220cc0a6802d013640c2016c14d03d6016c07e9181226e1c8c8c5401b8022006c054809f0022006c0548833005a0204008801b015200b44198078815300e411485dd026d00b6303801b0b9e0044016803b829a02f2016c01b0b9e00440728833005a441c00d8011220214cc0ad86d71066441c299869721fe173c3b581d902f60534881402d8036173c00880e50059006e008803b0036027c04290b0813f20cc856401b8076004400d80e104522da485490b320c2068480a401b807620cc00d90d7216e09cc80d4085845202a45b483490072050435d82d903090206007910480f301e4882403b802201ac01d4063a2623fcc031904880b30534082403b802220cc0a6809f21ce441c01d9102809f02fc873401f84721ce200dc5cb155e004602c8011003e013c00d8081010a0ff44bd8b3b01871114227814126ae03e2042c0210b9e07e47d64059809e004400f808507fa016459d8f631ed20ee43118df0810b013c7b78081803e0044027808105ba05740278f4f01030244027801b0022020400f802102ba3eba040c011009e006c0408f7100423dac0428177085620340c9408584723cfa027c0110042007c2e7804f010a030c064845b0d4e295c4bd83330772432c87082d7018e0b32064c01f0022013c04280c90042032c0cc906881930044042800d009e008400f85cf03f2438a061c085009e004401080a7203a007c04280c30b9e14cc15340c3809e0044042800d0042438c043901e810b013c00f8011026242cc01080df215d013e00f85cf0022013c2a1926280ab01540e24081803e0324008406787ea03da02ccab507fa25ec59d844502821aec9ab81a4809f007c008808500ce013c22d84670a6205e2027c5cf02c614ec02c817d009e388a033c0850102019c00d8011003e008406183fd12f611140a0824902bd030e06f9116810b006c0088021003e173c042828b03f2466a042c08100ce006c00f9113223e0ff459d83b90c4638f2040c01f0b9e030c29d82a7018614ec00f801100ce0204061853b0022006c0338085004204a40ad87fb0dae40a40b3818f166a1f840aa835d16a63aba064c45b0d4e0f5c09b40c38022008400f801b00ce021406185cf01920aec8cd40c98186006c0088021003e173c50e80588187006c816408585460212050ca2114c61a92042c0a70042001c88c408188b61a9c52b83330185019e00d80110042007c2e7809122da43ec033916680370044098801e8023007c2e78833003600447aa8953215a430c867808121aa0ff459d83b9025a38aa040c081215a435c050901a8103430c06490ad203643540cd92e88023007c00d85cf106600447c1808512a620cc7b28f330b9e3e4c0408f9907fa2cec1dc8df702020dea040c12103d617cc0404085906604d4008c8330036007c2e780db12a602142e780ed0022058c08b853b00b245fc72d811f043622da08bd18d23020ff459d83b90156398a080c4110be1004681290ff220a0ff459d83b9002238d2076c0850b9e43c48a6866300b1036e00f801b0b9e254c419801f0036021406d918121fe028482340db812220cc1459106810b03f404290f0819303b4036408582e203f44a6847b156a43fc09e8fcc80cf14dc02c401b803e173c419801b00d2019c8688f552036430c8568169010a43541fe8b3b077238ac0558101219d021603480ef21ad019e00f801b00d2173c41980851066019c00f8e5d003601a48c391010b9e14ec027406780ce007c00d80690b9e20cc06d8533019240940278e168193007c06480cb8b9e0aea064c833003e006c03480670196173c88283fd1c6a040459d83b90191036e41980cb0b9e463488383fd02d22cec1dc8e63015604048c040cb8b9e43c48aa8533009e3932033c833003e)) (q (ReplayFast.packedGroup 6 0x434c02190c3077e013c85b8083016e000486a81830f7a434491383a100b210ac1f1813b01a5013e015800d1066173402782bb21a1013e015800d1066434c02190c3077e253405b8001009e01661df800100b21ef417983a120360f8c066404f902e034c3de93210bc5010e419802b001a013c0158833000a003403c8085216e020c86a402b80da00840154019804200641a5810b261a03ec02182b514150226010819721c5021e0b18112810b003416787b7040500be010802e8103000c7ab4079813a01aa03ac9dd13a901c61108146806f14dc01b406f8a7a27b2021c1ef02c2010a036c00500d714f429d90d680d306e434140678a7a3f6a031c53d2259016e29d8e7280b309243c5403d808a00b40a4803d02a2037201dc5370075015629b853b2341013e00390d0809714f44fd40498a7a14dc8984043818206440f74041887202b201dc53b228d00de29d916c806707ac047402f90664332016c0450fce05ca015c005005314ec29b90e2804b00043de87a1261a2a7419983b90049009e5c2843907724c7c18f402587424a841f1835d2475008e0f2808e803f27cc0194017802e001200dc53b0e61005e29b853b0cc600848b64011800a003e29e853b226d002629e853b2319000e00180090042003c01680911f5d003e0018021005a006c0048091234641740539118801300b4004800f0b9e037c0fc8f70801f000c01680090152173c06f800102d646fc39c82210362076405c886f21f5002600880030042007c004800f002e3d3479f8f411e561f0c7a440178006004401080171ed63cdc0df8f7a802f007c2e383fd0006003c00b800903aa00840b7801100463d847978f81086208e40b2875915062d0c8d681ce8047004400f800f00463cb42ab81ba8047000c0048a490f86000c04284b91ec5007e00f8011000600840078f49003e00440078f41003e00440078f3f0e32025200fc011003e3dfc7b093090022000c01080951ef5007e00880030042007c7b581bf1e6d007e008801f1e76280c796401f8022000c010853701d50046001806b0006008401680110046000c010816f002200b41ce809303aa0094013860707fa171c00b801f204240cc81a8163143a10c411c8b43150626a43ac80d701aa46b41f9817f0f9207fc37081ec803f000c0108a1d003e058c108401fa05a40a400f86d710dd009e0168003004200440139021206a058c50e817c804f08cc013902b0376416a013c2330eea0512012c093002200b400180210e4e04ac50e800a8047003c809900b004a403a008c01100370ff42e38003005a25ec06183b2802f2e94071828f0c650046007802d00060084008801720e2428c85387c320f9005e01680110006008400b914521da069c8a440178006008405b874f002e06743ef91a2802f001c88b4011800600b40078011002e41ac04380f4802f071c1399072802300b40018021016e1d3c04c92e921d6037c877400f8006004422d86a702da003c64883b706de170414480291702043c13581d0801f019c001400987fa2da2001c0111066000c00485cf001e141402181c9029a025c7998f1d1f3200ec1dc8f9703663e4c9618817105637da007c833000600242e78011001e006c0a98df71e663c7403b801713e63e647cd8f95014205bc34b81091389005e2e78016803720cc001800f00463e6400d8f32804700242e7801113e6036200dc83300063e4c00785f302b61d447b281eb261e37da007c0110012173c2ad40099066000c7ba80091f3617cc11a800310663dd479981cb1ec90026001883300123e642e3801a8013000c4198f33000620cc7ba81e5005a009a001c0111066008c282802b001240c42e7814d012e010c0e4904b0366413401d83b9208e28d40014009805600440118833005e41340078139026605348248fb700121664825402f805620cc016802f204900ae00880230a0a20cc01585cf012e07240d983b9006e0104021c01100de003a020ce61042a3fda01bc0230056181c01b803b8b9e00ea01bc02d0022008c01585cf106603940a685050b9e07241dc8097036600cc0ad875125d2440c00190fe805720cc011802d001e012489a8011231a14ec05b805c8047008c02180b5009e010c011802b10660104826402b809e00ac4198037120a40c201bc04f006e012a027c0430022052c0158037106602440e39136808700ac01b88330066010c02785cf00aa4122027c043106640c441980370086012c0129048809720cc8274043906600dc019802b02f220cc01180370056012c89b913101de040c89a402b906640940088023106638d427c80431f9a01dc01b802b0b9e0004401895310664414883816f220202840848697166a27141ae829f0115010e0088833006e441c8738273004a441454c9100806f2ad4011c043106600dc2378023009e171c81b904702c60ecc1dc80ab1c2d013e01b80431066413201bc04f006e052c0084037809e00b40218023002220cc54c8036809f20cc011802d0086004402780d901964612027c833005a008c025912f044a049c720404b8066078410e40438022010c0a58833009240c44198023005a00bc024c833004600b40f580b300b644da021c8330046012402185cf00660a9a024c0231066172c02180a705764122021c833009240c40248043004620cc0f192db0ea2) (ReplayFast.packedGroup 6 0xa14f40018021000e003c0008003001a001c005800900fa02940f480b70e86004c29b8d2904da0c3a004c00700060024079802a8013001c01280090005003627f80030002251400180070042003a001c003000e006a001c00309fe00042e680070706005a001c007215a3f3481280010016000c87e800d0c4a0072006c001000e006c00b80d121e100060068001000e00840078a97002200a429b902921d6026488b40118042001c00c800e8003001c010800f0002001c0108029000e008429b90af21d608cc0468fd2801b001c00a8007204a006c005801109fe007c87e8a97220a008c006401f800e005c261801a8023001c0084013804e001e009800701fa01840058007023e03f401082250979004e00380fd003e004c0108a1c8027007c00180fd002600844f44013805a002c03b801f023e03f432c8021002500b6378800a803f002c08f80fd003d00262988537001100ae29b910a805314dc83740258a6e43d2008d0ad0022003200fc2250be5000600080198562006200ec26d21fd006607985310a6e43d4885800980120b1200bc53d13f1005629e90e6801f14dc29d9118801b14f47e6400180020032005c00b0002003c00680fd0a7a38aa009c53100aa250401d400f8a7a14ec0078e62802306d401a400f804214dc02d400b8a7a38d4010800a80130efc004400b8a6e38e2004c2092229001e003800180160024000804d023608942e888331e650026000804d02360024419800e8017002c000400f844a3dd2000c00100131614004400b976a01345148b528013004c50b80110032002c01089c70026002400b800f1e46094c0b2829909d613bc00a40198022002c01080130032007429882b700a9007601083c102b2003c63b86d905321c34215833309d613bc1958015071e05940588dfd098e3cda00cc00b0042004c008800900621c9c0ac8129001e1c348d68df51e623e2c08c92e700ee0f0c0ec8f8d0176019200bc00f1e35002600480a48027004c0058021002e271c00240178122004405b8009001600641ee802102de005c00e83c11ce63c3c7d78849008a058c8cd894b025e014200ec11d09da07e200ac12902b646b436b8119266207640a7807103610046004800b004227a4002400b8026002a007c18709da0a9a005c00f1066002c0488005003e1724017400b80160042007c00b001e002403a400f801200548a5400b8026002400e8833001614140488ff9209e398c8c08033024e0acc007401d8a0a0c1c54e930d04b6017c5ce9357141a2dda005c00913ba002c004801593ba05d2007d18d0672461a005c505005500262e785ef000900060048001001638fc28280151c8e14dc00740158a0a0084720853d001f061c6f9400b89fe002c0048001001e03c400a8e17004225a4014401581e214f40c38dec801f02cc70a400b8012002c0488e730a6e061c701400b804201bc0c380911c05002627f800b004a0024007803900a600840b78003016e1d3c08e8ee322763f848a180411ef60f0c2a48163008a00b4143894b06ba007489f400f8016008401280010029002e0128009016e1d3c01b800b000a14f402484c5007e03fc143912e8017003c0c3800a806f009400088332241009601b80090002009400c89690042011a012c02100061c9c05b817303a61d3c3af86f3022a046409281e303be005c4b4804f1f1a00948b58ef51fda36146c48069024614dc0ab803c806f000401b804301e202dc3a7811d0316001429e804a808700dc05b874f0ee2010c002404f9f16020c8b740438a7a00fc0219152806f005c07880050a7a00da025d04904064132020c03b030e3dea008c6630009002659080010012013c00080090021002e0018f811eee01047ba4009802e002c004404781e200a2004c073016e03c4004805d023a417c2ce905c802b015c002400b8a860d2c03f40098a620054004400189fe00040058ddd1c12000c72183c1018a390401084b91c8d0006023800b009625a40108003016e00040c187bd227601ec8a2934d2065012e023800b0006001429e8067007e018c89a80332061002e023800b12d2008405980b7000a1d3c3b881830086416a005c0b70e9e1dc40058005008600fc025400b816e1dc43a78203000a0f2c021800a808f011c02c801080c314ec3e94059800a14ec29e80b3209d011e023804f804200ec00240478042001429d853701664172021c1e3240e050c08c40379e66065c82740318aea00da017d18b209e0bd48c6402b830e3e42014c0b70e9e047482d8a411e6d00968ae8a411f09002e059904c800f002c040800b1e9e001c00688330269001e0058f5f004a3d4c0038f1505ba0f041cd8f54804b002c7af853b000e3c5416e8f55087221440128f5c8017000c005802f0061002e0058027800e42bc010809e804b1404020400b80560094013800d000e434429e8163001606ac0b58221029e1e740514027804a00ac0218027000e434404490bc804f00a40134043808e009601587d70056009401090d700d6009c0cb90b6804f170c15340258056010c010806b0da200043a7875f0f7a00940138b85010e2d7a013d0c114821674872402580021e843de86d10e9e14040138e31004a0a1c86f404380c200ae015800d1066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32002 : (runProg 6 (evenMask 217) (s32002,get4 s32002 0) p32002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h57 h67 h74 h85 h99 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s32002 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3824,(R Z7280 u74 74),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u32 Z1419 32),Z5066,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2238 u75 75),Z5855,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z2995,(R (R Z6746 u68 68) u71 71),Z2995,Z2995⟩⟩,⟨⟨Z586,Z4123,Z7446,Z586⟩,⟨(R u32 Z1581 32),Z5223,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),(R (R Z6108 u71 71) u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3158,(R Z6894 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4734,(R Z7608 u83 83),(R (R Z905 u17 17) u50 50)⟩,⟨Z1844,Z5400,Z1844,Z1844⟩,⟨(R u113 Z2556 113),Z6317,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3395,Z7016,Z3395,Z3395⟩⟩,⟨⟨(R u32 Z1218 32),Z4897,Z7807,(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z5582,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2801,Z6558,Z2801,Z2801⟩,⟨Z3616,(R Z7127 u71 71),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3854,(R (R Z7321 u75 75) u83 83),(R (R Z270 u2 2) u5 5)⟩,⟨Z1466,Z5104,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z5943,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3032,(R Z6786 u68 68),Z3032,Z3032⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4235,Z7476,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),Z5255,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),(R Z6160 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3236,(R (R Z6919 u75 75) u83 83),Z3236,Z3236⟩⟩,⟨⟨Z993,Z4761,Z7689,Z993⟩,⟨(R Z1897 u5 5),Z5484,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2673,Z6374,Z2673,Z2673⟩,⟨Z3436,(R (R Z7047 u71 71) u74 74),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4928,Z7850,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5662,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2838 u115 115),Z6622,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3670,(R Z7155 u71 71),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3876,(R Z7360 u75 75),(R (R Z326 u3 3) u5 5)⟩,⟨Z1511,Z5140,Z1511,Z1511⟩,⟨Z2316,(R Z6014 u68 68),Z2316,Z2316⟩,⟨Z3080,(R Z6831 u68 68),Z3080,Z3080⟩⟩,⟨⟨Z697,Z4383,Z7521,Z697⟩,⟨(R u96 Z1655 96),Z5287,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),(R Z6208 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3317,Z6951,Z3317,Z3317⟩⟩,⟨⟨(R u21 Z1051 21),Z4812,Z7720,(R u21 Z1051 21)⟩,⟨(R Z1950 u54 54),Z5534,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6426 u83 83),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3493,(R Z7071 u71 71),Z3493,Z3493⟩⟩,⟨⟨Z1327,Z4969,Z1327,Z1327⟩,⟨Z2145,Z5704,Z2145,Z2145⟩,⟨(R u113 Z2927 113),Z6672,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3715,(R (R Z7202 u74 74) u83 83),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z478,Z4015,(R Z7398 u83 83),Z478⟩,⟨(R u32 Z1535 32),Z5183,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,Z6059,Z2342,Z2342⟩,⟨(R Z3131 u57 57),(R Z6861 u68 68),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z749,Z4575,Z7562,Z749⟩,⟨(R (R Z1760 u66 66) u97 97),Z5335,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R Z6266 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3339,Z6985,Z3339,Z3339⟩⟩,⟨⟨Z1148,Z4848,Z7755,Z1148⟩,⟨Z1993,Z5563,Z1993,Z1993⟩,⟨(R u118 Z2776 118),Z6520,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3525,(R (R Z7096 u71 71) u83 83),Z3525,Z3525⟩⟩,⟨⟨Z1374,Z5029,Z1374,Z1374⟩,⟨(R Z2188 u74 74),Z5752,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6723 u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3764,(R Z7244 u74 74),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3828,(R (R Z7294 u75 75) u83 83),Z161⟩,⟨(R u32 Z1431 32),Z5070,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),Z5864,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3005,(R (R Z6753 u68 68) u74 74),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u75 75),Z4171,Z7451,(R (R (R Z612 u68 68) u74 74) u75 75)⟩,⟨(R u96 Z1601 96),Z5231,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R (R Z6120 u71 71) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3181,(R Z6899 u71 71),Z3181,Z3181⟩⟩,⟨⟨Z920,Z4739,(R Z7612 u83 83),Z920⟩,⟨(R u99 Z1850 99),Z5414,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2645,Z6326,Z2645,Z2645⟩,⟨Z3413,Z7023,Z3413,Z3413⟩⟩,⟨⟨(R u96 Z1232 96),Z4905,Z7815,(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z5592,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2811,Z6563,Z2811,Z2811⟩,⟨Z3620,(R Z7133 u71 71),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z293,Z3859,(R (R Z7328 u75 75) u83 83),Z293⟩,⟨(R u21 Z1475 21),Z5110,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2287 112),(R Z5955 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3044,(R Z6796 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4259,(R Z7490 u83 83),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z5260,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R Z6168 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3260,(R Z6926 u75 75),Z3260,Z3260⟩⟩,⟨⟨Z1005,Z4769,Z7695,Z1005⟩,⟨(R Z1918 u97 97),Z5514,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2677 u115 115),Z6388,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3446,(R (R Z7052 u71 71) u74 74),Z3446,Z3446⟩⟩,⟨⟨Z1293,Z4932,Z1293,Z1293⟩,⟨Z2112,Z5683,Z2112,Z2112⟩,⟨(R Z2864 u54 54),Z6630,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3675,(R Z7161 u71 71),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z366,Z3880,(R Z7373 u75 75),Z366⟩,⟨(R Z1516 u85 85),Z5145,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2328,(R Z6026 u68 68),Z2328,Z2328⟩,⟨Z3103,(R Z6836 u68 68),Z3103,Z3103⟩⟩,⟨⟨Z721,Z4407,Z7527,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5298,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2472 112),(R Z6224 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3321,Z6956,Z3321,Z3321⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4817,Z7732,(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1955,Z5539,Z1955,Z1955⟩,⟨(R u113 Z2724 113),(R Z6438 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3500,(R Z7078 u71 71),Z3500,Z3500⟩⟩,⟨⟨Z1338,Z4980,Z1338,Z1338⟩,⟨Z2156,Z5712,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z6698,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3724,(R Z7209 u74 74),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z518,Z4039,Z7407,Z518⟩,⟨(R u96 Z1556 96),Z5190,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,Z6076,Z2348,Z2348⟩,⟨Z3141,(R Z6867 u68 68),Z3141,Z3141⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z4627,(R Z7582 u83 83),(R (R Z775 u71 71) u75 75)⟩,⟨(R u99 Z1796 99),Z5339,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6278 u75 75),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3355,Z6991,Z3355,Z3355⟩⟩,⟨⟨Z1167,Z4857,Z7763,Z1167⟩,⟨(R Z2002 u35 35),Z5568,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u118 Z2780 118),Z6528,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3553,(R (R Z7101 u71 71) u83 83),Z3553,Z3553⟩⟩,⟨⟨Z1379,Z5050,Z1379,Z1379⟩,⟨Z2205,Z5770,Z2205,Z2205⟩,⟨Z2978,(R Z6729 u68 68),Z2978,Z2978⟩,⟨Z3771,(R Z7251 u74 74),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3832,(R Z7305 u75 75),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1445 96),Z5077,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z5870,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6758 u68 68) u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4191,Z7464,(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1605 96),Z5240,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R Z6132 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u118 Z3193 118),(R Z6906 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z941,Z4744,(R Z7620 u83 83),Z941⟩,⟨(R Z1870 u68 68),Z5423,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6342,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3420,Z7034,Z3420,Z3420⟩⟩,⟨⟨(R u96 Z1242 96),Z4912,Z7821,(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),Z5618,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2821,Z6602,Z2821,Z2821⟩,⟨Z3637,(R Z7145 u71 71),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3864,(R Z7345 u75 75),(R (R Z298 u66 66) u69 69)⟩,⟨Z1482,Z5124,Z1482,Z1482⟩,⟨Z2305,(R (R Z5966 u68 68) u75 75),Z2305,Z2305⟩,⟨(R Z3050 u115 115),(R Z6805 u68 68),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z671,Z4291,(R Z7499 u83 83),Z671⟩,⟨(R u96 Z1647 96),Z5264,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),(R Z6180 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6935,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z4777,Z7708,(R (R Z1036 u68 68) u83 83)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5524,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2681,Z6398,Z2681,Z2681⟩,⟨Z3455,(R (R Z7058 u71 71) u75 75),Z3455,Z3455⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z4939,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5690,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u118 Z2869 118),Z6642,(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3684,(R Z7170 u71 71),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z3886,(R Z7377 u75 75),(R (R Z400 u68 68) u71 71)⟩,⟨(R u32 Z1521 32),Z5157,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2333,(R Z6034 u74 74),Z2333,Z2333⟩,⟨Z3108,(R Z6842 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z736,Z4443,Z7542,Z736⟩,⟨Z1723,Z5306,Z1723,Z1723⟩,⟨(R u112 Z2476 112),(R Z6234 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3325,(R Z6963 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u21 Z1098 21),Z4825,Z7745,(R u21 Z1098 21)⟩,⟨Z1959,Z5544,Z1959,Z1959⟩,⟨(R u118 Z2768 118),(R Z6448 u83 83),(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3506,(R Z7084 u71 71),Z3506,Z3506⟩⟩,⟨⟨(R Z1356 u74 74),Z4989,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2165,Z5743,Z2165,Z2165⟩,⟨Z2942,Z6710,Z2942,Z2942⟩,⟨Z3741,(R (R Z7221 u74 74) u83 83),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z4055,(R Z7421 u83 83),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),Z5197,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z6088,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3147,(R Z6872 u68 68),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4683,(R Z7589 u83 83),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5368,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z6286 u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3375,Z6997,Z3375,Z3375⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4869,Z7797,(R (R Z1198 u71 71) u85 85)⟩,⟨(R u99 Z2015 99),Z5573,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u118 Z2784 118),Z6540,(R u118 Z2784 118),(R u118 Z2784 118)⟩,⟨Z3560,(R (R Z7106 u71 71) u83 83),Z3560,Z3560⟩⟩,⟨⟨Z1390,Z5058,Z1390,Z1390⟩,⟨(R Z2214 u35 35),Z5810,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2984,(R (R (R Z6735 u68 68) u71 71) u83 83),Z2984,Z2984⟩,⟨Z3794,(R Z7266 u74 74),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z3849,(R Z7310 u75 75),Z263⟩,⟨(R u96 Z1452 96),Z5095,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R Z5883 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3026,(R (R Z6772 u68 68) u75 75),Z3026,Z3026⟩⟩,⟨⟨Z628,Z4219,Z7468,Z628⟩,⟨(R u32 Z1628 32),Z5250,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),(R Z6146 u71 71),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3223,(R Z6913 u74 74),Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4754,(R Z7629 u83 83),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1885,Z5453,Z1885,Z1885⟩,⟨Z2668,Z6358,Z2668,Z2668⟩,⟨Z3430,(R (R Z7042 u71 71) u74 74),Z3430,Z3430⟩⟩,⟨⟨Z1254,Z4921,Z7838,Z1254⟩,⟨(R u112 Z2074 112),Z5646,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2833,Z6614,Z2833,Z2833⟩,⟨Z3656,(R Z7150 u71 71),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z310,Z3872,(R Z7355 u75 75),Z310⟩,⟨(R u21 Z1486 21),Z5133,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2312,(R Z5998 u68 68),Z2312,Z2312⟩,⟨Z3055,(R (R Z6814 u68 68) u83 83),Z3055,Z3055⟩⟩,⟨⟨Z679,Z4347,Z7515,Z679⟩,⟨(R u96 Z1651 96),Z5272,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2456 48),(R Z6194 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6942,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4799,Z7712,(R (R Z1040 u68 68) u83 83)⟩,⟨Z1942,Z5528,Z1942,Z1942⟩,⟨(R u49 Z2698 49),(R Z6418 u83 83),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3465,(R (R Z7065 u71 71) u75 75),Z3465,Z3465⟩⟩,⟨⟨Z1317,Z4957,Z1317,Z1317⟩,⟨Z2136,Z5700,Z2136,Z2136⟩,⟨(R u118 Z2878 118),Z6652,(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z3703,(R (R Z7181 u74 74) u75 75),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),Z3987,(R Z7392 u75 75),(R Z405 u68 68)⟩,⟨(R u32 Z1531 32),Z5173,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z6048,Z2338,Z2338⟩,⟨Z3120,(R Z6856 u68 68),Z3120,Z3120⟩⟩,⟨⟨Z740,Z4511,Z7548,Z740⟩,⟨Z1749,Z5328,Z1749,Z1749⟩,⟨(R u112 Z2480 112),(R Z6250 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3331,(R Z6968 u83 83),Z3331,Z3331⟩⟩,⟨⟨(R Z1121 u54 54),Z4833,Z7750,(R Z1121 u54 54)⟩,⟨(R u118 Z1969 118),Z5550,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2772 118),Z6504,(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3519,(R Z7089 u71 71),Z3519,Z3519⟩⟩,⟨⟨Z1360,Z5007,Z1360,Z1360⟩,⟨(R Z2184 u74 74),Z5747,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2962,(R Z6717 u68 68),Z2962,Z2962⟩,⟨Z3760,(R Z7238 u74 74),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z568,Z4075,Z7437,Z568⟩,⟨(R u32 Z1576 32),Z5207,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z6098,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3153,(R (R Z6888 u71 71) u83 83),Z3153,Z3153⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4707,(R Z7595 u83 83),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1833,Z5394,Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6294,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3390,Z7010,Z3390,Z3390⟩⟩,⟨⟨(R u32 Z1209 32),Z4882,Z7802,(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z5578,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2789,Z6544,Z2789,Z2789⟩,⟨Z3579,(R Z7122 u71 71),Z3579,Z3579⟩⟩,⟨⟨(R (R Z1410 u75 75) u83 83),Z5062,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨(R u99 Z2223 99),Z5834,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2989,(R (R Z6741 u68 68) u71 71),Z2989,Z2989⟩,⟨Z3800,(R Z7271 u74 74),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3825,(R Z7289 u74 74),Z158⟩,⟨(R u32 Z1425 32),Z5067,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z5857,Z2242,Z2242⟩,⟨Z2997,(R (R Z6747 u68 68) u71 71),Z2997,Z2997⟩⟩,⟨⟨Z588,Z4139,Z7447,Z588⟩,⟨(R u32 Z1582 32),Z5224,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),(R Z6110 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3165,(R Z6895 u71 71),Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4735,(R Z7609 u83 83),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1845 99),Z5401,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2557 113),Z6318,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3397,Z7018,Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1219 32),Z4900,Z7812,(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z5584,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2802,Z6560,Z2802,Z2802⟩,⟨Z3617,(R Z7129 u71 71),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3855,(R (R Z7322 u75 75) u83 83),(R (R Z272 u2 2) u5 5)⟩,⟨(R u21 Z1471 21),Z5106,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2281 112),Z5951,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3035,(R Z6787 u68 68),Z3035,Z3035⟩⟩,⟨⟨Z647,Z4239,Z7484,Z647⟩,⟨(R u32 Z1638 32),Z5257,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),(R Z6162 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3248,(R Z6921 u75 75),Z3248,Z3248⟩⟩,⟨⟨Z995,Z4763,Z7690,Z995⟩,⟨Z1899,Z5487,Z1899,Z1899⟩,⟨Z2674,Z6376,Z2674,Z2674⟩,⟨Z3437,(R (R Z7049 u71 71) u74 74),Z3437,Z3437⟩⟩,⟨⟨Z1281,Z4929,Z7851,Z1281⟩,⟨(R (R Z2108 u9 9) u57 57),Z5671,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2839 u115 115),Z6624,(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3671,(R Z7156 u71 71),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z353,Z3877,(R Z7361 u75 75),Z353⟩,⟨(R Z1513 u85 85),Z5141,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2319,(R Z6018 u68 68),Z2319,Z2319⟩,⟨Z3086,(R Z6832 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z706,Z4387,Z7523,Z706⟩,⟨(R u96 Z1656 96),Z5289,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),(R Z6210 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3318,Z6952,Z3318,Z3318⟩⟩,⟨⟨(R u21 Z1057 21),Z4814,Z7727,(R u21 Z1057 21)⟩,⟨Z1951,Z5536,Z1951,Z1951⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6428 u83 83),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3495,(R Z7072 u71 71),Z3495,Z3495⟩⟩,⟨⟨Z1330,Z4971,Z1330,Z1330⟩,⟨Z2146,Z5705,Z2146,Z2146⟩,⟨(R u113 Z2928 113),Z6692,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3716,(R Z7204 u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z4023,Z7400,(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),Z5184,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2343,Z6062,Z2343,Z2343⟩,⟨Z3132,(R Z6862 u68 68),Z3132,Z3132⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z4579,Z7563,(R (R Z771 u71 71) u75 75)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5336,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2485 112),(R Z6268 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3351,Z6988,Z3351,Z3351⟩⟩,⟨⟨(R u21 Z1160 21),Z4850,Z7756,(R u21 Z1160 21)⟩,⟨Z1997,Z5564,Z1997,Z1997⟩,⟨(R u118 Z2777 118),Z6522,(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3528,(R (R Z7097 u71 71) u83 83),Z3528,Z3528⟩⟩,⟨⟨Z1375,Z5030,Z1375,Z1375⟩,⟨Z2189,Z5764,Z2189,Z2189⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6724 u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3765,(R Z7245 u74 74),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3829,(R Z7296 u75 75),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1432 32),Z5071,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),Z5866,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3006,(R (R Z6754 u68 68) u74 74),Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u75 75),Z4179,Z7452,(R (R (R Z613 u68 68) u74 74) u75 75)⟩,⟨(R u96 Z1602 96),Z5234,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),(R Z6126 u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3182 u54 54),(R (R Z6901 u74 74) u75 75),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4740,(R Z7614 u83 83),(R (R Z932 u66 66) u81 81)⟩,⟨(R u99 Z1852 99),Z5416,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2646,Z6334,Z2646,Z2646⟩,⟨Z3415,Z7025,Z3415,Z3415⟩⟩,⟨⟨(R u96 Z1236 96),Z4907,Z7816,(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),Z5597,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2813 u51 51),Z6564,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3632,(R Z7134 u71 71),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3860,(R (R Z7330 u75 75) u83 83),(R (R Z294 u66 66) u69 69)⟩,⟨Z1476,Z5116,Z1476,Z1476⟩,⟨Z2295,(R (R Z5958 u68 68) u71 71),Z2295,Z2295⟩,⟨(R Z3046 u115 115),(R Z6798 u68 68),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z668 u69 69),Z4275,(R Z7491 u83 83),(R Z668 u69 69)⟩,⟨(R u96 Z1644 96),Z5261,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),(R (R Z6170 u74 74) u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3261,(R Z6929 u75 75),Z3261,Z3261⟩⟩,⟨⟨Z1014,Z4772,Z7696,Z1014⟩,⟨(R (R Z1919 u69 69) u97 97),Z5520,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2678 u115 115),Z6390,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3451,(R (R Z7053 u71 71) u75 75),Z3451,Z3451⟩⟩,⟨⟨(R Z1302 u81 81),Z4936,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2115,Z5684,Z2115,Z2115⟩,⟨Z2865,Z6632,Z2865,Z2865⟩,⟨Z3677,(R Z7167 u71 71),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z377,Z3881,(R Z7374 u75 75),Z377⟩,⟨(R Z1517 u85 85),Z5146,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2329,(R Z6029 u71 71),Z2329,Z2329⟩,⟨Z3104,(R Z6838 u68 68),Z3104,Z3104⟩⟩,⟨⟨(R Z723 u74 74),Z4411,Z7529,(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5303,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2473 112),(R Z6226 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3322,Z6957,Z3322,Z3322⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4819,Z7741,(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u118 Z1956 118),Z5540,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2762 118),(R Z6440 u83 83),(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3501,(R Z7079 u71 71),Z3501,Z3501⟩⟩,⟨⟨Z1342,Z4984,Z1342,Z1342⟩,⟨Z2159,Z5720,Z2159,Z2159⟩,⟨(R u113 Z2936 113),Z6700,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3733,(R (R Z7217 u74 74) u83 83),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z519,Z4043,(R Z7412 u83 83),Z519⟩,⟨(R u96 Z1557 96),Z5193,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z6078,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3143,(R Z6868 u68 68),Z3143,Z3143⟩⟩,⟨⟨Z777,Z4647,(R Z7584 u83 83),Z777⟩,⟨(R u99 (R u67 Z1798 67) 99),Z5345,(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u113 Z2507 113),(R Z6280 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,Z6993,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z4858,Z7764,(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u99 Z2004 99),Z5569,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u118 Z2781 118),Z6530,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3555,(R (R Z7103 u71 71) u83 83),Z3555,Z3555⟩⟩,⟨⟨Z1380,Z5053,Z1380,Z1380⟩,⟨Z2208,Z5785,Z2208,Z2208⟩,⟨Z2979,(R (R (R Z6731 u68 68) u71 71) u74 74),Z2979,Z2979⟩,⟨Z3773,(R Z7253 u74 74),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨Z247,Z3842,(R Z7306 u75 75),Z247⟩,⟨(R u96 Z1446 96),Z5083,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z5872,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6761 u68 68) u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4199,Z7465,Z618⟩,⟨(R u96 Z1606 96),Z5241,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),(R Z6138 u71 71),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3207,(R Z6907 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4745,(R Z7622 u83 83),(R (R Z958 u17 17) u51 51)⟩,⟨Z1871,Z5427,Z1871,Z1871⟩,⟨(R (R Z2651 u50 50) u51 51),Z6344,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3424,(R (R (R Z7037 u71 71) u74 74) u75 75),Z3424,Z3424⟩⟩,⟨⟨(R u96 Z1244 96),Z4915,Z7827,(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),Z5635,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2822,Z6604,Z2822,Z2822⟩,⟨Z3639,(R Z7146 u71 71),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3866,(R Z7349 u75 75),(R Z299 u66 66)⟩,⟨(R u21 Z1483 21),Z5125,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2308,(R Z5970 u68 68),Z2308,Z2308⟩,⟨(R Z3051 u115 115),(R (R Z6807 u68 68) u83 83),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z676,Z4299,(R Z7500 u83 83),Z676⟩,⟨(R u96 Z1648 96),Z5265,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),(R (R Z6182 u74 74) u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6936,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1037 u83 83),Z4779,Z7709,(R Z1037 u83 83)⟩,⟨Z1924,Z5525,Z1924,Z1924⟩,⟨(R u49 Z2692 49),Z6400,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3456,(R (R Z7060 u71 71) u75 75),Z3456,Z3456⟩⟩,⟨⟨Z1307,Z4940,Z1307,Z1307⟩,⟨(R (R Z2133 u73 73) u97 97),Z5692,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u118 Z2870 118),Z6644,(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3697,(R Z7171 u71 71),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z3975,(R Z7380 u75 75),(R (R Z401 u68 68) u71 71)⟩,⟨(R u32 Z1522 32),Z5158,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2334,(R Z6038 u75 75),Z2334,Z2334⟩,⟨Z3109,(R Z6844 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z737,Z4459,Z7543,Z737⟩,⟨(R (R Z1735 u2 2) u50 50),Z5309,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2477 112),(R Z6238 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3326,(R Z6964 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u21 Z1100 21),Z4827,Z7746,(R u21 Z1100 21)⟩,⟨(R u118 Z1960 118),Z5547,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2769 118),Z6494,(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3514,(R Z7085 u71 71),Z3514,Z3514⟩⟩,⟨⟨(R Z1357 u74 74),Z4993,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2167,Z5744,Z2167,Z2167⟩,⟨Z2946,Z6712,Z2946,Z2946⟩,⟨Z3756,(R (R Z7223 u74 74) u83 83),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z4059,(R Z7422 u83 83),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z5202,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),Z6090,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3150,(R Z6880 u68 68),Z3150,Z3150⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4687,(R Z7590 u83 83),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,Z5374,Z1818,Z1818⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6288 u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3384,Z6998,Z3384,Z3384⟩⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z4875,Z7799,(R (R Z1199 u71 71) u83 83)⟩,⟨(R u99 Z2020 99),Z5574,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R u118 Z2785 118),Z6541,(R u118 Z2785 118),(R u118 Z2785 118)⟩,⟨Z3561,(R Z7118 u71 71),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1407 u75 75) u83 83),Z5059,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R Z2215 u35 35),Z5825,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2985,(R (R Z6737 u68 68) u71 71),Z2985,Z2985⟩,⟨Z3795,(R Z7268 u74 74),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨Z267,Z3850,(R Z7312 u75 75),Z267⟩,⟨(R u96 Z1456 96),Z5097,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),Z5895,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3028,(R (R Z6773 u68 68) u75 75),Z3028,Z3028⟩⟩,⟨⟨Z634,Z4223,Z7470,Z634⟩,⟨(R u32 Z1629 32),Z5252,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R Z6154 u71 71),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3228,(R Z6914 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z989,Z4755,(R Z7630 u83 83),Z989⟩,⟨(R Z1893 u5 5),Z5459,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2670,Z6362,Z2670,Z2670⟩,⟨Z3432,(R (R Z7043 u71 71) u74 74),Z3432,Z3432⟩⟩,⟨⟨Z1255,Z4923,Z7839,Z1255⟩,⟨(R u112 Z2076 112),Z5658,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2834 u115 115),Z6616,(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3658,(R Z7151 u71 71),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z320,Z3873,(R Z7356 u75 75),Z320⟩,⟨Z1499,Z5137,Z1499,Z1499⟩,⟨Z2313,(R Z6002 u68 68),Z2313,Z2313⟩,⟨Z3075,(R (R Z6815 u68 68) u83 83),Z3075,Z3075⟩⟩,⟨⟨Z680,Z4371,Z7516,Z680⟩,⟨(R u96 Z1652 96),Z5277,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),(R Z6201 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6946 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1041 u68 68),Z4805,Z7714,(R Z1041 u68 68)⟩,⟨(R Z1945 u54 54),Z5529,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6420 u83 83),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3488,(R (R Z7066 u71 71) u75 75),Z3488,Z3488⟩⟩,⟨⟨Z1322,Z4960,Z1322,Z1322⟩,⟨Z2138,Z5701,Z2138,Z2138⟩,⟨Z2891,Z6660,Z2891,Z2891⟩,⟨Z3704,(R (R Z7185 u74 74) u75 75),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z471,Z3995,(R Z7393 u75 75),Z471⟩,⟨(R u32 Z1532 32),Z5175,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,(R Z6050 u83 83),Z2339,Z2339⟩,⟨Z3121,(R Z6857 u68 68),Z3121,Z3121⟩⟩,⟨⟨Z742,Z4535,Z7553,Z742⟩,⟨Z1750,Z5330,Z1750,Z1750⟩,⟨(R u112 Z2481 112),(R Z6252 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3333,(R Z6969 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R u118 Z1134 118),Z4841,Z7751,(R u118 Z1134 118)⟩,⟨Z1972,Z5559,Z1972,Z1972⟩,⟨(R u118 Z2773 118),Z6506,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3521,(R Z7091 u71 71),Z3521,Z3521⟩⟩,⟨⟨Z1362,Z5010,Z1362,Z1362⟩,⟨(R Z2185 u74 74),Z5748,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2965,(R (R Z6718 u68 68) u83 83),Z2965,Z2965⟩,⟨Z3761,(R Z7240 u74 74),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z573,Z4099,Z7440,Z573⟩,⟨(R u32 Z1578 32),Z5211,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),Z6100,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3155,(R Z6890 u71 71),Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4711,(R Z7596 u83 83),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1834,Z5396,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6298 u83 83),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3392,Z7012,Z3392,Z3392⟩⟩,⟨⟨(R u32 Z1210 32),Z4884,Z7804,(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z5579,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2795,Z6548,Z2795,Z2795⟩,⟨Z3613,(R Z7124 u71 71),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1411 u75 75) u83 83),Z5063,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u99 Z2226 99),Z5836,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z2991,(R (R Z6742 u68 68) u71 71),Z2991,Z2991⟩,⟨Z3820,(R Z7272 u74 74),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3826,(R Z7290 u74 74),Z159⟩,⟨(R u32 Z1426 32),Z5068,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),Z5859,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2998,(R (R Z6750 u68 68) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z590,Z4147,Z7449,Z590⟩,⟨(R u96 Z1599 96),Z5227,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),(R Z6116 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3179 u54 54),(R Z6897 u71 71),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4736,(R Z7610 u83 83),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1846 99),Z5405,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2558 113),Z6322,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3399,Z7019,Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1221 32),Z4903,Z7813,(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z5585,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2807,Z6561,Z2807,Z2807⟩,⟨Z3618,(R Z7130 u71 71),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z287,Z3856,(R (R Z7324 u75 75) u83 83),Z287⟩,⟨Z1472,Z5107,Z1472,Z1472⟩,⟨(R u112 Z2285 112),(R Z5953 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3037,(R (R Z6793 u68 68) u83 83),Z3037,Z3037⟩⟩,⟨⟨Z654,Z4243,Z7486,Z654⟩,⟨(R u32 Z1640 32),Z5258,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),(R Z6164 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3258,(R Z6922 u75 75),Z3258,Z3258⟩⟩,⟨⟨Z997,Z4767,Z7691,Z997⟩,⟨Z1905,Z5499,Z1905,Z1905⟩,⟨(R Z2675 u115 115),Z6378,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3439,(R (R Z7050 u71 71) u74 74),Z3439,Z3439⟩⟩,⟨⟨Z1284,Z4930,Z1284,Z1284⟩,⟨(R (R Z2109 u9 9) u57 57),Z5679,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2840,Z6626,Z2840,Z2840⟩,⟨Z3672,(R Z7159 u71 71),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z354,Z3878,(R Z7370 u75 75),Z354⟩,⟨(R Z1514 u85 85),Z5143,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2326,(R Z6022 u68 68),Z2326,Z2326⟩,⟨Z3099,(R Z6833 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R Z719 u74 74),Z4391,Z7524,(R Z719 u74 74)⟩,⟨(R u96 Z1657 96),Z5291,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2468 48),(R Z6220 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3319,Z6953,Z3319,Z3319⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4815,Z7728,(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u118 Z1953 118),Z5537,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2718 113),(R Z6434 u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3496,(R Z7074 u71 71),Z3496,Z3496⟩⟩,⟨⟨Z1335,Z4978,Z1335,Z1335⟩,⟨Z2150,Z5706,Z2150,Z2150⟩,⟨(R u113 Z2930 113),Z6694,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3719,(R Z7207 u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z4027,Z7401,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),Z5185,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2344,Z6070,Z2344,Z2344⟩,⟨Z3133,(R Z6863 u68 68),Z3133,Z3133⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z4587,Z7566,(R (R Z772 u71 71) u75 75)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5337,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2487 112),(R Z6270 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3352,Z6989,Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1161 21),Z4852,Z7757,(R u21 Z1161 21)⟩,⟨(R Z1998 u35 35),Z5565,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u118 Z2778 118),Z6524,(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3531,(R (R Z7099 u71 71) u83 83),Z3531,Z3531⟩⟩,⟨⟨Z1376,Z5039,Z1376,Z1376⟩,⟨Z2193,Z5765,Z2193,Z2193⟩,⟨Z2973,(R Z6725 u68 68),Z2973,Z2973⟩,⟨Z3767,(R Z7249 u74 74),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3830,(R Z7299 u75 75),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1440 96),Z5072,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z5867,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3009,(R (R Z6756 u68 68) u74 74),Z3009,Z3009⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4183,Z7461,(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1603 96),Z5235,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R Z6128 u71 71),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3184 u54 54),(R Z6903 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4742,(R Z7615 u83 83),(R (R Z933 u66 66) u81 81)⟩,⟨Z1856,Z5417,Z1856,Z1856⟩,⟨Z2647,Z6338,Z2647,Z2647⟩,⟨Z3417,Z7026,Z3417,Z3417⟩⟩,⟨⟨(R u96 Z1238 96),Z4909,Z7817,(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),Z5601,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2815,Z6566,Z2815,Z2815⟩,⟨Z3633,(R Z7135 u71 71),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3861,(R (R Z7331 u75 75) u83 83),(R (R Z295 u66 66) u69 69)⟩,⟨(R u21 Z1480 21),Z5120,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2302,(R (R Z5960 u68 68) u71 71),Z2302,Z2302⟩,⟨(R Z3047 u115 115),(R Z6799 u68 68),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4279,(R Z7493 u83 83),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z5262,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R Z6174 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3262,(R Z6930 u75 75),Z3262,Z3262⟩⟩,⟨⟨Z1015,Z4773,Z7705,Z1015⟩,⟨(R (R Z1920 u69 69) u97 97),Z5521,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2679 u115 115),Z6392,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3452,(R (R (R Z7055 u71 71) u75 75) u83 83),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z4937,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2121,Z5686,Z2121,Z2121⟩,⟨(R Z2866 u54 54),Z6638,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3679,(R Z7168 u71 71),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z378,Z3884,(R Z7375 u75 75),Z378⟩,⟨(R Z1518 u85 85),Z5147,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2330,(R Z6030 u71 71),Z2330,Z2330⟩,⟨Z3105,(R Z6840 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z724,Z4415,Z7539,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5304,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2474 112),(R Z6228 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3323,Z6958,Z3323,Z3323⟩⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4822,Z7742,(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1957,Z5541,Z1957,Z1957⟩,⟨(R u118 Z2763 118),(R Z6444 u83 83),(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3503,(R Z7081 u71 71),Z3503,Z3503⟩⟩,⟨⟨(R Z1354 u74 74),Z4985,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2162,Z5727,Z2162,Z2162⟩,⟨(R u113 Z2937 113),Z6704,(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3735,(R (R Z7219 u74 74) u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z522,Z4047,(R Z7415 u83 83),Z522⟩,⟨(R u96 Z1558 96),Z5194,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z6080,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3145,(R Z6870 u68 68),Z3145,Z3145⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4671,(R Z7586 u83 83),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u99 (R u67 Z1800 67) 99),Z5357,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u113 Z2508 113),(R Z6282 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,Z6994,Z3359,Z3359⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4863,Z7765,(R (R Z1196 u83 83) u85 85)⟩,⟨(R u99 Z2009 99),Z5570,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R u118 Z2782 118),Z6532,(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3557,(R (R Z7104 u71 71) u83 83),Z3557,Z3557⟩⟩,⟨⟨Z1383,Z5056,Z1383,Z1383⟩,⟨(R Z2211 u35 35),Z5787,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2982,(R (R (R Z6732 u68 68) u71 71) u75 75),Z2982,Z2982⟩,⟨Z3774,(R Z7255 u74 74),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z3847,(R (R Z7307 u75 75) u83 83),Z261⟩,⟨(R u96 Z1450 96),Z5089,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z5875 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6769 u68 68) u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4207,Z7466,Z621⟩,⟨(R u96 Z1607 96),Z5242,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),(R Z6142 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3211,(R Z6909 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4746,(R Z7627 u83 83),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1873,Z5430,Z1873,Z1873⟩,⟨(R (R Z2652 u50 50) u51 51),Z6346,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3427,(R (R Z7039 u71 71) u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u96 Z1245 96),Z4916,Z7828,(R u96 Z1245 96)⟩,⟨(R u112 Z2071 112),Z5636,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2823,Z6606,Z2823,Z2823⟩,⟨Z3641,(R Z7148 u71 71),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z308,Z3868,(R Z7352 u75 75),Z308⟩,⟨(R u21 Z1484 21),Z5127,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2310,(R Z5974 u68 68),Z2310,Z2310⟩,⟨Z3052,(R (R Z6810 u68 68) u83 83),Z3052,Z3052⟩⟩,⟨⟨Z677,Z4303,Z7512,Z677⟩,⟨(R u96 Z1649 96),Z5266,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),(R (R Z6184 u74 74) u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6939,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z4785,Z7710,(R (R Z1038 u68 68) u83 83)⟩,⟨Z1931,Z5526,Z1931,Z1931⟩,⟨(R u49 Z2693 49),(R Z6408 u83 83),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3460,(R (R Z7062 u71 71) u75 75),Z3460,Z3460⟩⟩,⟨⟨Z1315,Z4946,Z1315,Z1315⟩,⟨(R (R Z2134 u73 73) u97 97),Z5694,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2872,Z6648,Z2872,Z2872⟩,⟨Z3699,(R (R Z7178 u74 74) u75 75),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z403 u71 71),Z3979,(R Z7384 u75 75),(R Z403 u71 71)⟩,⟨(R u32 Z1523 32),Z5160,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2335,Z6042,Z2335,Z2335⟩,⟨Z3115,(R Z6845 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z738,Z4491,Z7544,Z738⟩,⟨(R (R Z1736 u2 2) u50 50),Z5312,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2478 112),(R (R Z6242 u75 75) u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3327,(R Z6965 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R u21 Z1101 21),Z4831,Z7747,(R u21 Z1101 21)⟩,⟨(R u118 Z1962 118),Z5548,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2770 118),Z6496,(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3515,(R Z7087 u71 71),Z3515,Z3515⟩⟩,⟨⟨(R Z1358 u74 74),Z4998,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2170,Z5745,Z2170,Z2170⟩,⟨Z2958,(R (R Z6714 u68 68) u74 74),Z2958,Z2958⟩,⟨Z3758,(R (R Z7224 u74 74) u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z4067,Z7434,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z5203,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z6092,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3151,(R (R Z6884 u71 71) u74 74),Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4691,(R Z7593 u83 83),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1830,Z5381,Z1830,Z1830⟩,⟨(R u113 Z2550 113),(R Z6290 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,Z6999,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z4876,Z7800,(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R Z2027 u71 71),Z5576,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R u118 Z2786 118),Z6542,(R u118 Z2786 118),(R u118 Z2786 118)⟩,⟨Z3563,(R Z7120 u71 71),Z3563,Z3563⟩⟩,⟨⟨(R Z1408 u83 83),Z5060,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u99 Z2217 99),Z5827,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2986,(R (R Z6738 u68 68) u71 71),Z2986,Z2986⟩,⟨Z3797,(R Z7269 u74 74),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3852,(R Z7316 u75 75),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1457 96),Z5100,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),Z5923,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3029,(R Z6783 u68 68),Z3029,Z3029⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4227,Z7471,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1632 32),Z5253,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),(R Z6156 u71 71),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3234,(R Z6915 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z991,Z4757,(R Z7631 u83 83),Z991⟩,⟨(R Z1894 u5 5),Z5463,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2671,Z6364,Z2671,Z2671⟩,⟨Z3433,(R (R Z7045 u71 71) u74 74),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4924,Z7840,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z5660,Z2083,Z2083⟩,⟨(R Z2835 u115 115),Z6618,(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3665,(R Z7152 u71 71),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3874,(R Z7358 u75 75),(R (R Z321 u3 3) u5 5)⟩,⟨Z1505,Z5138,Z1505,Z1505⟩,⟨Z2314,(R Z6006 u68 68),Z2314,Z2314⟩,⟨Z3077,(R (R Z6817 u68 68) u83 83),Z3077,Z3077⟩⟩,⟨⟨Z694,Z4375,Z7518,Z694⟩,⟨(R u96 Z1653 96),Z5280,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2458 48),(R Z6202 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6948,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u21 Z1044 21),Z4806,Z7715,(R u21 Z1044 21)⟩,⟨(R Z1947 u54 54),Z5530,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u49 (R u21 Z2700 21) 49),(R Z6422 u83 83),(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩,⟨Z3489,(R Z7068 u71 71),Z3489,Z3489⟩⟩,⟨⟨Z1324,Z4961,Z1324,Z1324⟩,⟨Z2141,Z5702,Z2141,Z2141⟩,⟨(R u113 Z2921 113),Z6664,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3706,(R Z7192 u74 74),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z472,Z3999,(R Z7394 u75 75),Z472⟩,⟨(R u32 Z1533 32),Z5176,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z6057,Z2340,Z2340⟩,⟨(R Z3126 u57 57),(R Z6859 u68 68),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z747,Z4551,Z7554,Z747⟩,⟨Z1752,Z5332,Z1752,Z1752⟩,⟨(R u112 Z2482 112),(R Z6254 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3335,Z6982,Z3335,Z3335⟩⟩,⟨⟨(R u118 Z1140 118),Z4843,Z7752,(R u118 Z1140 118)⟩,⟨Z1977,Z5561,Z1977,Z1977⟩,⟨(R u118 Z2774 118),Z6508,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3522,(R Z7092 u71 71),Z3522,Z3522⟩⟩,⟨⟨Z1369,Z5011,Z1369,Z1369⟩,⟨(R Z2186 u74 74),Z5750,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6720 u68 68),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3762,(R Z7241 u74 74),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z579,Z4111,Z7442,Z579⟩,⟨(R u32 Z1579 32),Z5213,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R (R Z6102 u71 71) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3156,(R Z6891 u71 71),Z3156,Z3156⟩⟩,⟨⟨Z883,Z4727,(R Z7605 u83 83),Z883⟩,⟨(R Z1839 u35 35),Z5398,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6306,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3393,Z7013,Z3393,Z3393⟩⟩,⟨⟨(R u32 Z1215 32),Z4895,Z7805,(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),Z5580,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2796,Z6554,Z2796,Z2796⟩,⟨Z3614,(R Z7125 u71 71),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1412 u75 75) u83 83),Z5064,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R u99 Z2229 99),Z5837,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2993,(R (R Z6744 u68 68) u71 71),Z2993,Z2993⟩,⟨Z3821,(R Z7274 u74 74),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3827,(R Z7293 u75 75),Z160⟩,⟨(R u32 Z1430 32),Z5069,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),Z5863,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2999,(R (R (R Z6751 u68 68) u74 74) u83 83),Z2999,Z2999⟩⟩,⟨⟨Z591,Z4167,Z7450,Z591⟩,⟨(R u96 Z1600 96),Z5230,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),(R (R Z6118 u71 71) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3180 u54 54),(R Z6898 u71 71),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4737,(R Z7611 u83 83),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1847 99),Z5412,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2628,Z6324,Z2628,Z2628⟩,⟨Z3412,Z7020,Z3412,Z3412⟩⟩,⟨⟨(R u96 Z1229 96),Z4904,Z7814,(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z5586,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2810 u51 51),Z6562,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3619,(R Z7131 u71 71),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z289,Z3857,(R (R Z7325 u75 75) u83 83),Z289⟩,⟨(R u21 Z1474 21),Z5108,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2286 112),(R Z5954 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3041,(R Z6795 u68 68),Z3041,Z3041⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4251,Z7488,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),Z5259,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R Z6166 u71 71),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3259,(R Z6925 u75 75),Z3259,Z3259⟩⟩,⟨⟨Z999,Z4768,Z7693,Z999⟩,⟨Z1911,Z5502,Z1911,Z1911⟩,⟨(R Z2676 u115 115),Z6380,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3445,(R (R Z7051 u71 71) u74 74),Z3445,Z3445⟩⟩,⟨⟨Z1287,Z4931,Z1287,Z1287⟩,⟨Z2110,Z5681,Z2110,Z2110⟩,⟨(R Z2862 u54 54),Z6628,(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3674,(R Z7160 u71 71),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z360,Z3879,(R Z7371 u75 75),Z360⟩,⟨Z1515,Z5144,Z1515,Z1515⟩,⟨Z2327,(R Z6024 u68 68),Z2327,Z2327⟩,⟨Z3101,(R Z6835 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R Z720 u74 74),Z4399,Z7525,(R Z720 u74 74)⟩,⟨(R u96 Z1658 96),Z5293,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),(R Z6222 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3320,Z6955,Z3320,Z3320⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4816,Z7729,(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1954,Z5538,Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R Z6436 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3498,(R Z7075 u71 71),Z3498,Z3498⟩⟩,⟨⟨Z1337,Z4979,Z1337,Z1337⟩,⟨Z2153,Z5707,Z2153,Z2153⟩,⟨(R u113 Z2933 113),Z6696,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3721,(R Z7208 u74 74),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z4035,Z7403,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1549 96),Z5186,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2345,Z6074,Z2345,Z2345⟩,⟨Z3137,(R Z6865 u68 68),Z3137,Z3137⟩⟩,⟨⟨(R Z774 u71 71),Z4619,(R Z7580 u83 83),(R Z774 u71 71)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5338,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u49 Z2500 49),(R Z6272 u75 75),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3353,Z6990,Z3353,Z3353⟩⟩,⟨⟨(R u21 Z1164 21),Z4854,Z7758,(R u21 Z1164 21)⟩,⟨(R Z1999 u35 35),Z5567,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u118 Z2779 118),Z6526,(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3533,(R (R Z7100 u71 71) u83 83),Z3533,Z3533⟩⟩,⟨⟨Z1378,Z5040,Z1378,Z1378⟩,⟨Z2199,Z5767,Z2199,Z2199⟩,⟨Z2976,(R Z6728 u68 68),Z2976,Z2976⟩,⟨Z3769,(R Z7250 u74 74),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3831,(R Z7303 u75 75),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1444 96),Z5075,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z5868,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3018,(R (R Z6757 u68 68) u74 74),Z3018,Z3018⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4187,Z7462,(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1604 96),Z5236,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),(R Z6130 u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u118 Z3189 118),(R (R Z6904 u74 74) u83 83),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4743,(R Z7619 u83 83),(R (R Z934 u66 66) u81 81)⟩,⟨Z1858,Z5422,Z1858,Z1858⟩,⟨Z2648,Z6340,Z2648,Z2648⟩,⟨Z3418,Z7033,Z3418,Z3418⟩⟩,⟨⟨(R u96 Z1241 96),Z4910,Z7819,(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),Z5603,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2816,Z6568,Z2816,Z2816⟩,⟨Z3635,(R Z7136 u71 71),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3863,(R Z7343 u75 75),(R (R Z296 u66 66) u69 69)⟩,⟨(R u21 Z1481 21),Z5122,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2304,(R (R Z5962 u68 68) u74 74),Z2304,Z2304⟩,⟨(R Z3049 u115 115),(R Z6802 u68 68),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4283,(R Z7497 u83 83),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z5263,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R Z6178 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3264,(R Z6933 u83 83),Z3264,Z3264⟩⟩,⟨⟨Z1028,Z4775,Z7706,Z1028⟩,⟨(R (R Z1922 u69 69) u97 97),Z5522,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2680,Z6396,Z2680,Z2680⟩,⟨Z3454,(R (R Z7057 u71 71) u75 75),Z3454,Z3454⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z4938,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z2130 u97 97),Z5689,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u118 Z2867 118),Z6640,(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3680,(R Z7169 u71 71),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z379,Z3885,(R Z7376 u75 75),Z379⟩,⟨(R u32 Z1520 32),Z5152,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2332,(R Z6031 u71 71),Z2332,Z2332⟩,⟨Z3107,(R Z6841 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z735,Z4419,Z7540,Z735⟩,⟨Z1712,Z5305,Z1712,Z1712⟩,⟨(R u112 Z2475 112),(R Z6230 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3324,(R Z6961 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z1095,Z4824,Z7744,Z1095⟩,⟨(R u118 Z1958 118),Z5543,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2764 118),(R Z6446 u83 83),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3505,(R (R Z7082 u71 71) u83 83),Z3505,Z3505⟩⟩,⟨⟨Z1355,Z4988,Z1355,Z1355⟩,⟨Z2164,Z5733,Z2164,Z2164⟩,⟨(R u113 Z2939 113),Z6708,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3739,(R (R Z7220 u74 74) u83 83),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z531,Z4051,(R Z7419 u83 83),Z531⟩,⟨(R u96 Z1559 96),Z5196,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6086,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3146,(R Z6871 u68 68),Z3146,Z3146⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4675,(R Z7587 u83 83),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u99 (R u67 Z1809 67) 99),Z5362,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u113 Z2515 113),(R Z6284 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,Z6995,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z4868,Z7766,(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u99 Z2014 99),Z5571,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u118 Z2783 118),Z6538,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3559,(R (R Z7105 u71 71) u83 83),Z3559,Z3559⟩⟩,⟨⟨Z1385,Z5057,Z1385,Z1385⟩,⟨Z2212,Z5788,Z2212,Z2212⟩,⟨Z2983,(R (R Z6734 u68 68) u71 71),Z2983,Z2983⟩,⟨Z3793,(R Z7265 u74 74),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z3848,(R Z7309 u75 75),Z262⟩,⟨(R u96 Z1451 96),Z5091,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),Z5879,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6771 u68 68) u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4211,Z7467,Z622⟩,⟨(R u96 Z1608 96),Z5247,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),(R Z6144 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3222,(R Z6910 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4751,(R Z7628 u83 83),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1879,Z5436,Z1879,Z1879⟩,⟨Z2666,(R Z6350 u83 83),Z2666,Z2666⟩,⟨Z3428,(R (R (R Z7040 u71 71) u74 74) u83 83),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z1247 96),Z4920,Z7829,(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),Z5637,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2827,Z6608,Z2827,Z2827⟩,⟨Z3654,(R Z7149 u71 71),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z309,Z3869,(R Z7354 u75 75),Z309⟩,⟨Z1485,Z5132,Z1485,Z1485⟩,⟨Z2311,(R (R Z5978 u68 68) u83 83),Z2311,Z2311⟩,⟨Z3054,(R (R Z6811 u68 68) u83 83),Z3054,Z3054⟩⟩,⟨⟨Z678,Z4327,Z7514,Z678⟩,⟨(R u96 Z1650 96),Z5267,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2453,(R Z6190 u74 74),Z2453,Z2453⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6940,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z4789,Z7711,(R (R Z1039 u68 68) u83 83)⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6412 u83 83),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3463,(R (R Z7064 u71 71) u75 75),Z3463,Z3463⟩⟩,⟨⟨Z1316,Z4953,Z1316,Z1316⟩,⟨(R (R Z2135 u73 73) u97 97),Z5698,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2876,Z6650,Z2876,Z2876⟩,⟨Z3701,(R (R Z7180 u74 74) u75 75),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z3983,(R Z7386 u75 75),(R (R Z404 u68 68) u71 71)⟩,⟨(R u32 Z1530 32),Z5167,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2336,Z6046,Z2336,Z2336⟩,⟨Z3119,(R Z6846 u68 68),Z3119,Z3119⟩⟩,⟨⟨Z739,Z4503,Z7545,Z739⟩,⟨(R (R Z1737 u2 2) u50 50),Z5322,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2479 112),(R (R Z6244 u75 75) u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3328,(R Z6967 u83 83),Z3328,Z3328⟩⟩,⟨⟨(R u21 Z1103 21),Z4832,Z7748,(R u21 Z1103 21)⟩,⟨(R u118 Z1967 118),Z5549,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2771 118),Z6502,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3517,(R Z7088 u71 71),Z3517,Z3517⟩⟩,⟨⟨(R Z1359 u74 74),Z5001,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2183,Z5746,Z2183,Z2183⟩,⟨Z2959,(R (R Z6715 u68 68) u75 75),Z2959,Z2959⟩,⟨Z3759,(R (R Z7225 u74 74) u83 83),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z567,Z4071,Z7436,Z567⟩,⟨(R u32 Z1575 32),Z5204,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z6096,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3152,(R Z6886 u71 71),Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4699,(R Z7594 u83 83),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1831,Z5393,Z1831,Z1831⟩,⟨(R u113 Z2551 113),(R Z6292 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3388,Z7009,Z3388,Z3388⟩⟩,⟨⟨(R u32 Z1206 32),Z4880,Z7801,(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z5577,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2787,Z6543,Z2787,Z2787⟩,⟨Z3564,(R Z7121 u71 71),Z3564,Z3564⟩⟩,⟨⟨(R Z1409 u75 75),Z5061,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2218,Z5832,Z2218,Z2218⟩,⟨Z2988,(R (R Z6740 u68 68) u71 71),Z2988,Z2988⟩,⟨Z3799,(R Z7270 u74 74),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3853,(R Z7319 u75 75),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1458 96),Z5101,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),Z5938,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3031,(R Z6785 u68 68),Z3031,Z3031⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4231,Z7475,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1633 32),Z5254,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),(R Z6158 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3235,(R Z6918 u75 75),Z3235,Z3235⟩⟩,⟨⟨Z992,Z4760,(R Z7632 u83 83),Z992⟩,⟨(R Z1896 u5 5),Z5473,(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨Z2672,Z6370,Z2672,Z2672⟩,⟨Z3434,(R (R Z7046 u71 71) u74 74),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4926,Z7849,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2105 u9 9),Z5661,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2836 u115 115),Z6620,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3668,(R Z7154 u71 71),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3875,(R Z7359 u75 75),(R (R Z323 u3 3) u5 5)⟩,⟨Z1508,Z5139,Z1508,Z1508⟩,⟨Z2315,(R Z6008 u68 68),Z2315,Z2315⟩,⟨Z3078,(R Z6829 u68 68),Z3078,Z3078⟩⟩,⟨⟨Z695,Z4379,Z7520,Z695⟩,⟨(R u96 Z1654 96),Z5286,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2461 48),(R Z6206 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6949,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u21 Z1046 21),Z4808,Z7719,(R u21 Z1046 21)⟩,⟨(R Z1948 u54 54),Z5531,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6424 u83 83),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3491,(R (R Z7069 u71 71) u83 83),Z3491,Z3491⟩⟩,⟨⟨Z1325,Z4968,Z1325,Z1325⟩,⟨Z2144,Z5703,Z2144,Z2144⟩,⟨(R u113 Z2924 113),Z6668,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3708,(R Z7194 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z475,Z4011,(R Z7397 u75 75),Z475⟩,⟨(R u32 Z1534 32),Z5178,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,Z6058,Z2341,Z2341⟩,⟨(R Z3130 u57 57),(R Z6860 u68 68),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z748,Z4567,Z7556,Z748⟩,⟨(R Z1759 u97 97),Z5334,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2483 112),(R Z6262 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3337,Z6984,Z3337,Z3337⟩⟩,⟨⟨(R Z1142 u85 85),Z4844,Z7753,(R Z1142 u85 85)⟩,⟨Z1991,Z5562,Z1991,Z1991⟩,⟨(R u118 Z2775 118),Z6512,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3524,(R Z7094 u71 71),Z3524,Z3524⟩⟩,⟨⟨Z1371,Z5022,Z1371,Z1371⟩,⟨(R Z2187 u74 74),Z5751,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6721 u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3763,(R Z7242 u74 74),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z580,Z4119,Z7445,Z580⟩,⟨(R u32 Z1580 32),Z5217,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),(R (R Z6106 u71 71) u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3157,(R Z6893 u71 71),Z3157,Z3157⟩⟩,⟨⟨Z894,Z4733,(R Z7606 u83 83),Z894⟩,⟨(R Z1843 u35 35),Z5399,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6310,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3394,Z7014,Z3394,Z3394⟩⟩,⟨⟨(R u32 Z1216 32),Z4896,Z7806,(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z5581,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2797,Z6556,Z2797,Z2797⟩,⟨Z3615,(R Z7126 u71 71),Z3615,Z3615⟩⟩,⟨⟨(R u32 Z1418 32),Z5065,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u99 Z2232 99),Z5847,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2994,(R (R Z6745 u68 68) u71 71),Z2994,Z2994⟩,⟨Z3823,(R Z7275 u74 74),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32002 ok32002)
