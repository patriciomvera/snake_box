import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s36456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 11879702673) (lf 9298122883533751631926) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 5239505895649074839560) (lf 122609439695047) (lf 122609439695047)) (node (lf 137455464251635) (lf 129749620506646) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 43432789811215) (lf 7896026197850478526480) (lf 43432789811215) (lf 43432789811215)) (node (lf 499771) (lf 1157502079175065608) (lf 499771) (lf 499771)) (node (lf 135254830145734) (lf 9002893888271801679880) (lf 135254830145734) (lf 135254830145734)) (node (lf 69827377979483) (lf 9076680881059448520742) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6241361933) (lf 8043564128240474112028) (lf 6241361933) (lf 6241361933)) (node (lf 1056825) (lf 1125988427059118094) (lf 1056825) (lf 1056825)) (node (lf 8523604059) (lf 7453367388276404027404) (lf 8523604059) (lf 8523604059)) (node (lf 3252619) (lf 1107993268392181828) (lf 3252619) (lf 3252619))) (node (node (lf 11879653543) (lf 7896107270340352737310) (lf 11879653543) (lf 11879653543)) (node (lf 13490512009) (lf 141300398063666) (lf 13490512009) (lf 13490512009)) (node (lf 15369576617) (lf 7453376396575170412558) (lf 15369576617) (lf 15369576617)) (lf 3244331))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 11363716799950966136882) (lf 9371909862027747311674) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965257) (lf 7305550239107557474312) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461525) (lf 9076545771971115532324) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44533509398537) (lf 6862900447727854010392) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094124077) (lf 1157536164036034568) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 1107960283043348488) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034555501002938) (lf 1125991174495682598) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 122056529404046) (lf 8043681221830785957916) (lf 122056529404046) (lf 122056529404046)) (node (lf 2105521) (lf 129753177489430) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 1098955282677645324) (lf 14966972575) (lf 14966972575)) (node (lf 3244301) (lf 9003074066341757288518) (lf 3244301) (lf 3244301))) (node (node (lf 3288703013) (lf 9371765736944066543656) (lf 3288703013) (lf 3288703013)) (node (lf 119860593524939) (lf 891820489163980868) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846250187) (lf 9076861011850404134926) (lf 16846250187) (lf 16846250187)) (lf 3309875))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 65425170161687) (lf 9298276018015710412876) (lf 65425170161687) (lf 65425170161687)) (node (lf 48933972369477) (lf 1125974681820774408) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800631) (lf 9224254832549881741348) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295670937) (lf 7600869289869380583448) (lf 14295670937) (lf 14295670937)) (node (lf 16980091053) (lf 1157516373094875148) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139083) (lf 891789696731103244) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527069) (lf 1062958370958917682) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1315079681179164676) (lf 7527028273677414498334) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 125358554284229) (lf 1157533966891794468) (lf 125358554284229) (lf 125358554284229)) (node (lf 1826977) (lf 7231862345302922264590) (lf 1826977) (lf 1826977)) (node (lf 3424537) (lf 1126029657402867794) (lf 3424537) (lf 3424537))) (node (node (lf 846773498580074636) (lf 8855401020266358947884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114897932) (lf 141300532396102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 909818389160312854) (lf 132507057627309) (lf 132507057627309)) (lf 3227973))) (node (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 9150666044325327929434) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470535) (lf 8707610875103090622472) (lf 52232641470535) (lf 52232641470535)) (node (lf 1117028513516011702) (lf 9224434976534976888868) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10330573028833030774806) (lf 7379409283991684235292) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325087) (lf 141296773808142) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 7305658327697637818380) (lf 8389369933) (lf 8389369933)) (node (lf 17114783935) (lf 1108019656671526962) (lf 17114783935) (lf 17114783935))) (node (node (lf 10846928735012546469894) (lf 6863008537417445982238) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14362984647) (lf 891803996489564198) (lf 14362984647) (lf 14362984647)) (node (lf 1876165) (lf 9224119712466432475150) (lf 1876165) (lf 1876165)) (lf 3490079)) (node (node (lf 12819226791) (lf 8043618184630142189620) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132676) (lf 1157562556744679498) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114685615) (lf 107757643005974) (lf 17114685615) (lf 17114685615)) (lf 3391821)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 16174686377) (lf 9371927874227233570870) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 7231754255613330292744) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528305913909) (lf 1099008059235991574) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9961593097067841052678) (lf 9372026932528314974224) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 483379) (lf 738678858701897736) (lf 483379) (lf 483379)) (node (lf 5973401625) (lf 891787498513547272) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936701104218) (lf 8707755006783841157158) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 14832345229) (lf 8043600157037493141532) (lf 14832345229) (lf 14832345229)) (node (lf 1564857) (lf 91270269943830) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 9224254819355742208012) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 9076897070334237114436) (lf 3318163) (lf 3318163))) (node (node (lf 11879653541) (lf 7896125284738862252062) (lf 11879653541) (lf 11879653541)) (node (lf 14564270217) (lf 141300532297778) (lf 14564270217) (lf 14564270217)) (node (lf 16711753897) (lf 9076689875064563744782) (lf 16711753897) (lf 16711753897)) (lf 3391789))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 13745036271621) (lf 13745036271621)) (node (lf 12685058213) (lf 9371927876426256826426) (lf 12685058213) (lf 12685058213)) (node (lf 14027448521) (lf 9002650693891923230728) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618513076) (lf 909817289648783396) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 79724190736521) (lf 7822131139562495524888) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074909) (lf 1098966828892192776) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 9224434961141814099976) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 9076897053841562697766) (lf 2072701) (lf 2072701))) (node (node (lf 270367) (lf 8043735265026314502172) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 135250735710230) (lf 46734412161093) (lf 46734412161093)) (node (lf 778321) (lf 747675606019391502) (lf 778321) (lf 778321)) (node (lf 3375377) (lf 9224471024023693590598) (lf 3375377) (lf 3375377))) (node (node (lf 7315234853) (lf 7527109346167288709164) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 107762944720964) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 90163309215766) (lf 62129722466349) (lf 62129722466349)) (lf 3506485))) (node (node (node (lf 109961364504713) (lf 3187075) (lf 109961364504713) (lf 109961364504713)) (node (lf 135802505322663) (lf 9298122900026426048596) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544200349672429731908) (lf 7305649318299359805448) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204444672243) (lf 9002902910864219226148) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47830836387863) (lf 9371765728147973521432) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 882794047046451212) (lf 4228341815) (lf 4228341815)) (node (lf 137453853442267) (lf 6125057699778824273932) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445872513899808129212) (lf 111056177938482) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125906229502117) (lf 6862963501421172195358) (lf 125906229502117) (lf 125906229502117)) (node (lf 43435608825863) (lf 1157554857613033508) (lf 43435608825863) (lf 43435608825863)) (node (lf 1777873) (lf 8707601871202370748430) (lf 1777873) (lf 1777873)) (lf 3195163)) (node (node (lf 1062952877763625100) (lf 9298140892434703007788) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 1098987169387544646) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 1107976775717404694) (lf 139104127393965) (lf 139104127393965)) (lf 3211591))) (node (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639513) (lf 9372063014101892137072) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 882780298319118344) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440393817) (lf 891803990382493734) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14563877001) (lf 7895918118056491204636) (lf 14563877001) (lf 14563877001)) (node (lf 17114325175) (lf 78068681285646) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 9002758782482003574796) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 891820483862380612) (lf 1056893) (lf 1056893))) (node (node (lf 12215189671) (lf 7379535385880762466334) (lf 12215189671) (lf 12215189671)) (node (lf 40136939708425) (lf 91264968343585) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 78070828908558) (lf 15906676901) (lf 15906676901)) (lf 3309861)) (node (node (lf 3288719405) (lf 8855419039062914973748) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 141303619682386) (lf 1695823) (lf 1695823)) (node (lf 131957100495022) (lf 1126007667169984534) (lf 131957100495022) (lf 131957100495022)) (lf 3359055)))) (node (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 168229171789875) (lf 8043681238323460374586) (lf 168229171789875) (lf 168229171789875)) (node (lf 13893165199) (lf 8707493781512778776584) (lf 13893165199) (lf 13893165199)) (node (lf 1675407238955171892) (lf 1126035154961088534) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 113260302041231) (lf 6862891440528599253016) (lf 113260302041231) (lf 113260302041231)) (node (lf 12752224443) (lf 74770146402312) (lf 12752224443) (lf 12752224443)) (node (lf 8120901705) (lf 9224263824355973709832) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140459) (lf 909818389697478694) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 4228112407) (lf 7600896313666168111132) (lf 4228112407) (lf 4228112407)) (node (lf 1548473) (lf 107762944606230) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 9002902897670079692812) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 8707773038774536716358) (lf 3449251) (lf 3449251))) (node (node (lf 6789194545579406164104) (lf 8043735266125826129950) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486237360290627659) (lf 10805198898) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136354744303784) (lf 9002920913168100835342) (lf 136354744303784) (lf 136354744303784)) (lf 3408175))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 22541666230281) (lf 22541666230281)) (node (lf 1499191) (lf 8043735291414593568844) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 74770146312200) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040562678857908) (lf 1107975676205875236) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286297) (lf 9150296712871999160344) (lf 1286297) (lf 1286297)) (node (lf 8389107741) (lf 1125988426656464904) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195859) (lf 6124958620587021942796) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727329366109) (lf 909834881834975282) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319071) (lf 9298140883638609985564) (lf 1319071) (lf 1319071)) (node (lf 11953868503918762827780) (lf 747687700647411745) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1056861) (lf 909805195020648462) (lf 1056861) (lf 1056861)) (node (lf 3490065) (lf 1107996566927065162) (lf 3490065) (lf 3490065))) (node (node (lf 90673421238059478307602444) (lf 9298077842039919706156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59929625469003) (lf 1107993271278157892) (lf 59929625469003) (lf 59929625469003)) (node (lf 1639371844329504812) (lf 90165456699414) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3408193))) (node (node (node (lf 1155085) (lf 3309947) (lf 1155085) (lf 1155085)) (node (lf 135252279746726) (lf 9298239993616737894484) (lf 135252279746726) (lf 135252279746726)) (node (lf 14564368581) (lf 9002749773083725561864) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672183) (lf 8707773020082839044132) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447049751) (lf 9371873814539030609944) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 88520081948684) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 7453223273088327909388) (lf 1810525) (lf 1810525)) (node (lf 14093889002893577470014) (lf 1126010965704917042) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 125356406571173) (lf 6862972508620426952734) (lf 125356406571173) (lf 125356406571173)) (node (lf 47834057990151) (lf 1157560355171254308) (lf 47834057990151) (lf 47834057990151)) (node (lf 1712289) (lf 747675606824828942) (lf 1712289) (lf 1712289)) (lf 3326235)) (node (node (lf 3288719375) (lf 9372062976718496792620) (lf 3288719375) (lf 3288719375)) (node (lf 130305886871693) (lf 1107994368642302022) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 111055640870934) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3457353))) (node (node (node (lf 112160656195725) (lf 5829873768000938803216) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622839) (lf 88520216551438) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 1062924286098292744) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710125068344) (lf 1098969576328544294) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 6107389981) (lf 9297870667660967264284) (lf 6107389981) (lf 6107389981)) (node (lf 9371806279240076607646) (lf 891801246435426318) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353237) (lf 891789696731332620) (lf 16980353237) (lf 16980353237)) (node (lf 2105597) (lf 9224263857341322543172) (lf 2105597) (lf 2105597))) (node (node (lf 26940786647049) (lf 7896044219945569435678) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101460473106039078920) (lf 1157559255793827878) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974919) (lf 1125977980355887118) (lf 974919) (lf 974919)) (lf 3309863)) (node (node (lf 3288703017) (lf 7896044233139708969014) (lf 3288703017) (lf 3288703017)) (node (lf 12322848423588720623686) (lf 141304022384722) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1657395039200706608) (lf 1098987168514752534) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3195219)))) (node (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (node (lf 64324987412517) (lf 8043735281518988918842) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465225) (lf 6051171642093026263048) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576181) (lf 7453232293481722200100) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1187857) (lf 6346391613663047041048) (lf 1187857) (lf 1187857)) (node (lf 16778756283) (lf 882794046778015752) (lf 16778756283) (lf 16778756283)) (node (lf 14564384969) (lf 9076707886164538376200) (lf 14564384969) (lf 14564384969)) (node (lf 140204578857179) (lf 9224281855247157641254) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 6375858207) (lf 8855274910680699322396) (lf 6375858207) (lf 6375858207)) (node (lf 1515697) (lf 111061479538710) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 8707773006888699510796) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 1062958370959016006) (lf 3383707) (lf 3383707))) (node (node (lf 19998818348) (lf 9298140884738121613342) (lf 19998818348) (lf 19998818348)) (node (lf 120410416455883) (lf 141303082745906) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846266603) (lf 1098956382189273102) (lf 16846266603) (lf 16846266603)) (lf 3162419))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239992635415) (lf 9150566957436944203852) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823237144659) (lf 74772293795848) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511223) (lf 882795692421578788) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1745053) (lf 6715398552731947221016) (lf 1745053) (lf 1745053)) (node (lf 12685058221) (lf 738678858970333196) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 738667307118805004) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 1107993268392067122) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351717) (lf 6641584558137745408030) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 141298250432548) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 1107963581577740302) (lf 1827037) (lf 1827037)) (node (lf 3227927) (lf 9076897073632771997770) (lf 3227927) (lf 3227927))) (node (node (lf 103915460010125) (lf 9371873825534146887724) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625468997) (lf 1157536168196784198) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307900154029) (lf 1125990074983677974) (lf 130307900154029) (lf 130307900154029)) (lf 3522881))) (node (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655861) (lf 9150666042126304673878) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854716100) (lf 7231871349203642138632) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 135805995245751) (lf 1062939679261343780) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777044238889312262) (lf 6346391615862070296604) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8523341871) (lf 1157559254048997388) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 9076536751577721241612) (lf 6241869853) (lf 6241869853)) (node (lf 17114816759) (lf 137447141425202) (lf 17114816759) (lf 17114816759))) (node (node (lf 30239724199943) (lf 7379508364282998194206) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211393167559) (lf 91268122558502) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 747675608972312590) (lf 1990891) (lf 1990891)) (lf 3473693)) (node (node (lf 97318524477583) (lf 9297996778346138517550) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629957) (lf 141300800831562) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114734799) (lf 135247849472022) (lf 17114734799) (lf 17114734799)) (lf 3244363))) (node (node (node (lf 1171471) (lf 9371648630159615164432) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 141303753916449) (lf 12416524441) (lf 12416524441)) (node (lf 122060287959238) (lf 7305793433487435923464) (lf 122060287959238) (lf 122060287959238)) (node (lf 16712130777) (lf 7453367402570055188518) (lf 16712130777) (lf 16712130777))) (node (node (lf 155037179789340) (lf 6862963500321660567580) (lf 155037179789340) (lf 155037179789340)) (node (lf 499769) (lf 1062938032275816462) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 1098955282677383180) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 9076707919149887209540) (lf 3187075) (lf 3187075))) (node (node (lf 97318121824421) (lf 9297996769550045495326) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 1157562554328760358) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175112393) (lf 8707745986390446866446) (lf 16175112393) (lf 16175112393)) (lf 3506473)) (node (node (lf 7583703081) (lf 9298077847537477845046) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 1157562559026380908) (lf 14027448523) (lf 14027448523)) (node (lf 1974509) (lf 1062960569982205974) (lf 1974509) (lf 1974509)) (lf 3342675))))) (node (node (node (node (node (lf 17314136068) (lf 3408215) (lf 17314136068) (lf 17314136068)) (node (lf 11879686313) (lf 9371909859828724056118) (lf 11879686313) (lf 11879686313)) (node (lf 13893198023) (lf 630578716099051528) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 134148203888662) (lf 2007157) (lf 2007157))) (node (node (lf 43433863553039) (lf 9371765723749927010320) (lf 43433863553039) (lf 43433863553039)) (node (lf 8254890043) (lf 725157614459142152) (lf 8254890043) (lf 8254890043)) (node (lf 1777753) (lf 9076680864566774104072) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 9224254833649393369126) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6241624093) (lf 8043591149838238384156) (lf 6241624093) (lf 6241624093)) (node (lf 1056817) (lf 90162369667094) (lf 1056817) (lf 1056817)) (node (lf 6376087583) (lf 882782498282045452) (lf 6376087583) (lf 6376087583)) (node (lf 3260675) (lf 1126007667170099268) (lf 3260675) (lf 3260675))) (node (node (lf 101716168335497) (lf 8043681222930297585694) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027399365) (lf 108856349179937) (lf 14027399365) (lf 14027399365)) (node (lf 16712081609) (lf 891790797048430606) (lf 16712081609) (lf 16712081609)) (lf 3260715))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950966136868) (lf 8855419042361449857082) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436416017) (lf 7453124191697502322696) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461493) (lf 9224119724561060380708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82209907429036952849072140) (lf 7379409281792660979736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124061) (lf 88519813513224) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 1125974681821265928) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034554964132026) (lf 9003074048749571244070) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122058542678175) (lf 8043699236229295472668) (lf 122058542678175) (lf 122058542678175)) (node (lf 2105505) (lf 141303082745878) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 1125976880844521484) (lf 17114587295) (lf 17114587295)) (node (lf 3293453) (lf 9076861042636729712710) (lf 3293453) (lf 3293453))) (node (node (lf 7315267629) (lf 8043618178033072422952) (lf 7315267629) (lf 7315267629)) (node (lf 128656686547147) (lf 891820487016497220) (lf 128656686547147) (lf 128656686547147)) (node (lf 1941613) (lf 9076897040647423164430) (lf 1941613) (lf 1941613)) (lf 3326259))) (node (node (node (lf 110512261177481) (lf 3473785) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633159703) (lf 9372062994310682837068) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995625029) (lf 6125057697579801018376) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975031351) (lf 7453376408669798318116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295670941) (lf 7822230218754297856024) (lf 14295670941) (lf 14295670941)) (node (lf 16980091037) (lf 88520081686540) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 909804095509020684) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345131228) (lf 1098987168514752562) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1315079681447600132) (lf 7822176178857304195102) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 125358554316997) (lf 1157536165915082788) (lf 125358554316997) (lf 125358554316997)) (node (lf 1810649) (lf 7305649321597894688782) (lf 1810649) (lf 1810649)) (node (lf 3473689) (lf 1126034055449444434) (lf 3473689) (lf 3473689))) (node (node (lf 1062952877965025444) (lf 9298122878036193493036) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912724082885) (lf 1062958370958917665) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 91264968343574) (lf 139104127590605) (lf 139104127590605)) (lf 3260741))) (node (node (node (lf 9887652997286160605188) (lf 3359103) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8120639541) (lf 9298239996915272777818) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 9002758780282980319240) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371592886) (lf 9076897052742051069988) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 84628054252200188107210760) (lf 7526983236581629083676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325179) (lf 738678859104550926) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 7453232280287582666764) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 1126034055449444402) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100617059377319) (lf 7527091324072197799966) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 891803994342080550) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 882783596854001678) (lf 1876133) (lf 1876133)) (lf 3178789)) (node (node (lf 11745419407) (lf 7822320306140008218676) (lf 11745419407) (lf 11745419407)) (node (lf 8117504253868195217548) (lf 129753177489490) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114456239) (lf 1062957271447273494) (lf 17114456239) (lf 17114456239)) (lf 3457357)))) (node (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 16174686353) (lf 9372026953419035902006) (lf 16174686353) (lf 16174686353)) (node (lf 13893197967) (lf 7305541231908302716936) (lf 13893197967) (lf 13893197967)) (node (lf 68727329169461) (lf 1126029657402867734) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961593105863934074886) (lf 9372080975723843518480) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8254873651) (lf 1157515273314795528) (lf 8254873651) (lf 8254873651)) (node (lf 5973385289) (lf 8707754990291166740488) (lf 5973385289) (lf 5973385289)) (node (lf 1702428837122097210) (lf 9002902911963730853926) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 990895282853224588) (lf 9371765730346996776988) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564849) (lf 141298384551958) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 7453376395475658784780) (lf 8523604047) (lf 8523604047)) (node (lf 3326211) (lf 9224471022924181962820) (lf 3326211) (lf 3326211))) (node (node (lf 12416524453) (lf 8043699237328807100446) (lf 12416524453) (lf 12416524453)) (node (lf 7969930299079227113608) (lf 111061479538738) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355549839560) (lf 9224263827654508593166) (lf 136355549839560) (lf 136355549839560)) (lf 3457325))) (node (node (node (lf 22541129293829) (lf 3506545) (lf 22541129293829) (lf 22541129293829)) (node (lf 134702859460773) (lf 9372026955618059157562) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948559) (lf 9224011622776840503304) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618382004) (lf 90165456814116) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7674638256168252850316) (lf 7895918115857467949080) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 1157559253780561928) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 9076897037348888281096) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 9224471006431507546150) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270365) (lf 8043744272225569259548) (lf 270365) (lf 270365)) (node (lf 46734143692805) (lf 141303753916438) (lf 46734143692805) (lf 46734143692805)) (node (lf 1056863) (lf 78068681195534) (lf 1056863) (lf 1056863)) (node (lf 3408145) (lf 9224480031222948347974) (lf 3408145) (lf 3408145))) (node (node (lf 7315365933) (lf 8043618180232095678508) (lf 7315365933) (lf 7315365933)) (node (lf 59928820162635) (lf 141300398178372) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 882795691481792534) (lf 68726792233005) (lf 68726792233005)) (lf 3359031))) (node (node (node (lf 109962438246537) (lf 3219847) (lf 109962438246537) (lf 109962438246537)) (node (lf 104465954168998) (lf 9150566961834990714964) (lf 104465954168998) (lf 104465954168998)) (node (lf 12544308438262509879364) (lf 7453223270889304653832) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775538391) (lf 9076689887159191650340) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832447000599) (lf 7600896311467144855576) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341807) (lf 1157532865769537548) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051466) (lf 738667308058443788) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445872510601273245884) (lf 1062960569982206002) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 98967590600869) (lf 7379472335485979164702) (lf 98967590600869) (lf 98967590600869)) (node (lf 5839069255) (lf 1098968479837356068) (lf 5839069255) (lf 5839069255)) (node (lf 2105561) (lf 9002749776382260445198) (lf 2105561) (lf 2105561)) (lf 3244315)) (node (node (lf 8707709976289488437388) (lf 9298239971626505338924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 1157559257941311558) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 1125991174495322134) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3293511))) (node (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 9372081028500401651824) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 891787497708077064) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393785) (lf 909818389160411174) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 972878685320454280) (lf 8043492070646436053020) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819226783) (lf 78073983025166) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 9076545758776975998988) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 8707755023276515573828) (lf 1056889) (lf 1056889))) (node (node (lf 12215238823) (lf 7527109338470707314718) (lf 12215238823) (lf 12215238823)) (node (lf 44535120437257) (lf 91270270304294) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1062927584633176078) (lf 16443547845) (lf 16443547845)) (lf 3326245)) (node (node (lf 3288719401) (lf 9298140896832749518900) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139599) (lf 135250735710290) (lf 44535523139599) (lf 44535523139599)) (node (lf 139654084542638) (lf 909835981346619414) (lf 139654084542638) (lf 139654084542638)) (lf 3457359)))) (node (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 168229171806259) (lf 8043699252721969889338) (lf 168229171806259) (lf 168229171806259)) (node (lf 14966972559) (lf 9002641686692668473352) (lf 14966972559) (lf 14966972559)) (node (lf 139104933028083) (lf 747687701452734500) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 113261375783055) (lf 7600761203478323494936) (lf 113261375783055) (lf 113261375783055)) (node (lf 137451705696443) (lf 88519813251080) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 909801897023062024) (lf 5973286937) (lf 5973286937)) (node (lf 139105067229403) (lf 8707773021182350671910) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 6375596055) (lf 7822257242551085383708) (lf 6375596055) (lf 6375596055)) (node (lf 1548465) (lf 141300398063638) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 9076689873965052117004) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 9002920943954426413126) (lf 3482023) (lf 3482023))) (node (node (lf 3959808045) (lf 8043744273325080887326) (lf 3959808045) (lf 3959808045)) (node (lf 181424653697099) (lf 17247649842) (lf 181424653697099) (lf 181424653697099)) (node (lf 136355549610152) (lf 9076707889463073259534) (lf 136355549610152) (lf 136355549610152)) (lf 3440943))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339772796951) (lf 9298113888429124780108) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948497) (lf 882780298318888968) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 1125990074983792676) (lf 2023543) (lf 2023543))) (node (node (lf 1482905) (lf 9297870665461944008728) (lf 1482905) (lf 1482905)) (node (lf 12685107381) (lf 1157562552315494408) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195851) (lf 639588116256112652) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727329366077) (lf 107757643006002) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319069) (lf 9371927859933582409756) (lf 1319069) (lf 1319069)) (node (lf 1459208065542299652) (lf 747687708901818404) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1056857) (lf 78070828679182) (lf 1056857) (lf 1056857)) (node (lf 3522833) (lf 1126010965704982602) (lf 3522833) (lf 3522833))) (node (node (lf 97318390243469) (lf 9371864818334892130348) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 1157560357318737988) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441399271468) (lf 1062939679260966934) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3440961))) (node (node (node (lf 15944059559941) (lf 3342715) (lf 15944059559941) (lf 15944059559941)) (node (lf 1107989974287311014) (lf 9372026969911710318676) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206597) (lf 9076536749378697986056) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 9002920925262728740900) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832446984199) (lf 8043744270026546003992) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228309023) (lf 141296640081932) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 738667310205927436) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634616894) (lf 129749620506674) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368103) (lf 7379481342685233922078) (lf 1368103) (lf 1368103)) (node (lf 5302181895) (lf 1125990077601628196) (lf 5302181895) (lf 5302181895)) (node (lf 9445732885817342951584) (lf 7231871352502177021966) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375389)) (node (node (lf 3154436111) (lf 9372080991117006307372) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323589) (lf 1157560357452955718) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734827) (lf 5503336470) (lf 17114734827) (lf 17114734827)) (lf 3490121))) (node (node (node (lf 112161729937549) (lf 6715317483540607893520) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416622761) (lf 141303082745889) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 1098953083654127624) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130805) (lf 1107976775717503014) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107389983) (lf 9371657643955939688476) (lf 6107389983) (lf 6107389983)) (node (lf 516157) (lf 1157536164438687758) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 909804095509250060) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 909834882371895364) (lf 2105593) (lf 2105593))) (node (node (lf 31338833158153) (lf 8043618172535514284062) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614661) (lf 1107976778603741222) (lf 114912455614661) (lf 114912455614661)) (node (lf 974887) (lf 7305793436785970806798) (lf 974887) (lf 974887)) (lf 3408169)) (node (node (lf 3288702993) (lf 8043618185729653817398) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 1157559260491448428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380161132188794928) (lf 1107994367903711254) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3227987)))) (node (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 9298113878533520130106) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965263) (lf 6124958618387998687240) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028053) (lf 747687703600218148) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9346855575561) (lf 6420178589958019465240) (lf 9346855575561) (lf 9346855575561)) (node (lf 16778772667) (lf 1157532865501102088) (lf 16778772667) (lf 16778772667)) (node (lf 16711885015) (lf 9224281838754483224584) (lf 16711885015) (lf 16711885015)) (node (lf 140204578857147) (lf 1062940778772971558) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 52231030431767) (lf 9150422815860589019164) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515681) (lf 141300800765974) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 9002920912068589207564) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 1098987168514850886) (lf 3178761) (lf 3178761))) (node (node (lf 19998916652) (lf 9371927861033094037534) (lf 19998916652) (lf 19998916652)) (node (lf 129207314784459) (lf 135250735710258) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 1107963581578231822) (lf 15906726091) (lf 15906726091)) (lf 3195187))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65424633258023) (lf 9298140910026889052236) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823505580115) (lf 1062924286098063368) (lf 185823505580115) (lf 185823505580115)) (node (lf 8121147479) (lf 8707745998485074772004) (lf 8121147479) (lf 8121147479))) (node (node (lf 1745077) (lf 6862972505321892069400) (lf 1745077) (lf 1745077)) (node (lf 12685058205) (lf 738667313360044044) (lf 12685058205) (lf 12685058205)) (node (lf 6107586635) (lf 747674506507763724) (lf 6107586635) (lf 6107586635)) (node (lf 114852675792889672121417788) (lf 1126007667169984562) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10773132750418941878276) (lf 6715371534432717832222) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 125907840344261) (lf 882795697723179044) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827033) (lf 1125977980355657742) (lf 1827033) (lf 1827033)) (node (lf 3277079) (lf 9224480033421971603530) (lf 3277079) (lf 3277079))) (node (node (lf 130304812884133) (lf 7896161321232462676012) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 108857154650145) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 91262820859926) (lf 139104396091621) (lf 139104396091621)) (lf 3547567))) (node (node (node (lf 42334217707533) (lf 3441021) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655849) (lf 9372026971011221946454) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 7305658325498614562824) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 1098968476817178660) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256777044239291965446) (lf 6420178592157042720796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341855) (lf 1107974028415385612) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 9224110704167666089996) (lf 6241820749) (lf 6241820749)) (node (lf 17114816735) (lf 1099008059235991602) (lf 17114816735) (lf 17114816735))) (node (node (lf 3691372583) (lf 7822230222052832739358) (lf 3691372583) (lf 3691372583)) (node (lf 117661570236615) (lf 882796797234806822) (lf 117661570236615) (lf 117661570236615)) (node (lf 16242262244) (lf 8707610878401625505806) (lf 16242262244) (lf 16242262244)) (lf 3490077)) (node (node (lf 11879702695) (lf 9371783754641110941742) (lf 11879702695) (lf 11879702695)) (node (lf 121509793800333) (lf 1157554860163170378) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734767) (lf 137447141163030) (lf 17114734767) (lf 17114734767)) (lf 3260747))) (node (node (node (lf 17043571204103) (lf 6862900443329807499280) (lf 17043571204103) (lf 17043571204103)) (node (lf 16711622825) (lf 141304022384673) (lf 16711622825) (lf 16711622825)) (node (lf 135254830153943) (lf 7453367386077380771848) (lf 135254830153943) (lf 135254830153943)) (node (lf 16712114393) (lf 882796791933206566) (lf 16712114393) (lf 16712114393))) (node (node (lf 155037179789342) (lf 8043555121041219354652) (lf 155037179789342) (lf 155037179789342)) (node (lf 499761) (lf 1098966829294845966) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 1107962482066341900) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 9224281871739832057924) (lf 3195139) (lf 3195139))) (node (node (lf 101716168335525) (lf 9371783745845017919518) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399367) (lf 107756703334433) (lf 14027399367) (lf 14027399367)) (node (lf 16175112361) (lf 9002893891570336563214) (lf 16175112361) (lf 16175112361)) (lf 3522857)) (node (node (lf 7583703057) (lf 9371864823832450269238) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 1157560360539963508) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 1098989367538040854) (lf 16577896691) (lf 16577896691)) (lf 3391829))))) (node (node (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 11879686289) (lf 9150566945342316298294) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 6051162634893771505672) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 135247849734166) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43433863536647) (lf 8043618164838932889616) (lf 43433863536647) (lf 43433863536647)) (node (lf 516155) (lf 1157503178686709768) (lf 516155) (lf 516155)) (node (lf 5973401685) (lf 9224254817156718952456) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 7453376409769309945894) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10478164998020239958028) (lf 6863008536317934354460) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 96718788214909369626001440) (lf 90170758299670) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 8707745985290935238668) (lf 6376054863) (lf 6376054863)) (node (lf 3285391) (lf 9003074065242245660740) (lf 3285391) (lf 3285391))) (node (node (lf 12416524455) (lf 9150485867354883948574) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 108862456250418) (lf 14564270277) (lf 14564270277)) (node (lf 16712081577) (lf 8707754993589701623822) (lf 16712081577) (lf 16712081577)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 12416622757) (lf 9150566947541339553850) (lf 12416622757) (lf 12416622757)) (node (lf 7583965201) (lf 639585919380340744) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 882795691481907236) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072136) (lf 7526983234382605828120) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107771) (lf 141296371646472) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 9003074032256896827400) (lf 16711885001) (lf 16711885001)) (node (lf 9298289549712696230074) (lf 9076861025044543668262) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 999903581619609742) (lf 9371864809538799108124) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9445588753034933305504) (lf 134151224066070) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 9224470992137856385036) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 9224434995226674561094) (lf 3211535) (lf 3211535))) (node (node (lf 4094009381) (lf 9372026945722454507560) (lf 4094009381) (lf 4094009381)) (node (lf 128657491853515) (lf 1157533969039278148) (lf 128657491853515) (lf 128657491853515)) (node (lf 68727060930637) (lf 9224470993237368012814) (lf 68727060930637) (lf 68727060930637)) (lf 3391797))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123407855654) (lf 9372081008709192351820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045651) (lf 738665109035188232) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 891802891676336164) (lf 7986667575) (lf 7986667575))) (node (node (lf 116560313417880) (lf 7896017195049270280216) (lf 116560313417880) (lf 116560313417880)) (node (lf 9298010295745849426076) (lf 76974471397388) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1126021967399051466) (lf 76971317051404) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445872513900345131196) (lf 1107994367903711282) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413531813) (lf 8043537107742221467678) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 90170758676516) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 7453223274187839537166) (lf 2105565) (lf 2105565)) (node (lf 3490073) (lf 1126035154961088594) (lf 3490073) (lf 3490073))) (node (node (lf 1062946280693858444) (lf 9371909854331165917228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724082829) (lf 1157554859894734918) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 1062940778772611094) (lf 139104127590573) (lf 139104127590573)) (lf 3293509))) (node (node (node (lf 9887797121270329483268) (lf 3383707) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825541145) (lf 9372026973210245202010) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 9076545756577952743432) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050111280234678) (lf 9224471005331995918372) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10330573028833030774792) (lf 7600770212876601507868) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292335) (lf 1157515273717448718) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 747674509460684812) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 1126035154961088562) (lf 2105473) (lf 2105473))) (node (node (lf 100067236446375) (lf 8043600158137004769310) (lf 100067236446375) (lf 100067236446375)) (node (lf 44535120453701) (lf 1157533967026012198) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 891790796242960398) (lf 16443613413) (lf 16443613413)) (lf 3227941)) (node (node (lf 12819226767) (lf 9371864822732938641460) (lf 12819226767) (lf 12819226767)) (node (lf 8707854109071898132620) (lf 141303082745938) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654084772046) (lf 1098986069003108374) (lf 139654084772046) (lf 139654084772046)) (lf 3490125)))) (node (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 9372062982216054931510) (lf 32439284441139) (lf 32439284441139)) (node (lf 14966972615) (lf 7453115184498247565320) (lf 14966972615) (lf 14966972615)) (node (lf 1675407239156768820) (lf 1108019656671526934) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 9961593105864873598982) (lf 5829873772398985314328) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8254873651) (lf 747686057956655112) (lf 8254873651) (lf 8254873651)) (node (lf 8120901717) (lf 9002902895471056437256) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936633724986) (lf 9076689888258703278118) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1302559) (lf 7379535384781250838556) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 10804936726) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 891789697536802828) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 9224480030123436720196) (lf 3350935) (lf 3350935))) (node (node (lf 11342749833) (lf 9371864810638310735902) (lf 11342749833) (lf 11342749833)) (node (lf 1663051) (lf 141300800766002) (lf 1663051) (lf 1663051)) (node (lf 136355549839528) (lf 909805195557945358) (lf 136355549839528) (lf 136355549839528)) (lf 3506477))) (node (node (node (lf 40133315338245) (lf 3539313) (lf 40133315338245) (lf 40133315338245)) (node (lf 16443154597) (lf 9372080998813587701818) (lf 16443154597) (lf 16443154597)) (node (lf 14027432137) (lf 738665108095549448) (lf 14027432137) (lf 14027432137)) (node (lf 9150688575524852891828) (lf 1062939679261081636) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7674638256168252850312) (lf 8043492068447412797464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094009373) (lf 1107974028146950152) (lf 4094009373) (lf 4094009373)) (node (lf 6241869907) (lf 9224470989938833129480) (lf 6241869907) (lf 6241869907)) (node (lf 68727732019293) (lf 9224480013630762303526) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270361) (lf 8855419025868775440412) (lf 270361) (lf 270361)) (node (lf 46734412128261) (lf 137449758998550) (lf 46734412128261) (lf 46734412128261)) (node (lf 761945) (lf 882783596853772302) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 1062960569982271562) (lf 3440913) (lf 3440913))) (node (node (lf 7315234829) (lf 7896125292435443646508) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710789) (lf 1157554859760517188) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441600868428) (lf 891802890870751254) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3350935))) (node (node (node (lf 109962438312073) (lf 3244411) (lf 109962438312073) (lf 109962438312073)) (node (lf 1107989974287311014) (lf 9298140914424935563348) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544308438262711230532) (lf 738665111182671880) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775538359) (lf 9224263839749136498724) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 30238650327047) (lf 8043618169236979400728) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228341791) (lf 891801246301208588) (lf 4228341791) (lf 4228341791)) (node (lf 137453719216330) (lf 7231862344203410636812) (lf 137453719216330) (lf 137453719216330)) (node (lf 2089087) (lf 1098989367538040882) (lf 2089087) (lf 2089087))) (node (node (lf 125355869667493) (lf 7895981169550786134046) (lf 125355869667493) (lf 125355869667493)) (node (lf 4899528711) (lf 1157559255659610148) (lf 4899528711) (lf 4899528711)) (node (lf 1777825) (lf 9076536752677232869390) (lf 1777825) (lf 1777825)) (lf 3277083)) (node (node (lf 1433647) (lf 9372026947921477763116) (lf 1433647) (lf 1433647)) (node (lf 130306960629963) (lf 1107994367903711265) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298240007368016167084) (lf 107756703334422) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342663))) (node (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 9372081032898448162936) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151174) (lf 909801896485994504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950812216) (lf 91264968441894) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959676957) (lf 8855148809891132719132) (lf 3959676957) (lf 3959676957)) (node (lf 17114325167) (lf 882794047180668942) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 9224119711366920847372) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 9002902928456405270596) (lf 1056881) (lf 1056881))) (node (node (lf 1384489) (lf 7600896314765679738910) (lf 1384489) (lf 1384489)) (node (lf 12101460473106039095364) (lf 141298384912422) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16443547813) (lf 1098956382189010958) (lf 16443547813) (lf 16443547813)) (lf 3211559)) (node (node (lf 3288719377) (lf 9372026952319524274228) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 141303753916498) (lf 43435743043599) (lf 43435743043599)) (node (lf 139653681889454) (lf 108857154650134) (lf 139653681889454) (lf 139653681889454)) (lf 3539279)))) (node (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 9298077849736501100602) (lf 1482805) (lf 1482805)) (node (lf 8191291231262545068174) (lf 9076428662987640897544) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641320629) (lf 7231871364596804927524) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 927837191354318991) (lf 8043483061248158040088) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451705696443) (lf 74775448141832) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901657) (lf 8707773004689676255240) (lf 8120901657) (lf 8120901657)) (node (lf 139105067229371) (lf 9002920926362240368678) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 4228112399) (lf 7896044218846057807900) (lf 4228112399) (lf 4228112399)) (node (lf 1548449) (lf 108862456250390) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 9224263826554996965388) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 9076707920249398837318) (lf 3514795) (lf 3514795))) (node (node (lf 163831125229612) (lf 8855419026968287068190) (lf 163831125229612) (lf 163831125229612)) (node (lf 181425459003467) (lf 129753177489458) (lf 181425459003467) (lf 181425459003467)) (node (lf 1117024664285675688) (lf 9224281842053018107918) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3457327))) (node (node (node (lf 40134926016521) (lf 3342709) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772698647) (lf 9371900864724097204300) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033618231379) (lf 891787497707847688) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523817079) (lf 7305793448880598712356) (lf 8523817079) (lf 8523817079))) (node (node (lf 1745049) (lf 9371657641756916432920) (lf 1745049) (lf 1745049)) (node (lf 12685107373) (lf 725157614727577612) (lf 12685107373) (lf 12685107373)) (node (lf 6376087627) (lf 7231763265011608305676) (lf 6376087627) (lf 6376087627)) (node (lf 114852675792889672658419804) (lf 1062957271447273522) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319065) (lf 9372026939125384740892) (lf 1319065) (lf 1319065)) (node (lf 1459212463588810756) (lf 1157516374705487908) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1056849) (lf 1062927584632946702) (lf 1056849) (lf 1056849)) (node (lf 3162391) (lf 9003074068540780544074) (lf 3162391) (lf 3162391))) (node (node (lf 130304007577765) (lf 8855364991469339918380) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 1126007669787672644) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 1098968476816801814) (lf 139104127639757) (lf 139104127639757)) (lf 3473729))) (node (node (node (lf 42332338626565) (lf 3375485) (lf 42332338626565) (lf 42332338626565)) (node (lf 135252682399910) (lf 9298140915524447191126) (lf 135252682399910) (lf 135252682399910)) (node (lf 14832804037) (lf 9224110701968642834440) (lf 14832804037) (lf 14832804037)) (node (lf 140204310421719) (lf 9076707901557701165092) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256632915856673923078) (lf 9372026936926361485336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8523341879) (lf 1157554856002420748) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 8707601870102859120652) (lf 6241869901) (lf 6241869901)) (node (lf 14093889002893577273406) (lf 134148203888690) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 3154452519) (lf 8043564129339985739806) (lf 3154452519) (lf 3154452519)) (node (lf 5839052807) (lf 1157562554194542628) (lf 5839052807) (lf 5839052807)) (node (lf 1925349) (lf 7305658328797149446158) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 4228243471) (lf 9150404811357684154414) (lf 4228243471) (lf 4228243471)) (node (lf 114912724033677) (lf 1157562556476244038) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175161551) (lf 129749620244502) (lf 16175161551) (lf 16175161551)) (lf 3162443))) (node (node (node (lf 112161730035853) (lf 6862891436130552741904) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416622745) (lf 141303619682337) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 1107960283043086344) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554777) (lf 1125991174495420454) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 155035032076316) (lf 6862945485923151052828) (lf 155035032076316) (lf 155035032076316)) (node (lf 516153) (lf 88520216166414) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 76971317280780) (lf 16980353229) (lf 16980353229)) (node (lf 2105585) (lf 8707773037675025088580) (lf 2105585) (lf 2105585))) (node (node (lf 10920724719606218145800) (lf 8855274911780210950174) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119310502125765) (lf 1157560355305472038) (lf 119310502125765) (lf 119310502125765)) (node (lf 581671) (lf 7453367389375915655182) (lf 581671) (lf 581671)) (lf 3424553)) (node (node (lf 7583703085) (lf 9297996782744185028662) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720590862) (lf 1157560360003092588) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1657395039200477232) (lf 1126008766681628694) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3277139)))) (node (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (node (lf 64325524299813) (lf 8043744288718243676218) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465169) (lf 639585917232857096) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 8707610890496253411364) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 26939175854089) (lf 6641539518842936737816) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548349) (lf 891801246032773128) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 1062924286098554888) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034555501134042) (lf 1098969576328806438) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 86441664369572614550765582) (lf 9297996768450533867548) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 10805198870) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 9224281840953506480140) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 1107994367903809606) (lf 3211529) (lf 3211529))) (node (node (lf 19998916654) (lf 9372026940224896368670) (lf 19998916654) (lf 19998916654)) (node (lf 129207314800843) (lf 141303753916466) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056427) (lf 1125977980356149262) (lf 2056427) (lf 2056427)) (lf 3227955))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 65424633258007) (lf 9298239989218691383372) (lf 65424633258007) (lf 65424633258007)) (node (lf 185823505596499) (lf 1098953083653898248) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 9002893903664964468772) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147990681) (lf 8043564126041450856472) (lf 12147990681) (lf 12147990681)) (node (lf 16980091061) (lf 1157515273583230988) (lf 16980091061) (lf 16980091061)) (node (lf 8255135827) (lf 76969169567756) (lf 8255135827) (lf 8255135827)) (node (lf 114852675792886373586534460) (lf 909835981346619442) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681447624741) (lf 6862945487022662680606) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125908377215173) (lf 1157532867380150308) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827025) (lf 6125057700878335901710) (lf 1827025) (lf 1827025)) (node (lf 3375385) (lf 1099008059235991634) (lf 3375385) (lf 3375385))) (node (node (lf 130303739076749) (lf 8043735273822407524396) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 108862456348742) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 882796790993436694) (lf 139104396091597) (lf 139104396091597)) (lf 3178821))) (node (node (node (lf 42333143932933) (lf 3473789) (lf 42333143932933) (lf 42333143932933)) (node (lf 3825655833) (lf 9298276023513268551766) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 7453232278088559411208) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144050661371822294) (lf 1107975676206137380) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1253401) (lf 6641539521041959993372) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 1157562552583929868) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 747674507313201164) (lf 8389369941) (lf 8389369941)) (node (lf 17114816703) (lf 1108015258624950322) (lf 17114816703) (lf 17114816703))) (node (node (lf 3154436103) (lf 7896017198347805163550) (lf 3154436103) (lf 3154436103)) (node (lf 13826064583) (lf 1157532867514368038) (lf 13826064583) (lf 13826064583)) (node (lf 1941733) (lf 9002758783581515202574) (lf 1941733) (lf 1941733)) (lf 3522845)) (node (node (lf 11879702671) (lf 9372026949020989390894) (lf 11879702671) (lf 11879702671)) (node (lf 130305886822541) (lf 1157559258209747018) (lf 130305886822541) (lf 130305886822541)) (node (lf 16174932143) (lf 891820483057057814) (lf 16174932143) (lf 16174932143)) (lf 3293515))) (node (node (node (lf 43431850270727) (lf 7895918111459421437968) (lf 43431850270727) (lf 43431850270727)) (node (lf 16711622809) (lf 137449759055994) (lf 16711622809) (lf 16711622809)) (node (lf 135254427492550) (lf 882780299258789896) (lf 135254427492550) (lf 135254427492550)) (node (lf 9445854497302812229816) (lf 8707745999584586399782) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 9297933718055750565916) (lf 1286173) (lf 1286173)) (node (lf 1056829) (lf 1107974028549603342) (lf 1056829) (lf 1056829)) (node (lf 6376087639) (lf 1125976880844259340) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 1062957271447388228) (lf 3219847) (lf 3219847))) (node (node (lf 92919941079177) (lf 7527172388865490616350) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270279) (lf 107762944606258) (lf 14564270279) (lf 14564270279)) (node (lf 16711983305) (lf 9076680867865308987406) (lf 16711983305) (lf 16711983305)) (lf 3162411)) (node (node (lf 11879702701) (lf 9371900852629469298742) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 1157562559563251828) (lf 14027448519) (lf 14027448519)) (node (lf 16846332147) (lf 1107996566926999574) (lf 16846332147) (lf 16846332147)) (lf 3424597))))) (node (node (node (node (node (lf 2483101701) (lf 3539287) (lf 2483101701) (lf 2483101701)) (node (lf 11879653521) (lf 9298140897932261146678) (lf 11879653521) (lf 11879653521)) (node (lf 14966972619) (lf 630578717978099720) (lf 14966972619) (lf 14966972619)) (node (lf 68727597867061) (lf 137447141425174) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9961448981879765196806) (lf 9371864802941729341456) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8254906427) (lf 88519813021704) (lf 8254906427) (lf 8254906427)) (node (lf 8120901719) (lf 7453376393276635529224) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 891803991187963942) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12684861581) (lf 7896026204447548293148) (lf 12684861581) (lf 12684861581)) (node (lf 1564861) (lf 141298250317846) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 9076680866765797359628) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 9076861041537218084932) (lf 3293443) (lf 3293443))) (node (node (lf 11342766217) (lf 9298059819944828796958) (lf 11342766217) (lf 11342766217)) (node (lf 13490495625) (lf 108860308766770) (lf 13490495625) (lf 13490495625)) (node (lf 16174882985) (lf 9002902898769591320590) (lf 16174882985) (lf 16174882985)) (lf 3326251))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 13745036271623) (lf 13745036271623)) (node (lf 134702591025317) (lf 9298140900131284402234) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448525) (lf 8707502788712033533960) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618513108) (lf 891802890870865956) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82209907429036952849055752) (lf 7600770210677578252312) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074925) (lf 1157554855733985288) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 9076861008551869251592) (lf 14564270233) (lf 14564270233)) (node (lf 9372076526007534436538) (lf 9224434977634488516646) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1318945) (lf 8043708243428550230044) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 141303619682326) (lf 1613893) (lf 1613893)) (node (lf 778329) (lf 738668406630432782) (lf 778329) (lf 778329)) (node (lf 3244303) (lf 9076897071433748742214) (lf 3244303) (lf 3244303))) (node (node (lf 3020201997) (lf 9371765739143089799212) (lf 3020201997) (lf 3020201997)) (node (lf 128657491869899) (lf 1157536168062566468) (lf 128657491869899) (lf 128657491869899)) (node (lf 68727060930605) (lf 747687700647411734) (lf 68727060930605) (lf 68727060930605)) (lf 3424565))) (node (node (node (lf 92369178460297) (lf 3539321) (lf 92369178460297) (lf 92369178460297)) (node (lf 135802102669479) (lf 9372026966613175435342) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 7231862342004387381256) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798732086666477617206) (lf 8707755005684329529380) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 30238650343447) (lf 7600878297068635340824) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 141296639819788) (lf 1564735) (lf 1564735)) (node (lf 122060556427466) (lf 1098955282677153804) (lf 122060556427466) (lf 122060556427466)) (node (lf 9445872513900345000124) (lf 1126008766681628722) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125906229469349) (lf 9150341752166807830558) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302198343) (lf 141298250694692) (lf 5302198343) (lf 5302198343)) (node (lf 1810593) (lf 738668409717555214) (lf 1810593) (lf 1810593)) (node (lf 3522841) (lf 9224480052113669275756) (lf 3522841) (lf 3522841))) (node (node (lf 1062952877965025420) (lf 8855419034664868462636) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121509793849541) (lf 1098987168514752545) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307497500845) (lf 1098969576328445974) (lf 130307497500845) (lf 130307497500845)) (lf 3342661))) (node (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639529) (lf 9298276025712291807322) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 9224119709167897591816) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 882796790993535014) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 7822131141761518780444) (lf 12416393353) (lf 12416393353)) (node (lf 12819292319) (lf 747686058359308302) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 8707610877302113878028) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 7453376426261984362564) (lf 1056895) (lf 1056895))) (node (node (lf 11678318759) (lf 9371765731446508404766) (lf 11678318759) (lf 11678318759)) (node (lf 48933166964805) (lf 1157536166049300518) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 909805195020877838) (lf 15906676933) (lf 15906676933)) (lf 3260709)) (node (node (lf 855780697969049742) (lf 7896161325630509187124) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8707854109071898083468) (lf 134151224066130) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654084772014) (lf 1107993268392067094) (lf 139654084772014) (lf 139654084772014)) (lf 3539277)))) (node (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 168228903354419) (lf 9372080996614564446262) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609439662223) (lf 630578720125583368) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675405039931916340) (lf 1126034055449444374) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 95668115996815) (lf 6420169582758764707864) (lf 95668115996815) (lf 95668115996815)) (node (lf 1007675) (lf 1157516372826439688) (lf 1007675) (lf 1007675)) (node (lf 5973385241) (lf 9076689871766028861448) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140467) (lf 9224263840848648126502) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 2080563215) (lf 7527109337371195686940) (lf 2080563215) (lf 2080563215)) (node (lf 2105535) (lf 17247387670) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 8707754992490189996044) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 909835981883523142) (lf 3416479) (lf 3416479))) (node (node (lf 12416524425) (lf 8043708244528061857822) (lf 12416524425) (lf 12416524425)) (node (lf 50033081294923) (lf 5503336481) (lf 50033081294923) (lf 50033081294923)) (node (lf 131956697792680) (lf 8707773007988211138574) (lf 131956697792680) (lf 131956697792680)) (lf 3359023))) (node (node (node (lf 40133852209157) (lf 3178869) (lf 40133852209157) (lf 40133852209157)) (node (lf 1098981675520925860) (lf 9372026963314640552008) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432081) (lf 747672307484508168) (lf 14027432081) (lf 14027432081)) (node (lf 9298262528114529304756) (lf 1098968476816916516) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7674638256168252833928) (lf 8855148807692109463576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107757) (lf 1157560353292206088) (lf 8389107757) (lf 8389107757)) (node (lf 8255152219) (lf 6051171644292049518604) (lf 8255152219) (lf 8255152219)) (node (lf 68727732019261) (lf 891820483057057842) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270353) (lf 9150566931048665137180) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 141304022384662) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761937) (lf 891790796242731022) (lf 761937) (lf 761937)) (node (lf 3457297) (lf 1098989367538106442) (lf 3457297) (lf 3457297))) (node (node (lf 59926403915789) (lf 8043699245025388494892) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1157559257807093828) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441600868396) (lf 909817289648668694) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3375425))) (node (node (node (lf 900812294652559497) (lf 3277179) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135252682408119) (lf 9371927890719907987540) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704738771141) (lf 8707601867903835865096) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672215) (lf 909817290185850916) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47830836371463) (lf 8043708241229526974488) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523341883) (lf 1157533965281181708) (lf 8523341883) (lf 8523341883)) (node (lf 137453853434058) (lf 7305649320498383061004) (lf 137453853434058) (lf 137453853434058)) (node (lf 14093889002893577470046) (lf 1107996566926999602) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 125356406538405) (lf 8043555122140730982430) (lf 125356406538405) (lf 125356406538405)) (node (lf 5839118407) (lf 1107975679092113444) (lf 5839118407) (lf 5839118407)) (node (lf 2105553) (lf 9224110705267177717774) (lf 2105553) (lf 2105553)) (lf 3293467)) (node (node (lf 3288719399) (lf 9298276000423524368428) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 1107994370789785670) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855504637150434525356) (lf 108856349179926) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408201))) (node (node (node (lf 94568470151309) (lf 3539327) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416639129) (lf 88520082333708) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215151126) (lf 74772294025224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259286072) (lf 1062940778772709414) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 6107160605) (lf 9150296715071022415900) (lf 6107160605) (lf 6107160605)) (node (lf 17114325151) (lf 1157532865903755278) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 882782497342373900) (lf 14832804045) (lf 14832804045)) (node (lf 2105599) (lf 9076689904751377694788) (lf 2105599) (lf 2105599))) (node (node (lf 22542605918217) (lf 7822257243650597011486) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039095304) (lf 1157554857747251238) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15369543845) (lf 1107963581577969678) (lf 15369543845) (lf 15369543845)) (lf 3260711)) (node (node (lf 7583703087) (lf 9372062981116543303732) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534031) (lf 137449758998610) (lf 52232104534031) (lf 52232104534031)) (node (lf 1974385) (lf 1062958370958917654) (lf 1974385) (lf 1974385)) (lf 3162451)))) (node (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 33538661834789) (lf 8043708259921224646714) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465229) (lf 9224002615577585745928) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576213) (lf 7305658340891777351716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113261375897743) (lf 6198817661073102192664) (lf 113261375897743) (lf 113261375897743)) (node (lf 137451705696443) (lf 141296371384328) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384981) (lf 9002920909869565952008) (lf 14564384981) (lf 14564384981)) (node (lf 139105067163867) (lf 9076707902657212792870) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 6375596047) (lf 8043618171436002656284) (lf 6375596047) (lf 6375596047)) (node (lf 2105533) (lf 141300532297750) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 909804096046317580) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 9224281872839343685702) (lf 3547567) (lf 3547567))) (node (node (lf 163831125229612) (lf 9150566932148176764958) (lf 163831125229612) (lf 163831125229612)) (node (lf 181425459019851) (lf 129751030005810) (lf 181425459019851) (lf 181425459019851)) (node (lf 1941739) (lf 1062927584633438222) (lf 1941739) (lf 1941739)) (lf 3522863))) (node (node (node (lf 40134926082057) (lf 3211639) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638307680279) (lf 8855419052257054507084) (lf 34638307680279) (lf 34638307680279)) (node (lf 1522266157846528083) (lf 909801896485765128) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511255) (lf 7453367401470543560740) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1482909) (lf 6641611576436974796824) (lf 1482909) (lf 1482909)) (node (lf 16980091067) (lf 88520081457164) (lf 16980091067) (lf 16980091067)) (node (lf 8255168603) (lf 7305550241306580729868) (lf 8255168603) (lf 8255168603)) (node (lf 114852675792889672658419772) (lf 1098986069003108402) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319057) (lf 6346436652957855711262) (lf 1319057) (lf 1319057)) (node (lf 1459212463857246212) (lf 90168610930724) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 106390194915959185433296928) (lf 1098956382188781582) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211543) (lf 9224434997425697816650) (lf 3211543) (lf 3211543))) (node (node (lf 130304007577741) (lf 9298086849239174463532) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1157562556342026308) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1107975676205760534) (lf 139104127639725) (lf 139104127639725)) (lf 3506497))) (node (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 9371927891819419615318) (lf 1515577) (lf 1515577)) (node (lf 16443416773) (lf 747672308289945608) (lf 16443416773) (lf 16443416773)) (node (lf 140204310421687) (lf 9224281854147646013476) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256777031044749778950) (lf 6198817663272125448220) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4228243487) (lf 1098966829160628236) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 9002749775282748817420) (lf 8389369947) (lf 8389369947)) (node (lf 14093889002893308837950) (lf 135247849734194) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 2751782919) (lf 6862999530218191224862) (lf 2751782919) (lf 2751782919)) (node (lf 12027664488512367419398) (lf 91262820859937) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1990885) (lf 7453232281387094294542) (lf 1990885) (lf 1990885)) (lf 3440925)) (node (node (lf 11142112670088899641358) (lf 8043618181331607306286) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306155323533) (lf 111061479604298) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175161519) (lf 134148203626518) (lf 16175161519) (lf 16175161519)) (lf 3195211))) (node (node (node (lf 918828892453732493) (lf 8043483056850111528976) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 134151224172660) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101254) (lf 1125974681821003784) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905775554745) (lf 7305793449980110340134) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 155037179559964) (lf 8043537106642709839900) (lf 155037179559964) (lf 155037179559964)) (node (lf 516145) (lf 141296774299662) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 1062926485121548300) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 9002920942854914785348) (lf 3162371) (lf 3162371))) (node (node (lf 10920724719606218129416) (lf 9150422816960100646942) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490512069) (lf 1125991177113255974) (lf 13490512069) (lf 13490512069)) (node (lf 16712081637) (lf 882783597793673230) (lf 16712081637) (lf 16712081637)) (lf 3457321)) (node (node (lf 3288670225) (lf 9371846809433940754486) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 1126029660020228204) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188794928) (lf 111056177938454) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3293523)))) (node (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 11363464596172608782372) (lf 9298122885732774887482) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436448785) (lf 7231763262812585050120) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 9002758795676143108132) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361898505) (lf 6715326495137909162008) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124085) (lf 1157533965012746248) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 1098953083654389768) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134010) (lf 1107976775717765158) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 104464343359630) (lf 9371783744745506291740) (lf 104464343359630) (lf 104464343359630)) (node (lf 1450145) (lf 17247649814) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 1062926485121810444) (lf 17114587343) (lf 17114587343)) (node (lf 3178765) (lf 1126008766681727046) (lf 3178765) (lf 3178765))) (node (node (lf 1417261) (lf 9372080983420424912926) (lf 1417261) (lf 1417261)) (node (lf 1053962173398221003) (lf 141304022384690) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925323) (lf 9003074035555431710734) (lf 1925323) (lf 1925323)) (lf 3277107))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638307581975) (lf 9372026965513663807564) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1107960283042856968) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 9076680879959936892964) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295474329) (lf 9371729699350954491928) (lf 14295474329) (lf 14295474329)) (node (lf 12684992669) (lf 747686058225090572) (lf 12684992669) (lf 12684992669)) (node (lf 8255135819) (lf 882782497342144524) (lf 8255135819) (lf 8255135819)) (node (lf 139105067245805) (lf 108857154650162) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1315075283132653572) (lf 7379454321087469649950) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 125358017413317) (lf 891802896977936420) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105567) (lf 738668407570071566) (lf 2105567) (lf 2105567)) (node (lf 3408153) (lf 1108015258624950354) (lf 3408153) (lf 3408153))) (node (node (lf 130304812884109) (lf 8043744281021662281772) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 108860308865094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 891803990382395414) (lf 139104396091565) (lf 139104396091565)) (lf 3195205))) (node (node (node (lf 42334217674757) (lf 3506557) (lf 42334217674757) (lf 42334217674757)) (node (lf 3825639465) (lf 9372081014206750490710) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587159) (lf 747672310437429256) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050661371822262) (lf 1125990074984054820) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10330428900450345598984) (lf 6862900449926877265948) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819325103) (lf 88520215674894) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 7231871351402665394188) (lf 6241820701) (lf 6241820701)) (node (lf 17114783967) (lf 1126029657402867762) (lf 17114783967) (lf 17114783967))) (node (node (lf 3691307015) (lf 8043591150937750011934) (lf 3691307015) (lf 3691307015)) (node (lf 14362935495) (lf 891803990382395425) (lf 14362935495) (lf 14362935495)) (node (lf 2007269) (lf 9076545759876487626766) (lf 2007269) (lf 2007269)) (lf 3359007)) (node (node (lf 105015105872015) (lf 9371765743541136310324) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 1157560357721391178) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114685647) (lf 909834881834975254) (lf 17114685647) (lf 17114685647)) (lf 3342667))) (node (node (node (lf 25840603766799) (lf 8043492064049366286352) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 725156514947497992) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101254) (lf 8707745983091911983112) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2056315) (lf 9002893904764476096550) (lf 2056315) (lf 2056315))) (node (node (lf 4093878285) (lf 6862972507520915324956) (lf 4093878285) (lf 4093878285)) (node (lf 466993) (lf 1157560353694859278) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 7305793435686459179020) (lf 6376087631) (lf 6376087631)) (node (lf 3227907) (lf 1098986069003223108) (lf 3227907) (lf 3227907))) (node (node (lf 11342766245) (lf 7822320294045380313118) (lf 11342766245) (lf 11342766245)) (node (lf 119310502125705) (lf 107760797122610) (lf 119310502125705) (lf 119310502125705)) (node (lf 16711983273) (lf 9224254820455253835790) (lf 16711983273) (lf 16711983273)) (lf 3195179)) (node (node (lf 11879702697) (lf 8855401025763917086774) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 1157562559697469558) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846348531) (lf 1126010965704917014) (lf 16846348531) (lf 16846348531)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p36456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2c18380fd1fc23f4407e889d018a1a542778fcf11413f867ef81451f9a070c2af85b90ab53f7e21680c5093e13bc19c84590b021624314855b0b921b242d083e09fb33eac7ec80b3094e0aa44ac4fdd867211625a9cb5316aa0c927edc1351f56152c192469781fa3f1415180f11fb2225c45188ad040613a434b8fcf018a0ae47e8c1451fa20f740e14fcf893e0ce47dd845902fe3f3a34bc2030d2e0ae40a28fcd0176070c2af85c90b12189a34bc4e9018a127c19c8fbb08b216042c4817f0c52156c34b8e409fb33eac05980b5094e12a44ac897f130a098c26f86091faf041411187570f4f21043d34fd58bfe156a45ec079026222f408f4fd384ae0c2418888cb05223f0c1518fcb112e09cc136889d1f2e227a34ac2a9060e0b1c14c82dd0d2a227c45982590edd22f617080f111793f460a28fcd1f9f17f47204fcd828a0ae41174fcb8546095c13a827904de24e449d8f97841a0b247cb821e9f9316647e3c55d0ab53f164658fc1056a3f12467c56302a122f6186807902420bac29d85170a423eac45e8083119d232e098811e917716642ad42e1861a01e409082e105d614ec2908fab1196020c45d4fc185223f0408f8fc5914203ac4b44fc3927a09e44504fc1826204d44504fbf89ea1b2a7dec6dd0bcd3eee1448e6692a70b74148489b92a603ac44d4f89887a3e2439b4fb98e9a3ede40f87829f6b0ea41c94fb387263d7e7af819a9f6315842ad4faf833e066a7d6c77f033503ae09a84a701d53eae09a80ea9f53067c0ca4fa790961f5a7d2c43b1f470e547d0c7d90fe53e7e4048850972f17fc5cb4f9d85621dba7cdc8390e4d3e662b1855a972f15bc59bc59d0ab5199636c8664958b16742f2484d87520e5240cc7050b5d1b5e37386d68edf1ba42728305020a1ec4392c8590ea91c1637685f50e030c1441388290f6919d637486ed0b5d14ae07d874d0e0a14163ed839688db1fcc1f8c839109908d61bb835a820703f408780290056027404f812f0012001400380250002074c3b7823904861c0411a82fd05020aa41588103032a1df43bf87830df21bf43828819105e1c9439b874d011a035c07d83e9069e141422d83f108da14ac33a48018ada156a236c60d0c22121c21a853708da202c3c4c865100114ae04c80070a5601ba1f8c7890b5e0e3c2fa83f10fd3208443287e88a570d8476081bd1c4d08d6380810f1f3203c429582348fef10ec11fc7f70c221c244194235805600a40e9876f047e08d411c809d013e04bc0028ac5060a1ebc3d887190e1e1fa43aa81050a4a138c7ce452b805600a40e9876f047e08d411c809d025e0014003852b1f3604143aa870f0f620c1437486ed166e06f45cb81990b5e19de3be853190922062295c02b0052074c3b7823f046a03f404e809f025e02640028077075214c408287530eaa1c6438787e90f620c142958f9c8a630ea40e9876f047e08d4298467599f62b0c67c8ccb19de17ec22b856f045a18b406286750cee03aa298c5250a620c143d787190fd23e760e9800103321dfc3c286fd0e121c9439b87dd011a035c1ca834f07e13e6e07e80990012001c27184e50f123e747cd81991ebe0e527cec07107960f4475a4f9b9d9606f47144f998e0200ac014810f03a61dbc11f82350486027404f812f000a00040ca877f0f061bf440f87250e6e1d3404680d701f60d3c28284d9020a1d4c3aa87190e1e1fa440087b107e20c1425d853308d91cd62b187348f13066439cc77d0df220642d94701805600a408781d30ede08fc11a823901fa02740978005033e0ab438081050eaa1c3c3d88305158a02640374735845a0542380c10f0052000401581d30ede08e41218235047e1c0406b82ad000e0014097809d013e1494296853109b2137c27184e5060a1ebc3d887b50e321c3c38988010f12209c0d885750bea11b42d6843b103221243f74701855a001c002812f013a067c0e980fd013e026400087350e6e1ce437c86fd0e0220643bf87d70e4e02342ba819d01e23e6408287550eb21c3c38987b10f160c140d886e90dda16b41d4807715893e66292853109c60c141ca87b907e21c5c3f64f978f4a1e9c38787110f621d5c182853102091dbe000816101aa1dbc39dc81f0e751f2e40487ca9ecb3d941cb4f959f22067237fc6ff00053e4e0e9819c8f0f3d8c3a5470d8e1a1e1a7c8c7850e0f000c38487069f1b0e5c7af819c9713167437a86f30de21bbc2a2853f1f1a17fc34e869f0bca197432f84ab04fe131c22d823108062e247bb857517812e262ba8b889f1f212c3924f8d8b3a1bd437785e5061e167437886ef062e3e3414886a29f1b3e2c20185750ae62f4a7c5c5450a7e131a3e4c7c91f13212c3f847d990721f627c3c00f02853e1600787818f0204fc38087648ed71c343b54f8387960d0a7c0cf6d0ef93dfe7ac87ee9ea3000c7a881429efb08447ba843a9ef720243fb4f79903e1fd27bbc43d04263dd63fb88090f413dce11c8b2a9ee308ec1094f6f8f323db642487629ed70864108471f90921c7a7b4c81f0f3d3d9e1ca8f6580061f647b1c8390dfd3d86007813e9eb73d6c1994f5f8f0a3d7640487dc9eb71f547acc8490f793d5e05480929eab05047a9c0031ea31d8c42486f69e9f212c3e44f4d90721e027a5c5a90b56298a3b6c84b0ed93d2621081f90be9) (ReplayFast.packedGroup 6 0xb40818147067622a4451820905de226c04188a708520c3c44681330002042403688a509b60bf416e827f058e22d417886e70462035439b86fd0e9203dc28084491156126428c85528893121421a8537089213ee40682e390b21fea163c429061e0b1c174851f113e154c10684a50dd622c216ec2c70002228407a82dd05c61d2444f88b50dfa09643738737060a035c3db84850a0e0f0638a88130a6d0bbe16f82ef11410bf626d8209058e047c0128007000a0024097809f013a00ac014802d021e040c0a3800105fa0a7c45080f505ba0b8c16f8749113e22d444d86fd01061cdc06b84850a0e190c29b880b101a1c6438788630fc21b4c1de84bf0a550cee0878029004a001c004812f013e0274015802d0206051c08f80b911190bbe16382e505da227c45a86e704190b0e15782ee8413043c0148025000e0024097809f013a00ac0168103028e047c44680b7041106c626d85a903610a7629d84148413043c0148025000e0014004812f013e0274015802d0206051c08f889d1146225c4468209053a0afc1618107113222cc17788a507820ce419d88a902a2182c66b85890c610f06666858102a10bbe27085ab036306c41e0878d102a1f92104c12f013a00a40878103004a001c0028009013e00ac0168147023e2274177888d0266228c44b8099064a080c10481ff113222bc44d82a70dda020c4538193067a042c26884f309ee13e445488a51166182c2d581b10d7a1e2c414885c867b04cc084833c83271bb4153800109f6147c28c88b511560b6425380d50e6e1bf43a4819301e9129e12c8643060a1b5c241c7af08d32194431433d885222742a984830932129424f88ab116222a41318609029601cc26988ad0732131a177c00700021b9437786f10de622d445988b10556181c13182230f4a1c3c3d88305059e0b5407a80d50e920b864258736823f00940038009025e027c04e802b005200b40878103028e01e4098811f02420b9c17582ef05c20b1c29084690d2a1a5c373820d016e129a10fce5f0976395a106c29f04b20834182833d043d1dbe42c87a48d2f22fc04188d08d2b22e404188c6894f22dc04188c088d3223c0418892828f01e409a8fab090614ec2a1854b0946129c254849d024224fc4c0897f130a238437580bd12b2182413181470296136c26e897d130e0b0c192810b058e01b44a582a704460c1419ec7a510b21ec20a5c6eb089a1fec387880d107a14dc234866c828f080c0ff894b11360a9c11187a50e1e1ec40ea83048207043c014802b013a04bc03c8005000e052c33f810304ae0c2418888cb028e225c139826d113a227c34b82971f85051e188830904f23f2c14b893c8207052c081810f005a00a4015809d013e04bc03c8005000e009445e8fd9112e0cf4451867f001200140038695060e2af40a38abb199a1dbc2c488a911623354301822e828f2af41878307028a051c44c4abd861e0c1c33f80fd018a2af43b78fa68d2b001400380250d2a2b1c159822911420a34665469581fa00140038025018a10fc34a8ccb19a60a3425e8f978876233e07d87f30e9720e43a54695919e0a3c7e2433d804a00a445e810f005a001c0028009013204bc04f802b02963f644518897013a0cf41878307058e03f434a85870b1222bc45886ed017622a466a806f0c063f3266ac48d09be11343fd87fd0e1e1c4441e87570ce20be4082476f861e0c1c22a845719aa1b1c15888b28d2b03f444e80c50552127c66a806f00e23f7c27784590b12185c45888b304c61dba19ec025005222f407e8f970d2a0acc19e46958cfe1a527e0cb3d16760c927cbc029005a228c0158897013200240038f97018a01bc038820306722cf459d8e25064a0a3415a88a09f2f19fc46781b90d2b0a5c19ec28f11410c662b083408297040c07e810f005a00a4015809f025e01e40048005000e1a5419e830906220c74465814b112e228c139889d05522af40bd831919992af644e82a901fa337c18cccd50189052e18c831104ea09e41378abd029605a46644abd8382053c2b481c6867b1a5408180fd021e00b4014802b013a027c0978009000a001c01288bd157a0c1c1878fd9112e228c7cb8899067a051e15680bb1152137c08287570eb21c4438987fd0f1606c40a3822f0b12180c4588fbf891a11320a3c147045a05fc2d18cdf0686161c7df88af0b4e22ca7cbcf97021e3f64451889d05520c3c18380fd018a33547e94fa782fe333266ac4550672115c45284e3020a1d6438987e30782168c36588b30b4a161c4574ad98b321742565c457045d2afe7d38736957b03f408780791fb2225c4518abd1f820cf644c88cf199a336c062833d0672161c66a4abd9fb2228c07e8abd113a0aa455f82c111661ba427281050eb61c5442f86b90c0e16244584abf957a2b2c1018325157e05fc55c4acb913a1bc43798acb116622c4062860708ae2b627e9cccd02fe337a7e0cac7056608a47f188a0958f3f045638fd31fc20c940bc8fe38512332a7f0c28915853f4e1448cdc958f0a245634cd5914a22bc2d48cd51fa316642e74fcf8ade054255ec2030572051455e8ab906493e5e10182b9028a070234ac103021e00b4014802b013a04bc03c8009000a001c0128fd30d291a5e1548f968d2b026407e807100de04bc03c88bd0d2e3f6444b88a3061e)) (q (ReplayFast.packedGroup 6 0x28343788a0f0c0a181c45589fc86db07e401280bd0dde1bcc50686f514161bc4507854f0a8a169c45189a71136220c1b683e700a201b448585f113fa22a424388af8c0e22ae05d89de91531bbc3798a0d092a02d446444878de21bbc50784e50dea282c21281fb025e1bcc50686e50646121a2f8c6f10dde283c27286f5141610940fd812f0de6283437283230c0a1234243c671107e1c44396880f014614dc08b8079024a259a1b6c6ef0de2283c45186f3141a1b94193833913fa181424684dd0ce220f438787fb0899046e37886ef141e1b9429f8323061e13941588537060a046c091896683f302f437786f514161bc4507854f0a8a17c42d385a5134e27ec45181f9090e0f9c028806b00da220c485812f03f61394158836d0e561c3c3aa810491471bbc3798a0d0a960c7413488a30f9f3eac46441f98dde1bcc50689fd091a1bc450786050dea282c2f885a513f6169c4d380bd0dca0c8418b8671107e1c4439681f911362aac441855f03f618c41b681cb028a16320fcc6ef0de628344fe848d0de2283c30286e50ce220fc388872d0dea282c2f885a513f6169c4d380bd0a9e15140fc836d070e0f9a1b6c05100d6220c097836c8be302f437786f3141a1bd450586f1141e1b9455381f90be22094388883f11461f3c4fe8605091a19c23e7c6ef0de6283405e8aa711460e0437a8a0b03f217c441287110eea2f143e78495119201144d0857502e9228e13382691342011446447cf817a2a9c37786f5141607e42f888250e2220fc3a08a730de628343788a0f0dca19c433786070f9e277c07180c1119117c637786f514161b942f841f983f207ec4d0804311051f3e31980bd0dde152c29f8381178a11fc2358a02890f02f437786f514161bc4507833913f616941c38aa686db109405340bd8aba165c37786f3141a1bd4378854b0a8a14fc2e580bd090e12342488495140627f44fb88c90672116406086290bf611ea05ec6f50de2165c2e585a30dde1bcc5068a0f0dca152c2a2853f017a180c302860713fa277c22c80c101860c9c1e483391192242c4fb84e505620db438788570d76131c50484bd097e2f621b6c6ef0dea282c21086f3141a09a409686e50a9614fc39f87cf107a03841b6866f08d618cc23d8a02817b168c37786f3141a1bd450586f1141e1b942a78323064202f4485812b09ca0ac444f86bd05fe099c134885710be2684464870f0e2a208c3ad85f7020a1084212805113ee220c02280ae817b1bd437885970b9617342d186ef0de6283450586e5114619c441e883f108a1c3c388871510ae20943a280bd119204b407280251136220c453c1fb084a17da05ec6f10dde283c37280bf017a27f44ef84dd114b0aac35e48a384d2098c46480bd13bd227e15884e50ce21af441e889d90b2215a44dc54f06460c8403580ae9133003c4498336912f1bcc37a858c91271f1c3b58142911f1da4431c8090f891d1e38b8746902715642aa86f30de208b431447f595aa069c5a447e58a8a0c8c18b810a8fc71674351478d8dea1bcc51c85a514c11e2e1458f768ea71bd437885970b951d2621e873780061fd440f87028e371bd43778ac48e333d343f946fd90921c6a34bc28f0d2b043c4b944fb897210ea27cc6ef0a3e154a168c2d104b20c1227bc203028a0642157c2af054a0a8447e42af91f20abc48e44ed860a19bc04e87b285e310b4178402d805a04120d8c53f0dde06c2092c30f0a7e0492268c5630299129e2b08342890714dc27d844c889314dc22486d2889714dc36b844988d2202a16ac13309da0b5219ec7a504450cee38c88630dad0c462b1814e85fb17f42ad42f186720e2a16ac5130aa50826214851305aa08242a9839905df127c1a142dd867213bc1f142d589ce13a41a142c78bfe2cda13cc399082909d63d8830484af00042328356841310a410485528483120c182420d8bf6197a090c131024108261ba8414836310542cf85e6829711a43a941478bfe197208fc28b0425040e38b881681ab058c125409f85aa129a04ec711107d00b629b875510b22032015c12f013e02740158029021e040c01680790612232c08f889704f622c4000800704e62274136889f0dd6052c07a87490dfa1cdc06b8487111a095c0a380d50c1202e4454414b859208320a3c12f013e02740158029021e040c01680790612232c08f889704f622c4139889d111a0c4412b800900020a9c14f889901ea064c3a488a50dfa1cdc06b8487017222a430484db0295047e18882570012001c000827504f209bc13e88d7127624e44a380bf1286182424680d5054e0a7c49b80f503261d244a086fd09b61cdc0a580d681ab1bac11187a50e1e1ec441e8305048219b2016c10f005200940038009025e027c04e802b005a040c0a3811f111a02dc06a4193826613dc036810a81ab00940038005001204bc04f809d005600a4016810f0206051c08f88a304122274177889b0106229c1878307111a04cc44b809901aa22641538587115e064c19e810b09e613dc45481b1114903561048307021e00a40128007000a0024097809f013a00ac0168103028e047c4468133067622a406a810b09a213b427b84f9115a229445982fd0dd2182c16e86850d72216c42e87110e261ff43f1844b09760ef206ac10f0052047c0128007001204bc04f809d0056) (ReplayFast.packedGroup 6 0x222c5a48ad50276018402d88788f7b05b403385590bf617f43de8215045a1f1445f488b86420c5c0e58897111522fe5538bf9169200240a087630df21e64409c28b04211ef62fe85fb0ab21bcc378811b087e204c5538be517f2002419a87bd0df21fbc45ec4bd0875204e03387c5875a151429f831d061e132412783a5017a2f7c11e8b1a8e13019c37986f10a8a14fc5cc8b81075a1c245c68b39045a204c31483a50bfa1322384c0670dea1bc4377800f117a10fc19a87c50e121da409f8b990b5216ac53548bd8de61bc42a2853f0c4e15642fe8b99075a2e3426483a4917312e43c5488f897a1e2a09dc00f0276223c19a477b97322fd418e830f0ef522de116833c916b15b40a748b397660eb45ef48af88f21972454c8a90b4a29a4455c63d14b522a637986f10dde29b431e8a5e81871bcc37886290186189a451c5a913a5222e37886ef0dea29ac2a7832306420c5c05781cb1116274c02d85a915a9225e37a86ef112d227e37a86f30b25226e5ce8f7316e9225e2d285ab1399216637986f1017202dc08d47178dea1bcc2a7854b0716162a315c4571145134630382ab044219c43d288591079019e37786f1148a019c24886f5147e13442d3833d1365134603384910de61bbc52186f1148a0c7418b84d1045e18ac5f944d18e2e05b426848878abe163238bc49100ce2d2437786f314861bc45228887146a18145f9811b11461f3c10a8bad06c6003c38b8332910f12445cc806716921bbc3798a430de2291421f8887175a003c19b87330f7a085430386f917e61e643f7855f0c5217ec2fe8be517ea2fe421c843b0c7a1a1410948878922019c37986ef14861bc4522888313ca181c22b8bf291070c7418b8aca907f0e1c19f4733866e1c5e447814089a3157c44b43298dea1bcc0c3858c82931c5c39941258642019c37784910de2291437a8a3f062e072c4d985a70fe9019e03384d1024a019c37986f502910496188806786521bbc3798a430de2291403386070c0a279451a8145018601d2033c32900a204e437986ef14861bc45228125110e019c492807509ca0ac40a289e504c6209e0958fd680cf0ca424886ef0de2291437a8a3f00ce26cc2d3873517e5049624886ef0de2291437a8a3f024a05144d985a7045a2fca092c6f50dde28fc21281fb025e0ca402881390de6290c3788a450dca2794155826304461e94387872b0f62028c18280790dde0c8c092811513191f462a783230642010c057432989221bcc3778a430de2291437a8a3f0fa22794413883f028a0ca44d989250b4e2fcc0618605146920fe2b18896904f1bbc3e8822d13c90ca637787d113ca12443788a450dea28fc2a78323064205140c689b3015e0ca444348258ac61bd4379817f0b191f462b184910de61bbc52186f1148a1bd418e830f042a181c3e88bf30c522e642fd858d17ea05fc3bdc77b16dd1f4618b849106421bbc37a8a3f0de229142d381c713651dee1268631847602f2315c60713c905260a4858c8bef0ccc447813e8be315943a945958eaa216439f44918aba1d4a1b6c713104d0cf6190831703850ca607e819f0b4e015c03b8ad483f31bd4379858a83eb1bcc377865e823718c42ab862a817f15742c540bd8dde1bd450581f913ee10843798a0d0de2283c19e89a70b4e1b940fa85f7104e1c4c40887b5104a1c443a0836d017a2fcc30389df017e2324134812d0652124406180e10236242a19ec6ef0de628340fc80bd0de2283c1908317067a181c4ef81c30dea1bcc0a481450b29121e38b877a867b1bbc3798a0d017e2324134836d0dea282c0fc89f70922108405e86f1141e1b942a7854517e619c42d2884313f61c4c3e8833d06e217c419383e6867b1bbc05f88c903f227dc01280331136220a05fc3290dde1bcc50681f913ee124405e86f1141e1b941908317113e20fc06080bf13be242c15582630ce2121c41e81cb0e1e04e419e483f86521bbc3798a0d0de220fc507489f86da0ca437786f514161bcc50680bd0de2283c4d385a717e620fe30380c113bd0db637a86f303f20db22f8c0510dde1bd450586f3141a07e44fb849108421b941348671107e1c44243812d0e5a242c033888303f6029a243c0510dde1bd450586f3141a07e44fb84910de2283c372889f090e1694441806b13f50ca60fc83190de21bbc50786f3141a27f430286f5141607e44fb80bd0a9e151418e832913f60f9c02887cf17e6169c4d3806b00da220c48585f104ce098c4d08fcd13bd1f3e37a86f306db157c2c543298b4a0ca45d641f9817a1bbc3798a0d0dea282c3788a0f03f20db44fd85a50f9e27f43028bf311462eb42af858d001218c40b682151732083c3cc822d0df22d243b18140914715ac1a147cf8dde1bd450586f1141e0db44fd85a50de6283445788a886db1bd4379854b0a8a0db43e783390b1a157c22c47cf8dde1bd4505836d134207e401286f1141e152c18e88a30b4e269c44d888300621f3a451c6f10dde283c3798a0d13fa18141d480bd17e6157c459436d86da02f44518bf30752160445588b383f20d8c05e86ef0de61bc42a5853f0c62189c10a85fb17ea2f945cc820f0f321be43de88b1175a0ddc5e2847708c6280a458c009066522ae1b688a311531bbc3798a0d0de2283c37288a9017602e44ef890b04c6227a451c6ef0de6))) (q (q (ReplayFast.packedGroup 6 0x13943798a690dca152c18b82950cfe010452980bb016a27b446a860704c6125406486b914b6215c23d870f0c6620f433640418de21bbc37a8a6b0562139409580b10de629a4372854f06460c84302848d0d72215c42d885f0e1e1c4438a873f101a1ff43ad8537089a226c1db81250732291c20e8419111228bc05787d1008200944d288d504ce0392061c6590ab5018637886ef0dea29ac27280c30e1e018437286f314d2215c1de85a3112e27b415886bd0c0624ea1dec0c30e1e1d543d283bd0dde1bd40588317064201840e581ad13990ef637786f501620c5c190806103961fd44e640618dea1bbc3788a6b0de629a415880c30e1e215c27286e500c2168c35e860514a6225c05d89ec80c30ef4061870f0ff61bc437786f514d6139405886f314d2153c2a2806107ce0c9c19c8a530c0a3efa030c06700c2030c38787550f49018605886f50dde0c8418b8061038e27323e7c56f06810ef61de818d113d0ef6061870f0eaa1bc437786f514d6139409580b10de629a42a78323064202bc44487e10c0e27b444d8057139a051444f86ef0dea030c38787cf077a294a3f0c6f50dde030c38787cf14a6215c3aa86f114d60ac427286e50d721af42d1867f0dde1bd42a78321064602c405788890de229ac272812b0a8a14fc44d8059024a0f9c22b84c917d212f453247cf8dde1bd42a78321064602c4057888910ae1fec3aa86f114d60ac4272812b0de629a437285450c0a123435e85a31136113402c832707ce04923d2c6ef0dea1bc4535877785621d8e27286f8877b209437786f50a9e0c8419180b1015e2224061870f0fc21bc453584e50a8a14fc3b183270672019c02c841f15820ef45c4838d15ba132c46847638ac61bbc37a854f06420c8c05880af1112030c38788570eaa1bc453582b109ca1bcc53486e50a8a163437c805700b22734092814507ce27b42d188968df304ac08240c38dde1bd409586f314d21cfc06188d5092a09a407040c38dde1bd406189ed107a1bcc5348321063a0c5c1878fdb119203045938a53091a1be413389a5008a1f3a37cc6ef0de61bd453486e5119219c2061c73f0dde1bd43798a690186235437c848d016a294a37cc6ef0dea1bcc53482630de229ac303883d0dca19c2061c2630256125407040b18de21bbc37a8a6b0de629a402880b111aa04b424a82690df2250c37c86f10dde1bd453586f314d2030c4f6860710b22c9a37cc6f10dde1bd453586f314d2030c4f68607127e267405888d504d2125402886e5063a0c3c06380bd049e18cc336883d0e1e1d543a286f912691d1609684e511351be637786f30dea29a405888d504d2125437286f114d6030c4f68607127e267406380bd063a0c3c12786330cda20f438788570f4a0aac18b82210172294c26e86b90cfe0a3449b40c3924a1bd4379831d062e030c4128887045d18c64148776827704b431840c3863a030c4928317104a08ba061c16d042a1bbc37a893f133a1bcc53480b111aa09a424a812d0de229ac372831d061e180c116813b11061be406380bd049e18cc2fd866d107a1c3c2af80c3126a139415888c08df31bbc37986f514d209a424a812d0dca03845878b0716261d140078715028221143b1866d0df218cc3cc88ab041d220e37786f5127e267405888d50de61bc418e830f0ad6220c31385fb049e02f406388aa841b1bcc377820c91571bbc37986f514d2152c29f8b2b08f622aa4a3c30501c61ecc3a0c8410e81250e49a84e51136165407049418f660c1249fc53f06460c3c0914937852a28aa492c6ef0dea02c446a89250dea1bbc29f8323063a0c3c091893692770c7418b822e926f2674063824b0179249649b8924927315842c54937961624dc57086ef0dea10441ae85e50b2e167c1bb8b1b1646153c2a28b1307c20eb403349378dea1bbc190830f00f2074c0f389dc924b2c2c2ba8b1683631bd4377854f036217aa485c12d01ca029c47ec74110821cb2468c4bf14c9232637886ef0dea29ac3798a690c0a181c52980c113d9231e0f385e68f5721943d540b180a20c8c37886ef0dea29ac3798a690dca151429f830f016a02cc058812314a627b408d8935133a137430282ab14ea226c3ad80ef0e2a299442f84c90cfe1ae2460c6e50a9e15143aa885711361af402885a307cd22fe134866d01ca211445bc8150e8922a62cb85cc914b1bd437781e30bcd228e2cb85e491370ac408248978c0e229205fc6f50de602fa3afc75f1015222e29b872f8e82210440747138e261cba3afc8650ebd21e62a5853f08f120de2cb85e68f8b159c1a1463181ca165408241f5909620da09dc62b027607d42af83288be31bcc37886ef0bf6197432f862908b608c410a84391eea083a0fac0670dea1bc43de80bd03ea155c2ac85fb0b961dec2a5853f08f618c444d41f58f7a02f4033854b0a7e07d423d889b0c6217c43bd47bd863a0c3c12547098aea2f12318c6f50de61bbc454433d978a2f942318bf48277019c37a86f30de20c74187855f0b1a162c0b683630ea61c2409d87c50c5217ec5d9833d104a09343188b5c867b2eb419e87bc8f8b019c2af86f50de616342c583630ea605b4384813b175a22dc3dec6f50de21bbc44b88a314d504ee190816d0abe019c37986f10dde153c19187bd0c52189c0618215045a10fc19e8075015e) (ReplayFast.packedGroup 6 0x27f22d7c3ad09a312ec42441f5875a297c51541ef800e00040d487f10fe61fbc17081f51e9a1f644088f6d0336066433a827f039a0b2c0b581670d4608c40b686cd01b6036409e86470252098424a80e5053e13443a085af03de250250ac7f30fde3d347b68a1494e7282c09f4a6d87d21f641cb4a6b80261c1a534cf7b0ed11c8e391878494cb078c0b34a61875a28ac0078a5f8f720fa43e08a5b86ba0d8c1994a5788220d723dccf4d0fb220440cc83930b6207343dc4a3982d605a40e6816d14712956516814304621d940b58f4d14a707340cc4a47897620bc14487f31eee3d341188a45833a07340b54a4386c628fe1f4835c94731e040cc4a378022026c00286ff0e42019251ac7070ed21e1450a4a2f843228b61078f6f028528ae0d483ad001e287c1c94a29851227f2510c7c1102216ca50fc7d50fbe3db43868a15827e283e0cc8a0b82da07340b34a09801604fa3aac5fd0ea9281e14488d18422066c10a819f02a122fe2ce880091570f04436489f83ae1e5437b489b8ade0d0a425c3e9072521267d1882e900317f4400484189760a241cb8839842620c63d187de8d47167435185ed09560fa41cb482f897610f2414cf5d072d209e2f9812b86da2032016c12b0059188621186208c7b04b431e47e182561f8240fc2a9104d134637484d090371bac45f481582563e72404c48f11a118e631c80408fa71ba444f47bb8256226a06ac26d01a919c637586708cdf1bac33746d38dce1b4a36ac6e70da91b3e37386ce8da31b9c368466d8dd619b235bc6e90d6d029e09780a6814704bc05140e5825a0392070c12d01c1037e09680de81c704b407146b98dd21ae235ec6e90d791ad637486b48d771ba435d45f38dda17ca3cbc7bb0f2d1d763dd875c8f5b20543e94761902a1d82385c7ad0e151e8e3d687a28ea31eb43a8474f90121d3a391c8090e451fae41487ea8f2b20a43ca48059082201240bc81f10611d3640f874c902320e440d472190721c8238ec84b0e39203e424882e8a6f205c29b480d902214da405c80f0a6d1ede40685368f6b202c29b43058f6e0c1237bc7b50609000e37b80028e171c2c00146fb8df6000a052c12f01490476094811c84f3144c13c48a78de222aa055c13701551c5615587148ff704bc3fd44f78dda229a178c49f05e110b613984f685bb10b416e4a0384e63f32057c137015d02b609b80ac821704cc08541238262048a4ffc6ed1e911b2e37886ca8cfb1bcc33e46e38dde1b8a364c6f10d911b1e37886c68d8b1bc436246c38de21b0a464c1371191064e15f81928f6705d418287b30eeb21043ba49fd84261e7c0cd47b98bde0fa42f44103860a14dc08187b88f5f1ebc18249fb860a1eec3dc49f7842627d60ce879f9f6e1e7a4f6c41106c1279605480728d47167435186a90b5e17bc2f348658152023a38bc3290e2d1e3e432878e93bf0f2c0e549dd8462084a4e9c57117fd1f763468f9f0fb91c0e3818002939b15d45ea48898de21bbc44449b38136022a4d3c27f1eed269610c813c93432dd42ba8bd2933f116c1188662909f207c427498597aa26145ff499d862e0c3c5c48296931b25645b2498796ca090c58b498588c62fc249ac5450a7e132a05ec93512661bc405e89350d06281a4c0c6f50de201045318683144524e637886ef127224cc5108681143d25fe25f839692731bc43778939143925f64be898117a525f64bf897c8c731bd43798a590c7227fa4c0cbc108ce2c5a4bfc46308d62c7a4becbed08ca2caa4b3c68d08da10f24accb0b08ca2db24a5c6830d023e324a1c19f0b9924ee5b6823b172524e652a868314ad24de5b78bf504762e6249ac6f1017a27cc34089f492671a1c34283228f1b1e3453349258de2019c50a86811425247e56e83b317f123ce040808312a9235651d8a370b4e26ba393c10f003202340018f630e4d2346095826501c9188601981f300ae242a30bc6170c42156a055c20501552326219820b015909e62138278918310b427485528beb1bb42fa48ab8c4a13c436342778de209dc30e867c913f0ac435d483f8ac220fa44bc567067d1ec62cb85ec8ebf14dc3af811c85a30aac37481e90b560b443d887148f0f17243e24105825e016427181048e5f04ac156805702091c5637484dd0c161af2350c0030f0e03d231ec269092a14dc39780e086471bc437783230a8a14fc18b830f0522048c516899f0e1e18f42ff869f0e2a1a82444c5ff0d3d221e37a86f306ee24e2133c26702ed220e1e5807090af0f2c03947fd90561cc640a87308ff707ec21280a28feb17ec3f2c55f0ab518f637886ef0de629b42a5853f063a0c3c23d824f14be02f431e80d116551f86272889b0fc21af21bcc379067d17c62fd85f1087e189a3f0c85f0eb720543ad47d18bf6156a3d8c89d0f611e9618b830f05211d562b5855a876f0edc499891f01e623ca1dbc3b712f603bc51447158b42131a388c33907cd1c3e1478289173d123637a86ef077b07342f543b781e203b44cd4263851e066a058c6f50dde1792020c6f50dde02c402087e5126904961bc80488083010437786f50a8a14fc191830f0246267407784c714c9018618b830f0525010637a86ef0082299437786f5061e14fc191812301de2672020c6ef0dea0c3c29f80610646048c4ce80ed1456044c3788a6b0562)) (q (ReplayFast.packedGroup 6 0x1f640b38187189a0024458836306ba10446a3841980221bfa1b5c36307022d7a0fac1ef03e909be2b083771f6a0d720facb45168e15c47b88e44835718cc13781ab0ae216740a981f503522efc5dd8ee9075a003c7df87b90eca1f040a1813f066e0dac305873883eb16740d4841903ea06a451c8231145e3aca20cc00f000e400463e41ab84de15c42ce81a902a619fc50a8bbf17763c6c774855f075a003c51587b9143e3efc3b287c1072a0d8c20c8143027e0cdc27f816d06d6134c24583c10b1e1df442f85ef0a6206aa50ac59d03521f945308efe84df15c42ce8755035218cc5b4855717ce285475f821914aa001c6448387030e0d040b4804d0b221144137867c942b06a47e18377110e0d741f483fd081a28541c987df143e1c34003819906320cfc0e6849709de059c2a9818715452f9e2ce87551e362fa45f38f719fbe3f0a5b4c59d1f6109560cd879f0421094612a830904a12d8e1448f7096bf22c462642bf80e207f415f81c2825715cc09581ef1c3510867d38336825707bc0d48fdb075a003c2b8857316d22d8c5af859d0f723efc3b287c1028604fc19b848b06d61e143be8f5d0a620e4c1ca85b1083213fc269812b13fd0dae245825f075a06a40cd8199053e0b2c21081eb0faa1ecc1c9839506d613fc269810296d3003c1d6900b035206640cd800f075a2da42ce84211f7e1f54521500b8f0a218c7ae83331487290c1c94fdb83de3f6c804427b84f619f20c7c18f0cf940262b885731d0d401e1448d629fb73f6c0f790069f6b0fa47da833ea00f15cc73d8b6b16da3f7e1bb835d0a320ff47ef4fdb835207bc1b0835f1f860e0420890070f0a15cc6a98fdb16563162803c199082239ec0e98d76a0073d641994f9f88721fcc3f787d91eb20e4c521832e95973e9c199426d8b3a1f920f7cacb09a23e7c0f7826d075a2b2c5238e24959707bc8018acaa00b00446a15003a00609b40f7845b06c20fa41c987d51eb20d7c1c0836308ce36ac4588c2ca00707bc13683ad08ce36aa7e6c3971f4210ea136cf9f04da07bc7e68abb86ee3f0c1ae83e915760e4c3ed8f7906ee116c21c843f06313f362b88a471c4d2af62ce875495770ddc2b08a1587520cfa136c1ef08b63f0c56541ef9f3e06a41368abd0ae207bc55d8a15105d06060ed818102cd2aee007800718f2061c0b381cd1f9a06620f7cf9f04da2af42688f9f04da2af40d481ef15751f962fe87e483df18cc0f79001830e0e041ae835f009a103424e847a83df001c1d68c33148e07bc4174ff9897619d27fbcfa1072d2af623384631ff23fdc0d4859d0f721f048008a1f157a3772800c00f1bb93fde22d81a906c20fa45158ff69ff30eb42338463035237747fbc45b06be0e0455d84670c8f001c619426d84da191c2684fe1847a3eda323c59d0eaa06a43dc879d08b63f0c23184670c8a3fda136cf9f0352191c1d4826c9fb31cdc21c426d8c66158413687851ef63f8421c426d8b3a15840d48199039a059c0b5826d049e1b742f385871fb1191e2ce875508b63f0c23384630c8a191c0e681991ff21e0a7ffc343087e10ea323c59d08b63f0c1d4883f0c8e0fa42f481670ac2161c19f4ffd9eba3fea323c4630c8e3fee25d83969ff33da47fb4647943e001c3238c6a9fef373c7db8df08487090c00f80da835716c42d681ab0d711086165800f1eda3d642988143027e0ccc2d8829f04be07ac21087049feb1c340cc4ff384d2040a7f8c37306b93fbe1bb835c958f05bc5634fed802e30ba7f5c00714d53fa617080da9f3f15cc7cf4fe79ef210f27f1c76106093f161f4810d012d3f0e1bb835e9f3f3e7c7e28fc30ae2385a7e1cfc3035216742b88e77075a1ee43f9882e9f8715847e181a90b3a3f627e1c59d06c63f8c0d485711f853f9610c81429fc70e1c2b0859d0ae2316c0038fb1035216742fe8e691d1608640a187690eca3dec3dc843907523f8621f83429fb70e041bb8faa9f8b3e7c7e28fdb0d453f7e2b08319067e125c27785529fb70d8c1c083771886385445887c31ef220ba7e9c4ab08793f162ce8fc50bfa3f6c35181a906c60e047d58fbf1cce39fc10c8fd314593f6e7e28557035216741bb8fd986320cfc21f83a908721ee43f94fc59f8a1a8a7ebce671fa708f46de4fc59f8a3f363c28fcb9ef620ba7e2c59d03523ec41b183811f563efc7dd819a9f7f0eb47df4f9f88ce118c7cf8dbe9f8739dc1d6800f1f7f0ccc3dc87c09f57003c0038c589f3f116c1b0841106be0ddc1c083631f3e3eaa7dbc219041d3eae6218e151a7a002400888b11f4f3d640014f9f88b60d7c1bb8f9f0f0a218c7ae8abd1b793e7e0d4819b051236ea7cec1a902853dce0e981989ec702a4025438f87520e3c44d843f086d3d267bd8f5d19ab12ec1ca843b17670ea421f889a973b00443854b9381b21cec3814b2b80221c1a593c7070f42083a591c70b0fbe0e4a58fc6a90b652c6e7b48a06962f09b41274b1386da17d2587c68f0ab52c2e36d85e4907b20f444e86b882f3076c0bc8166960f203c3cc43db87b60d0a458c3ad11612b8610a821095ab30b40048daa9597118c2338dac958f001c09f4ac5846205aa55ec3ad001e0cdc21a8394957712ec50a8a1f14eb20bc1cb8a5f88b60fa41b046a389760d741af83e908b619d61cb8fa1105d191e1448a470c8a) (q (ReplayFast.packedGroup 6 0xc5c2488567110e162c1c385970b9a172c0cf83dd038220943a98a9f159e2d940cc8005002a3e423a9c57515822a3c0cc8005002e3e42248c6f50de61bc42a7854b0aba16342c5816d09221c5c1c5818d0b2e1d4c2e683a9033e22a42fb8b350aea2d02454c717174a15d45ae449189220ea437986f50aba163441b907b02c620942c583810de22a2c59e8a9b000e22a451c4a8b8de61bd42ae858d20f620942c5838102da1bc454588a9833e22a2545c837039a17dc545800903320ccc842cf590ef917de00785f6a107003c51c50819efe10e283fcbb90aea2d9a7adc00f1eb541f62b2855a9fbf3f7c1c94bd99eba0e5c5a18bdd174e2f64007906aa0f720dc37a86ef06420c3c0f385970822179283cc5970ab5415e82b85f2a0ef1bd43778321061e079c20585e491130c5c1878291111141d637a86ef08061792839c84f0f0541c613f869ea0df3f9c3e1506d86b2162a835cf7b10c6111c19a9069a02210da833c3e91ead41962b4855a9f0b3e140cd50639eba0e52830c0430159417e44e87b68ffb13dc3fe87fa905320a43c2505d897210f219dc33b1041416e1f48390909312e44245059834e3db4504505786da21aa82ac17d02cd414e2cd83d10745414614589fc906f1bd43778836a09f166c1d1504d80ce1a041ca412f825e203440587130e82029417f80e495df2bb45778552a0970d8c2c75049812e0244100c201015d411e00a801f186941160e68ac4a08705340a7819f042a0952820c36306bd40fe44e8274a07b3d345f3503b93fa40e61188168a06b3e440cd503382fe4014813c169204b073411889f695c32b840a8501f801a2d7a806c56f033e054410a83a90b56226c21f861095a700645af40f78e061d3407b47b98246025a0bcc2b903fa0c92042c5730f7202140bc812b15a605fc0c690091cf6317c1d68009201606741448e6c95a704ac2b18633206a158c8048e7b20460eb40cc877d201614c400485b118be17bc80a426f8d4e1a7c275836a82f31ee4042812b0ae205e40bf900d201105e62b7814d033e06643c28f5d04de2ef45e081791d0d2b465698ad106491fa61fa87e90be93ef62ce81e11f7905e60bc856f029a053c0b38169057207841358324a03b408c0cc47b98ae21ee27e5cf91033128362238610916b08ec10747b98ae6021481387b90256158c50688b51cd206040bf882503c205a40a7814d04d60ae45c28324916b04ac2b18fcb1169283609585630c6622fc506901d02fe40ca80ece671ce20eb42238fd7a03e1f043ec839307d240741b04a0d8ac628347e5c17f02d208c481c4a0d941a16bc7eb8fda941b158c22d86450c7618fc1b0835f207210442f185890312079c1728a0c8f7304ac8029027010a1ee4734812b200a22d645a84d10c8a3f6a4eac0031eb22eea3dcc12b200a158c2ce8085117e27547338e71075a111c80f87c10fb21ee4812839293ab04ac2b189d51f961a6a4eac59d0ac64014319845b0c8a18ec1af90390316161c2c485e713aa1b741265039829e053410a819f041e1e7c0cc50278256158c3199027206f05fc81ad005206705a40a781e104d6093a813c12b201a409a818c18d029d40be6b18369183940b604e86708487373c2338242a04b0fa40cf85e906ba161c0a64f63831a0e047b1424184821b5258fc7d9072902160e6812b200a02142b9857102563a1c2b188b509760e543ea87db0a623de421d843f204e39dc2238e8b0e6a08b42fe819f163e18ba45ac12b0ac60eb48128e76844f062c11388b4a05712ac21d5029845a0c42813c563204b3efc7345021885e02aa7dfcf490d371e143d08a06810b07340958085200a15cc0958563201a1a6c73d8d590b3a10447df469ba01a04ac2b185730c66409434d900f875a3e7e25d83948d37354c208809706ba0d8428e837d08f502160e6812b200a073480785730256158c34d8e7b075a39b4810839307d202141ae836307022b2c0048c5e8d3704ac2b18573204a1a6c1d6839307d202141ae836106c60e0422d8acb1f3e002422388bf18c51a6e2b180790ae607342ce869b0ab540962b9812b0faa3d6481283ad203e111c45f90211ce140962b990211ccd3efe1ae85e906c60e042c38c5f00123efc811c19f029940863ef870d16361f6a80fc32f06c60d7c80ec45b1f3d406e3f987f91e9a3eee3d18a0691930024565469b89761a8c7dd839707020fa404185e90bda232434c869b110940660d68064a02f116c21c50158ac606341c0858ea02710e4808c36308b60d7a807c12b200a4036095856f0ae6221c7f78fc304de0ddc22d85190fb61f3c19f8f79087e125c277842708722dac2a9500582fe059a7fac3a906853f7e7fa87de93bb27740b54fdb851227da7dac009188528fe1bb8a3e9ee30e1c18c457b8af617a25f3c00900261bfa5dfc01720092eee1d6833696d307340ce4b5f8dfe2b2c3ec8a4294c3084c52acf690e0528ae1fe8ff0942b3d4c09f42b78d4e1a7415b86ca8b27134c19b448b800e10660b18a3886f70a24109436b857a1b2a138c5dd0b2507d6138867c83df0ff41bd835c835708f4109412b825607bc0d581ef03ea38e41d6859d0c6615c4722841907260fa41ae838106d631347ac80090916078c6a380110005122e0b385870bd110663ec848b03c6351c8008c4d00121062245c7d51eb2) (ReplayFast.packedGroup 6 0x162c1298381110e2eb425c8aa700120d8c37888631eba41ac19a839717e610fc1f486270ab202c22f8c0410de61bc42f848a59ef610ea384c0bf17ca0eb45d5448d87e23d340cd85ab0d150e3e31a8a4084a70e3c12981b10a8a14fc4ce84cb091a07342ba870890f30a3c0ce4709817e1bc45e28bd5051e12fc513819d13021e142d29062891b1bd4377848d07d217aa246c253017e21e4246870890f3094c1c789cc891b06c4129838f0a8a14fc265899d0de20a3c25f8a271302169c2d28fb2871f2e24129c253071e2de449a806110f2263449c438f836202fc5b780410b3a156c2ff808516e9094e12986f30dea01042c6816d0a9e14fc1c7841506420c7418b830f06522094452859d091a2f545598b53002e261a246c54f0a7e0e3c20a88a50b3a018449a85590a9614fc23c8a1b115d094e1c7848d04a522be4be8938891b153c29f8415114a078c0b585590de61bbc18e830f115e093a1dec1cd1fbd0e3e4a5838f04a72d942a5853f08f22564129438f929606c41de8b650de61bd4020858d136a063454780170a9e162c2a5838b06c612340cc877f0f0a3d3c7bd895916da0e3c1ab43bd92961bd437783bd036206643c28f5d072a02c42ce8b7909722db24dac0bf16de010437a86f30b160d8c2c6816d06420c7459a819103520e1c4df8b5c9297010437a86f30b1a1bbc19488250bd602c42ce81cd03c6058c2ac865f017e252c31c89b5035215c45e249b58ae22d024a5c317064202fc0e181b11296270454283ed153d252e05f86f50de21bbc7ef89b5137226dc2d2894a938306c44d08b4107da2b924d0c0071471261e0038a148ea708e41074639817e2fa2129c753134215c418e830f0ea6094c31c80bf0de22f144c385a7140106c602089c103622ee41948aa1002e20945a180070dea1bcc2c6816d017e2f6c0d48a14938306c405f8bdb00821bd437986f10dde27040b385e70bd605b42ac859d17c2162c412888706c60d645a18ba70cba06a45ef85f71ec2423c3b28f4d033618d431f868314b9271602082c6938302fc5ed81b100821bd4379858d104a221c0b18b43174e06a484141b18de61bbc18e830f16ce06c483f857317be104405885590496197a3a9c6f30dde0c74187824b0cc506c6190830f03ce1bd437785e716ce0c8418781e70dea1bbc2ac81b10bd6010437a86f30dde15cc5ef906d0cb90c8e51380ed126101063a980410dde1bc42aa855713821a7c5f0832317be1bd4379865f0462179c0e68b8d051627da191c0410ea61bbc37885550aae270434f8be1017e2f6c3798321062e157c2b18bdd1686070c35581a9064618d44e749c18ea6155437a86ef0bca01044e0804100c21bbc37885570aaa1a74255827f0dea179c0e685e507d2153c29f8079082a06743c285610abe158c5ec49c195e61044452907e8ea7158c2aa86ef0dea17941f485570bce07343a989c1158206643c28f5d072e270e25d8bf093831bbc2aa86f50bca0fa42f381cd097e0a3c7c648a9817e22a45fc49258de2019c51d86831249235637a86f111a926fe1d685f693773db40a0494b92962fe24d6c4bb0875261600783328d5b02744054477888e0cd222ecf69041d0cf67af839480832f042aa907500810cee7b68142811716ac19740418aae1bcc377804114362f4c045833b0c7e18ec4e8433b817e2f140d485631681022e29f854b0aae010450d8477017e2f1457b85450ac2157c2b18ba508b22f2c5a08447035226ea020c5550dea1bbc2f38557143602fc49980410aae286c0d485710ac62d42020c53f0a96155c2aa8a1b08ee073419d8af7017e1bd437785e508160fa44d6833d08c6118422e8aff003a06643bf87850efa3e3c3a78531011602344c280410b62107c3564985817e0cf42ab85550de21bbc2d284250d5a019c1cc869d130a1aac2af8bfa8d5b29e42ab85550de21bbc37282db0dae21b41e084e509ae1ab407c907117fd26b637785550dea17942ab86f1138227144e185a5135a0e6434e89bf0d02274a4e1c0bf126715c45fa433b8aaa1bd437785e70de21bd449989cb0de6273c19185570aaa1bbc2a5853f039a286c23b89c30c6e17942058aff07d20cea499c5630ac2157c2a2854b08b22bdc2ab80bf0de214fc4998bad17e6111c50d8477067a292250dc6f30dde22be2a5853f115d24ce2aa85450a96116457b85570dea1bc43778321063a0c5c18781a9169a3f042f2844714a216a451983990d3a293456089330526286a5f4cbf503522d4257bc0bf0dea1bc45f28be917822bdc84689ca978302fc19083170ac6070a57bcbe90aaa41d45e086ef0dea17942058af7017e2f942f381cd07d20cec846c1a90ac62d1a19dc323003a06643bf8f8f011a022c2b882db0a1e07ec212833b0be92fa65f480bf17ca155483a8bc10d562fc4846857117d92fa62af8be8a123073404b508f80821694191508d8aaa2222065c97112c2032c450497b8d0225ea845c3cb0745422602385810091421e0e1806ea0f71acc08148c78dea1bbc2ce88c70bc92b3e1d483791151231e37a86ef06420c3c208859d118d2b0605f8321063a0c5c1878bf903522d4a54dc6330da52a2e2ff847a91532f841d68bb6906f003c19b47538de21bbc34e869f095609fc7c6449182fa053205fc49106c602fa248c837039a1bd437986f10642))))) (q (q (q (ReplayFast.packedGroup 6 0xe8a0c2c0191f1e0b840468a5f01b505e60c2824702d100f601e8178853700f44604209807a082214cc03d05a902fe01e855280db00f4192404185320c1c14d403d807a01b42d080410dea1bcc37790750bce41dc2c688250652058c05f83210ae22d0418b8a9e864300f403685a10dea1bbc2f390770de601042c6816306522094444863916a2268455740bf807a01b42d09075111202fc4998bc4832f06a44d240b186c60d5a036c03d0756156437a86ef0bce41dc37980410b1a058c1948825016201b4145819716722a5c18bc1a91341065e03680b1017e0a2c5cc40b18756156437a86ef0bce073401e9075017e02c45e2857117ea06742fd848b0f062fcc5cc8f691ed502c601e83ab0ab21bd437785e720ee0734058840b20ea010405f86f306420c5c2c6858b104a0ca438b816d07ca070c24581a9032e1df47b68a09027e001c42b8a808917010437a86f30b160d8c01e83ab0ab21bbc2f390770b1a058c41281cd0162102c1f4907515ca2d0400e8571033a2d443bf86631e9e116c1ab445f89560fa41d34449864626621f2c54f064241821d8c0ef12390eae01e804104a7167c2ad420d93b2276c34089d68363050c534843a82173dd410840bd8f460842036c06d17aa00f42cf907480db00f402086f50de61bbc2ba8b790b1a2094194859f16aa2b04559848b0bcd01861e5883e807b00f40858061165d019e0d6819880c3018403386f30de206c405e8a5d008201b2033c1b1017a0834033806100821bd437985a514b201b60368b3683f3143c16d84488363019c1d48061041a00f40d886f30de2151429f84cb17e212ec3c640bd807a02f42338bf1041a02f404281b0828f0b6c36a40bd88b600f40a3845f17e202f45f64147807a116c0a3820d00ce423c28381b107620eac37283c110da1b3a0a3ca7b14f202f637986ef028d01b62a5853f1515019e08584c500ce0d8c01e8bb704a60e0455980131191019e02081f880c3019c49f806d017a042c01e86f30dde24d45f883e500c2267c01e8bf1126a06c4129806108b60d841f48841173d01860d884bb041a00f412980410a9e0c8421e8ff909a21fcc1f483a9159e3d340388061015a42440cc43e5807a2fc40d882530a9614fc23d8bff06c218dc1f48ff8861f11a436a42979246262c0768a12817b01b449f810b007a2b7405f81b1123e151429f84cb0a9e0f941068321062e0c3c0e38297017a06b42d480f3135116a646c894f01e22522036c06d02171bc43778f8b0f4a1f8a036c03d036201042a2853f062e042c26585a900da216405c8bf117fa0d0c25d88a9176e111c51845a98a8a14fc26585a9007a06c402086f1016e21645f88151173e2ff425d8b55043227aa2d4c5a90a8a14fc265803d041a06c42d3885901722fc45fe84bb0c0a26f22d4c5450a7e132c01e81b10dea1bc42d489c314c516a601e81b10dea02dc42c8bf117fa12ec30389e8898b221c129406784a6153c2a280bf041a019c44383e0841b02fc1068be4871f07344ee431d839a27da106c20d04a602fc1c78b49007a2fe402086f50de6152c2a2831d062e1c6c59b85fd17322fcc11782190b16221c1ac8bad08b2111c4f3420d817e00f45fc8041041a10b62fe8b36841b02fc1c78b49041a2fd437986ef063a0c5c5f98b99045e086431f863b13dd0e3e05f803d17f2094c41288c6841b00f405f89c517f1019e8478066817b1bd43788061135e27242d289c680c3067c37a86f11e96235201ec1b10be208341d6803d0a9e151405f8253110e0f8433f86f10a7e0c8418b81c300c226c40d484c5017a2d1a106c32104a600f42f888870cfe06c405f85450a7e0c5c1878b3d098a2eac5c08293038612e414581a91355018601e832104a606c42f883ad0a9e151405f888707c2019c340867f0a7e0c5c0e184c511a900f62f8882500c200f4106838f0d5615cc5b8438f8a9e151405f8253110e0f840d883ad00ce1bcc378838e841b094c443857316b900f603088250be2153c2a280bf04a6221c1f080410dea1bcc2c583810b1a19fc0d886f10a9614fc01e8baf0d56131422c8bab097228ec5318a67149a16a430489c9085a27aa01ec1b104a6221c02086f50de6162c2c6816d06c6153c2a280bf07c217c441280610cfe1bc429f83ad041a00f45b886ab098a02f45b6420d8a9e151405f8253110e0f8402086f50de6162c1c0867f03621bc429f8aab0d56131455280bd897228ea01ec3ad001222c400a87bf0f821c743ec803d0076413437a86f30de228f45208269092a10940fd866f0bea0db442140618be2094c41287bd041a153c2a280bf110e0f8433f81b10de214fc262806109721c245f6806712761a044fc406184a620943de820d0a9e151405f888707c206c40308925017a0eb44598b5d04762e02030c67f00c117c633f81b1017e1bcc2a2853f098a2f9425c870f104a22bc5cc87bd0be22fd449b877b140a02f431b89a6915f06c405f8be50972151433f853f098a094c4438bad0de21bbc2a58bf308b2111c5278a4d0d06018450c470f836202fc5f284b90a8a19fc29f84c504a6221c5d680410dea1bcc2c58381154e00242c6816d0de2152c5a488af0ed21e140a082150e1e2fcc22c8447149a181c525470f80821bd4379867f0de21bbc31485590e1e2da42f348af836202fc37986f50082) (ReplayFast.packedGroup 6 0xfd42ba81d68d5f04cc09880a10a820c345fb86af0dc60edc098813311d6143c374813710ee049c368892d03f610944fd8103108e1ac433846d1826204cc475850f0dd204dc43b81270daa21a4436886f013a27ec33881ed0d6224041e085dd083a249a357c6e9026604dc43b80a10262049c319866f1076211c23489fb03da07ec480892d0bb61b441db412f8d52210c09787e30d5d1e2630f89288d5f0284099813710ee1abc5588033006224842c488f68d5f04dc09a846f0b12011a237c137026a0122106c04f00622ac2097c6a90a9a150418d830d025e1b8c33e859d0bfa1a92097c131026623ac42180a10ca2242406386d9165902862a0830d0cfe04bc371820d0ca2193c050828f0262151c18a867f0d9225cc5138a1d13e6034459086ab0ce62c92050c67f0a820c3437186330a8e0c543648131024e04d425784bd096e19b444883b10dd202840778a85019625c4244880b100a11ba050c6e9026204dc093813311be21d44828915018e0974169848908de2c8440387890d5e1d1c3d787b50142038a336c13102662a5a106c12f0a8e0c5433f86c9026204cc106866d152f03cc078868511e119b633f8541061a1b8c319813702662a343368a8501de21d4212841d12321764488466d8cda2242547c137026221ec0fd8974951b04c4099897701de246a1d8c13102660ec2542c137026221ec212841d12ea17644b64891826204cc09a889101de2282336c4b7095e049c3564287826e049c0998135122e24c44978877112a24b414182870dd209a424a81fb084a27ec423882d0cda1aac2f9420d8cfe1504186812f0dc618cc2a383150d920a3c1064a81925e03b44cb4a7b826e04cc43b88fd083a24b42ec892694f303b42728998908704c40998135115a03b444a46ad8dd609a424a86ad0cdd083609b8131024e04cc09a8973110a289c48b88cd144a1ba42728269092a19bc421884506da23f451185d9142e143420e83c0825f151c18a867f0d9204dc0988133026a0edc3738a6314b225cc4428a27122e233428784e514f207ec0fb81ed1446268c10685850b0e17745128a11142e12540198423010204ba53cc133122e151c18a867f0d92289c27282b1026225cc28782db026a233409b88850dce049c53c89fb10de1b5c53d8a230c6a28942c18a110846124c0814a7b824e27ec416813711fa221253cc13112e6143c09a88cd026e2214373812704ca09a44d18a250b0a288c21285890bea28444158493078129a605287130ded299e063825d1fc60472531c13102661a1c341844894b304c4099868107630ec44bc4a518796422c1d285f104120cfa527c31f062a04cc09b9086949b350c525c5751a7929261ae836106c6116c4a74a4187021a8a51ec1a7027d28ee2888478946709b437144538a3a048a227c44f08a602fa518c3c90749286e0d4819a942b3e040a14a058bf641f2500c2c113f307f40e049ef8bfe166435348cf933a12f446749eb8e9603ea4f4c3a5084e0e9a4efc5990bfa1afc35249dd835a0ecc19e4709837a15a44cf83dd0b9e1c242e849db81e20842443c009110d27663ef839693a70f2c1d042b78b420ada1bac375068127462cf83a688db10ec236868a939f165428983a481cf039c02349cd8aa2151c1f089cb826e04cc03849c98ae62c224e3c571162927162338f7693872f3c2b98b60938315d42b88b72937f086435587f6937b119411c8f76937315442a38fb10ab615741f349b7826e04c404849b5826e04c42028090936304dc098813300e20e6404849af950e05bc58249a98ce618a2265c74112810bce17982f509961be24d3c2b10d712686546857315591c7638e86fa84d709cc1358168933f06f40a8499d897a10f24c6c38106b90726023804d086202aa0e2c1c5062607224c3c01d07da2c8a47ec1fb084a17d2240c269092a038c47e80a488fb120429d847c930309a4336497d865610e24acc49f092e0d7a0dac1bb036a01b20d9c1b3037201b24a7c43912973dfc19a48a7857a229a4a4c1df011e0b9c0b545f1880a0e8a2f5c3610bd217ac2ce85f0927f16847ea47878f0e046a49dc59f1273102c1d1493788ca10e249ac16905ca09ac01e49338ade053a492c7e30d4e17f4365491f85d21b8a46cc56f11360e9419f849f0a26139c21480be85370d741b085110535235625c8fcc918f417c35c48c18ea21f7a459c17d115122c60f1816a915f13bc05f48a9829a0ae40a748898792277a443c369066519d625c867490b3118c7fc4857830e059a14dc499053520961e38375017d1efe29085230bd9080e10182b500d91ef60bf85908f4b2c14543878d826e04d40be80468ef70cdc391cf7f08751c6e1b1804e8e2f04dc098808e8e1f04dc09a80468e130af42de88a711351bd62e685cf057a1bce27a86c68de3005c0118c5c8ddf146405f46e58db21972367c3ad0725198e2d083a48c7707d43268fc88c73194c0fa4637892e11ea304c4e5113a0a3c35d45f18a360ba432d86e28b2b0f24827455385821724364420b841602ba2a7c5810ab5152e364859d0a8b1f94365453f8ede2274110828d0d71132e2ca80e0898b06b480c87230331122e30c82bd0ab6167436443e587ba0cfa1d5c5f906520bb42f243298bf217a2102c07500e2081405643258aba165c1ef83218bf2173a16ac59f079e)) (q (ReplayFast.packedGroup 6 0x9841548805125d025609b8133025e03bc43a820d123210940fd8131012a0edc0b1850301420bde36a8b1310d508360988133012a0edc3738163026e04bc07788750a06224405081350d5e1b541d887e310d221b443784d717ee027417b8a8d0b0a160c10688f485ef04dc0998875024e09a424a867107821acc20e89fb122207b42ee88fe812b058c09b8133025e03bc43a85030142153418d8131024e0bdc48c85db0bb2174c35788ff1222025419883b103da01fc20e8af916021ba436c826d15fa19f457d8a8d0cd219ac83d42f7826604bc0778891014215342a0831b061a0bdc546850b120a031c59686d909950bde09b813301de21d421281fb0dda140c4488127092a0bdc09983150a8e135c48e86c90d220cc609983150a8e135c269891d1226185c36542f7878207e641585f482c704dc099812f01de21d444880a102620bdc16d811502220b5c16983b711fe24142ed850b12322a342128481004e00c4014870711ea1dc40b1816116ee1b6448a412f826204cc097897307ea288c0fc832385b60b5c1db85db13ad07e6099812f122e04c44b983f514461abc19182b109ca04d446681f9144a12541348331026e221405081270bc20edc28786d510da21bc1e089fb083a07b43baca170bba275a2f0c137110a04c44b981270bb617644eb8a1703da143420e8102828f143c0a34545907a19c21fac135025e23340fc8a25092a09a41988133122e04dc442813112e6049c18a8547063e07ec212826706461b2436583f502320aa415680ff13c226ac48580311076268a1fac13112e604cc16d83f5076d046608c842503f6040c18281010e6222dc3fd810f01c104660fd811884cf07ec24a82690562099c08cc11902260c1445b80e084cf0ac4272842503f612541348103022218f20fcc331025e04d44668133122e04dc442813112e602842a6831b024e0c542a385e104ce099412e8261134627cc4f085850a16288c1db84250a1e1514365867d0b120c8c3198a1109ca124c0fc4545826a23340998917026225cc09386030c3e187450c832309be123c4634331825e04c44b980a102660c542a386e70dd229f41db83230d221512133c12f115617841338135119a04cc48b8137110a04c44b980a1024e0c542a3831f060a09d44a08731116e194444e877514221fb44d180311012286419886cb0646160c27287d302ee288c09c84250b4e029c4d5805103951fb609788ab0bc2099c3f648ab826225cc09982db05a60edc28589f28bc304cc0978917026225cc18a854705520ac44f085e106451fb609a88cd026e221409383050ca216245084651916e124c40243318c06186c19184e50d71099e09b888503ee07ec4d18585144504be05081370262049c0998843025e03b4151887f04ce149c299852d091e122424984951322264c4c18997066218c41db86250c9e27ec0fb81fb128a161c4ca464f826209942c489448c4b153418d813110de218436986330cfa180c30d86248c6315342a0831b061a193c265ca330cf90cc6098813305920b3c4b282f58a160eda133c131025e03b409b887f0546210c093813305ea251401881f704ca0cc41db8651132a1bb421284cb059225942858997121609940fb8031026204cc18a831f00a2015c2d480e503961d0c09c863104cd132e13284ca8ca304dc098887f024e17642ed898f012a255420e88f3059629c453443319086099409b813101da21fc15181270dce0b3c26542f5826204bc076813710fe210c050812702660c542a387ed06620bd412e826904c225944cb895f0b0a2654212850b076e175c31986531326141c369886d078229e42f0c61d0d95175e09880ed026e21fc151854d04ee07d453c89990c061ae42eb885c8a1715342a0830d0ca228cc0fa4331825e03b4098884302660cc416582c9059e25544b283b702c6176c4ca85e1122a142c4558982922b0c6c186824c9157195c2a747ff87ea1b2a285c137026221fc28587430baf0db447e450b826e04c4402887e866304bc07687ed026e04c443f80a1024e04cc18a8547066207b40fd8955132a175c2c385dd0bb6260c4c783b7124a108c28586c90daa29e44554331825e03b43f68137026221fc1518843024e25043a0880513060cc42c489968c4b1ae44cc4331825e03b4098833112be210c09b887f024e1fb415189410e820c1440289830b0e26543ad89fb0ffe218418a8547122a1b2c30186251322137c4974331824e04bc07687ed054625043a0884306620392497c0e5020a113401380291595245609782a301da02840988133062a0c7c53c89990fa61ae430385a712be16a441dc1450385201601980e48fdb04c437686eb132a16144cb4331826204bc07683150a8e0cc4374854b13310cc6097813101da210c09b887f004e00a438587c70066260c10a82a30142153409381330aa2151c182875b020a0a5c3c7899106620ce45da83e10b421f9422c478f826604d421f80c48da3119421e44cb806207dc26580e4825f04cc09786af12611ac631a86d28d5f151c18a854a87eb150418686910fea28ca097c131026623ac166813710ee210c35482a5025e24bc13484950d5e1f8c1fa81ed03f624042ed892c87eb1aa43f182690dd204cc09b8877026223ac09389fb0f5e1fb4416878f14f61c1449685d90bb6249c480850d0102) (q (ReplayFast.packedGroup 6 0x4dc442802d1356015c0f98135119a04c44b984e50eea1a4424a8269102a04441794775826e221401689ab03e61c0451186e901fe04d44668127115616142c189a3142209943288304805b03fc09b8885026a233409889730106186422486e909ca1dc417f81f703f6268c51185850b821a445098495083e016437c802d0eae044c3a080e08ee318642248137110a04c44b980830e02288c2e08a13083e01643b88713014601fc04087748ee304dc44280830c3211243808a230b82284c07f875902091c0627286e901fe04dc4428135119a04c44b980830b46049c0998267084a1a4445584f7105620b41b6873113f61c0412e89a30d0a16242858a11076e124c287880c8c3303fc09b8885010616fc2e48a231426016427186190eb21be230cc137110a10940fd80830b460aa61b685f281ff04dc4428135119a020c17d82ad01fe0aa415889ab13c2289c2df8a230ee200c430c89a30c06280a3b8c137110a109404185a3014e1cc441585f28c3326ac04185b713c204dc4428135119a00c40198029004e268c5088707028a1da409e854f0c322d2a3b7c6bd083e417a3b1c133026e21dc48b808303e607ec47d85bf0e091ae62a0830d0d721b8a388c5bd14b11ad63b7808313be180c2d18131026604d435983b70e2204c409988df05b6140c1d88a5909ae1d8c35a476f8106277c30185a3026204cc07880f30d660edc3438501059e1d1447882a50d6e1d8e18788548e8b04d409987118c3618740624221826204cc04189df0d660edc47582cd1086180c093828314c60a3430e890304c209d43b782208e0b04c4099892d01da2652380c03104ca029c07f89fa8d7317ec83c46b38a820c3437186af8b2e2812348c69114491126098813308911a9e16786d28d2304c40998a808d0b04c409989f312c203bc482423f843208fc21c466b8aba17e42c546698db21a9a311c5e30c0d170e2cc85c3161d185e22c80c48c0f15742cc85f91f8e181434785ca8c0b165c2fc85e68beb07ec21287010a9517862fc80828ba7102c4e845a78b2e3f1a2d2c40b074d152e0fd85f28a8b07ec212882689db12547f9448b8b360f441d243f5826e04d4198c18d008d0bde20589b6841b04dc099806e83f306340a641638abe19cc2c6412f83a63f7a050c269092a13b204ac0950d0a1a0c4cd409592f625ca041c137026204cc050812f010603cc0788871012a23b40fd842502c607e41db82cf05ed07e60b18133025e020c0798137026203c4438809511da10943768127062a151c0e588fd10560f0426b84d311e2239c36486cb0d22185a0e5c133026204d44468489092a23a431888ee82c704cc097808301e203cc09883150a8e058c152829f11e2237436586230915058e041812f01e603c409881330a020edc27f88e50bc6236c1658135111a13f4474863111de09a409b8871012a23b421281fb024e1c1204ac12f010603c407981310266025428084ff076e17644724095825e020c07980f102c6025409881330d5e23c415284d70dd204dc4388135111a02842a6831b024e0f0429b885f0e8e1ae430181cb11c200cc0fc88ef0b0a19f40278ab10db21f8a0fcc131026a04cc446826901c9072e0b18131026604dc4388135111a160c2c388ef11ae09a401880e482c704c409a8133111a124c24a88e10b0623ba04ac083026204bc07980f102661abc47882a50dd204dc4388135111a02840938529083a108c47288e10bb217742c183b711b623bc16781ed04d20902041c12f014204dc098812702660c542a38891012a237c43d83f502c62a3413480830a52109420e897512da17642ee854b076e25441d882d903da0ac41204083825e22440b18a8d092a09a41fa81310266025446f84d9026e21ec0938083076e140429b87470396201426589690062161c49e408387ea04bc4488163151a12540988133012a237c26c8127041a14dc3a3814907822114134813710f607e44b685450bb61abc4a88671076207b40418605100a028c4b7833112d11516098809507ea04bc4488163151a125409988df09b2049c10683c1105625d454785f489971d1c072420d812a04c409784ff12da07e62ec81cb812a04c44ba812f1122058c546849504d204cc46f84d9026e21ec05086af11fa0ec4415882305621d6c44e85450fa6181430385a50b4e25bc4ab896b039616a20b1c3f5026202540978133041a07e40b184fd0a0225c431883b687eb04c404a80a102660c542a386e70dd229f41db87ff12f107e60988095025e2244247849312de25a41988583151e04c44ba820d026e21ec2c4893d0062029c39881f8866304c409b887b0266237c2a8854700a20164388896a841b04c409b887b02ef109421189750b0625a20b1c12f026204cc04a88df09b204dc43d8891024e0f043db853710be1de439282e30e8e058c4ba85850b0624f44b482651009058e09781310266025446f84d9026e21ec44880a1062a15442a385ef03f6058c30186cb07621f4c2d285a712d616a40bb896f0396255c1308745100a01443888968839704c409988df0562072c028876283970c542a88547063e072c1f38563028a0ce42c74177826204dc43d813311be0c5418f860b0f76255c02881cb0272051449e803104ca05da0b1c131026e21ec09988df062a151c4d389790d96186c30e896f12ae) (ReplayFast.packedGroup 6 0x12040638115849e2422082c133026e00b443b8103014a1ca42348731122e04c447582cd026a225431981050d22120406380c90226242449586d30cb60eda082c025026600b448b813111d60b3404181270146041418282a1053e23ec48185b70b8a0404324855a820b04cc0168917010604c437686e714fa1c141db85990d1e16ec2ad40a3826a04cc016889504ba098448489030a160402012c103026600b448b813111d60b3409b88770892041429284e109ba0a5c4948115004a0edc3f180a3028e0294394811908d22a6a0a3c1350266225409b8877006600a401389211596047619c8bb482330454099802d122e112415286e9026223ac1668135112a020c2d1854d0636049c3958731113a0c1435b82690c0619f434840a3805a04cc09888eb026e21dc040892700fe240401283b7022a040c48b80830b4617740a390570e0900960998131005a23ac09b88770146249c012807f0bc62402012c02d0266028c4938449020a1374494813109c20a5c2928917054a1ba408188eb059a04d444a813710ee049c53389090a161a4413486f7060a1c4c3b080a5023a009401980c9124224ac1ac82f0814704cc0168449020a1374494813109c20a5c2928917054a1ba408188eb059a04d444a813710ee049c0408a671212142c34882690dee1c4c3f580a501460094019805112420b74178838d068a0fca08ac133005a0a3c48b4105826600b448b8449054a1ba4081813111d60b3409a8895026e21dc09381050d060edc07689270102143453384ed1212142c34840ed8cfe150418681310266112401689170d060edc3718633010603b42ef82870c923f1a082c133005a245c15286e9020604c447582cd026a225404185a30a9a0c6c09386bb10aa217c430846913f60974134826112121a44481850b076e143c36983c10c66123c3c4867c820704cc0168917026223ac1668135112a04dc43b80830b46049c29a852f083e109420e82970e0a249c2e085bd08920abc07686bb10c227ec132826911ee03fe2c2869081db04c4099868300ef17641db402d805a040c03b828501fd01de09b8131005a03b443f808302661bb43748705133216f42df898b00ee01645374103826e04c401680ed10fe07b40fd89550e0a176c09b8131005a03b443f81fb0e0a020c09981f30b5217044c585bf14f2112415185a3012a1f4c42f875b020903fe098802d01da0a8c421812702660c542a380ff0a4e14b4244848f092a124c4c989910d22260c318864f076e27ec312867f14c6186c36340ff826200b407688430106168c09980ff04ba09a413089650d22257c28583b70202112453c8a630fa6217c08185071326194c2f085d70e09040e09b8131005a03b443f8127078210942f087048203020c2a683150a8e09dc30e89ef0d8d03fe09b8131005a03b443f82a30106168c09381330dee27ec13a836d10c21c9407f8101022a040c53c84e3052e16f42fa8704822b00b40768131026e21fc15180830b4614942f98705022a112435d80950bb2176c479898e822b04dc098802d01da21fc04181330b7e1cbc2d44101824e00b4151827501fe1bdc1b68713026e04c4076887f0106168c09980a300ae01642d482970b82152c38240ff826e04c401680ed10fe0a8c04185a30266107c21282970e0a16f43048448805b020c18d81370262049c099830d026a25cc466888501fe0bcc18086910dd6125408a856513be1ae41db82db0a1e04645118597005a285c2ee89d7140a07b403f86f714ce1e5434281d702a60932016c127026225cc09b8885026a233418086910dd6125417980ff0266020c08a856513be1ae41db82db0232288c287802d0b461074040810103e626ac2df844909ca0f0442f86bc82031bdc08187130202028a08ac135119a0c0434884950dd60bcc07f8137110a04c44b98083024e04cc18a85470646288c13381fb084a046451382db022a044436383b70902166434780310066268c2a78a10864704c44b9813306460c0434886eb05e600b407f8137110a020c2d18127026614cc4fd877110c226ac02b8ad700ee16f422484e50d7914ce09a88cd06021a4424a86eb005a03fc09b8885026225cc04185a3024e04cc0f981ed1356275c30c85c10bb6112450983b709ca1af420f850f20bd0c06179802d01fe04dc4428135119a020c2d1812711560c0453b85f5144616142c189a3009e00c4554430191560bcc01680ff026e221409a88cd026225cc04185a3024e04cc2b289df0d720edc37385e1144607ec08c89fb0a5a123c4308a190d7a186c51342f3805a03fc09b8885026a233409889730106168c09381330602097413482610d0a1a444f0850b076e143c179861d0c3e112450c84e5091e1af43f0885f00ae01641e089ab052e10942e08a2285e704d446682690d220974342826513460bfc041854d062a151c2c2863b14461b1c3808448805b04d446680830a9a0c542a3860305e6289c363802d04ba09a4342863b0d2100b609b8885005a26ac0f980ff026a233409386210a6614b424a872f0d221d6c45583048c43151c3018137110a00b44d58135119a153409881330c4228443ab84e309be0a5c7ee8a188eaf04dc4428135119a00b44d586211422015c0f980ff026225cc093872f02761d5c3ad80310e82268c070858902221a44375830485e7)))) (q (q (ReplayFast.packedGroup 6 0x21d403b8919084a07ec016889104d212542d180a5021e038c154874281db04cc487813710ea00cc0148027121a2b2c19c8ba8814b04dc0998875084a07ec0528731105613da070c1370266009404080ef10ea01dc48c8503005a224424a86eb0106168c093854480ef04cc012808101de140c0168891092a1bac041812701fe01dc47a80e10a6e1d1c09b813310ea2244134849501ca00cc2c3890c81c3009404080ef026604dc43a802d112209a437580830262107c20e890f1222170447c85d903e60edc16d80e1019501de041802501de03fc09b813310ea140c016889104d212543758131024e03b420f841d121e24442de83b102021a0403b410181de04cc09b8875024e224428180ff01da107c48785bd07621704157803103ee168c06586bb0222216c3a080e281ff04cc26b84d5076216f448740ed806207dc051c0a30a6e052405240cb826e04cc43a85a3024e14bc20f890f0b8216f415783b113f6218435d4081826204dc43d80830266020454781f303da16a44a885c112d6107c2ed80ca81030094098813311be136409b887b005a224413486eb0106168c0938081076e0384065841f084a10744b5897512da17042de85dd0b520ec44a882ad0d760b6481f40cb804a04c409983b701c2140446f84d9005a224424a86eb0106168c2a685410636049c18a8547061a04d41e0885f0fa60ec436389ef0c7a093c23d80ca81c30c542a3867f0d8e296204ac131026e21ec09385870129037e019842301ab132c29b4081804a04c409988df09b204dc43d802d1122125437580830b46049c04085f9012b15144ba4081804a020c09885290b4602042f985f912e9020609884ff12da12dc09988df09b2168c18a8547104622743e983b10d8e170c311402d804a020c2d181370262049c0998135005a03bc26c80f110f622844bb80810b1216144b4817712ea124c37684f7105619441e0825d0a020bd43424081804a00b4077813101e225dc09a88a1026e21ec0418133127a00c4040856513be1ae43a283b714b21c3c5584081804a00b40788135026203bc450813710f600c40fb89770106168c2a6831b026619f40bb8081014e014402b80590b5225ac2e485b913720ec4324864d0c9617fc04a80cb16590206098813710f605dc09a88a1006207dc132872d0e621d0441585f312ea160c0708968805b009404185a3026e04cc06a802d0102224443a80df01da109421189190b062432076c137026621d447a803103ee03b405240df826e04cc43a88f50062099409888df0b46043c2fc891909ee20ac45b80de81db04dc099887511ea00c40fb82650e5a1cc43a0882b0be624642c1890d01c3124c0724081804a02043198083026204cc07980e111ae03b42fc88ec81db04c409a8133004a03cc446813710e200c404185a309ee2084415846901da072c1db86870d4d03b645b826501c900b601280d50106168c016858901da04dc09881270266224443a88df1232243428186ed03f6109427b8493006620ac39887ad07820294053837109aa134c03d800d084103b601280830b4604dc0988127026604d40798871111a23b447086ed03f6109427b8493006620ac1b687310f5a0294053836f06e20074006870b0f8e038440684d50b25038601281310266140427e83b70c6223a206ac13102662a3407988ee810300942a6831b0d6a19f2016c133005a161448d402d804a04c409980f30b0a23ba012c137026600b448b8877004a07dc0fd88f70e0a03fc01680250266245c09b887703f61c1404081f711ee07b448082ff026223ac09a8895061a125407080e3018e035448440e1805a00943b18449026604dc43b81f311f6020c48b81fb0e0a170449184e1083e0bec181813111d6168c093873f0e82227440586bb0a1a03b449340a3821e045c44580e2810304cc09b887703ee23dc09a88950066161c4904025826204cc01688eb026a225409b8877122e0094081810f00fe020448089270bc6028c17c829f12060404348849501c204cc0168103026223ac09b887700fe240404089270bc6245c1db8115022e0b34187873c814704c4099802d004a040c475813710ee01fc4808081124e178c1db86e7022a045c0878917059a04d444a854d0636049c08281190d22028c3d7894108d21d0436980e30c66123c33e861b1251046624a8269128d041608a8133005a04c4475813710ee040c08b8025122e0b3409a88950106049c018803311ee24842c486910dd609a43d7894108d2027408285990daa04641db4115826600b409888eb004a245c1668135112a020c09383150a8e0452081c025026600b448b813111d60b3409a88950106049c18a85470206045633f82830d8e180c2b286b9076e1b9c1108691092a09a48168940820704cc0168917050204d4099802d112a009409b8877020600c447b80331242162434882690dd6245c09888eb059a020c0938941013a04142cc811502331a3c2a74115810604cc0168917026223ac1668135112a0c6c093830d076e27bc2878a670229041609a8133005a225447b89210b121a441348495062a151c36386030ce1040e0128103026600b448b813111d60b3409b88770106153418d8127014a1cc408281190d2219f4051827713be240c53e829f060904660998137005a21dc081813111d604d444a831b061a) (ReplayFast.packedGroup 6 0x2eec15087c10db220446b082f18d5616ca16dc55d05b61b641718447149615d4150c00f0aaa355c6ad81a917761f047a687d903320a8436742db85b60b8e2ba8d5c85b7292c2ae800f0aea0b6a16ecd67075a35aa16dc4471aae35846ad84b917760eb4133cb1f0f8106c60d882671a8e003c6ac8d691b32360c20190531a660a0411c8a2e859b0a2c13a42a9851229547b542a38aba356a13ac1a9142a286a133c5751ab206c62aa82a905461b6413b84ab0362099c13a84471ada361c20182890bda34dc0e6823913ed09d62aa827508761fbc3fc8f590f4620dc1d483a30806361c15bc2891ed50a8e15485550546099c15b84471ada361c6d284030516414c69b8d9f047226340d4821318523dbc56342b784ea157415b4275801e15546b28403074609d41d48fa7106d099e6a5844704cd0ade2aa82b709560e941d383a9080620dc6c38d8b1b0a1f0c10c86ab102e283215bc55508761fbc7ac883707520e8c2018d871b1626fc6c2426784ea099a154c2a90db215d40d84277891609da0d8cd3d1aba35440078447043206c424584ab055f0a247be41b19ab609dc0d484ab03610aa62aa8575054734f46ae8d511ac2111c10c828b04223df43d084ab10c60e941d4883684ef155c2aa827707490a861f481cd0bd90a6e1e780be852f1324012428784320a0e14684bd1ef90a060d48d9684ef0f3c15b42758002007c1058d2e84d3100c82942678aaa350c6a58403088e0e9c4c684ab183210ec004873684cb1fe445e41db8956076a130cd55049b100c1d1824185360e9a110c447001e07ca105c403149107ce01084651fb1076e1d483a4839703f40cf807482ef0ea41b18aca82931cdc21d412d854a14fa04fc6e7013d00c62478030814304b40504147825a1ab209dc3731049049e46c83a2823b0ac43f04119825a206a08bc00b147904561e489ce804f125401341058b3628c2081c56b08ae0d02080c597065103fe288863681e3165c1d540ef8ac61ef2076c5ff0cc903962ff86e4805b15a401640e385ce114a070c569133d037e24d863881ab10cc10540cb8ace0f92052c4f50aa5028e2b7833e812b0b0427886c8810717e42c64081899e14e4266407783b605aa02dc4eb0d8d00ce0fe81e6805b06f40a640298d963f24363402784d219ba012c1310266020c2d18025004e03c40798033076e025401485250a5213fc472802d11e20a9435d885d06da04cc09b813110e217642a588ec805b04c40998033076e009401380f301e2020c04a8029096a14a4292802d026a2234134813710e21bac2d1812700ee166434785c30ab6238c2e285a900b60efc3f38285010101de18a854700ed025618a85470cfe19b403bc6b30d8d00a60138285026204cc0168025004e03c409a80f3111a125409b88710dd6020c2d18077105a02542d482a103e600a429784d709aa23c447185bd0be623b2014c8610b4604c409381330a6e1aec01488f0812b04cc09b813110e2049c04a8537083e109447185c111d902560988133012901de0168025004e03c40988135026603cc4468269026e21c43758083024e02042d48077012b135c26a88f10b92238a03bc1330262009401380f3024e00b437580f1026e21c409a888d04d202042d484950106168c03b88f10b7e15144764081854207cc4fd4077805a009401380f1026204d409980f3111a09a424a813710e21bac04185a3024e0a9435d89fb10be07ec0f983c111da16a420f85c111c500ce0168025004e03c40988135026603cc4468269092a04dc43886eb0106168c09386870a020b3c01988f109ae0a9435d885f10c20f044fd841f084a07cc47188ed0b8216a2019c027059e00942808687005a03c40988135026603cc4468269026e21c43758083024e00cc26a88e30b7a172447685a903f60a8412040338106009401380f101e600a416785010d0e00b409881350266223424a86eb024e1ed423486b0805304cc09b813110e2107c21288e30b7a23b2013c02d0dd6009404181370262049c0998891092a09a403b856513be009c07784d910f61ae41db850101be00940988133010601dc2b289df004e03bc35c83b70a0204dc43d84d90c0600b444884950dd6049c014841f078221140524029804a009c07781310266020c03b856513be1ae41db8501026e21ec26c802d112209a424a86eb0b4625ac01480330b8216a41568057027500ce098813710f6049c4ba842501a900c6072844d05c61cfa014c13112d204dc43d84950dd600c404a893c804f020c03b89df004a224409b813310ea02040198029004e243405184d509a612bc4878acb023a244a051c025026204cc46f813710ea224404180770aca277c35c83b705b6140c301802d04d2125437581270146032c4228847078227ec20f8425121e24642e085bd055d032e24a80a58c6a2602051c133026e21d40128891010200cc486803111ea07ec2c38918810304c4099808300ee15944ef86b9076e009446f8503026e21d4301802d112209a424a86eb0b46049c04080a51232028c17d81f311f217042df890f0ede0ec2051c133024e224409b88750262237c28180a512320b6c051841f01961c4448740a583f610940514081810601dc4ef8025095e12b45f740778266009404080ef1122038426a84d3095a244c0768083004a02040778133026e)) (q (ReplayFast.packedGroup 6 0x12ac1f4843d0f920d5a01fc3b7060a0b54007803f01ca111c6998d8d00420eb40bcc70b15961f7c1a3839281cb366469b8d9100420eb4187403f876e0b5421f878f03c200fc2408571088e368a01fc78f096e003c26985570aaa05e401f83a7074a0f3c14c86790cc206040728231049201b402086c3145a041c0cf82c48533101c14d403f853200fc2a1867901ca132214cc5570aaa12ba01fc78f096e003c21f855505360e8c1b88299018a01c403a8205007e067c25843059b2e111c6cf41e18aaa11f40bc8305074e146423c8181093a0314083806d049207840b5430588fa28ec2888543093a1324062841d020e196c18244d38432367c267c289099b06a4265ca39046227f225bcd69088e35b225ac28904e910762ab841c896340e451644af8a2a144c32e85770bc9128e03a842f00dd0a6e1e2829a891f05ac58b81668913061c0b444819b3615c41db437f86fe0d7a234c3a713d21bba1acc6d90d3909c61ac827088bb06a44498bba88b3050422e8766860b155c2aa86cb12a61a7a105c1bf036e01b20a3cafd0ae22bc2050c1b101421574105830508b236346cc8d971ad208640a3445995ea10ce2aa824c85bb1dac3d1843284170c14007820b05ba364425d86a308760d8c4a54147801e2eec1d687c7028e1cca16ec20b060a157416e87c70f861e8c7bc843b0872116c1af858102d208c47db84bb1acd0b760078837066a0b741b1835f06ba116c1f4825b1ff2363a105c305001e082a224c21908650b263918334828f1e8c22440a183620c1400780a11b3215746cb81471b1a2eec3e3876b0501051e6c1855d1b2e15c46cd8d99064e15546b48219028e098422c8497094203941648d9d04621aac1078b070c21051e6c18d691a66008410c800f1f4e360c0078555106e0cd41d4836306960da41d289e7184a28ec0c3849d009902860d88305028e0282157c4bb055d114e36c865e8143003c2ae80a11b0236145dd87c31ef226b2050c55d001e02846c88d9f17761f0c7bc89371a6d113619184378ed21e84219c449028102862b8855d001e02840f8821906461e84419820f0c1e08c433384330593155c330865f092e114a0f8c2dd1a5610dc41b40a18ae2157400783230ed21e84419844d04323dac0a081430c1e283410782a503e2199c375823105920284461846908673684219825a88d3155c330865f093a114e28d8478889b003c6b382dd1a56008418744378f863de449b4147860a15740a38d871b0a3594007821906770cec41b87c707731dac7ce433b8aaa0ea41d284ab08761fdc3f785ab0675096e10c800f087208fc3f78f6d1eb2050c2d58836828f003c0a381f31a6d051e2b8800f064e155c2aa825b04c2116424b84a30942051c10c83230ed21e8441981410286083c108860f141a07c411882c9054a1bac33080a108662312191c8631ef60c8a0a3c55d0aae34ac6b58d6f0042119449b80e50cc219743f887f30fde35c436182310d9a0b841f88f590d56036441b8a5d0d120ed41dc84b1028d096e12d845b086e11941a58d2b0432278c141857d01ca34ea12dc00f02a6155421c87ef0ff23db47ac87a3106e0cd41d48369074a0e8c2898121089a086411f820f042205040a1895b0dd20b24152825b03e204a43d9444d83e634aa224c16d2072083a21bc4331a5e119c6c444338ae2119469c4305860a35146a384bb08761fcc3ec8395075a15746a44423875a119426843058aaa2b8c1268304883f061c0264305860a350a20ec6d902d20fce2bf865e860b351c2b88d4d060a1fe445e843b1a9e0f9625583bf8db209da1d5c7f90f8e0c8e21c834b06690c163d182f51832005c004870a85eb061c0b4823106f634fa16acd4b088e351a130c4e709de0e920d8c1b105aa0982151c70b0ff220ba130c1b105ea0984191830505460eac2b9845b001e355c6ac836106be0fa41b183350f821f647fd43ab9abe364c007855d07563682151c3bf0ae6355c6ac8439001e1fbc7ac8bbb05450efe6c98d9b001e10e43f78f59177615746d043059aaa15cc6c442618362098416ac2d50ae60c121dbcd87088e360a182cd5d088e356216acda3088e366a130c32305ea06c4130830508b615cc16a43b1843222d216ac55506e22bf46c4840305aa0e9c1ad837d0af202fc28a85e4860b09842aa85731b12366c20183a7074612ac1d48305086d09862aa8ae704c10c8e0d8832286e30fe41e283a286db0fa47e983a6864715d418043058fde3d6441b43018ae2357a17ac1b11a7a15cc6a641b18aba06c216dc7c706090a867b687991ed506c616d81b106da0a846c68d591b2e003c1d68d8303520c0400782f48603000c3838f6d0f0a0dc2150c00f06460a8217ad00b02ba0662150c00f054235746c883ab1b3d0a8615082f5076235ac1808d348763003c1d5cbbb0f821f1c7a6876b06e306a40cc8155027d0bd66c782f51acd0db669e8d451a86352c6a4836d1a8d0dbe1c0835e86db111c1b68009148230621b6cd27003e2752194c3ad001e007c5af4323888e35746c88d9f075a34dc00f830f89763d9a182d04106690c0e00f870a8603003c17fc01f14aa0bee10c875285f326ec3cc42f5801e08646988239041e28bc3d0879910c6203c41b85ab14190b6e0d882db05e715d46ac42819ad20a047f242a19ab606a46ab83ad001e) (q (ReplayFast.packedGroup 6 0x2d6c7408e151f56154c74183bf09560e64260843d01ca02fc3f8836301d23e3c02480990111154e14688ce86d7043c2b0855d0c0601e429b879b0fe2267421e84ab0aa62ec47868e3f08fa0dac10c895c8aa7158430183bf056e39022a7c10f0e921bec25584bd0a6e3a0c1df8e808a970a247b5879f1435124e2b184928a87043c29b449380d215542ba855f0a5a119424983e90ac20e9c75b84ab021e10f43f9828913d514b62b08de48927007403484650aba158471e8eb71cfe3c140878537051206a47d64367815201ba1b2c02108ca1f343fc897d06d901a62b18068811b007438540698aaa01a41a2852d003a0e94255854b011a157c140843b0ff2124c385408d8aaa01a41d183e9074a0d14296846509560074028843d0fe23d3c7c782e106ae0d9c1b48365021e036c06b80890a8602322a5c54b0abe003c2aa8069074a12ac1a2852d003a1bfc3858f4d0ff210ec2238dd70aba1514704454b88ca003c2aa8069074a12ac1a2852d003a1d222a2c1a903db0a240cd40698abe0d142968069075200740f682810842124e00485751b52369c616841d851209de0c3825d82d240940b341ed88ca0d14296855f00d20ea400e80510aea15c40878277088e10e43f887ef0ff23e3c1708f590e16035c06d832f0012124c12e8365068e02340f6808884ef398c7178e1f0512233c73286d9083a09dc11884ab1eed01a62a2800f07520074034834b159501a600783a9003a14fc2238b2515960d8c1b480691879117e22f87488a8b119400783a9003a014429f8441021e2b2c38186ff06d20d941a3873b1f361c9c06b80db0112150e12e81ed83da242a29fd081106d01a62aa870b0e0e1d243fc8769095610e41d3843f080e0a6c0748049009a01a40b680c5042a050229bcf8f05c214da1b6c36d06ad14de046904501b514ce08787270e06073439d816b0462036a296c55f0a5a13b408581b1001e102c29285328a6b111c26c45338aaa0e9c25583a90aea13642238c63110e371c3e184651fcd14b62af852c8a5f11943c5452d89da0ea408581b10aea102c2928c430a53005c1b488c88a4b15540f1857b14c914560108dc28a1f008461844ed8a2a042a274c5610aba38ea1e2c16f158e13a401d425b888e096a164c44705910a062238db48217157c08542758092011c1b1816d0bed042e1e2855f02161584292410b821606c414084ed0a1e0f2c1e88d7b183e35e410c8007200e09d2287c555074a12ac2b08c1f1a5a005c00384650e9113b62b08d62836315540d88939015215542769089074e04d4074850e8a2b155449c41b183620f1608585611ae506c62aa852907520f2c1e883cf078a14940858d7b1a5a35e423281b115de101c1d384ab0a2a130c21e85e51afe1fcc2f786ab102216b20d8c0e90712107c0d845298aaa0e9425585610a4a042c6a08d631af634b410c8465087a1fe42ba87a31aa6083c293c187207113b61cc84ec8a4b00fc6bb45178f46214a287c4090535143601084650545142e2b08ef6829312ec0a4450389763d92280c4651ff10afe05482bf13c913fe2af8f1a89fb0a3c81a44f7802e008461c44ed8152138c28b809089d3067c04c807289c702a47ab809109c30bac09144dd881613662aa84d5874e0e8c25583a90ef5134e2059052850315846a041b18aea354a01fc03f02160a040d843df87be02fa25bcf6b0f321e747b68f4d0282282c0ce44b194da0d82138c8631eba290c4c240df931a061c0b3816901be09c215cd01306690a0614080b30702107a140c2b90501128e00a870a88bb002400a844d875a2d7a211cd91088e363217cc3a70746144427484c885c70e04026410b807e042c17142f383523d4216ac0fd01f10b360b682f885771e847b542b985760ae4251831305760ae4056806e8217157408541f180421c1a085c10b03e20c1416a800f076e08542ab85550ae2366c25b8275059a09fc26a8d9c83e3042c223830505aa003c1db82150aae15542b88da3096e09d4166827f09aa3692085c55d021608540f88d431b023614007845c83e3042c10a8423001e0bcc007844d03e1108e6a38d451a92108c69344af89763e92179cd971a66363401089d4821715740858d4b1b32361c69b8937095e1fba085c2150216350c57882f306d702cc05b828106260ae4159807500de0dac1e283cf098602b405f8389083d0a06135822e8217042c0078215095e09ac3cc87ef016e08bc15c8075075220dc39987c702da1dac0b48281046224dc1078d2a8217351c10a8d271a7e24dc144810a87731aac345433b828616cc408876485e7362c0078d850d5618441dc883485c70cec1db82f3088e0b8a229c55708a50cee2ae803f06762934258800f042a134c6aa8d851b022eec1d687c70e66055c385433b807e2934258821509a60cec6c344d79eea10e2269c21509a5135636c826e8677003c269833b1b09134e00785750646356c3b48f9c86d7155c2aa83a50d4a0f3c1b544b19ab215d46c144af801e08547b68f59028620dc0cf83a9093b02dc03a40a18aea350a01fc1b1007e0282240c10900e910ce14487a30e16034c109403f8aba00fa162ca55042100fe16a803f096e0c140078433058a36646c88d370d460eb41c0830f002630a2219c78f08650b1610c84b485330da456541e185120cf2072c3a50746) (ReplayFast.packedGroup 6 0x13444ee839506960d3c3ea87db10823d643a68f69065e03e410884430c63096440f46258ac636ba2d7c28b033905e62d78021069200dc1448625075a05e40048563189a15d413b8e1a8c4b158c72745af88ca0d2401b82890b5e0d1c22389370fe61fe42ba8f4d0f46067410981cd046205ac2b18e18868f158c1a3461b81a203ea308c2bf1ead0d2630880370c3637dc14483490c4715747004349801e06a41d6819b1f661e14431870706920cca30dc0210c22003c30d82a90b75186e01080690c22003c01b82a90501184601b861b0c4618642238219055e18421a8c351105d188e0d4800f006e0a244fe819b0aea08c43c28a391ef61c1c6e08355105d186e007802108ca188c30d803705461822311c021001e18860d4861f851240d230ec55d0ac639422ddc55d0b75186e22381f28c3315742af8e088c2315746fc46098aba157c79a45e18976175e7d18515888e26b21a3c55f1ca50a062af8f2e80d3003c38587c70fbe0eb41c98347130900de01b828100d2158c2f04069850200dc03485d7001a14522ebc281006e13dc2eb80170046158c14080371c36107462645d78bae0a0401b87070f0a13dc2b1855d1cb217d614485f3835a066a2f0c5611c71175e140803700d214562b18cd289d3157c2b18e5a850300dc1408dd309d2086401b85e10bae002c0d385df145a08c451c85148bc313a410c8281006e01a40078cc5034e050c3b38f69056d17662af8ed489d30a0401b85da850300dc14085d90502008401b806909d233d22dec55d0abe3b6a140c021050208642de85d70bbf002c2ef45d7806e01a42eb45df834e3d422dec0210b7a0a0601b85bf001e0a040d382f4850300dc03482808bb7157c70145d98ac23aca290c5210245175e2b08d028b7f157c2b08efe8b77157c79e44e9806e16ec3b4855d001e000c7ac86ff0e423b4c1dd81af1596221c0328a0906c6012c637436d8aba3b4a140c55f1a4107de2b18e24806f00dc0fb82810ac237321acc55f1bc900de0fb82810ac6158471285750ac2157c010846503ee0a04034855519de3adc5bf8b7b1cce069c0058a390df61bfc001870b1ea208c47a782e11e9a3db43fc821b043a2e4c06d8199022e0db401b82d703d61eca0fbc28100d207dc65e800d0ac615742af8da91baa121c1dd85bf0a7d07de14080690ac615742af80210aea13a400683590e161bfc00184470f8e20743908f6d1db638bc0fb81170352097c7a844e999f208846654487888e375a1b2c447126d0d6600681f28503158c1b285d7000a0a041ac857509d206b42b08c47090e38522ebc28106ca0d6427481ad0ac236ac17ac1f1051215ea140c36506b200342eb82f50abe0a0217ac5d7088e15d42aa8465004207c43a4870b0df61e8425587cd0ff20e9c1b683e906d2157c70f8c510816150c17a45d78b9214d61aa834d129d0d961ac80690bae0d6429a80690aaa32e414483650e1a1e8c109823104722914664453580d214d42ebc561199914d6034855f19ae14d4223840b195e00742e4c5550b8b108438583a90ff2170e81583a48b7f0d54210435980d20d64007800b000e15d42ae85611a0a302466f81a9090f0a240c3903a86b301a42ab85550aea15c424388631ef61c1c0f88355069a267421e84ab074a27a41d483330aba15841f38de71bd213d41ac448785121e143d0819b033a084c0d381a9039a08c40b5855d19cd0f96507811683ef06bc1dd813f0b622614443806503ee27fc0ba848710590c8e223832280d31584034410b8aba3ad2034c06902160f9475945ab839a215a1f2c10b0abe01a41f28efe89db03ec3a787a087cb158c2ae8e390a963bf2162c2890589042e08580690b560f94085855f00d2374c010870b0f8e01a41a2856309da06c41d4888718dd0f96085806907ca16ae00784f78ac638aa1f2c563021601a40728e2b0ed21e142ae8ed303523dcc09f8199141639b2085c56302150a6682a817d204d042e2af83450b5613b41d481b1021601a414c84f70aea0f9470d44f789ee16f62dd87a1056d16ee00787068533396c64f800f002e0a62293c527042510de38384368b57157c03485bb0b5636c42de8009189a10742c645bd821e0a2400e855501ca15d437f87a11c361d2c10980fb046212ac0b583a7039a0fa439345ab801e08640728437003a16aa2ddc01d1cb6380c007828901ca043c37f87850e9603ec255848b14363cf22d5c5751c3615747a881a91d3516a62ba8e128b27067c037458d8aea386a28ac0230a290cee354833a8a1f005c287404b82da0264025438f871e06722c1c1a90ed21e142beca0f1ec115ee3c2819a8af31e147b940bd851202f22bbc55f0aba3c12292c2891d75124e2ba8dbc81cb007438340698ac603941a284ed0796042c2ba84930c0606c4034855508160e9c29284ab1b7a38547d5854f88ca14de0108748892715d41e580690abe39fc1f2c40b0a4903962b180e486d73fa43cd40e5892601a42ae856101ca3734074cde30a9636aa072c069003a15d42b0855508ca043c07283a7095610f43f887f30ff20b843a5808d01b603ec11882891c4a399c0038169030e31a2072c5750ae20fa408784650ac2180c00e806901ca399c75c85370fe2267421e83e51d75039603c8407024215541b883e9021e11942b08603003a01a41a2854f06d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29d2211c0010132009c76084bb0d0a052421d801f0ff23a241a4c433148d0226044800100320d1e38583058ff21f7c25d8a74836302fc0c1c475081a0d82044c099004e000400c86ff0e963b0425d803f821e0a2407d40018ac602640d88183001e1874338800d001e02640008d49195e159401f4001801200340078001013215541828447011209a61348ab904990226627810f01110c162aa860c830706c404c84dd03060c141a48d45088e1942182c1b109ba060c18284d90ca10c1604c8d8f1ace15942118d9101ae08643b587a30282083c17d816d046205a46ab4183868e10fc2aa86090609039e0c180e6860b0264338855f060903f607e80c489bb06c426e86528ccb111c2bb465389b2194a306c6650aca183226ec1b1068e10fc0d8855509ba18262b2824d026a0c54099831b045e031226ec6650361136604c84470c110d1e20184d883630264013834709ba003c00680091c86391c6678c490aca06c226ec34709ba009c04c868289bb1a1c04c855d004e13746c24685804e02642238684868f0d1c04c8027001e00347138e431c8e333c2b2848b021e0a2472484ab088e3e5a1a3c099004e1a0c2ae80190e0e1e8404c80271d820a241a3821304723a22343c4470132157401386858abe3c82341c55d1e2115f60d4857c8af31c1c2bc4681803e108233cc2c10d3d02662b18098865f41a419746718aaa00da337c45b09560d7c1d2836307520cba32dc3ad1fad142e4f6841108ea138a0bac3ad0b7d04b605480708133026432d83ad0a16003c25d85e11f3e0c3c3ea87df003e004c0d48f6d1eb214c4386833d027e050c41b85b3033207ac12f8443025a1dcc0ba465b8132168c19385550cb619bc00785bd1c5119be04c855f0cda3b3422380d70e16007c0098e6b18da037e06f836e8cdb168c332c3270aaa16f232dc0270aaa157c76184471c4e3af4007854303521da43c2813f033205b40aa81cd02ce39a2329c24101ad02662b180988ca31044524464f88b627b230dc7950eb117c633f828b0102010410980d112e5078620881e314ca024c021835c813302641d681e109763e7c3ed874d1ef220bc22d836107d20a2430d884083c302641d68027097617842f881a903c1192e07d80d1042517263a680fa8b7f3e7c35187d506c6400a299c2311fb505e62088f568133158c0bc84470a96026414480271c8614cc70c823913ee084c0e987a11a8a3dec80b89ec8a670a240138e4304ba038c2c081871a8a0d7c1ae8c4b0032116c1f480090a6505e62b18178806f26d401b45778e16035e3fc87c7057102662d183270c06111c2aa85770b7a1722044c36f131a116c1f484390fe23e3c170808901ae02642df45c9804e385c144801f047217244fb800d0012074c66781b1189115de2d18327088e15542de8027051209740c38c490012004c2e4454390c63dec256c83703b610ea22fc10f00320a2438386ff0d421e143d0874b03da084c10880fb035a12b2071c9ed03c622c420880e3012d0d1e08780190512172437d86ff068e10d44f543478032155422f854282f315dc1a3800f068e06a414484cf13fa08e40bc45778aee192a256c233095a207a325c0270be215542af860d969609322f8c55f1c9115de00785a3064e15542bb85bd880609341d185470aa2293c1f34577804e06a414489fd046208e451c857686ff06a41bf45778abe3a2a1bfc00f0032000c37f8f6d1e9a15f2120c0190e1508861be847306bd042e239837e806f17c42028240804f158c0858037004e1574716410b806e042c013855d1ba9042e0858037004e0db2085c037004e16f42b08221021501a62ae8eca806f01a40138e2b006e01a40138e290a17157c2b08e2f1c4a11161d685e080d3158403442b787da02344ec4069804e01a46e682b7088a0eb42f080271ba5111601b80271ba10ade013855f1bad01a6013803700d23ac475985a308ca1434005800719de31a47fc84d107d20fb41d486111ac501a60348027006e0adc1108ec8856f009c01b82b680d3008403442b78abe3b320bcc55f1d29009e2b08563056e009c0bc8e38856f15842b1802702f236ac15b856308ca009c0bc84bb0512291c4de8e14856f009c0bc80370ac638da013c2b7004e05e42ae85611bc50ade2a582b686b320bc1a78396856f15840bc8359004f009c28581790ac2157477e4027804e142c0bc82b70ac215da013c50b02f200dc0138f2d0ace3bca013c03702f2142c013864e863b07347e2402788ca192c1448f6b0f423dec4ce879b05c2008432880db021e044418e8f6b0f360b84010846501b21e847bd8937088a1e644078f6d0a1608640b3816d134a06940d0802713ed02761f48096804f054c2b881d70f261e4404e889d004e1aec3064651846205ac0e6828913ea3daa327c5751d26159c73c464b806e142c304464988ca20ba285c54b0a150ade232882f0ff21e8c15b4639851207b43cf8f6a8b7f0374844450b82f200dc2df84650a1615d42af8561148e39fa285c55f0a150d261a485690ada3cd21a4ce510aca394a0bcc179069218e431ec5630aba36ca31cc56302f20d2431c863b8aba396231cc28902f20d2401b861d08ca12ec52389bd0aba387231acdfb0ada36ba0bcc179069200dc31a8625075a178431bc5631b6118d61448349006e0d1c27483ad0976) (ReplayFast.packedGroup 6 0x1a1e00f86870d4308e4144840f13fa1c1c0cf80090d4a1cd464b4687917e3b3232ecb05049909ae135865d0806167c17c83608cbb000413585a10ab617fc2b98b4f049909ae085826b1b5e0eb43518685070230b2317c2131eee1e8422d8f5d20b60d82135c10b04d638a425d8677201e1f6c7bc843d08b60dbc622426b8216000411c826b097619dc222900f0fb615cc7b48f79042610f4146845b05ca0dbc62a42e58b3a0b1c2ad85fd1cc509ae11c85731caa0b1c72b84bd051a084c7bb879d08b60fc41dc868d1ca61b340bbc5fb0ce61972085c001021618bc356862f04d6042c00086a505ca002400981768c5f18bc135c10b000209ac08580010d0e1a84356cdc3163a194a350c0010cee1a941724687821600046d88e1b0cee31344c68381030e059c226c5dd0b1d042e0858403049a1a1c4c680091545042e085844d1bee0eb4342845d8d4a30e2226c44d001a002435086a518de0eb400082390ae63284163840f08ba3d74353c4bf07291a960c6831101660b8a350cec91a2e324c11c8f631b1a0a240c2444d803e00042268ec9047215cc79882c71e661a761468a60821736c47158e4f003e08e41d68685189a26341b783e90822116c085426b84d6393a348c18718991a1e201824d02ee263400a8aa289231e147c941778806167c1ae817707451176799845d1945025633981510c5a025431442e59546194c62f426b97ae194c74841fd803e11320bec8b320aa05f42488169029e07f4172826b00d91a16004801516bd19be76785731cd517564c685d5202919b6208898c8ca740140bf814f126a053231ed00502fe073480e463b81f6033410946379ed21e1450341c782fe071a31ace11003e3ab2318cbe70e063d3458d452b821e14aa317cb45049917ae20881e30bd622c20e3c14f029a22a40b4816704d607f40e382e5139a06ca311c6cf075a1a122edc0191ab115e66d880191a8d09362cf824c89ef000416343498d52085431740bd81c63092000c027000202f41a48027017a00046e782890ac636b400781a9099e15144fe84f71b7d0d262ae8dee82eb12f4355828f08d902f605e80011ba6176c6ea8565090e05d40078a490af202f40008dd30bb637542b2848702ea003c1a48dd68bb702f40008dd302ea003c2af8dd7090e11145248579880637421ffc01b0af105d600080bd0ac636a205ec0bd02ea0ffc10c85db0c33111c15745db8002188c1ff854b02e90ffe0ba80bd00020ffc222863c87ff000431b4175817a00041ff800f0bb605d430c4625851212ec523845b06c20fa442090451f19176e00085da87ff00041ff459389760a24420826981f218c410840bd8aae155431a863b088e02f431287a30b2641941448f6b04d2100c0068a488b2702f42c980010aaa2c8412640bd8c6a18ec22385930002155c2aa8df920ca36bc0078219017a035a31dc5930002186231ac5930002188a312c5550ff21f1c21d866f0871164e2b1866d0b2518367c88f928b2700042c9800f0c49164e0008df70512164c31a844701ae15dc38687a3033a084c0e6823102b205ac6e04593851206a4267854513fa370427bc78509c7057c38344b785120e3a1ffc5630abe36d21f2c01b0e1507660068cd282170e4c6a387d7021e3fa2000c1d90002009c1ef81d90002158c31d84f70ac607640008289168a0f9411c801f0ae6061472e84b71a8e194c22683ad0cee00346268cd30216138c05483e907fe3ecc0848592830b074c0878f93030a1dfa27bc1d9000213da2ecc28909d308e4530440f8f420dea1f2c1d900020f9420785d90ac6076400084e90c0618ec0ec80010cee1832342c3e914b519de0048013089916c633b85b08c1b037c62644e983b2000427445d98ac6386a25bce4f0ce2351a207c3e503b200042b18555168a093472743e583b2000401383df8ac639121ebc3d707bd0db62dd85828503074c105c1a9033107660ec801f0002009c25b8ebf001e082c6b486711d9215742268ed28417000425b8b91004e3afc2aa855d1da618341268ec883b3000425b8e6d004e3afc140860306da004c2ec40e7834e0ebc13887690f0a0f92037c0a91292039c207820b03b201bc083806c86db003c51a81a906d9176673680df18dd12de140800f05fe0a042ec800f00021a1410c84b68d0b157474d461d8ed61e8c22444b7851212da308c55d1e3117662a58280881f02a47ab808f081e048a2ddc3ad04e113fe1d48984850300042ec86110472007c0078001004e16ec27f861d089a0a0230ec027000213fc00f800f0ce2187408787030e76036c22d868388060d821ffc40f07fe02fa329c475081e0d82328ce9b0c43038c6cb4611801e000401385bb09fe184414083ad16be004c2af8e9d01be327a308c027000213fc33886110c3b157c6cc4611800216ec00780190c4118360078609875a2b4a2dfc0190e0d00062ae800089db13ac26344dd839a17a2265c395118203ea15fc19f0995099e2768212813302a415f8949011e14847ab408984ce0cda000c56309ba0224004800f000202645208c4e89bb02240078099004e158c72344d9833e294a044c5630111108e223834994920fa425d8ff70a29022600080990112108c182870b0026007c2df83a9075e0d2420880e319ce184463043498e16007c6b583491ab510ce38587f90fbe)) (q (ReplayFast.packedGroup 6 0x42c0ed86d31b8e09ac16e46d3888e0a1a16ec6251bf5076e6e58e0f088e086416e87f90f8e145421d883703b637fa0acc59f09ee1b4c2cb808b1c1637e40ac83048da7167c045859709f915666e586251bfd13f627e8dc482b31c340ac410b8216022c00085591c0236c42e18e0705161a9461c86cf802a19ee38387850f4218a60ce815b0425170e2ff88ba8ab3042c00084f70ab2156c2fd826b0c510f3601b80010ab617ec0458e0b165a383c69d8221088e0f9405f87f9079a170a314c629097a19ec22388bd14921fcc3fc83e90fb20f9420883971a6119ee0008db50d4a30f4337c0150c6d18a66dc8dff1c1e1a942238c41002a05222acc59f0ab200043149079011638242118df88c531564045800120f218a231ac3af067918a66d9822d012916de00d828b0c190b263528c3a82b31e8c145870b042605640ce4297897a0b22085c29709ee022c0008dc51b4e370c6e586a50b6e371c22388bd14921fcc3fc83e90fb225fc6e08405021516de50285fb045a1cd433985b70c5118c6223894b0a290a5e27b8001052e1ab46d8429784d218c214ac30d0a8e0c5414a82968c6300040408041004a194c311c6251b5d16f625d8e988b171a2c1d7811d01f113f63128df887230a3c7c9437f8e1a1dac2be43298f8e1f7c311425b847208f474f408b84b600041bf83911ba639b4045826b1d91022e194808a872309a4000858b04b60dfc1c8808b001e06a427e82c70cdd13f67358ed1003e13f22c5c25b072209a46e8437f8b16022c09c85a3064e0db42de837e8b17022c1b6859f06fd033e25e828f133a033c07d437f8116096c6e8837f01c6359a12dc00104d6096c045800f0b1618c416d8e908c63022c00783ad201615122c5c08b001e133a271c40506c10bfe00c810f0187030c381425b8116096c17f84cd847a12d60d48a2885ff096c2b983910116003c09c85a3064e133c3188dc084b700041358001096a156c045800f09c60e4412d84cd0bfa37f417f8f38899b09ac6fe862d1e75096e1c884b509c60004266826b1d2e096c79c44cd8722000425a855b09c6022c00785fd04d23a5c79d828d09990df61be867b0b1518b600f82390d39096e223825a89c700042ad85fb0bfe022c00781a905b6152c2a282890f0a27f47bd8707046228e4755899d01a6371a25ac4b50116003c16d44b5896a022c00781a90722151414487850e0e27f41188a391b923a5c06680d30b42154c31a44b58116003c25a82db83521514144878509c627f212dc08b001e086412d82dd08b60b6a2e4c019021e1724381439189760e4225ac08b001e000425a854b0352151414482150f0a27f44318f7b0b7608c451c862d087e0ae2316c5590c5a167c74a4391875a022c00786c307d20e443ea87db1eb23de4199901108791b0e1ae836106c6116c83789848677085419d46a1801a1c1a061c73b01b5022e061808b064e168c318c59f0b7913ce27982048187030c045462f8b420e9a22fc009038d0cbe0cf81ec84d3000413541c780260004318410b9a522e7461740c38186000417c40c38002194c0bf830d063605a412784030b3e030c1b0408b84d2117c000810b011609a419783ad038e111480786a31fae1f5421f85310d42371a197c45f038e3702141c2150505071e2d18001064e18bc0e3832e8d7712e4145833c865f0eb400084bb088a403c3ea87db0fbe3d642988f691ef21c34197843f0d461a845038e708d67119c3a4462f8b46000419381c70c5d1a5e6118c99021e0b1c7cb84bd193518de38187070c6d18be0008e6b051218bc74c88bf058e3a5474b844709af119c26b81aa8c5f0a2435984bd1d2a1cd40cf81ed0f0a1e0c3a78f7b1ed203ec4ce85f1821a17c22c9c78d02f9117e2d18001064e071a172c59d1d3109a6085800105ca36a46d783ad088a403c3518fd71b6a1f543ed836308863d643a68f6906660034134828d085a36e2134c4bb04d218ba1c7c7a3071d0b96000810b08be0eb404584bb088a403c3518fd70faa1f6c1b184431eb21d347b48f79066620bc006845b08ce0d841f489ed05ca103404081210b2618947198d3f00821a5a2c9c5931c251ae671085fb1c3d117e045810b1c5238640718d450512097422f8009030e312a22fc0191c520a24000845f0e06111c0ba8f691cae06ac1638e548d6f17ec316408b8002054c17c808a8d67111c0ba42f98806167c12683610ab60c3418f85410a9a26d40f3847b0caa17b2135c4030b3e09341b0855b05f215042a68a8a8117022c135810b0d660eb4222900f0d461a147eb87d50a6210fc00086a10d4a30f2359c0010d6637446ff85731bfa1adc21f84471bf617ec116862d8ce618b235bc0010d6b406c45e46b3800215cc1638dfc8cef10446ca41fd8bfe3b42045c26b021600040fe808b075a19dc222900f0d463f5c3ea87db0fbe10fc2988f690e1a281c35086a518e51a861168735029e067c2d986a90b12046a045c6a1088e022c0ba8ed08d431a1c7668ed10e6a0a3c0cf819b1e9a2f9c3528c6c8d0f007c35041fd821609ac0008687075a07f4222900f1fae00343ed84430ae61d347b48f79105e116c1b083e90b2622fc1638ee08d0f0004343808b058e1ac62b98ece8117111c00082390512103c10989fd10c63dec3cc819f0872203c0a8845b042a0d7c50683630115) (q (ReplayFast.packedGroup 6 0xb4045800109fa165c2ad82dd1b82369c6e484bb001e0a242118dc70bfa0a0a16ec04301c6188c00780d705ba09b42ac828d0c4a097469884b7030e1c1c0088c3681af003c223861d01ad0dae11e846703560064087836a859300442bb42699ab63a9c2d08036808709a402141db8f461c341448213042208c410a816b02a207347d440438592010c01684950ae61a940ed449580860b2411c840e80870b2408c804308be1a9462e40438592046401684950116131c35184bb0512117c63284cb1d52108c2f0800d0752010c67544cb845a1cd4070819f0c6a33aa263cea5092b08f4207c4bb0512210452f8f76859b37241668367802a002421942c9805a04641648dfd0ae63702164c6a3005a046416482cd0ae60e0461742cd870230fa164c4bb005a04640048423086600546e48dc7051222fc141c081008209446e589f30c8219144b341db88be32620e3c009059107162638024830b05fc0a64119805a000481b410b8516097416682108133165c372402d800209ac016407589d2176c383406f801229aa016c001021600b404c800d001e002408c85c300de0a2403a8cd3189a386c11c81850a16351a03ac10b005a026400681190002003c00485c300de1a941448c5f0472061461285970dd501be04082890082009403a8cd31c9e397c62684bf00de12dc6a3874f016f043c07d40758b26328c6078c93097e06f407084b7016e3d74426807482330264004800f005a022c72c86a5193902ce25f808b0e0e1bfc5af88510e96162a04cc10b005a000414480990b86020402080b30d5e13a408c8e9d1c363a8474882a90c72086425f80190026067c0d389e11ab2317c67280b706cd046600085c30d5e0a2408584b70b2e038c3838579003236646ce8d8d0c7218740cf885303b502f638384b68167000404c85c301020104144802d021613a40e380b318be3a8474884bf20f2060c05e86951ab102f628589ed19ca19641d789f316be033426540b38216071c0168001096e164c383801901790266016808b1e5a022c08580b31cb20a242748e9b096e3fac3838271193a00641d483af1b2e026468f40b38512000427481c7193a164c74d40738002156c25d85150fe61f641cb83e90caa0d82016c00104d6103c004800f001a00040e2855b0bfe010414480730bf6042c040802d0232111c05984950dca0a0c11c81850d4a3512141ce191d32338c14180e0892b164c25b8e571ef622f208cc0011482394c34385d4805b00042ad85ff00820a242fd8633005a111c05986e50d2d02ce22384bb0a2a3e5c50c87f9016a1e8c46680c7042500b63198c9718a2304c25d86a3005a03842c480b3144a233424a8118881f00040e2855b0bf617fc20744f7888e3dac3d180d6881f0104085800104d60204012840f09ee18c42df84470da60aa452480190ced16fe14484e91d2a038c25b85bf1b2118c614484e9000217542238a4901ae104438687a30482281c6a245d59ca6164c74a44f7851213a435183470c4a0d8c00c86311aba142c4f68ce908b60ebc268440f851213a420784f70e0a3a543698e9889ef103c14484e9000213dc62e8653189513de144845f0c9612f472b440f851213a435182c90c4a0d8c3188c6280e700042ad85fb0bfe01cc085808b00020a24020840f001a003c135818301021c4c3878f371a3212f428586f6881f042c045800104d6103c31d8f370da63cd2207c28909d2022c38986ef1d2501ce000855b0bf617fc085826b011613dc0048ca5192a14540398f7b0472103a27bc289011613dc2748c6105923a4a0e2c1c50b2e0024007800d0e22042c000826b0b3a02042ce804101161c4c38785d51ca11c3e14484bb0e1e060c673850b0d2a356a389c08b0002164c3128e508e23042c045800104d6167464a8ca900e60a34387c23904261e8c18241c58b3e071227bc4b70e9e3dec3838013019e32a20e2c4f70b2e0712274c01f09d1176600f85d88e0b1c0464d84b70e9e3dec06787068e033fac25bc7a10f0a12da2f8cf5b1f3d0716040810b011617c431d8f37192a12f40458f37051a01040c185d51ca21bdc2858d19038a069c4d546f79b1e1a5609086948c7712ec21984bb060a1d443d182890c7517c6085808b059217c479b464b80262f9c38187490e963da432545f1897a0a340098be70e061d243a58f690be203ea164c4bb05911bbe0458001068e007c182870d0f46281c3128e1c80e718946304043837a00b402180728dd7156c372c41113da19562fc86550bc91b5622380d68d0b0ebc7eb4619897210ca258c01f0e9111761d781a706790f360cf83248593004c3a48be708b612c215cc4470571042e085800f00120b2422e8db08593042c00083cd0ab617ec000826b05920024007800d0c321a945208dae8c33000461b8c3d185a300c2f085f9037a0ea42e743cd8216165c164c009001e022c1648db282b312e41458f8c82170564085808b000238042e18e070b2e28147018219051a3dac3d087990f3a3db41f88143033e076c1e2c26b1bed076e25f82710d160ea435485d082b300040ac855b0bf6042c0ed83cd04d61b4c6fd86a306c60e0461e80150d0a000c1d483af0dfa3db41e28cc6879b076c00081590ab617ec2ff810b1c1e111c52486191bfe0fdc20083cc8c33086430c41db800205642ad85fb0bfe) (ReplayFast.packedGroup 6 0x118c6e485fb06921e0c503879d07e21a2c35485588557003c1558dc50a8a1e141bfcf7b0e0e0ab61aa899c855715c43578dc8846f15d406741758b361fd20a5c28d097a1194010843d111e1fcc3fc82330e960fc43d1814b042205d430184bd0d160aac11187a90eb61ddc07c41758042003c385410b819e0004089810b088e1b4c45e85752036369a0a5c00d0e15044e25e8465087a1fcc1f8874b111e08dc14683c512ce1a2c0ba800d0aa603e4089877702961b5a0bac4bd0a9d042e2ba8dc6819f01cc000828f019e373c0858e6902ea111c76182ad1c4e1cd42c9819f0af10ab60678073051e373c0858e6902ea111c7618041097a0ab423e8ec508ce26744678a1d0ff2043c040837f1aca102c76081e302010ab603980010d5e1f44760859f06fe3af43ef900e82eb12f445e8f970fe6043408787d91aca078c04b83e9081625fc75e410b80e6373c000801f02163b0c0ba8e270e6a08b40cf814f04c61e14037818d18d505d600787070f0a15cc1318ec503521abc760410b897a01cc000844702ea22f42368ec10fe61aa42cb8f4d0bf2250c13140cf80e60a3c24a8153021612dc06780011b5a2c5432940cf897a3dec21d8443133a1d3c07d80f9019e043c08880d10d4227dc4fe81e9055a075c10bc61b0df1042e25e800f0216097426784b7042e05b43a78f7b0e0e03e407d843b133a033c284844308820464238880710061d7444e86f90e2a045c345884f0ecd0466322863f0232084a24ac28f09ee176c039828f097a00042c58dad1b7e1cd40cf826313fa1e143c1823b1ef637cc24a843a8b1712f40398001078a178470b8e8d0e6a1abc2fd819f1d12156c2c582628bc3176411c800d001227dc10989fd039a074c3d0819f0e9e1cd407d8ccf1892350c08688648bb701cc00085d5088e22f43f987f91e9a1e8c0ce8213140e056c70b45d5800239247458df108be08e464685bf93fa063481144f7851e01cc00786d309ee003c03985bf1b7e0b6c2b98def0d5e37ca2dfc00f097a01cc00083c50bb23a3435785fb1d12156c2a2858b8b3e1e147428f5d201d15e6131903d18d515de21f83488ab317ec339862689ef37c42ec8e8a893b15cc7624495887e17ec1a4cf69109e08441a4868a884708f444743c5847a27121b5c5f90b950be62cf87f4859b12f4147899d119e259c3f987f90222044c3a58f4d0e161b5c07c819b001a219c15687250df10a0e2cb85d084d712f425d8f16840f12f478b41fd8ae239ca0f0c1e10b32166c76841e19dbe168476541c787a204860de849d01c101f610380ac80e70004045802d00e60a0c2cb855b00fa09ac0e38e6b0d6209ac2cb86e50242043c6b341c780fa0004135808b005a01cc14185970ab6038c0f08d67001e043c12081210ff23b3c2338001133a10e4768844705ba3b32090c26b058e060c0fe80410102048425e82cc80e700b403e8305038e1a8c17c859707020dac62b857318ea1abc0398c7286d72a4c000865301c6311460e800f04810be6016808b070231c2166c28f12e50afe00a8c1c83c32e2c3298e288167073443c407d83c2165c016808b00020afc6d48495001e374425d86a308460d8c6eb85f1140a0b741d483af1bb2376c02080810ae60a3c6dd80e303de17e40c083810b9e288c056819f0dda221450f80b30ffa01f44bf42bf805a078400082bf1b760b3417c8dd0859b00b400085970ab615cc6ec85fb00e6375a15fc02d00022c3432941e1805a0782141cb95049a3b2a0f0c08b1ba905e62fc858e8233145c34640758c821a32021c3a904e100de59584b6805b046400780430bb20464021802d001e0a240d587a10e0e00647f5823d006e022c4fb89fd039a069c32887070032078403a8c5f02f233920f0c25d0a16061c612402d801e010c01b802d1d3e12dc383801901c6366a08cc1e10ae6078402180370232386c14481ab0f42097403786908233010c01b811908be1a9462f41e1808600dc0168e5d03c2176400486a51941078601b802d00023a7c2c9845f1941010e01b802d1c0a010c2b98dc2808700dc0218db100020f140458e010b2e0a240078001096e09c41d485f9057e173a021c037005a38142b9803700021ab201bc0370086078400785d8808700dc2b98037008600b40a984951bfa12ec16686a283c300dc2b98037005a010c0f0801f00020a0c1358e5485071a8c1a3838104d3002462941e18ae636da069c467047a1c0c066c7490e763da406d80f3035500de141836b03c2003c045828909ee033411e8467081e223c17f80371d4e3a642bb8d60806f022c00080d30b4200dc13482dd1ab9034e74a82dd1d2503361b5828909ee0a0c0f0800f005a022c0008ea51d520b7402082f91d5a12f4144825101023a5c4f9843301a603342a944f7801e13da0f0c0d7001e000431282890ab208f423381ab111e0bfc3d08feb0af209ac64d81e11b2915e6000826b011600040718d9105ba363a2acc625001e15622bbc59b006d1566016800104d6038c6c9801901790dae1418043005a022c000836b1c423874144823d08ce06ac44787a11c463dec16e8439088e387a1b5c043005a000413580e30c4a0a2472a836b1a89142e2fc85ea89fb17f47e444cb917a131e7bd84b68507010c14184958b3e100c32e89d1074612ac1d486c285bb166417e42838086)))) (q (q (ReplayFast.packedGroup 6 0x20a08ac59b02290dc62cf837089cb15cc68944d7815227b420880911eae147427044ad83a627da24ac4ed0d3d0ad615a8290890f0d8c27f4035806a0192238c3ed0a01117e2b88e54888715c463244418ae2388221cd01b0c910ede10a819f06f70a2412a43658472223a1aac5630ca50d2e2d087e4866f3d4c563432fa0361452195c16702d2073429942dd84320aba12bc1d31fb506c60f781b0846f063418841e184720dea0edc00918a906ae087823904cd05f62fd89a8819f1afc56c407380e6076c089817d019e00046e88445085a375a039c17d022606ac03941db80e6044c0be80cf000215c46ea85c31bb106ae00080cf0b4206aa039c07302fa044c6e741ab9faa052e2b88dd88227033c2ce814b0ae2044c0be80cf00023f546fe81ab1b6e406c28a88011c1906ae0be8001019e0a240a5800f03c21f940d54113829615c4089814b02fa033c0ed80011faa15d481b8dc883e70e9c34c85e483b700047ea8db68227052c2b880cf00020bf40be80cf000206ac14484471ed61e8c08941ab9faa38320a5c17d019e01cc0d58df303e601cc0be814b1b5a06ac6f980cf0002076c6f58085203637bc28a82dd1be1076e039817d029636b40678001046e36fc400859303b637c43fc87c7088e10ec25583a507520cdc0048c34846f01cc0be81ab0ae637ca0a5c07302fa06ac6f980cf029607ce2d085991bd602146f7414b80e605f40d58df3019e00040a58deb0ae636fc21684b71be23dec28a414b801e05f40678073000207cc6df814b085a37c20f9c07302fa06ac6f980cf16c61e842a1844704da37c20d5c001058e033a0bec0cf0b3a05f40d58571046e111c06780011faa07cc81b87e51cc507ce067817d0356111c0008fd503e508de0d5844702fa033c00082371faa1f942b88ee0846f003c0be8021017a06ac1a5817d001e095c22380cf00020bf411b42578042034a11bc5751d5107ce2b885750fca3aa20d5c1ab03e605f411b8001019e3f5481b82418ae238c211bc17d126e3dec25b81ab82fa06ac1a585710aea39ca0d5c17d126e1fe4010870b02fa24dc3fc87a303e6033c0008009051206ac1098211047208547ea825683e7003c0f9817d8002033c11b8fd5048205f403990371c4d09060be80cf00e60004120844706a9090600080cf046e3f54007817d00e63b14233853f08720ea43f987ef0ff23d347b682410afa359476081e30c0d08de0be832b00e639a20bec32b019e01cc000834b065e003c004817d06ca10b414484d7088e08dc7244365800201cc007800902fa033c14484d7088e09b4745417d9d1a2f3c725817d191d0cbe1a5832b019e01cc000832f06ca0edc223842d1c923c9c2c98c8d0026034a1dbc36500e60cac1a5832f000211045e786531c950d96039834b019e00042168365088e3c9c1448467047a0f1417f84ab09760edc2d28f1286cb0004067807306560d2c197842d06ca110614484d686cb01cc793821902960abc78a432f9d1a0a24233823d078a0bfc25584bb1aaa1694742432b8656033c03980011faa1272195c32b0012003c0a980cf00e600047ea832f088e10b414485d4865f08e414484d70426392c647879d031a3d34197814c86570cac22380cf00e600042ec835585fa3b0a1a6c5731e290d2e06780011fa90cae0008073019e007c34083a90e161fe400f85730ab6052421d85ff09560e9478a43238e0e160a166cf4d1ed2234215dc6130b990a662b88dc883bf09240ef816a84af38848188c64846f164c64641e186460aea085c4b9075a0cf2067c10b019e376c0f0810b019e000411b800f165a36e42ba86531b9508de11b80cf0216095c0f042978816040212bc289096e09743838017030e310211bc1e10216033c2ba8dca83c301cc0678df50217033c00081e1052e002408582371c66164c63b423782160a5c0f0823708ca01040678001096e291c3e58f7b126e10f419584ab04ae00941f4865313a2395a085c237019e042c14b800903c208dc06780010aea388c633901b031a0d940a7822d1d550a5e0f08237019e00040f98447052e0a647718e33045a05fc0a74299846e008400080cf03e6111c05e829683c308dc01080cf0002003c0f9870b0e0e111c3fc87690f0a192414b82991dc615f40f087d1055715c47724299804202f214bc0210e063da40f9843f02160a242ec80d304223aac75682150d6d08de06780731d8e000411b800f001239346488299052e3a3a14cc289047216fa14bc2890532117c6484237819e01cc76385d91d1e033c0398ec70512097425b806f030e32420a5c4470c3a044e3e387f90959042e2ba8e74819f033c085814b0226000411b8297001236a42c98c30852f052c11b8113051e12f40008da9052e1fcc7a6863c846f003c14784bd000208dc14bc43b133a121c2318dd90fa20d2c1aa8acb0dfe165c2468dd4846f003c14784bd0fe61fe43a58f4d07e21c2c07c82630d160d340d481a70dd20a5c08e414b851e12f42328021133a1fcc3a583f101f21a2c27285710599044e2ba8dba8217033c08582370226132c25e828d0ae20aac000825d029612dc1968f5d072a05fc6db8daf06ff167c3e842ab851a132c22390331b69044e08980ce846f003c08580cf02970dfc25b410b819e042c0a5823705560a3425e80011b4e406c21d899d087e) (ReplayFast.packedGroup 6 0x9fc01d854d0a8204c409a89b5174211e423288d31326031c7bb8b7c80bb01740ca89b115d9065602a83d1007604dc0988315061a293c1fa8a9900562df4148810f051221ea02ec055073201744db8aec80bb01541cc803b00321d2422d846506c22e8202ac05d0b720c54186839b007601740ca8aed021e0c6c098830d16fa0704005800516762a643c68b5b049608e402a8962838301740ca82890ca9065649d81c481eb00ec00c87030e9a03d202ec195001a0c6c18a831f061a272c02e419580760c5418681c100321bfc3a58291004a12ac05b8289032907060e281c112762bd20e0c1c5052a16841d18403038a00ec0e0846512762bc20e0c1c5052a16841d284ab038200ec09b81310a6e2bc421e87490fe6004c26e8f4d011e2a743c681cd041a2cfa0e0c295038a272c2f486630956070207bc69306d503d608780f5077a03da067c565019d185e0098019150517a649d8ab48b8b12fc2e445b993962b222bdc19f206913de50a8f7289bb00ec00f802116c103de00c810f01ed01760398ad080ab04dc099805d00aa21ca198c3e91ec909d627b86fe845f07e454c41c9834e18e20cac65316f90616822811e81773fac2bd403b81760ea401d8b25163a01cc3158b10824b115c1a140bb832a2c642cf80bb162201cc58e40bb830a072456f803b164a15ac05d8ab7026e04d43e88b29034e28dc092418580762c942b58b050fa208bc0cf818513922ca2117c03b164a15ac3e88b2903922b7c09b8135045e04965438125138d08be05d8a37156d08360d38198839304dc09885e9032a2c644da84dc832b0e340e2413d8aca41e201dc03b156e02ee09b813300e20504588403b838a00ec17b8ade807700ec05d813c807704f4301831b062a00ec11741458022177a01dc07900a204f409a803b033e051458681c9163a2a1c0898a3716220ea444d403b841a09d409b8135161a00b45888195024a1f3c2b78a8706c60534002816d007509d658a8027052a0b1c2dc420d827a180c18d8137062a04d404d8a87066208ba09ec13d0c06185a0cac137026a004400e8a87024a2c5209ec133062a0c3409a80c5087e2c74586813d027215bc0a8819f041a06541cd843a832b04dc09887f30ff23d34385827515be023c0e68289032909d65ce87a504e9083609a813d041a2adc09c8137000a2a1c3d2812509bb1374584420d826e04cc0a0c883038904f658681350266031458e843f160a086432c85c5027a05040cf800b041a2ada2e2c13102661da43b38f7b1ed210ec2e2821101e6237232cc31b026e0c3409a816d008e26bc584856102d2188c12746178a9a04cc2a381350c2d195657685c91621106620c8b7280771c7401d465380e62e42237c38708dd194600287068c9700142ed45d1800a1c2a097c5670ba101c609b8133041a04bc038464587522b2a0c2c563030918f61e488968c7715c45a74635800e05bc7aa46319ed6001c52a4623852a24fc0e2461d86ee0c6214ac541052918562ff8fc88bbb15c455645c788ca11ac5f545b98ae22ca226ec5751629106611c8b9a87c30c54186839b895617c219bc563058d07162a083150a8e0c340e24333905206620e2c29103890a4e18a831f111109d600d80191611070e00a8336829f0c9c2a88547025e0f8c0a78399004a0c541868290829f053c18a831f025e067c1d4831b026e04c4186807301222a8c57a8a3715a107065618ab7051217220a7c12f063e0c541fa81c0825f04bc1fa812f029e06f40cf83a9038601cc5f1808b16d62bd45518bbd03a6221c842819883870c9c17b89cc829f04bc0de81c3064e273413a878d0a9a15442b1817f0ab6053c1c5868302d2196481b414f82fe158c0a7855b0a9a150418d854701de163c30a85dd0cfa0e9c7ea84c884eb0c54186839b0b420a4c01241c3a00a04be0978315063e070c1e8861c825f0c9c0cf83a90a8215442a3838d07c20f8c0de85b90b8e1704097833304ea2cfc20c8ae3082a0fb426e8fde883304dc09885e884eb0ccc09b813104ea10642f4c1e3011d10662a883270a9a0e2c1c68541082a17a42c7800f08310ef6255827f00490cce039802d172104be2a38551064e0e341f183e10b82171c2dc81bd033e0ea418683bd006617a41f48333166604bc571433386360c7c3118191001e0e4c3ea8f5920960cca1dec137026202441d4819f07d20ef438b4623833e09d230ec07317ad17c6148802484eb04dc09a82748bd73dec7ae8a7486eb12941ed8375017d12962288455017d080e2b1820280ef01dc0b582eb00d9080e188820302a107d625281f483f3158c0fc42078bd6081c78745eb897612fc78f422390b61e9c11145e18ade05322edc01b0e0d120610680bf053612022d8c5b10331175600283fe8b8b276c21d45bf8b7e12ec25e8efa8b7f3c0c25f8ef2843f087c25f84bd1c9d16f62de8ea1097e3a422dec4bd0b791696233858b9f12036a290c08f0a42024a14fc29f04be1eba2bec79710dd15e62068b0a89e315742fc85cf0b960b0427886c68a23158416344e789ce125c28880be8ab30ebc1ca454389721a2229fc341067e125c45745338dbe197a280c3cb067d13fe25e85c889ef3e6c4d944d5888e1712110c40b09a9027e283809e836308840d8403189be00c208ec6e9023905f62af817c89db157c2ac40838aba)) (q (ReplayFast.packedGroup 6 0xeae0398d52809f0e1c7b88237031a013a124c70b0f9a1f7c21a83aa848f0924123806c85df34446788d0f0a96333a08ac3c90ace0bbc31e40c18ace0f242ca81150181141e4318f7b057103061a1833f085206c2027c0c1009d13e60078da7001230bc0fc84f9076e36ea27cc00f1b4e002411b8c2e89c3111c29a870b075501761d7805c815302a42904057831a0e1c02b43f7802e194207ac40107ee06c41a080f50685024e04884e10125139e0038b2a8897141c373844a89bb13d42da86c8898b126424d866a898314f42a4847889530f0c04441338b42422c2808f83085204ca252c3f71fe110c6214843101210e8e1fd83a284131584104440d84322c9a149c40d0525125e11c8fda822704ec007800902250d6625d8f5d1ef60d62089c327022512062b88c9888ff08a4036447b85160952237c18902990a762a4829c82df0d847f8816e88d308f42d2443586ae10d41cb42238c16088c38a444f8ac210961b78f7106f2263424b84ef0a3208bc044441f879624ea19cc5a10ea904ce2d081330672130c1d24059870e01647b8441b87ba20fa189c3070626079a104cfc31fde0ddc1044419821e119446744038776221a184c2190016069c516419183fe064418481e687fb24cc02680c10f9d0fd604d83b309890d0619f8341084e06c21f9ce4504323c6a1f3c0050e050f8e36c859d0bcd0f8636b857d03ad0f5e20d87e885db0bb437143bd8b9628042e7436b8b2e1b041b5439b870a0c621ccc28b1de109f6254827d0cf90dd61af8e47035a333a1afc1a9034e343a014c0290d26016a159c2b305be01b21aacf691ef2213c108843b0c161a2a18fc5f911450c6e2ca8567020a02fc31e416f9f0605bc4e943158b3e0f2c069430d8012003460241798aba05e217bc68d033a1b340e687b0822731146268113188d0a6e28d85e4852b36fc6e484631b850a4e1fe8088852315d46f9424f834e002c7e5424d801e2eea125cc951896325c2a58c6c846717fc2ce8668845f109c1c1833e8413146419f84270049080e3c0819a83f739742b98e1a838b3cfc2b98e9a83830fb433a41b586e2130404441b38bc60fca012c0250a7d06c601284a4832b00941ba417f804a11a20b7c02509cd053e012820280ef009403b4147804a06c20a0c02507ad04ee0128354826f009414d4135804a0932099c025089d04c60128a50824f00940d940ff804a06d207ac0250275034e0128126807b009401e40bf804a0822053c02509f1022601280be80db0094036405d888e022202cc0b5083d015e2f08563014617042c7403b8752212a018c56b0fa100960e282f7014e03fc0188571007600640128bbd01a62e12018c03b01fe043c0188133026e0714441805d0a9a1504053847f004a04c45e78adb01ea171c17f887d00b2026c02b8989155a2534149878d083103fe02e80a7028d03be1f68392818f08547e740a7862a0c342f8805d00623f0c07f861c80e30f242cd85ca80df12e41ca405d806215843114053957e036a012c025026e04cc0a08030804b00c40128053001600142378a8880a700940188ab9000e11bc53f4025861a0c6c0188315063e014c5688ac30ac200ec14a8291038a00942d0828909563f541e28ada80a70fd401885610c4600145518a93007615342a0831b061a093c23d8aad08ce08f409b8133120e014c4404055887e24da01ac5f90b9900c6018806f006a15342a081c108f60d7a018c07100aa01bc1e880c7006a26d401883a906c60e0402e8aca80df01c402a8031029e15342a085510a8e01ba01ac07100aa00c40a7854d0a8215442a3803500df12041f3403580aa00c40a780350ad2053401a80a7038205fc4e14035814e2cfc05381c1006201c402a83d1159a00341d48137026a01bc0b6803509ba2d84565816f01dd00d601d807100aa0f440378031159a00341d481a7032a2a740098be715961c8401a419586360c34127848881df1c6c54e406f80622b3401d8055075204dc09a8117034e1da42fb806f06c6012454e40a780e201541e8803b0062053c09b81350042031c38587c7014e07040fc80ef06c6013c0c389c081df00c402a83a9130a18ea053c07100aa0f44063859b032a03bc01d8021006201c402a83d1018e1c1c3d081c1014e0da45568aa915123f8454941c18aba188a077c07100aa0f44063855d0b36065431185510a9a0e2c018831b0cfa029c07783691341065601887f5014e0da42ee40c780aa00c40a7800f001a002455c81f914fd029e01d80210062191402a40718a8e154402a83e300e200c202ec617007500c61f08ba900aa00ec2a88547006201441f180a7136a2e8401084650e92151c2a88055006201441f180a7136a2e8401d800b000a017459d8b7d15321e344de8b5a814f017401d8aed021e01541d480a7033e00c451b8a990caa002c59d8b7d0f1a099c11c8b5a814f151c2a88055006201441f180a7136a2e84063854f0075029e01880a7018f002c002822f1675029e32a805d85122df2023c1a7146d00c60e28ac9032a2a6402e802504fe01541e8803b026e04c409983150a8e04d402480470b0e031c456887f11d6265421281fb014e1cac392877713321b2c3018b7d04ce3e5c1198030818f031c576810f00750656063805d15da009413f803b026e04c432a810f005621fa063c05d004a) (q (ReplayFast.packedGroup 6 0x17c634e90451f2917a600082c68bcf0044318440d847a10322f2c7dd072d178e0cd85e1a0e60ee22eec3dd0f89172600a863487f33dc41fc883e8b8f069c0e144dd8fea18ac22b846b09ba13b22e0c219088e3df22dcc73709f516d62ff8fc6867706a40be424d82ae057c22c417d875a003c19d843f049a2264354821502f916960d481c284f70c64335817908a209ea2cac56720f1063e0bc818f0cd516460cf848782f2121c19040ef875a03ba2c3c19f007516061d4855688e7181423981008aff15bc07f86f51f9d03ae2cb8708818b08b439a810301d603122bec22d0e6a115c3c34579842a14da0b1c5f902c5155e0cf832083eb05e40fa80828aab159432284308aa708b439a8103008a03122a8c6df0c09153611684570a6d031622b80c5113509f61b48334809b013413e859085b30a2c25c905d023206741ca868d05b2105c225453f834e002c81a4505834e414223dc5751d5d11d60d481a719ed11ce28f853e881301cc045802d1da50fee1aa850487f30ea421f83951f4213ea1cfcfc31fde116c1f48674825f166c09741058b3e0e7c038c3f908f5016e2b3859b00e2041402d85ce85830fec20442bd8b9e172c02dc2c100b5029605286c9057a3f3a1eac289051e3b1a185c3d50145080623a84728267373c0878d64815f15ac0994093812602bc100830b0f7112a61e384a88a930a3c43c8fb9016d070e00381c28a8f003c0048c2c8a8315cc641453f8cae247a059c4bd051e26744b387f30d9a3d3405985ec83b3003c0ec452d8ae63b5a292c28f0a491406145852089e713cc0058005188d13ce66680071811139678085731cf5135e0078009189912be0d681a9199908ae82c877c80db08ac036416f9ea605ba24fc37714ad0cee29b833b09d9046625c828b02320a2c25c88b90c82259a24cc0731c9d11e623c857509c911e6675857119c1119e0d48f848803006422384671fb1095e11d8256849b09341d68a208743043c1cec46501b50ace10c80e884e709cc159406b80d640821bcc49908f100ee080803b0643165c2ae832082df093c5058116826300041e58f830a0204c41d0837912b20dcc202840109e60222098c00102620e740b7426180023e0c280908b04c2127c204c4090111061625c85eb0f0a1e840c285ae892b18946a2447b880e022221bc0070016301a207c35d1db212fc764435d897612f47684347802210da074c1a908f500062b0800081b308f417f400181b2157c2ae856300023734074852c85d7043c23441fd91960bac0b5419387d2044206cc0d9032507de25585d2836729cc105419383ee04e400081b31ac6373400c819283ef00040fb41b3800207dc0fe8001004e3abc3388eb10366399c18286a3070231a400384a28367000401380e31d5d064e01380011d5e38940d98eb1032607f4182870b0016001c67784d718d107f60008eb28327000471281b31d62358c0fe8eb3000206cc75880271d5e064c171c6a3000e0e0463441938d6617240c98eb883fb000425d8eb28367009c00081351d5d064e13f828f1d76155c2aa8192832f2b1408f4169847207f206cc001032e158c06c8231047238540b580271c6a05a42c0835d0aae08f40d98e3e832f036411c8231032e12242af80011cfe15742a58e7c832f036411e82390462157400080270aae065c7758e7d05c63c1a0cbc0d9047208c42af8001032e320418b8e7e832f0864000819718b23eac00982f2832f05a40b5816d039a065c3b28f4d04150b8e0b4816b0afe160432f85e306b903662af855d0002103c1a38efd1dfe036463e8007035228ba06cc55f00023bfc7db87991eda1e6c170855d1dfa009c77480df06de39ec22d801f01b20374171816d032d0d1e2078347092a157c2ae8001095e26341f484b5108204d477a44af9902152c63f44958aba000401384b51dd5103600c8b26868f103c2af8001004e004c0038347081a3bb21a3c40f000e004c1a3855f0026000424a8219026a3bda24ac007164d103e2b18001004e38d471c84950ac60004013840f1c69125609a8e3687c30ea4257419383061b6424a8232818b064c062412385ce048a158c2d907c100a6275802884470ac411144f18b2e13c2141c2831f9d0dae2ae836a836b130c0da430d801e0c32117c561045d01c62b38070866b003c19a453d8b3a15e21bec55f06f914de2af86b683e7167c0f9446b8ce617ec2af8627057a1ada218c55b0c26172a141c56f0f8a229c141402b8ff2005c015870a8123025c04881e908d608020fec23d1d0107a621890488223078c04b40878ae23a02017ce79027638da015c005005600bc2ba87f3004e021c04ece75058e07f2043c46507e23d343a58110805f00bc013901a805f00ac00384650fe63d34013802f0ae215d471082c71c460a342a9810d083234f4059809707d2102c33a8e18805f001c2d4402b800e1fc47a7801708ca0b847c7813b098e00ac0b5823101b2036c017810d021e0d5c04e8d3e8057001c0e681e31a7e043c0158086822321e41478263097a106446781e901f21a2c08881d70c361dda1d9c3b309723d9a29ac2891f2910ae21585ec8a4308e4256429b8a320a6a28dc00f07fd05060a085ca88e711cc044446b885e0cfa14ac29508d63a342328e9e88d7119c2358e8685230a446e444358756356201ec2df0079) (ReplayFast.packedGroup 6 0x19a63348c83001a3052334c0050012341a134c2691c7d19567da8e148c0f043c188c28d097e099a112c225062115966db812b1b65154e23f815089eb0fa417b44f3851e289a063c7a10f0a0a2c0cd8211033e031a0ddc5f90b2e158c19085cb03761b1a218c3e912fd06ce0d481b2885b159421840958bf6025213dc10304f5016e1e4805a8123000404840a589ea0292186c553205104be1e4812e84e70c3427941ff83fe09ca0abc13902ad04a6094875e812b158c04a4409851a20e44bf40439ed6067c3d0804306410cee51f897e832f07347b48196863b0a3c2e243038606307400c8c30860700440098d2a85ff31340028cd285c7069c1448202845712ec1448fdb10820c74133420d800e0c3a0abc57501b6083417181570456082417f800b000e3434644841b0ca2198a17fc0db041a0b8c0ab822b041209341368f1a8457055c115800f000e3ba43368c7c84570004126822b005a10b477f422b86763ba20abc15705fe001c1f0822a85ff0824000830f002a0b6c12683e1191a13f4645415780e6000417f8007058e15cc7778a4102ad0bfe03982ff002a09b41268eed1482320217fc07300021c1c3d084bb0e92116c4f682c716c63bba171c57505c60bfc1048ebe85ff0b8c75982e31d7e0bfc20442e38aea0b8a17dc2c71d710b8e17182090ae60bea171c607041a01cc757830505c60c0a303c6070412373a303c0731b99083600080f7041a15cc1638f30841b000407b80730ae608341638ef8841b08242ba8001041908ae10485610ae608aa07ec0fd02ab1c1c3b48154867715cc78e824d1e360cec27e8f188bfb0a2433d424d8552086412645db887e22920a1c219028514b624f8ebc89d73d341b0446987d20ea41b0c10109b20c82115c2c7191d08361638f1482af0b1c6414155849e055408b40fd82ba055c115820c81bb085406e80fc866316742ff86d90cf213aa17fc6150a590bee00082eb858e3b1206dc57501ee176c2fe80db05fe001c17d800705d50bfe2fe82ff002a1c2c1988209060a35da198c0011b060c3c6b942ff8bfa0bac17dc2090c0e35da175cd8318420f846b942438662263206dc0f70bb617f4000801b01b6001c121820905d615cc17f836107d20bec1638f0085f7006c28142eb80023acc25d82c71d721acc6e642438036001c37d82e10922000475f82c70485036e00d80f70bb617f423482090caa0bac63e8de106de043c11c845b01b609b41708eff0f360bea175c2090036000425d8a41058e30cc1758c828cab31a45208eb288d3195423486711912167433446718036000425d83e1058e323c1758c3488d3006c0008ee909763774163810f08d23bba32acc6b1d5e0f8475f42ff8036116c17f82a31bc117f603985fd1b0600b46b445fd80e600042fe802d0812170c29645fd801e17f22edc6710002195410485da8cab000416386548ce301cc787802d1d9110ae2ce86d908560f8a334c561089e3f543084663889e0e1c0818f1a8cb316747d885ff1bb10f8641f83e11ee113ae36c85ff0b3a08cc34f84eb0d95195e1d48ffe8cab15cc77c46458ae23b3a306c4bb056d17f600d85fd1d7d181e5208c1e861f052421f834307520c3a2fec2890c1916062c083fe87c310fc1f045db858e0d3217fc23905fd0f3e0bf8e5c81ef0f3c07b81350b9315d472245218aea3afa24dc1351d7d114e2d080be879f15d4290417f8b420b1c0768453093606d41d283cf02fd14862e480f70ae6158429045c981ee01cc09a8e348923176c14484908a4304d41638e4a8a37001466c44f7826a39121d8c01b18310e8e09a8d42867f15c475c433988ae3dc212bc5a10792181a07bc575026a03dc003800b001e095c19c833f083e31e219fc5a10002156c2fe833e84c30f2c1d18260867f01847578eed0a96134c775433999fe0ce406082ee84af03dc00782570b4202fc6b98ddd1d5e0a86144852084af03dc003800b001e33fc6058339107e0f241774221843217220f9c0151841050e150814281ef08ec0f985a10fca146c07b84f70b42095c110833f0cb2086403085c90cad0cfe20f8eae84431684110825780e6095c32c80bf8796422c1d28561017e0cfa12bcec103520ec207bc5a11f92122c1e8855d01ed07ce0f9823b800224fa0f9c5a10fca146c0f9837504ae13dc11081c30c8a28bc11d82391be519167578c6b1276174c7b883c3098606c2110c447044113de7938ec31e4208ec25a42578b421f9412b83b10caa086427b43b187fe359212bc6631d8507ce7e482570bf2102c0f942578b421f9428d860707520f241d88d731dde095c75743b1893a198c22383b10c89181e2fc855d07cb0ef430343b18f460f941d88d888cc73c9c12b8d868cbb15cc777465985b63baa32bc2db1915195616d8d8484873b1409982428ca7003c759451b826a146c6c185d3081616843f28f1b0002156c34c8ebf063e19462a58f188c2315cc78e451b8a3624fc78e82571d7d146e2b086111dd206a428d46458f8e20da212c567084919062ff8fb08c7b0f744f2438185160e020d9c7690f0a06ca31dc1df0151185e14580070c2d18d600b84630e9117c625c8f64889b004421943818022001c2f843478432001c1a340df830e215c06f8381131a157c22646278f0a2d7c311c3a90c370c8426c86068c2f004c2f845f78516))))) (q (q (q (ReplayFast.packedGroup 6 0x8c42328021073a24dc086843f02220c641f480b0832704340c940c98002001c2724045851e000426584b7087e1d3c7ae8f7b06320d0c07d899d07521a9c6f58feb0192321c466804504b904a600082111efa1e8421f8f5d044103460688485025102a604b88b104620d440548e271c8612e42fe40a9812e22c411883510082025c04084bd116208c40f1828f09da08ac2688da91c6219240ef852f005602a462246b780b231121a8ce330456395a0e5c28f04c6072c07c4123917a1c64131409783c622c4205859f012e1efc09142e3833e3d0425b8f5d0075075e532816d11620b8c118828f03ae345c67a84bf096a084c25b8d1f06a21e72171cd231db2002c17143519eba3d341f882d788620bda133c3590f41085e25b8203802e1c1a0ebc00b034e0a3c10141a5851e12f403c8153096e099c4fe85050e9e3dec16b81a5034203e445e81d709be085a06fc28f0016037c1a887848d673e4406f45bb9c66189472b452f851e13b435985bb13ba14bc1f488411ff21ac62328da88a5f285c1a786b089db390c714852f1b5d134642c846307d220bc26884ed0d611ace2fe8e268d63291c05985971c591a660738cf4898b1314715468f9e0619b614582768c7315c476b46359e3e07c470346179bc23c0c30b8c7c8c5338cc67e80e71da1188e145832a8c43002c34946099d9237dc3808c928177069c05d45fd8516047c3d0879d1eba3d341f88397072a0fa424682f71c8d173e7ae84b686a33d747bd870706a225fa2ddcccb19721194523458b86b212da1aec35d1d9e18d463645778d5e3d0a2a0c5711e6114f62b88f448a6b069c131451b835215141318ee48a2f3bc40748eea8a170084232858a89af15a407f85ce8763135c1d844ed891a1fca049c405089e04c4049412b9c9604ac72344e580260c3a26bc011002a34f2262c0371c9d11ae00a843287b715ac1ed84ed08d61b2213ac01104e9126628b811e83b7076c7204411800a334205bc28d016d0e3e2b88e3e86df10fc1d487c486d7146c629433b803a005c60c4275800a09d2195c5f3000a3e42160c2c10c5d065e3c2828b033a065c3814329887e3e0a176c56b04990b6e22b87c4853715dc45e42718ae23972126c4571f0508867fa8394838b069c12a4141841200b40a0857302ae00dc1c680530a82320c78680150c31050601680cb1d020e340298655006e0464741826d025639fc73e81410392337a0a0c5f90a7a3f242ae826d1cfe08642ce81c51aa610444f6831f098a1a3c0a041c5881a36f20bec7850c45036e25d844c8197189401b404386d60a4a01bc38d00a600dc0218c4d1c36032c00482091c71032e2ec8db0808700dc02181c501b6001c14486cf06ee032c67281c902f9071606d800706ee071416d8270838b3a6c2a5817d82063a7206dc289071a014c62f815719460cec3ed87df1ed21c343144043806e036c0be8043005a39ec11086af1dfd010e00384e50086055c00a85731e8a01d629a815b0d39010e144807509fa3a74021863880eb3a7c1c68ea10b7a165c2fc80751ab210444f6829b05d901d6003828909ce004442880750d3905f61c6805318be31f426b824d0ae6327c3578ca081b70e34029803701b6001c0e282710a9606a416d8e9d02fa39ea138ce9b0bb238020e2c1c50a8a0b6c3c285bb1cf5036e62f8c7d193a135c16d403784120e3402980db189a38e400482711cb200dc2858d4684e30a241d6832920160e3a06dc38d00a6036c1b684b706de0e3414480db096e014c26b827107520cac0b6855704050dbe64e84e70c41036e1c6805318fa0c5c77e80db0a1635da06dc38d00a631f41c0834701b50c5e25a8231062d0476345811d01f103f600580fc82ab002c0aa4243851617ca0fdc19f1ed22b8206fc1a70335014e22780df00a607ec0398eb081bf037c12186a500a61262121c0df00a6090a06fc0df06de171600782890bfa12460af815d13ed0dbe02980df06de19b46ba436f82ae1a646ef40df81be01cc0fd40df80a6037c73c42438d4a38da0fdc44f00a63b2477980df1d2207ec3528e4e83f7003c0ab8f330c5a37da029c44f00a5036e78184fd1dfd014e33686a500a50366087826680a7014c06d80d9081e037c5208e2b1cda35a4007824281b3036c02980df148207ec70d8d471cbe03646d841fb83f60a34007836f1ab213a4699436f897e003c2e28dc30487006c12141fb801e36742488ea081b7014c06f8a411e0635dc7598e7b1bc2036611c860680a7290406c85ff06de26347e4845b07d2037c35880db1c56351c72c8db11c360eb408780190472014c1c940db8d62036c0078e9b1b86182421a405d801a017206cd00106de116c4c683e914821acc0fd80db001e370c74f843501b239b2359cff90d6339ec0ab8e3885db0404176831e8d5b0ef4350c6f30b991a7e0d48c708d333ac42808efa8d2f00240068c0c8d2b05bc6794693834e28e411890508d23355c0ab8d4486170dcc1854541800e150233cc57304d119de33c86768d1334fc0078d628c8f191c56a46879c82001c64246838d06003c0048c448d0738940038c688cab3eac32a46818d0230640078c1e8d03001c0048d408cf719ec003800b180119ee60c8005195d13e627c8dbc8cf300240068c068cef31a40028cee8ce319c4642800d182d19c600280091a11) (ReplayFast.packedGroup 6 0x158402c8c6b000e00440958ebd061e3afa095c0d700d201646358d650b4202fc67881058022001c0b740db88761154255810480d309b406b8069071a014c06d8d6d183a001c1048d6306da35ac6b484470a0e05f47eb40db80d20e3406b80db041208341b68ed3071a014c6378011000e1c1c31340db80d20e3402980d701b617fc095868306061c1c38581b30ff21f1c7e48edb05723ad2095c51101b701a406b8209071a014c34180db1dc23ae41648c7481b70e34029868301b60e340298c6918e6100461840e7871a014c63480e7180d01a606b8069026a3b22034c0d7026a014c6b38c6d002204ac765822100d2170a110c13500a631b40038ecd1d9e082475884011ba104ae09a812b028b0824758412b80a631b4003832281af035c0a282210256391472184fd157a391c71a85cf201d04ae110814501ae04ac72241f5830e07d4244412b9c92390c14484bb0256095c71a84c70a29095e2b385c31c960f146d6412b9c92390c723812b088a144471a422184da051406b82211b0e360c6c0824784320a242a581c909760abc6c28cb70b8210fc2ee8d728443051406b826d083a0b841238073051212dc110825685c30a2478d85e719110ad67de82b484af31e42f38eec848f091c789420f8ca23c6a0a2c0d7028a350c2d080011faa362415880c11b0a133469741458b42035c0a28e4500e638d405f8256828b168400082fd0b4200047ea80d7028a02fc1078ee907e63c74007840d1bd9083e0398eed04320d1c63c81870912215c11881cd041e1e747a6820b03ea3baa0a2c5a100023f5406b82e1069e05142448f1b1a1a08c4184434f869e01cc7768eef043210346ee42e181ae0164170425780b23124667801105120cac12b8e46828b0fcc64481451a190d3e007800b19fd0b862d080bf0222095c1af828905c2050c79043118bf20f92170c54b0a8a3234273878484bb18c479040d784ba04d406b80371b19035e24a820904da189406b425d841204d4029825d006e08342628c930326004417084fd06463cb2170c03700a6324c17084c484bb082409a805304ba0c4427e8625069e004471b811301790d3e6238c4b189e044c1d68b5f003230b2188c13500a60c4400886251c6e044c3858e370daa394a188c0530c4a312a12ec209026a09b4029825d05c7139c25b425d8c4a0972164c44705910b861a38f2e85af35a40398d6285a70c0c6eb84d51b990b060398eec8563360c0398d728547003c0038c7884d7104462540d79b2235d406b8d8c84bb31ec64980d7192d091e1a38c86848304d402940e3897e0b5a054c0e30151083677980371d65080e00580071819075e007820c8223002c0038c0a8163002c0038c0e815302a400080b102223afc1638638822302c405488b114ca09b4118816d022239141f98459001e001c7748059191104460588111000202a416388b10462025c0f181d70512084c3d08f5d0a82161c4fe41d7896a080a088c00101520b1c13840b1815201cc0f18097022202c47138eaf1d7a373c064885718d502c600082c700e609040eb833f0ae202c40648dd883af000416380970c890446054811114ca05b4458823104da025c03981d7051212d411582131e223b9c789879904320c247b684591a16269400383dd033e279464341d78456390a088c00101520b1c4588231012e078c08882890b16075a088c00101520b1c4588231012e0442110cf5d1ef600047cf84bb0cad08360038c7c840715c479f41b7833e06dc0df82471471077e38381b283af084c3d081a110ae12020d2c2a3069e140a0d0c0070405064e007800718f50446115845e81bf130c16040a981c629940b688b10462025c08880a901be064c78f8ee91e1e3afc145811f08ce1e843ce8f191eba3d341f8820705ad064e532816d116208c404b81e30326068475986531d92374c01087070e161da42c187df1ec2161c76941a1823e1e840d0800f1eba1c1c0f8835312fe37da0d0c68f0c2d064e45882311db23c0c007853d0c6a1e842c18fb70aee3d0206fc09701bd04460548001012e037c0f188b102223b64764840f051e064c76984730b29064e0d485e3067a3b54092c3a902490446054809701be22c411881d70512044408f84b7096a27f43ce874f1eba067c7a68193097e1a9c1d481ca8327182431e8f2c8223025c05480df116208c40f18f33051212d417189fc821b0f7416d40df8152397c7158e4f116208c408f83110f4204347ae8431022102a607180a881973bec0658eba81a30fc41dc40b180b231d2054c09700e601e405880a901be3bc45d18eaf07323b9c25c84b70456132c3a78f5d1ef603ec07c8395072e20bc28482d309be105c06840df80e616fc04080410a4a078c45889d70462064c7588ebb01be33bc6e684650a1a3fe483386828327162c0d28efa8163025c05888b1046202a40408041034208ac6e780c9032506861358f17008a3af20c9c05918d502c6458823103c602a404b8081008202c420781a1051e077c0c9800100b230c4287820c83bf3744232854f143a002c003847d19e618ec63641a19da2376c064805918ed02c6458823100f2054c14482130f3a3d341f880b1097a223c13188790d1a118c23081a1056102c645882310512084c3cd8f4f05c21e847bd80b1045637fa0c9c4650cea064c28540b19162)) (q (ReplayFast.packedGroup 6 0x15146148783015e02f201fc07d008600fc03d807f03ae162c0c9407f81620434003807f07da04442b58289035204947d9407f800e325422b81a906f615c410a8537193101ee1448007001e02c403d807f03ae064c64082671ed501fe144856707ba1f1421f81330b86050c64f8c9319463dac418807e8287050c1f682af11aa0864656414399360a1c64b4133826615c465041338ae2326416e8caa80f701ec12581118b163272058c0b10b16080a03dc5a30a9615141258c9f0f0a0fb47fe403f807e0a24003800b001e04440a181330ad6093403d8c108287050c27e8c7e828702bc27e8c10822300fc144800f0a8a1e0c1a58133017b15ac126856b000e002c0588c1708ae12f42b883490bf6305201fc03f0512001c005800f017a0444099c1d70d0e106432341118512001c005831b0b3e044205ec59f017900fe2d080070016003c05e8289000e002c007813304e6320463f848b1ed612ac3d0874f007e191a099c5a105120c6c088cc11194a0f2c7b58371074a1e8410284ab0e9e0b5205ec54b190202fc609407d81f6010c03e80bd002e30942c58c2280fb044407d8043069602f400b807d184a12dc7bd82ac822303ec0218289022204cc00b8c29184a152c0a185c1184e069c255848b180104ce08883270552032a088c217183e30a42a5831b184d043e77b860d1dfd0426223827c81f7010c07284b6819735ec0398d9880ff0fb44bf407d803a005c6154069803a0e82021c04300d201f403f8e270cda3932064c47302d501fe021807d1c4e01a47268c49177e17dc00480051c6a333c722804300fa389c0348e4d0516350c25e81451c86043c6d6407d8192010c71580691c6604d471484b91a7e014c622808100820a3c3518305089a1d44386868301f621e41b9807f039a221403e8166819309040218135098a12540218135019213141048625189638dc00881130bed032602180691cbe04d42dd404587a20c82021c069008601140658ec71aca3afc75e810918d6044400780c882233b1c75e8d65063a373a084c4b917062e1c003801116561c2c7b287490f0a21443fc87df07d20fac1f784fb072a10fc24284db07520f0442f84a71d5e111c1d681851d821af415282f68197010c0228ebf00d2010c02283d502de01a402180451d8e12f4065800b19e20f2c0998001068610fc7cb40cb9aca13fc6e740c980b23aba022c04300d201146c5866d008601140348d8b1842032c6c18d8109720a2c06482b1048e361c08683171b0903266c08cb708ba03246b940cb808601a40228c21000e362c3108cb706e2133c6c2848b20a60f44289820502121322064c0c91a5d0116065866d0089043e03480810082181c087823103fa25ca073c4fb06de0e52065c04500d2010c073404582fa010c0228381191101160be80690086032c08881810546044425c8081008201120c0c4b903020044595870b0dfe3d943a4878510a21fe43ef83e909f60e5424284db05160bdc16c848d1785061625c85430d160b3c31f844a830317dc00c8c3482fb01a402182e31921044678b8381190d035e14581c48197032c02180690222051433680d682230444065804300d20bb415180d702fa414c2458513030a01cc6448011051606020c2c513073231e40088181a06a0f34264417d81ae0a8c0c080731e323224145817c83030a8c1cc8eeb18f205f60d480112069044602180690512032c088814502563dac3d0879d0e9e3d340be83d1091612ac0e5417d8256086428b8073041d05162cf80be82570b0478d41119e520864144854b1ed63c943d087990636218c2738f6d1de232447c381870b21032e065866d0196010c08886930702302a08ec3e904e9032e02180690196039e02c80d79de201cc78f40cb808601a468a8c910022139c3b481a7146e167c1d485df022e08640b68f290c563bc41dd8f250bf210b4041407b87920b6a021c06900f6010c6b88d69026a014c6b38c1d000e039a021c07b00d204d4065811d0412035c764836d1da6014c63780110d06139c5af87850752010c0db83208087169c2fc83610c020df4021411d80d201ec09a80cb0412035c029868302560514008805109ce000c37f870b064621447ac874b0ff20ae4207828f02390516034807b026a0824095801100a61a0c38583051da104ae034807b026a0824029868318ee31b4073c3030c31035e02986831d7631a4759801101ad032e09a807b00d2032c07386991d91039e19380e7002218a402984370c321a52073c05301ce31b2065c07b026a01a406582090419032e09580cb0022014c21b8619028904ae1048eba8197014c63b80cb18d1035e30c8eb08197014c1cf8c6c80f701ec0658037026a3632065c07b019604d402982090d0204ac06b86251a6104ae3128c2281af004c7f58196819701ec0348d9d026a18946ca407b80d204d402980cb00f600dc1c08c92815b17e41de407b80d204d4065838100d204d4065805301ae003c145805303de06040568081008212f425b88850e9e01ec38340d7830a082463d40cb805a0824065407b80f603ea034c0d700d2389c69f8e2b0256389409a80530d063114008817d1c5a13f42cc855d1c5e3f5471884011b5105f671483ad16be38a2095c06901ae0824713406981ae01a475f806901ae04ac0b7c0731d5d04ae06b80691aca) (q (ReplayFast.packedGroup 6 0xc6a080590006010c19d8027000600e42fb8d4e8073009c0018d4100b2000c02180271a8e0cec60c8453195e1c0c7bc8289065600e46a440298b2e02b40644027805203ec0898003004e01343368e5e809b01cc014c00300fe38e4021800300fe009c720828b083236aa013c00300fe00a471c8027083a044a013c0290086000c03f80271c9e0fb471c801d0e161f7c0778e590aba17e42b889871eca39741d484ab00fa3f42014c0730086000c03f80271c6e11c46d540278696026c0398029022607640c3823b015e009c1c4804c80530d2c2ce801d01ca1c2c3d087c70512084c1188489189a14a41d4809f1cb215742fc80690642172c24581bf0051027e2018571079e334a04dc09b05120d2c2ce827704e615c41348fd502fe0efc56a82310956036204dc01d01ca1e8414482130462026c2ae893f071d026e71d861f0ae212bc0bf8e3e80ff0164001807f0136027c72f81450516000c7278db100860fb4001821f0a55027e001809b017a010c06783ed08e236e4581867509720a2c0ac83970bca07443ed87df1ed21c34109821103360a9c04f40cf8006010c72b8daf0516106205ec14500fd026e05e80430006026a05ec04300fe114c00180bd0ace0b1c2b88e5508e236da05ec04300fe114c001851108be1594021800300fe114c288845f08e2010a04dc59d0ac23f54138407f8086000c07d82ff013601fc13580bd000a336c0e08465197102f662a81c108ca30b203fc07f0ace0f2431584f1068501fe021800300fe336c1458419197101fe02180030b3e001462a8c4f051617cc3c1884f0ae20dac018807f18a1026e07d8043000615c4288836a811b101c254407f851212f41dc4039822a01fa001c09b011a000c01c80590d11023601c800f013602347598039001e026c04680431b9a00042b882fb1d76149420c40b188ca2672057c5a1036a0e941d38407026d00e601c808d05ae026e20e80028073000c04d8043007200742cb80bd016100e602180390006026c04685711d721abc0584039815e026c0468003008600e400e80e50e161e143e3818710ae13642434039803a03943b487a10892036c1f685710072033c08740399e122c8c7b285f7075212ac01c8f0c81b703943b487a108923bdc2b88ef9019f061c0b140b18162169a057c0af0006026c021859b003a000412980b1017b061c2fc817901060d8c2aa40b1830e12240fa864d010502be001809b0086023407287a1015e149429340af800213f416381f4813703ec04680030086007404d8eb306463b4a04dc0731d6a06a407287850b560662046c059000501fe1e487c5087e036a03dc3dd09e21f1201fc385068100e64ef80cf04fe15ea001c043007e000c3418007007215c463a8063957a137201cc03f0006001c60e8683086e010c639803918da31bc2388c30807300e4637831b18e202fc2d08c77008b0a3c25e85e2800700fc021804500f600fc02280030086307400b870b0f8e018c8178d630ae20cd46b7843f02ea35ac2bc82f280c7307400b8d690e161fe42b58abd1ae20a3c45e853f087e3e0c65940458086000c01f804500fe023404d81050d5e018a04dc0b10c8902360578c6c80ff03943c28abd081e0adc7648ed106ba098c2fd81a9027a018a022c003007e01fc17c804301ca1e1400e808d05560a3c131853f033e15c476e804519f502362b8851a80ff0d2c00140478ad60dfa001c03f0086000c023807b9ace307400b81a51ad1011e01f80470006010c04687f90fbe1f1c03f810500c601ec1f680b1056e0e4c25583a90bf20c84207807d856a08ca03dcecd1d9204247584047800600fc021808d0ff2011c20782b71d921b446e8404781ca1e1403e810500c6011c1ee861a808f0414031856100d20ea40238cf30c1a33d2034c5990621018e765860d1da500e60d48110800700fc0218069000630746b68d69205e358c00b807a800700fc0348043017a3acc63783691daa2e3c00e808d01ca2b2c3e3881d0ed21e141d4827d0b3e10fc0928ed3000633d42458371040a041c2fc855d0052172a001c0030e3e1bf404d81a70bbe018c06e8038824b06a4179820b076a04fc12f821d0c1607440ea8818817b02343e380bd020a167c09281330286122c255854f05a5050e00e808d0f8e1c1c3c285a70bfe050c0848cef0a4a1aca0a1ccf90a6a3b8a099ceb502123b6a092c5711d7204247704105803a077a05ecc7309c231a2034c03f0086054c0348aeb15d230746b6801703421da43c280bd063635aa05ec1a905e6066c0cc813f04be087414281eb113d01a601f806918de010c07287850b3e02f418d8ed2817b06a408282631f6217fc76c4069808602f4034831b003a1c1c3c2859f0ae23b7409280bf08e9049613186411dbd01a600e87030e761c1c3c287690352082c09f8263039a05b4082863302ca08c403486591bb504162b8859f017e041467d40bd8086054c54a8a9118e602f4088c31b18e102f600e87070f0a1da40d482f3041604fc10d821d03a207543d940b187da007419f8369049218e2057c60d18dd01fe6368c7318de1454634407d98da31bc2868c3080f73e9c23b405b8bf2016a01fc04300fa001c01f867b0d0201ec611807f185204346138c250a8a0d643c2407f85123dac3d08359184901ee14486810cf6001c18d8c270a96) (ReplayFast.packedGroup 6 0x2962b985751e45024e002830e809b1e0c026403f80fe159c0808605082608bc01f80a6812300740338209012603047308e591c8e36cc2cf840b08ca02ca03ec355002a0f9a033c0670122168c05280ef00fa168c05280f5041215d408280fb015a03d407d82090516041c11c811f0f3a0fc40fb83b8820f30d400a832b083e330207dc20918d6005420f80fb19e104162ba82091bea324400f841f1a2a03ee1ea832a815b37c4646828b003e0cac20f8d1080fb013c2d180a501de15bc2b9857501f601f40568d8b1aca30841458315065632da07dc2091b1103d60c6838707f903be10480ef01ea15d47878f1b1d7e37b4355828b018e08e47ae811f13fa1e643ce81a30a62203c1f8900d0d160e4c2d684b307ad03be10480ef0aea081c1ea80fb1d7a3c4c04d8dea81f7039c76183b91e92214207bcf5d1ef60e545d984fa81df08242ba80ef1e2d03d62ba8f1e815b008c0f9409b847212641dc4091812608242ba85a3003a02446d68e27051608e420f837513f9024e104809309ba00a60a985730052392a049c2090122172404984b90aea389c724828b06aa17f43c1815b0b5d024e2ba8e42812315d47264079880a113c098809301221474271406b9a16192c643406780f2019c00e40698082289a027c83f03f201ac027406780d2168c0528209013602b403340a588ae040c814862b045a1624052811a815b15d42808ded03a60a2c0ce87831ed2006c1088215046e02ac7898c8d062a0cac68840ab897a02b2033c57503a63af476186ab062a167c67881ad00ce1df429885b30752034a04dc57500d2082403c8f17062a34540d685d5192220fc0fc804f078602aa03ec61d08aa129407a809a80d315d403482090c2215d4034820901ee074c25c80fb0ae616dc14580c717a22f340568f5d1ef601f207dc57500d2082424e40f78ae63caa034c57501ee01a41048ebf01cb14046f6406981ee15d40e98f1f0d4a0ddc30e8ca308a211540728d23061601a207bc54d0aea074c07b839f097203ec2db828b018e02b47ae8f7b17922f1c03e40fb9d860f5405640f7841203be76380e78ade3efa072c00507e9024e252809281bb151c32340db8006064206cc0a1029d033e20f8144817f098405f40c982720502054c09f1c3502860c58224813f02a40014069852608041ad401d803a351c001801d1a7a028404f806904da00746a080031a7a03dc3488d4b088e014c34083b113aa35242b985990b6a353204fc01d000634f403480f715761a42034c01d068a027c00e80691a9e000c69e838d0972014c34083b10865027e1d18d4480d300746a78135073e351200ec069013e393c00e84f6813f01a400e8e45071a1312034c09f04da01a4001801d1c2e0324034801d0006385c70f838d019e385422380530caa310c0088148819f01a400e80030412385a04fc0690006007470b809f0192388c598838d0972033c709805305161954621801116561c0c81a8f950e161a743d088511ef21f7c108868b09f60b441ca40cf8972180c2b5862b08ae384c1d4828b072a21243ed8f69109e0d2408f868d0c861ae204fc0690006007470b809f019304d470c409f80d2000c71184b91c3e027c70a84470bae13ec46a83ad0fe60fa470e8f4d07e20a3c17b409f803a000c0348e17073e388a03fc56700fd01a600e8069013d02be2ed853680fb12e40ac839509f641741f783eb09b61214196848280d301a4136813500fa395c0e9821f0a9236ba03ec1350192087c02980af00f9032609a801b043e10ca057c06906ee040a034c01d00d2027e71381d3092e36b2034c06901ee027c72982091c6e014c62580090036199204fc06901ee014c104801b013e12ec33c8432813f17a4034407d8d062b5414481aa80d30074034809f1c92393425c807d1c6a111c2eb84fb11aa0ea41d687f307d213ac723407d80d2007404f8e4d003602f462480af199e001403e40bd89720fe203ec70b076601f472340af803a027c7248e4d00d212e403d8e47051e02b62f08f92813f01a4104809f071a014c05686830a022b52056c4b9003610ca04fc0690412399472084471c820e3400d809f1cc2014c0ed85810841027e32d8e408137080411a407f87b211541a1407d89721fe43ef80e680d300740348e27026a38a2034c0691cae14046d74069826a007472685011b590076001801d0b1901360e985ae803b000c2ba801d00d22af402640698aea000c7118069000615d40e084651b4d01a60018575003a00a417c8e1880b30aec041401d800616342ba8003009a000c01485110006163400e80030aea01360398e14803b000c2c6804d000600742ba8e231c3e386414583ed09720fea00ec04d000615d400e814519910076711828b003a310c7118e1f00b620fc70e83a90d5617cc0d68738803b0074195805b1c39013600185a880870f0c1e3803983620e6c04440298aea1102013c0731c49000e0018027005238940398e2a8053000c0138d3f1c56010c0148e2907da00e471986b10ce900a601380030072010c2cf8d3f017e1adc00e8ccb1c66013471685670b2a0f24014404d851e0caa01cc0430006009c2b885111c61009e00180271a8e009c00180391a8a010c52384651a4d00e60138003007235040398d468073009c01c859f017e016433d4039804e000c6a38073004e)))) (q (q (ReplayFast.packedGroup 6 0x1b142df808100d101460a8819f0b7e178a026c575005200e402881390972013410a806b1d6a3adc75785eb0a4a21441dc404d897200a401c8151033e013475a8eb70a4a178a026c4b9051627f40cd82390f0601346f240598aea017401480391e063bc402c8eba80d712e4145821104aa1e843ce8f5d1e9a0fc403783970b5e1a2c20b81cf0585019e0de805f01c1017601c80291de63bec2ba8ee71d6201746ba85011bbd017601489ed1bbe116c1b2400d8ac60032026c28b06a900f614784bf0679003601c804d00d615d401e8ee31d863b547668cf90972014c006855918e6128c3ef403d8aea01ac026803d19ea3afc0298c6f002a019c764403d807200a4223803d00ba33f467880530cee301c00a85b8807b00e47688cf31d7a028401e826480d7013401c857500fa01ac7a18d21001a01d2035c039014a01ac6928d110972014c1b38c1280d70ebc035828b097201bc19e81fb0fb501ae01c8f2900a632b400a806a814b3c4c68d8053001a19bc64b407d809a15d401c807d014a3434691805300fe01d2052c04d0aea01f40528039001a02ac03ac28b092201d2055c3af001a3c7c0298b5f002a328a052c0391e66345c041c28b001a13a46fb407d865e01f202ec44700720174342820680fb00e403e8d0b1a3a014c145869709d2330a03ec06b003e00546f58053186d01ae006863680cf0ebc80f405f8b2e01aa026c039005216fc2ba804d1d5e3ac47598dcd00a6007c33b8432809b15d401c80290a4a01347858eff1dee379411c85010456032a026c029009a017c681404d807200a42df804d00be34040338cbe809b020c1aa87db0f063e4c65a807d009a01bc2348396810735fc0d58de880fb020c77d405f8052017c774805318fa0054059405f81460a2c03e84b906aa1f6c3c1806f0b5e066c02f815d0e0501f601c80291dce014c63d85bf00f9028e01480391de2014c64286710cdd020e6ba8ee70b6e014c0028c7a809b0a2c04184b913ba0d540268d7881070a2c77a80ab1ae900e62b18083007215cc1638ed6810701cc04140a180a631b2041c039005215cc2b182fa808700a423d4039808600e40148573005a0cdc780407f801a00246074043807200b40214067847208aa02cc001097617ac34d4043808600e402c85632036193c4174059866e00a42b98de7054235f2021c039005200b42b182c70085015e093814c808715cc09a8ef8807b00542e8403984da015c021857500721844014857500ae010c03380398ac617fc36c803d04fe028c01c805907c5015e2b18057127e15d43088057005215d42b1893f00cf01cc32e40578aea015c6c18f0f03a615cc78e86d900ce0c7c30283e9007208cc25582790aae0cca02bc0a10ac600a40a980a500ae01fc078829d058e020a052c5750052019c32e85730ac63c541978f26810719f4041866b031a10a41c5407f8ac603fc23781e680cf16742b186d9007a028c01c842b0bda105428c895301d9010e050856300861b7407f814d02a2062423f405992a6197c2c2904280af17e42ce860500ce040436e8415084e135a021c0330c0900f636c85ff0b3a09bc1988150807302842b182df01b207fc01e814c806702842b181e503ba03fc2a94029806600e40ab856104120b1c0144039807200cc2ba856f0ae6082417540398412010c01980ad0086029c03f80eb0072015c06f85750066054c2b984791b12323c36d81d3023a0c7a021c0df006615d402c80430a72036c027845302a615cc05284791b12323c0d685d480b3037c2ba857300b2039c78e40df972e00ca06dc53b01bd02b603f80eb00721b6c209831e814f0f7409040a3860e08a406c40918d4e20c4409406b8bf21bd2033c1010a3e1812019c06700660824035403380ce03ac03f803902a6169c2fc80330826228c36f85230c0209ec086838703d101662ba834c806703ac03f80390ace165c2d385f90122115c0868f710066147c302831301b6020c30989f90b9900ce2fc859701e2040401980db00b102462fc85a70b2e159c03d86010aa20c4c4fc86ac80cf024409c8067014502460818209012215d405380a51e4a13740678f211a1e042476040a78ac2024410481030aea15cc0a980a708ae13747c18f7108f2171c64740a78ac2024410481030aea029c1c3883f00c20ea40568107003e057c25a8dce815b06a400d81d3050216c43bf877d0bde1db47b6858f02da045c0b08cf104723302053c1a90aea029c56387651e9a0a04077810501f60acc056410781de041c00083cb025a02e47c141098432035a083c15505dd040e1048091021215d40818f251e2202f478c410382063afc78f82b30cc5040e1c3810307c2041a084c209012215cc2ba8109014a3b046458f2509ba0a2c00a825c821306a4084862b09ba0ea47958ec51e2a1aec78e41098b4a029a083cebd1e2e0acc78940ef9b0e35941598d8a814f323463582b3192101ae053805b0aea0284053806a81d70f4c1c188968167001431b40a7820640a42c4857c80d701fc02b80eb0ade165c2d385f9037615fc30083a9060e03c437086c707d218142e681cd03ca067c0cc8fdf0f0a01ac6c040a3814e08242ba8f251bde3b0400f82390a02047c6c28f69083e03d468783e71915010e02180a311360e0c0d840a78412029c2ba8f18814f15d478880e71d81) (ReplayFast.packedGroup 6 0x3a742d3861501323aac001801100b9005e00b83690a521c1c1d4878506c23a741f48248807b028c2ca803d00c604d4745857100b617fc754403d814616540338c63000e00f47458e9d01363aac30c8011093e000a04dc5ff012d00f600b85711d5218547388e9d007a3aaa033c06700c6025604a80a280cf3a7405180731cfe02f404d80668147029405182091d15028e051859f0156003c0058e7f017e33a2055ce711d4606a417a8dc6814b39fc0398e9c814739c40318ea3035207b43c283591d39026e30a8eaa812f032473840959d3a01cc0608e7e811733a40d68ea280eb15c475440639d2201cc73c8e6b00ea38640318e950432026c62e8007058a1bc4045406380e6018c73c4075812a022c74885631cd6370403a855b05ca406c0584095812e39e2031c08b00c6025204dc3391d2a07242a58ce308363a4a03ec5bd077101d604d808b01360d1403a80a300f901d61a28e1900ea3a5c2fd85ff1d2a3a6410c80a501ae338a052ce191d2a086474c807b01d23a4a051c5ff1d3203d462e80a1805602c204dc0731cf1025e0398e90812b15c474b408b84123a12027c6730cc20ba40bb404782d217fc741401fa0123a7a00cc019003e000e21a82090006180c6aa80a30601000e001808b086a02546b08047026a35540278c1b019e016c00b8cb11aa2188c6ad4047812e011c6af4095813616842ff8fb10869013e41f83a91ee210fc2278d550ac23564694804f003a02546ab83c900c2356c65881af0ae2357c49f8d61126e1fcc050881105e2000a04acd59012a02f46b040958ac20b1c04a40a380c6000a045c209011635646aa8d571aa234a40528c1b01460074003850c814b35642328561009e3dc41c3801d087e086449b823f0fde203c163860f1ac2199c355866b1ab5028e0518d56812b357c6ac83ab089e0252051cd590ade0b1c0218d60814315c42af837f1abd026e6af8097826a0252001c0970196000c0148d5c812f003409d8d5c809b0014009804c812b15c46aa408b86023552041c00d02ae0072040c097000501fe26184070c5d01f674b80758ae23a12037c029032501a62b4859280cf3dc41c3866b0942063a01ac0350de60c82021c0c7097203da01dc00d1c6a055c7784037806e36f40168dbe806f36fc01b81351b8100de2b08dc3006e372c1638dbb0192039c6d34037873e370a013c0371d21006e3fa8eaa802b15cc0138043026a006c01d8ed71d9e055c7728007002a01740e181a91db900ee013801b000e0054021813502ae019c383878500763b441c88d6680cf010c09a8345007614b4033403b8086009c2b9801b01fa00ec003801502ae10cc0e184b9033e06a467e8edf064a051a01dc007002a04d40ab81531d9233d40e1870b033e06a43ef8ed300d2165c2d3855d00760c9401a809906261b1a00dc043026a014c013815718ee31bc05084b9001a01bc00d8c1d073e1a0c02e869f07fd01be09a805318de00344f6849f08b61a0c2588c3080db00a40eb40278086003400e8e2b093e009a021c04300e6148202ec5f10e161c1c1f487df0f0a01741b0406b851a12f47bc829a80d31abc76b4057844e15b4093805702a20624036401b80360afa033ceb100e63b22012c4c106f2009202fc5730aea3bba011c023208d01761d4806e80a30a3c7a687d907e2038a01ec7070f0a1c2c429828b097213d42f840399e1e00ec78c400d80a200342ba849b0aea15cc09a803902720f7c78e8f1f06fe0a2c78d805d007a174c6f68f190956026a02ec0391e3e03946c14051801a15d40398051026a00a47578059846e0edc0fc4051826a15d42b9803900523abc63c83991de23bbc2b1837f1dda014467f81c71dd61aac02c8d730ba63774255823909321a2a02cc0291de23abc2808ddc80a3005401c80291de2001419585b71dd600f46b9404d8e061bfc14582cc807b00cc14b400d801a08b439a8039009a06f401e857300a2025476b4051805200e4006822d007a15cc2ba805d0e6a01340de8095005a3c7201ec00d009a15cc01c8735037a067c1168029012a01447728edd00ce3b3c1d6803c80a300e439a81bd045a025411b85750ae6067c014805100b2017c145807502160024653405f9e8e022c79540598ae61cd40cf803900523c3414589fd0472379a028c0731df10136006822d0ada00e4028857300b2013476b4059845a00e4014823700ba01fc03a80591e89017602c8f0080a301440068735033e08b401c8029046e15cc02e805f00e6019e2b6804d1d71017e25c828b00ea066c33480af0f0901762b9822d0ada00e402e80591dc901762ba80730145014601c802900a2345c7648ef301063cca028c00d0e6a067c1168039005208dc039805080b31abc04a40519a023ac477d8c7b051600540029034809b17ec83c8094801b158c0268059001a3b542ba802d1e350036034805900ba0034028803900be019c01c86c51da61aac0408041097e13ca02fc00d009a017402c806900d603840de803900bd01ae2ba869b097e3d7403a8395072e00241d683e9193a263478c406980b201347648575005a3c3a02ec00d00a2013401c805900ba3d04033c1bd064217e42cb86a080bb00e42ba808b1e3d0166039804c80a308a40dc8150809b003401c806700b2017400680390052013477f8efd1d661aac14580510452)) (q (ReplayFast.packedGroup 6 0x2c62b80070056006466e853f049e0fdc2b882cb0bbe1da408b817102e60a7c21e87ab01e6091406140198012004402b800f041201740058c570056007c709800708ca008400085710e1639cc3e6802306c610f41ab84ab07d2274c1638063003239d2011c0090022015418c400b80ae007c709800f04120174000883f070e0ea40058cdd00c2018c00c809c80170044010800b034e1c1c37f87690e42045c0258064803f015c007820900ba15c47398057001e002400082c71cea006403180c1062a0dfc7378cdd007a06b402240198022002402b800f04120174232905d017a00ac62b400f802a015c04a40098022015c01b80390512002409c800f005a009c73d813100f2006403a400f803e004401c80571d0e00840048037001e0aa417a803d03521abc74d400f8072015c00f80011d0e0b1c75080230462002409c8037051200440108075001e001c73d8c5f019e20fc00e8063075200f410c8090804700e40048139006e015c1448011004201d410984b50f423a6c7f581f118be003c20d8e7a803f00e402b801e801300dc02b80390512004401180410012094412d803108fa0a544f8403180ae00e402180368013008c01b8057007202a400b885305120004821869b0022013401881f11d42063462f800907ee39ec67284dd014e033c01e807d1d35013601c805700463a840548037002200040168241030639ec62f8a2b009a06546724023806e015c01c8023008700b41048e7a8047015c01c8023006100e601b80570072010c0168575006100e601b8011047200a40ab80591e06149408f8505095a12d42ec89fd0f42340c6bb8efd00da125c0cf8f5d09a609042ba81cd007101662e28036808700340148e38806f015c00a8e6c806339140068e86804b0c3406240238bd2022a00ec209000217ec3398533004a198200bc0010e1a3eea008c011003a003400b813b1b79005e0398031068a0074006801700220004043803700b2008c31b403782760072018c0ab003b005c008806b003a00c46ef802d1bd500c600e801100d600c46ee820d00a6027c25d80dd186611ac01b4031814a007604f80110926027c2ba80731b85005e02b808e802300a400880570101004600b806b0bd2015c6e08dc51b8636ec6e584b900860a2c6d389dd056632ec008845707b5005e0008069002e0b1c041801d0062027c14c4031803a01a400b808300020b1c09d8298803b01a400b808300ae00da00bc07700d2027c00e8031011e01ac014805b1b860a242de8017043204a2018c077013e165c01880290101023e00a8dba80d3028c03480778276003403580631b76372c0218dc280d302bc051800d00020b1c14c8001058e01a453281e302f6123c03b8fbd014e035404740af814602ae006813b006d028e051809f005200de01b8dba81470d1404f80ab07ba17742ba8da7017204b46178023000e028a055c09f015615d465d40ab813e0d142ba8da70016028c011829900d6370400082c71b8602f46e540a380d63704000830f1b8502066dd8299006d01ae040805700d6028c2b980368147015c2b8806b826a01ac1484081826a373c0a5806b80d60304051808101560004163837f015e04ec6dd40af80d6167c06983a9017e04ec6e5803d1b8a32ec056c6ab035a1ce412140ab813e369a040c0a300d6000409c8081058e167c1bf8dbb1b9600f405f821901ae32ea051c02900d701ac05180a580e6374c0168dec814701ac09a8ddc80d715d403580571b85021e000800f09f2044c2c98db080d701cc24980578276027a027c0571cfa013c74180870b4239f473385ff0fea3e6401e854b1c29015e2cd83d1091615c474081750aba17e430a82bc809f399c027809b1c29013e14684bd009e00f41aa83b90f06214c2b18fba809f15b434d8f7b133a116c2318e810bf601ac3c185f519be013c02b409b814600f409c8e670a8a1e147bd8dbd014a195404d8e77016209b474140a58352399c30f82f5002639dc04d8c588147152c733409b826a290403140358ad20a3c734869b20863d740518215045a08a45018813007a1e741f880350d161aa404d8e85025e39dc74384470d69026e04d86a6806b15a433f84bf1d0a166c01a40a3814612f474340a3851e15a40a8819f03361e0c4278e6904aa27f412c869b0e9e168c09c80f90d16088c35a8e8681370ea404d8e89051e028c73b83af19c2038410a8e69042201443ce40a38cfe0a0c44d819f1d0e10fc091409b81320a34734409981323a2c743809b0f0a3ebc39a409b9eba3dec8078cd51ced026625f828f077221447ae8f7b072a0eb473b8cd51d0d025e0538e171d0e043401e85dd087e030403182dd1cd1025673680731ccd01de18382e700ed008e01180211fd9022e2b88e9e80eb027c054853f19c9019e70a853f19bd017600a8e6880b700a40608062807b0294008c0170022387c2b7805b00c604d418a8e8b01163a7402e803d1d55017613187851ef602c46e3405b8022387c2b78e9d1e921a6c7384017802e3a2c0088e1f00ba3aac02d80631d3a010c738405d8022387c2b7803d858e01d200bc42518c601742128c630022387c0538ce9000a04d4031856f061e3a72008c0a300ce318c003803d1cfe025403180171d16025c01e8e7f0146019c6318007012a018c00b80111d1501760098dc68023) (q (ReplayFast.packedGroup 5 0x33200bc00b001a082400a8057002e3a2474680850005005e008800b00ae003c006820918b6004c0048001012e016c0498ce0802b0024005800d0412015c00882950006000400a802b126e10f421f84ab06860e6c3248063078e01c431740158016015c221800f801a3dc4228883f09de0e1c05a8049085e0224001800b00ae002403f83e100c5000e00682090016015c00780190006385c07a8c5a80070044004846500320054007800d0016015c00b81c100060074621801b006600fa00ec00d07c2002200bc0570016005c01e8015001e0034003806300b6007400d883f01ea0ea470e80ad1991006e00c80570016005c01e8015000e00240088c6101620a3425e80d10fe5006600a80090022028400d80110026015c0058017007a00540068209000e00240008035051a12f474483550d5602641f3846d00c60ca46704017801a006400b801b802a003c00682090016015c00480110142385a00cc00f001a002c02b80190672310a00cc00d002f089c01240158022002402b800d0412002c7478465001e388c00080f518ce00ac49b843d087e12ac2de8343073602344e8400f801a08240058057000e0024008800f002a3a3c74482b3007a137414a84231d19005600b800f00ae00440108007051614fc005801500c6003400d803d09ba15c400c401d819e003200dc007051614fc006800b00ae0acc3188c6100c2339a00cc0cf19d500560048007002e046400a4017801a002c02b80070ae23ab400b821909ba00f200bc057001e002c75381a906f6001a007c00d0016015c00380110182018c00780210ae2005475685970d5e006c03d82190bbe33b200ac01100121194006800b00ae001c25c828b017a417445c8129005608c410c8c63003a3192007c00b00ae002400680c100c6082400380111d1e025c14580bd19c202ec62d400d8012002c02b800700e600440068e77004211940078e150512026c0338e7d009e018c2d3864909761fcc7bb8051008d003e02b800b001201cc0068e770272003c017804f19be002c02b8009000e01cc000869b05120fdc821818d18b1003e008800900ae002c039800d1cee001c0008438801b002c004807300ae001c0088135048239e462c830500261c2c00b86548017003c014800d001201cc00587a30032005409a83051c6d0066014857500161e741f88f7b0e9e001c0088239001201cc01d805f051a267425e80b70d1a116c15886cd02ee04ac1dc8eeb063e0fa420584091dcd005609a81570012001c039801100a60c14037862d1df5003e3d0800b800e07840084007802a003c00480110412015c02e8b5916ae0084232801f1c26) (ReplayFast.packedGroup 1 0x2000c163800f00060034104800b00ae00240038011052a005462d8e8d002608f400b80630b4202fc67083e7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36456 : (runProg 6 (evenMask 217) (s36456,get4 s36456 0) p36456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h13 h21 h50 h51 h57 h67 h73 h74 h85 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s36456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1235 96),Z5696,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2014,Z6713,Z2014,Z2014⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z7378 u75 75) u105 105),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨Z309,Z4843,Z309,Z309⟩,⟨(R u21 (R u13 Z1474 13) 21),Z5956,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨(R (R Z2241 u75 75) u105 105),Z6845,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3108,Z7595,Z3108,Z3108⟩⟩,⟨⟨(R u13 Z680 13),Z5110,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u32 Z1638 32),Z6166,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2404 48),Z6993,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3322,(R Z7752 u105 105),Z3322,Z3322⟩⟩,⟨⟨(R u116 Z1022 116),Z5271,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1854 116),(R Z6496 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2670 116),Z7137,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1330 u10 10),Z5742,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2047 48),Z6739,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2989,Z7499,Z2989,Z2989⟩⟩,⟨⟨Z372,Z4926,Z372,Z372⟩,⟨(R u32 Z1521 32),Z6000,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R Z6867 u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3154,(R Z7617 u105 105),Z3154,Z3154⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5152,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1656 96),(R Z6274 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),(R Z7019 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3375,Z7788,Z3375,Z3375⟩⟩,⟨⟨(R u21 Z1096 21),Z5362,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6534,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),Z7165,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3560⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨Z1379,Z5814,Z1379,Z1379⟩,⟨Z2138,(R Z6778 u75 75),Z2138,Z2138⟩,⟨(R u51 Z3017 51),Z7530,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u74 Z501 74),Z4983,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1560 96),Z6052,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2329,(R Z6923 u75 75),Z2329,Z2329⟩,⟨Z3201,(R Z7700 u89 89),Z3201,Z3201⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5199,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6368,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2476 112),Z7085,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3434,(R Z7826 u105 105),Z3434,Z3434⟩⟩,⟨⟨(R Z1142 u85 85),Z5495,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1950,(R Z6576 u105 105),Z1950,Z1950⟩,⟨Z2776,(R Z7324 u75 75),Z2776,Z2776⟩,Z3635⟩⟩,⟨⟨⟨Z267,Z3879,Z267,Z267⟩,⟨(R u32 Z1425 32),Z5863,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2200,Z6813,Z2200,Z2200⟩,⟨(R Z3049 u115 115),Z7560,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z588 u10 10),Z5063,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1601 96),(R Z6108 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z6962,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3255 119),(R Z7730 u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z957 u17 17),Z5247,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6414,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7106,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3465⟩,⟨⟨(R u119 Z1192 119),Z5603,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1971,Z6628,Z1971,Z1971⟩,⟨(R u119 Z2828 119),(R (R Z7355 u75 75) u105 105),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1245 96),Z5701,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,Z6721,Z2018,Z2018⟩,⟨Z2962,(R Z7389 u75 75),Z2962,Z2962⟩⟩,⟨⟨(R Z322 u5 5),Z4900,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5974,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨(R u48 Z2249 48),(R Z6849 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7600,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z715 74),Z5133,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1644 96),(R Z6242 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),Z7000,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3326,Z7766,Z3326,Z3326⟩⟩,⟨⟨(R u116 Z1028 116),Z5279,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1864 116),(R Z6500 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2674 116),Z7143,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3528⟩⟩,⟨⟨⟨Z152,Z3830,Z152,Z152⟩,⟨(R u74 Z1350 74),Z5746,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2061 112),Z6745,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2994,(R Z7514 u89 89),Z2994,Z2994⟩⟩,⟨⟨Z380,Z4930,Z380,Z380⟩,⟨(R u32 Z1531 32),Z6018,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z6877,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3158,Z7630,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5173,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,(R Z6286 u75 75),Z1723,Z1723⟩,⟨(R u48 Z2458 48),(R Z7055 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3392,Z7795,Z3392,Z3392⟩⟩,⟨⟨(R u21 Z1102 21),Z5455,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1924,(R Z6542 u105 105),Z1924,Z1924⟩,⟨Z2750,(R (R Z7309 u75 75) u89 89),Z2750,Z2750⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3866,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1404,Z5841,Z1404,Z1404⟩,⟨(R Z2158 u10 10),Z6797,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3026,Z7536,Z3026,Z3026⟩⟩,⟨⟨Z519,Z5001,Z519,Z519⟩,⟨(R u32 Z1573 32),Z6062,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2344 u77 77) u105 105),Z6946,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3208,(R (R Z7705 u89 89) u105 105),Z3208,Z3208⟩⟩,⟨⟨Z927,Z5211,Z927,Z927⟩,⟨Z1772,Z6384,Z1772,Z1772⟩,⟨(R u112 Z2481 112),Z7090,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3443⟩,⟨⟨(R Z1146 u85 85),Z5501,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1956,Z6591,Z1956,Z1956⟩,⟨Z2780,(R Z7330 u75 75),Z2780,Z2780⟩,Z3644⟩⟩,⟨⟨⟨Z288,Z3883,Z288,Z288⟩,⟨(R u32 Z1432 32),Z5870,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,(R Z6829 u89 89),Z2208,Z2208⟩,⟨Z3055,(R Z7579 u89 89),Z3055,Z3055⟩⟩,⟨⟨(R u74 Z606 74),Z5067,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1605 96),(R Z6125 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),Z6968,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7734 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5258,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1822,(R Z6421 u105 105),Z1822,Z1822⟩,⟨(R u113 Z2555 113),(R (R Z7121 u89 89) u105 105),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩,⟨⟨(R u32 Z1203 32),Z5643,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,(R Z6644 u105 105),Z1977,Z1977⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7361 u75 75),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5712,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2022 119),Z6726,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7397 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4910,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z5985 u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z6855,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3133,(R Z7605 u105 105),Z3133,Z3133⟩⟩,⟨⟨(R u13 Z736 13),Z5140,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1648 96),(R Z6254 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),Z7006,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3333,Z7771,Z3333,Z3333⟩⟩,⟨⟨Z1036,Z5293,Z1036,Z1036⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6506 u89 89) u105 105),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7149,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3538⟩⟩,⟨⟨⟨Z158,Z3847,Z158,Z158⟩,⟨Z1360,Z5797,Z1360,Z1360⟩,⟨(R u112 Z2074 112),(R (R Z6768 u75 75) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2998,(R Z7520 u89 89),Z2998,Z2998⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z4934,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u32 Z1535 32),Z6026,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2307,Z6888,Z2307,Z2307⟩,⟨Z3175,(R Z7689 u89 89),Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5185,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1734 u33 33),Z6349,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2463 48),(R Z7060 u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3397,(R Z7801 u105 105),Z3397,Z3397⟩⟩,⟨⟨Z1121,Z5479,Z1121,Z1121⟩,⟨Z1932,Z6562,Z1932,Z1932⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7313 u75 75) u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3615⟩⟩,⟨⟨⟨Z247,Z3871,Z247,Z247⟩,⟨(R (R Z1410 u75 75) u89 89),Z5848,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u74 Z2177 74),Z6803,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3032,Z7541,Z3032,Z3032⟩⟩,⟨⟨Z531,Z5035,Z531,Z531⟩,⟨(R u32 Z1577 32),(R Z6074 u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2348,Z6951,Z2348,Z2348⟩,⟨(R Z3233 u55 55),(R Z7711 u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5224,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1783,Z6396,Z1783,Z1783⟩,⟨(R u112 Z2485 112),(R Z7096 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3449⟩,⟨⟨(R u21 Z1151 21),Z5507,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1960,Z6595,Z1960,Z1960⟩,⟨Z2785,(R (R Z7345 u75 75) u89 89),Z2785,Z2785⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4751,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1446 96),Z5883,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2214,(R Z6834 u89 89),Z2214,Z2214⟩,⟨(R Z3078 u52 52),(R Z7585 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u13 Z628 13),Z5071,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1624,Z6134,Z1624,Z1624⟩,⟨(R u112 Z2386 112),(R Z6983 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7740,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1001,Z5262,Z1001,Z1001⟩,⟨(R Z1844 u52 52),Z6440,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7127 u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3505⟩,⟨⟨(R u32 Z1212 32),Z5657,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1998 u55 55),(R Z6652 u105 105),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z7367 u75 75),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1316,Z5733,Z1316,Z1316⟩,⟨(R u48 Z2035 48),Z6734,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2979,Z7493,Z2979,Z2979⟩⟩,⟨⟨Z353,Z4922,Z353,Z353⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5990,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z6861,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3143,Z7611,Z3143,Z3143⟩⟩,⟨⟨(R u13 Z740 13),Z5144,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1652 96),(R Z6262 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),Z7011,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3341,(R Z7777 u105 105),Z3341,Z3341⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5305,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1899,(R Z6516 u89 89),Z1899,Z1899⟩,⟨(R u113 Z2712 113),(R Z7155 u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3553⟩⟩,⟨⟨⟨Z163,Z3854,Z163,Z163⟩,⟨Z1374,Z5808,Z1374,Z1374⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6772 u75 75) u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R Z7524 u105 105),Z3006,Z3006⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z4967,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u96 Z1556 96),Z6046,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,(R Z6918 u75 75),Z2312,Z2312⟩,⟨Z3181,(R Z7695 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z883,Z5195,Z883,Z883⟩,⟨Z1749,(R Z6360 u89 89),Z1749,Z1749⟩,⟨(R u112 Z2472 112),(R Z7066 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3425,Z7815,Z3425,Z3425⟩⟩,⟨⟨Z1138,Z5487,Z1138,Z1138⟩,⟨Z1941,Z6572,Z1941,Z1941⟩,⟨Z2770,(R Z7319 u75 75),Z2770,Z2770⟩,Z3619⟩⟩,⟨⟨⟨Z262,Z3875,Z262,Z262⟩,⟨(R u32 Z1414 32),Z5857,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2183 u105 105),Z6808,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3041,(R Z7547 u105 105),Z3041,Z3041⟩⟩,⟨⟨(R Z536 u9 9),Z5058,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1581 32),Z6092,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z6957,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u119 Z3248 119),(R (R Z7717 u89 89) u105 105),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z953,Z5237,Z953,Z953⟩,⟨Z1796,(R Z6407 u89 89),Z1796,Z1796⟩,⟨(R u113 Z2515 113),(R Z7100 u105 105),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3455⟩,⟨⟨Z1180,Z5540,Z1180,Z1180⟩,⟨Z1967,(R Z6604 u105 105),Z1967,Z1967⟩,⟨(R u119 Z2821 119),(R (R Z7351 u75 75) u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3665⟩⟩,⟨⟨⟨Z300,Z4767,Z300,Z300⟩,⟨(R u96 Z1456 96),Z5946,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2237 u75 75) u105 105),Z6839,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R u116 Z3086 116),Z7589,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z5091,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u32 Z1632 32),Z6150,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),(R Z6989 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3318,Z7746,Z3318,Z3318⟩⟩,⟨⟨Z1016,Z5266,Z1016,Z1016⟩,⟨Z1848,Z6448,Z1848,Z1848⟩,⟨(R u116 Z2666 116),Z7132,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3514⟩,⟨⟨(R u32 Z1219 32),Z5678,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2006 119),Z6688,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7372 u75 75),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3718,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1238 96),Z5697,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2015 119),(R Z6715 u75 75),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2946,(R (R Z7380 u75 75) u105 105),Z2946,Z2946⟩⟩,⟨⟨Z310,Z4848,Z310,Z310⟩,⟨(R u13 Z1476 13),Z5958,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2242,Z6846,Z2242,Z2242⟩,⟨Z3109,Z7596,Z3109,Z3109⟩⟩,⟨⟨(R u13 Z681 13),Z5122,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R u32 Z1640 32),(R Z6237 u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2405 48),(R Z6994 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3323,(R Z7753 u105 105),Z3323,Z3323⟩⟩,⟨⟨Z1023,Z5272,Z1023,Z1023⟩,⟨(R u116 Z1856 116),(R Z6497 u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2671 116),(R Z7138 u105 105),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1333 u10 10),Z5743,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2048 48),Z6740,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2990,Z7500,Z2990,Z2990⟩⟩,⟨⟨Z377,Z4927,Z377,Z377⟩,⟨(R u32 Z1522 32),(R Z6002 u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R Z6868 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3155,Z7624,Z3155,Z3155⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5160,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1657 96),(R Z6276 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),(R Z7021 u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3378,Z7789,Z3378,Z3378⟩⟩,⟨⟨(R u21 Z1099 21),Z5368,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6535,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2734,Z7170,Z2734,Z2734⟩,Z3561⟩⟩,⟨⟨⟨Z186,Z3862,Z186,Z186⟩,⟨Z1380,Z5815,Z1380,Z1380⟩,⟨Z2141,Z6793,Z2141,Z2141⟩,⟨Z3018,Z7531,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z504 74),Z4984,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1561 96),(R Z6058 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,(R Z6924 u75 75),Z2335,Z2335⟩,⟨Z3205,(R Z7702 u89 89),Z3205,Z3205⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5201,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6372,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2477 112),Z7086,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3436,(R Z7831 u105 105),Z3436,Z3436⟩⟩,⟨⟨(R Z1143 u85 85),Z5497,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1951,Z6581,Z1951,Z1951⟩,⟨Z2777,(R (R Z7325 u75 75) u105 105),Z2777,Z2777⟩,Z3637⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3880,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u32 Z1426 32),Z5864,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,Z6815,Z2203,Z2203⟩,⟨(R Z3050 u115 115),Z7564,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z590,Z5064,Z590,Z590⟩,⟨(R u96 Z1602 96),Z6114,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),Z6963,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3260,(R Z7731 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z967,Z5249,Z967,Z967⟩,⟨Z1818,Z6415,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7118 u89 89),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3488⟩,⟨⟨(R u119 Z1193 119),Z5610,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1972,(R Z6634 u105 105),Z1972,Z1972⟩,⟨(R u119 Z2833 119),(R Z7357 u75 75),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1247 96),Z5704,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2019 119),Z6722,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2965,(R Z7391 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z323 u5 5),Z4903,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1484 21),Z5976,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2253 48),Z6851,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7602,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z721 u77 77),Z5137,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1645 96),(R Z6244 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),Z7001,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3327,Z7767,Z3327,Z3327⟩⟩,⟨⟨(R u116 Z1030 116),Z5280,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1866,(R Z6502 u89 89),Z1866,Z1866⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7144,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3531⟩⟩,⟨⟨⟨Z153,Z3831,Z153,Z153⟩,⟨Z1351,Z5749,Z1351,Z1351⟩,⟨(R u112 Z2064 112),Z6747,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2995,(R (R Z7515 u89 89) u105 105),Z2995,Z2995⟩⟩,⟨⟨Z403,Z4931,Z403,Z403⟩,⟨(R u32 Z1532 32),Z6020,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z6881,Z2295,Z2295⟩,⟨Z3163,Z7631,Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5178,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1727,(R Z6288 u75 75),Z1727,Z1727⟩,⟨(R u48 Z2459 48),(R (R Z7057 u75 75) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3393,Z7796,Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1104 21),Z5459,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1927,(R Z6544 u105 105),Z1927,Z1927⟩,⟨Z2754,(R Z7310 u75 75),Z2754,Z2754⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3868,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5844,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2161 u10 10),Z6798,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3028,Z7537,Z3028,Z3028⟩⟩,⟨⟨Z522,Z5004,Z522,Z522⟩,⟨(R u32 Z1574 32),Z6064,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2345 u77 77),(R Z6948 u89 89),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3210,(R Z7707 u89 89),Z3210,Z3210⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5212,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u51 Z1773 51),Z6390,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2482 112),Z7092,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3445⟩,⟨⟨Z1147,Z5504,Z1147,Z1147⟩,⟨Z1957,Z6592,Z1957,Z1957⟩,⟨Z2781,(R Z7331 u75 75),Z2781,Z2781⟩,Z3649⟩⟩,⟨⟨⟨Z289,Z3884,Z289,Z289⟩,⟨(R u96 Z1440 96),Z5871,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,(R Z6830 u89 89),Z2209,Z2209⟩,⟨Z3056,(R Z7580 u89 89),Z3056,Z3056⟩⟩,⟨⟨(R Z616 u75 75),Z5068,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1606 96),(R Z6127 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),Z6969,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7736,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5259,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1831,(R Z6422 u105 105),Z1831,Z1831⟩,⟨(R u113 Z2556 113),(R Z7123 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3496⟩,⟨⟨(R u32 Z1206 32),Z5645,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1981,(R Z6646 u105 105),Z1981,Z1981⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7362 u75 75),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5720,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2023 119),Z6728,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2973,(R Z7490 u89 89),Z2973,Z2973⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4913,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5986 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R Z6856 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3137,Z7607,Z3137,Z3137⟩⟩,⟨⟨(R u13 Z737 13),Z5141,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1649 96),(R Z6256 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),Z7007,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3335,Z7773,Z3335,Z3335⟩⟩,⟨⟨(R u21 Z1044 21),Z5298,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6508 u89 89) u105 105),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7150,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3539⟩⟩,⟨⟨⟨Z159,Z3848,Z159,Z159⟩,⟨Z1363,Z5800,Z1363,Z1363⟩,⟨(R u112 Z2076 112),(R Z6769 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,(R Z7521 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z4935,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u96 Z1546 96),Z6028,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2309,(R Z6890 u89 89),Z2309,Z2309⟩,⟨Z3176,(R (R Z7690 u89 89) u105 105),Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5186,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6350,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R (R Z7061 u75 75) u105 105),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3399,(R Z7802 u105 105),Z3399,Z3399⟩⟩,⟨⟨Z1133,Z5480,Z1133,Z1133⟩,⟨Z1934,Z6564,Z1934,Z1934⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7315 u75 75),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3616⟩⟩,⟨⟨⟨Z258,Z3872,Z258,Z258⟩,⟨(R Z1411 u75 75),Z5849,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2179,Z6804,Z2179,Z2179⟩,⟨Z3035,Z7543,Z3035,Z3035⟩⟩,⟨⟨Z532,Z5042,Z532,Z532⟩,⟨(R u32 Z1578 32),(R Z6076 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R Z6952 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3234,(R (R Z7713 u89 89) u105 105),Z3234,Z3234⟩⟩,⟨⟨Z936,Z5225,Z936,Z936⟩,⟨(R u51 Z1784 51),Z6398,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2487 112),Z7097,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3451⟩,⟨⟨(R u21 Z1160 21),Z5508,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1962,Z6596,Z1962,Z1962⟩,⟨(R u119 Z2815 119),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4756,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1450 96),Z5934,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,(R Z6836 u89 89),Z2223,Z2223⟩,⟨(R u116 Z3080 116),(R Z7586 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u13 Z634 13),Z5072,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1627 32),Z6140,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),(R Z6984 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7741 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1003,Z5263,Z1003,Z1003⟩,⟨Z1845,Z6442,Z1845,Z1845⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7128,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3509⟩,⟨⟨(R u32 Z1215 32),Z5658,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1999,Z6680,Z1999,Z1999⟩,⟨(R Z2864 u55 55),(R Z7368 u75 75),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,Z5736,Z1322,Z1322⟩,⟨(R u48 Z2038 48),Z6735,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2984,(R Z7494 u105 105),Z2984,Z2984⟩⟩,⟨⟨Z354,Z4923,Z354,Z354⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5992,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z6862,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3144,(R Z7613 u105 105),Z3144,Z3144⟩⟩,⟨⟨Z743,Z5145,Z743,Z743⟩,⟨(R u96 Z1653 96),(R Z6264 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),Z7013,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3351,(R Z7779 u105 105),Z3351,Z3351⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5306,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1905,(R Z6526 u89 89),Z1905,Z1905⟩,⟨(R u113 Z2713 113),(R Z7156 u105 105),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3555⟩⟩,⟨⟨⟨Z164,Z3858,Z164,Z164⟩,⟨Z1375,Z5809,Z1375,Z1375⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6774 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3007 51),Z7526,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z4968,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u96 Z1557 96),Z6047,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u13 Z2313 13),(R Z6919 u75 75),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3182,(R Z7696 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R Z904 u17 17),Z5196,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1750,Z6362,Z1750,Z1750⟩,⟨(R u112 Z2473 112),(R Z7067 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3427,Z7817,Z3427,Z3427⟩⟩,⟨⟨Z1139,Z5488,Z1139,Z1139⟩,⟨Z1943,(R Z6573 u105 105),Z1943,Z1943⟩,⟨Z2771,(R (R Z7321 u75 75) u89 89),Z2771,Z2771⟩,Z3620⟩⟩,⟨⟨⟨Z263,Z3876,Z263,Z263⟩,⟨(R u32 Z1418 32),Z5859,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,Z6809,Z2189,Z2189⟩,⟨Z3044,(R Z7549 u105 105),Z3044,Z3044⟩⟩,⟨⟨(R Z538 u9 9),Z5059,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1582 32),Z6094,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z6958,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u119 Z3251 119),(R Z7724 u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u51 Z954 51),Z5240,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6410,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7102,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3456⟩,⟨⟨(R u119 Z1181 119),Z5541,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1968,Z6612,Z1968,Z1968⟩,⟨(R u119 Z2822 119),(R (R Z7352 u75 75) u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3666⟩⟩,⟨⟨⟨Z305,Z4773,Z305,Z305⟩,⟨(R u96 Z1457 96),Z5950,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6840,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R u116 Z3092 116),(R Z7590 u105 105),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z5097,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u32 Z1633 32),Z6158,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,(R Z6990 u89 89),Z2401,Z2401⟩,⟨Z3319,Z7747,Z3319,Z3319⟩⟩,⟨⟨Z1017,Z5267,Z1017,Z1017⟩,⟨(R u116 Z1850 116),(R Z6493 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2667 116),Z7134,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3515⟩,⟨⟨(R u32 Z1221 32),Z5679,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6704,Z2007,Z2007⟩,⟨(R u113 Z2921 113),(R Z7374 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1241 96),Z5699,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z6717,Z2016,Z2016⟩,⟨Z2958,(R (R Z7381 u75 75) u105 105),Z2958,Z2958⟩⟩,⟨⟨Z319,Z4854,Z319,Z319⟩,⟨(R u21 (R u13 Z1480 13) 21),Z5960,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨(R u48 Z2243 48),Z6847,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,Z7597,Z3115,Z3115⟩⟩,⟨⟨(R Z697 u10 10),Z5127,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1642 32),(R Z6238 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),Z6996,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3324,Z7760,Z3324,Z3324⟩⟩,⟨⟨(R u116 Z1024 116),Z5274,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1858 116),(R Z6498 u89 89),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2672 116),Z7140,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R u74 Z1347 74),Z5744,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2050 48),(R Z6741 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,(R Z7512 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z378,Z4928,Z378,Z378⟩,⟨(R u32 Z1523 32),(R Z6004 u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z6875,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3156,Z7625,Z3156,Z3156⟩⟩,⟨⟨(R Z774 u77 77),Z5164,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1658 96),(R Z6282 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),Z7035,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3384,Z7790,Z3384,Z3384⟩⟩,⟨⟨(R u21 Z1100 21),Z5414,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6536,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2748,Z7171,Z2748,Z2748⟩,Z3564⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,⟨Z1382,Z5816,Z1382,Z1382⟩,⟨Z2142,(R Z6795 u89 89),Z2142,Z2142⟩,⟨(R u51 Z3019 51),(R Z7532 u105 105),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4985,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1570,(R Z6059 u89 89),Z1570,Z1570⟩,⟨(R Z2342 u105 105),(R (R Z6925 u75 75) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3206,(R Z7703 u89 89),Z3206,Z3206⟩⟩,⟨⟨Z920,Z5203,Z920,Z920⟩,⟨Z1765,(R Z6374 u105 105),Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z7087,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3437,(R Z7832 u105 105),Z3437,Z3437⟩⟩,⟨⟨(R Z1144 u85 85),Z5498,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1954,Z6584,Z1954,Z1954⟩,⟨Z2778,(R Z7327 u75 75),Z2778,Z2778⟩,Z3639⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3881,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1430 32),Z5865,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,Z6816,Z2204,Z2204⟩,⟨(R Z3051 u115 115),Z7565,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z591 u10 10),Z5065,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1603 96),Z6116,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R Z6964 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,(R Z7732 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5253,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1819,Z6416,Z1819,Z1819⟩,⟨(R u113 Z2553 113),(R Z7119 u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3491⟩,⟨⟨(R u119 Z1194 119),Z5624,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1974,(R Z6636 u105 105),Z1974,Z1974⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7359 u75 75),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1255,Z5706,Z1255,Z1255⟩,⟨(R u119 Z2020 119),Z6723,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7395 u75 75),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z326 u5 5),Z4904,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u13 Z1485 13),Z5978,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u48 Z2254 48),Z6853,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7603,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z5138,Z724,Z724⟩,⟨(R u96 Z1646 96),(R (R Z6250 u75 75) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),(R Z7002 u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3328,Z7768,Z3328,Z3328⟩⟩,⟨⟨(R u116 Z1031 116),Z5284,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1871,(R Z6504 u89 89),Z1871,Z1871⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7145 u105 105),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3533⟩⟩,⟨⟨⟨Z154,Z3832,Z154,Z154⟩,⟨(R u74 Z1353 74),Z5752,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2067 112),(R Z6765 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2996,(R Z7517 u89 89),Z2996,Z2996⟩⟩,⟨⟨Z404,Z4932,Z404,Z404⟩,⟨(R u32 Z1533 32),Z6022,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u13 Z2302 13),Z6882,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3166,Z7632,Z3166,Z3166⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5183,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1730,(R Z6290 u75 75),Z1730,Z1730⟩,⟨(R u48 Z2461 48),(R Z7058 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,(R Z7798 u105 105),Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1105 21),Z5475,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1930,Z6552,Z1930,Z1930⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7311 u75 75),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3869,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1408 u89 89),Z5845,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2162 u10 10),(R Z6799 u105 105),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3029,Z7538,Z3029,Z3029⟩⟩,⟨⟨Z529,Z5007,Z529,Z529⟩,⟨(R u32 Z1575 32),Z6066,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2346 u77 77) u105 105),Z6949,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3211,(R Z7709 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5216,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u51 Z1775 51),Z6392,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2483 112),Z7093,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3446⟩,⟨⟨Z1148,Z5505,Z1148,Z1148⟩,⟨Z1958,Z6593,Z1958,Z1958⟩,⟨Z2782,(R (R Z7343 u75 75) u89 89),Z2782,Z2782⟩,Z3651⟩⟩,⟨⟨⟨Z293,Z3885,Z293,Z293⟩,⟨(R u96 Z1444 96),Z5872,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2210,(R Z6831 u89 89),Z2210,Z2210⟩,⟨Z3075,(R (R Z7581 u89 89) u105 105),Z3075,Z3075⟩⟩,⟨⟨(R u13 Z621 13),Z5069,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1607 96),Z6130,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),Z6970,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7738,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z989,Z5260,Z989,Z989⟩,⟨(R Z1839 u52 52),(R Z6424 u105 105),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2557 113),(R Z7125 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3500⟩,⟨⟨(R u32 Z1209 32),Z5649,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,(R Z6648 u105 105),Z1990,Z1990⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7363 u75 75) u105 105),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,Z5723,Z1307,Z1307⟩,⟨Z2025,Z6729,Z2025,Z2025⟩,⟨Z2976,Z7491,Z2976,Z2976⟩⟩,⟨⟨(R Z351 u67 67),Z4916,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z5987 u89 89),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2261 48),Z6858,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3138,Z7609,Z3138,Z3138⟩⟩,⟨⟨(R u13 Z738 13),Z5142,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1650 96),(R Z6258 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),Z7008,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3337,Z7774,Z3337,Z3337⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5303,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6514 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2680 116),Z7151,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3540⟩⟩,⟨⟨⟨Z160,Z3849,Z160,Z160⟩,⟨Z1368,Z5801,Z1368,Z1368⟩,⟨Z2084,(R Z6770 u75 75),Z2084,Z2084⟩,⟨(R u51 Z3004 51),Z7522,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z4936,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u96 Z1547 96),Z6030,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u13 Z2310 13),Z6891,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3179,(R Z7692 u89 89),Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5189,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6352,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2468 48),(R Z7063 u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3422,Z7809,Z3422,Z3422⟩⟩,⟨⟨Z1134,Z5484,Z1134,Z1134⟩,⟨Z1936,Z6566,Z1936,Z1936⟩,⟨Z2768,(R Z7317 u75 75),Z2768,Z2768⟩,Z3617⟩⟩,⟨⟨⟨Z260,Z3873,Z260,Z260⟩,⟨(R (R Z1412 u75 75) u89 89),Z5855,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u74 Z2180 74),Z6805,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3037,Z7544,Z3037,Z3037⟩⟩,⟨⟨(R Z533 u9 9),Z5053,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1579 32),Z6084,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z6954,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3235 u55 55),(R (R Z7715 u89 89) u105 105),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u51 Z943 51),Z5230,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u51 Z1785 51),Z6400,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u113 Z2507 113),Z7098,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3452⟩,⟨⟨(R u21 Z1162 21),Z5529,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1963,Z6600,Z1963,Z1963⟩,⟨(R u119 Z2816 119),(R (R Z7348 u75 75) u89 89),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4757,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1451 96),Z5942,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,(R Z6837 u89 89),Z2232,Z2232⟩,⟨Z3081,(R Z7587 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z5077,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u32 Z1628 32),(R Z6142 u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),(R (R Z6985 u89 89) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7743,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1014 u52 52),Z5264,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1846,Z6444,Z1846,Z1846⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7129,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3510⟩,⟨⟨(R u32 Z1216 32),Z5661,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2002 u55 55),Z6684,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7369 u75 75),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1325,Z5738,Z1325,Z1325⟩,⟨(R u48 Z2039 48),(R Z6737 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2985,Z7496,Z2985,Z2985⟩⟩,⟨⟨Z359,Z4924,Z359,Z359⟩,⟨Z1519,Z5994,Z1519,Z1519⟩,⟨(R u112 Z2275 112),(R Z6864 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3152,(R Z7615 u105 105),Z3152,Z3152⟩⟩,⟨⟨Z749,Z5146,Z749,Z749⟩,⟨(R u96 Z1654 96),(R (R Z6266 u75 75) u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),Z7015,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3352,(R Z7780 u105 105),Z3352,Z3352⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5309,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1911,(R Z6528 u89 89),Z1911,Z1911⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7157 u105 105),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3557⟩⟩,⟨⟨⟨Z165,Z3859,Z165,Z165⟩,⟨Z1376,Z5812,Z1376,Z1376⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6776 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z7528,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z497 74),Z4974,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1558 96),Z6048,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u13 Z2314 13),(R (R Z6921 u75 75) u89 89),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3184,(R Z7697 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5197,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1752,Z6364,Z1752,Z1752⟩,⟨(R u112 Z2474 112),Z7082,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3432,(R Z7824 u105 105),Z3432,Z3432⟩⟩,⟨⟨Z1140,Z5489,Z1140,Z1140⟩,⟨Z1946,(R Z6574 u105 105),Z1946,Z1946⟩,⟨Z2774,(R Z7322 u75 75),Z2774,Z2774⟩,Z3632⟩⟩,⟨⟨⟨Z265,Z3877,Z265,Z265⟩,⟨(R u32 Z1419 32),Z5860,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2191,Z6810,Z2191,Z2191⟩,⟨(R Z3046 u115 115),(R Z7550 u105 105),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z565,Z5060,Z565,Z565⟩,⟨(R u96 Z1599 96),Z6100,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),(R Z6960 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u119 Z3252 119),(R Z7725 u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u51 Z955 51),Z5241,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6412,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7104,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3458⟩,⟨⟨(R u119 Z1184 119),Z5583,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1969,Z6620,Z1969,Z1969⟩,⟨(R u119 Z2823 119),(R Z7353 u75 75),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3668⟩⟩,⟨⟨⟨Z307,Z4778,Z307,Z307⟩,⟨(R u96 Z1458 96),Z5951,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z6841 u105 105),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3101,Z7592,Z3101,Z3101⟩⟩,⟨⟨Z671,Z5100,Z671,Z671⟩,⟨(R u32 Z1635 32),Z6162,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2402 48),(R Z6991 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3320,(R Z7749 u105 105),Z3320,Z3320⟩⟩,⟨⟨Z1018,Z5268,Z1018,Z1018⟩,⟨(R u116 Z1852 116),(R Z6494 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2668 116),Z7135,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3517⟩,⟨⟨(R u96 Z1229 96),Z5692,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2009 119),Z6708,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2924 113),(R Z7375 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1244 96),Z5700,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2017 119),(R Z6720 u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2959,(R (R Z7382 u75 75) u105 105),Z2959,Z2959⟩⟩,⟨⟨(R Z321 u5 5),Z4875,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u13 Z1482 13),(R Z5966 u75 75),(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2248 48),Z6848,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R Z7598 u105 105),Z3121,Z3121⟩⟩,⟨⟨(R u74 Z714 74),Z5132,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1643 96),(R Z6240 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),Z6999,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3325,Z7761,Z3325,Z3325⟩⟩,⟨⟨(R u116 Z1025 116),Z5275,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1860 116),(R Z6499 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2673 116),Z7142,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3525⟩⟩,⟨⟨⟨Z146,Z3829,Z146,Z146⟩,⟨Z1348,Z5745,Z1348,Z1348⟩,⟨(R u112 Z2058 112),Z6743,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2993,(R Z7513 u89 89),Z2993,Z2993⟩⟩,⟨⟨Z379,Z4929,Z379,Z379⟩,⟨(R u32 Z1530 32),Z6012,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z6876,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3157,Z7626,Z3157,Z3157⟩⟩,⟨⟨Z777,Z5167,Z777,Z777⟩,⟨Z1712,(R Z6284 u75 75),Z1712,Z1712⟩,⟨(R u48 Z2457 48),(R Z7054 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3385,Z7794,Z3385,Z3385⟩⟩,⟨⟨(R u21 Z1101 21),Z5453,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6540,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2749,(R Z7307 u75 75),Z2749,Z2749⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3864,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1395,Z5834,Z1395,Z1395⟩,⟨Z2144,Z6796,Z2144,Z2144⟩,⟨(R Z3022 u57 57),Z7534,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z518,Z4994,Z518,Z518⟩,⟨Z1572,(R Z6060 u89 89),Z1572,Z1572⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z6929 u75 75),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3207,(R Z7704 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z924,Z5205,Z924,Z924⟩,⟨(R u51 Z1771 51),(R Z6376 u105 105),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2480 112),(R Z7088 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3439,Z7848,Z3439,Z3439⟩⟩,⟨⟨(R Z1145 u85 85),Z5499,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1955,Z6589,Z1955,Z1955⟩,⟨Z2779,(R Z7329 u75 75),Z2779,Z2779⟩,Z3641⟩⟩,⟨⟨⟨Z287,Z3882,Z287,Z287⟩,⟨(R u32 Z1431 32),Z5866,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,Z6817,Z2205,Z2205⟩,⟨Z3052,(R Z7578 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z605 74),Z5066,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1604 96),Z6118,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),Z6966,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7733,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5257,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1820,Z6420,Z1820,Z1820⟩,⟨(R u113 Z2554 113),(R Z7120 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3493⟩,⟨⟨(R Z1195 u85 85),Z5632,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1976,(R Z6642 u105 105),Z1976,Z1976⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7360 u75 75),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5707,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2021,(R Z6724 u105 105),Z2021,Z2021⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7396 u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4907,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5980,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨(R u48 Z2255 48),Z6854,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3132,Z7604,Z3132,Z3132⟩⟩,⟨⟨(R u13 Z735 13),Z5139,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1647 96),(R (R Z6252 u75 75) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),Z7004,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,(R Z7769 u105 105),Z3331,Z3331⟩⟩,⟨⟨(R u116 Z1035 116),Z5287,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1873,(R (R Z6505 u89 89) u105 105),Z1873,Z1873⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7147,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3536⟩⟩,⟨⟨⟨Z156,Z3842,Z156,Z156⟩,⟨(R Z1355 u89 89),Z5785,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2071 112),(R Z6766 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2997,(R Z7519 u89 89),Z2997,Z2997⟩⟩,⟨⟨Z405,Z4933,Z405,Z405⟩,⟨(R u32 Z1534 32),Z6024,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u13 Z2305 13),Z6887,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3167,(R Z7688 u89 89),Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5184,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6292 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z7059 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3395,(R Z7800 u105 105),Z3395,Z3395⟩⟩,⟨⟨Z1114,Z5476,Z1114,Z1114⟩,⟨Z1931,Z6560,Z1931,Z1931⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7312 u75 75),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3614⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3870,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5846,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2176,Z6801,Z2176,Z2176⟩,⟨Z3031,(R Z7539 u105 105),Z3031,Z3031⟩⟩,⟨⟨Z530,Z5031,Z530,Z530⟩,⟨(R u32 Z1576 32),Z6068,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6950,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨(R Z3232 u55 55),(R Z7710 u89 89),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5217,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u51 Z1782 51),Z6394,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2484 112),Z7094,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3447⟩,⟨⟨(R u21 Z1149 21),Z5506,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1959,Z6594,Z1959,Z1959⟩,⟨Z2783,(R (R Z7344 u75 75) u89 89),Z2783,Z2783⟩,Z3653⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3886,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1445 96),Z5879,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2212,(R (R Z6832 u89 89) u105 105),Z2212,Z2212⟩,⟨(R Z3077 u52 52),(R Z7583 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u13 Z622 13),Z5070,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1608 96),Z6132,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),(R Z6982 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7739,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z992,Z5261,Z992,Z992⟩,⟨(R Z1843 u52 52),Z6432,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2558 113),(R Z7126 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3503⟩,⟨⟨(R u32 Z1210 32),Z5651,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1992,(R Z6650 u105 105),Z1992,Z1992⟩,⟨Z2840,(R Z7365 u75 75),Z2840,Z2840⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1312,Z5727,Z1312,Z1312⟩,⟨(R u48 Z2032 48),Z6730,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2978,Z7492,Z2978,Z2978⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4921,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z5988 u89 89),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2269 112),Z6860,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3139,Z7610,Z3139,Z3139⟩⟩,⟨⟨(R u13 Z739 13),Z5143,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1651 96),(R Z6260 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),(R Z7009 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3339,Z7775,Z3339,Z3339⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5304,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6515 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7153 u105 105),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3543⟩⟩,⟨⟨⟨Z161,Z3852,Z161,Z161⟩,⟨Z1372,Z5807,Z1372,Z1372⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6771 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3005,Z7523,Z3005,Z3005⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z4966,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u96 Z1549 96),(R Z6038 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u13 Z2311 13),Z6892,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3180,(R Z7694 u89 89),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5193,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6359 u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z7065 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3424,Z7811,Z3424,Z3424⟩⟩,⟨⟨Z1137,Z5486,Z1137,Z1137⟩,⟨Z1937,Z6568,Z1937,Z1937⟩,⟨Z2769,(R Z7318 u75 75),Z2769,Z2769⟩,Z3618⟩⟩,⟨⟨⟨Z261,Z3874,Z261,Z261⟩,⟨Z1413,Z5856,Z1413,Z1413⟩,⟨(R u74 Z2182 74),(R Z6807 u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3038,Z7545,Z3038,Z3038⟩⟩,⟨⟨(R Z534 u9 9),Z5057,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1580 32),Z6090,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6956,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3236 u55 55),(R (R Z7716 u89 89) u105 105),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u51 Z946 51),Z5236,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z1787 u33 33),(R Z6405 u89 89),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2508 113),Z7099,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3454⟩,⟨⟨(R Z1173 u55 55),Z5537,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1966,(R Z6602 u105 105),Z1966,Z1966⟩,⟨(R u119 Z2817 119),(R (R Z7350 u75 75) u89 89),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3663⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4763,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1452 96),Z5943,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2236 u105 105),(R Z6838 u89 89),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3082,Z7588,Z3082,Z3082⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z5083,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u32 Z1629 32),(R Z6144 u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),(R Z6987 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3317,Z7745,Z3317,Z3317⟩⟩,⟨⟨(R Z1015 u52 52),Z5265,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1847 116),Z6446,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2665 116),(R Z7130 u105 105),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3512⟩,⟨⟨(R u32 Z1218 32),Z5671,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z6686,Z2004,Z2004⟩,⟨(R Z2866 u52 52),(R (R Z7370 u75 75) u105 105),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1328 u10 10),Z5741,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2045 48),Z6738,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,Z7498,Z2988,Z2988⟩⟩,⟨⟨Z360,Z4925,Z360,Z360⟩,⟨(R u32 Z1520 32),Z5996,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R Z6866 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3153,(R Z7616 u105 105),Z3153,Z3153⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5147,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1655 96),(R (R Z6268 u75 75) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),(R Z7017 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3372,(R Z7781 u105 105),Z3372,Z3372⟩⟩,⟨⟨Z1095,Z5312,Z1095,Z1095⟩,⟨(R Z1918 u97 97),(R Z6532 u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7164,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3559⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,⟨Z1377,Z5813,Z1377,Z1377⟩,⟨Z2136,(R Z6777 u75 75),Z2136,Z2136⟩,⟨(R u51 Z3016 51),Z7529,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u74 Z498 74),Z4978,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1559 96),Z6050,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u13 Z2315 13),(R Z6922 u75 75),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3189,(R (R Z7698 u89 89) u105 105),Z3189,Z3189⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5198,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6366,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),(R Z7084 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3433,(R Z7825 u105 105),Z3433,Z3433⟩⟩,⟨⟨Z1141,Z5494,Z1141,Z1141⟩,⟨Z1948,(R Z6575 u105 105),Z1948,Z1948⟩,⟨Z2775,(R Z7323 u75 75),Z2775,Z2775⟩,Z3633⟩⟩,⟨⟨⟨Z266,Z3878,Z266,Z266⟩,⟨(R u32 Z1424 32),Z5862,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2193,(R Z6811 u105 105),Z2193,Z2193⟩,⟨(R Z3047 u115 115),(R Z7551 u105 105),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z586 u10 10),Z5062,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1600 96),(R Z6106 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6961,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u119 Z3254 119),(R Z7726 u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u51 Z956 51),Z5242,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6413,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7105,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3460⟩,⟨⟨Z1191,Z5597,Z1191,Z1191⟩,⟨Z1970,Z6624,Z1970,Z1970⟩,⟨(R u119 Z2827 119),(R Z7354 u75 75),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3670⟩⟩,⟨⟨⟨Z308,Z4779,Z308,Z308⟩,⟨Z1466,Z5954,Z1466,Z1466⟩,⟨(R Z2240 u75 75),Z6843,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3105,Z7594,Z3105,Z3105⟩⟩,⟨⟨(R u13 Z679 13),Z5104,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u32 Z1636 32),Z6164,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),Z6992,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3321,(R Z7751 u105 105),Z3321,Z3321⟩⟩,⟨⟨(R u116 Z1019 116),Z5270,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1853,(R Z6495 u89 89),Z1853,Z1853⟩,⟨(R u116 Z2669 116),Z7136,(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3519⟩,⟨⟨(R u96 Z1232 96),Z5694,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2010,Z6712,Z2010,Z2010⟩,⟨(R u113 Z2930 113),(R Z7376 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36456 ok36456)
