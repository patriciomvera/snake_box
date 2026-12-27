import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s23764 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 8043537107742221467678) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622825) (lf 10805084172) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 84666959151130) (lf 8389369933) (lf 8389369933)) (lf 2105473)) (node (node (lf 10330573028833030774792) (lf 7896134297435675148328) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548465) (lf 1157536166049300518) (lf 1548465) (lf 1548465)) (node (lf 16577781927) (lf 1107976775717503014) (lf 16577781927) (lf 16577781927)) (lf 3309867)) (node (node (lf 100067236446375) (lf 8043708253324154880046) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551710733) (lf 1157560360539963508) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153054011597390000) (lf 1098989367538106442) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3228003)) (node (node (lf 3288702993) (lf 9150548940839411433544) (lf 3288702993) (lf 3288702993)) (node (lf 51132995625029) (lf 5503336460) (lf 51132995625029) (lf 51132995625029)) (lf 66528440393833) (lf 9371729694952907980816))) (node (node (node (lf 1215997190170869775) (lf 8043681222930297585694) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1126004373065261210) (lf 1157536164438687758) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6375989279) (lf 9224263834251578359834) (lf 6375989279) (lf 6375989279)) (lf 3482023)) (node (node (lf 120409073901723) (lf 9372062974519473537064) (lf 120409073901723) (lf 120409073901723)) (node (lf 1468220762757857351) (lf 10805198898) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136905372803273) (lf 134148203774002) (lf 136905372803273) (lf 136905372803273)) (lf 3506491)) (node (node (lf 128105521160359) (lf 9298239972726016966702) (lf 128105521160359) (lf 128105521160359)) (node (lf 43435743043599) (lf 91262015537160) (lf 43435743043599) (lf 43435743043599)) (lf 16846348531) (lf 3309935)) (node (node (lf 63225610018867) (lf 9372026965513663807564) (lf 63225610018867) (lf 63225610018867)) (node (lf 12618104422856315822150) (lf 134148203888652) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 68727732068443) (lf 9371765728147973521432))) (node (node (node (lf 44531361898505) (lf 9150566932148176764958) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091067) (lf 88521021472794) (lf 16980091067) (lf 16980091067)) (node (lf 106390194915959185433296928) (lf 1107976775717404708) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457297)) (node (node (lf 52231030431771) (lf 9298077842039919706156) (lf 52231030431771) (lf 52231030431771)) (node (lf 40136939708425) (lf 141303753916484) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722466349) (lf 127550328815666) (lf 62129722466349) (lf 62129722466349)) (lf 3211591)) (node (node (lf 3020201997) (lf 9298086854736732602422) (lf 3020201997) (lf 3020201997)) (node (lf 999913480378695822) (lf 137447141163016) (lf 999913480378695822) (lf 999913480378695822)) (lf 9298276040563618513108) (lf 3424633)) (node (node (lf 16443220149) (lf 9298239993616737894484) (lf 16443220149) (lf 16443220149)) (node (lf 8120901657) (lf 909805195020877838) (lf 8120901657) (lf 8120901657)) (lf 9372081034554964132026) (lf 6420241642551826022428))) (node (node (node (lf 1482909) (lf 7379517376979811090472) (lf 1482909) (lf 1482909)) (node (lf 17114325179) (lf 141300532297764) (lf 17114325179) (lf 17114325179)) (node (lf 2900082) (lf 1062960569982205988) (lf 2900082) (lf 2900082)) (lf 3522847)) (node (node (lf 1319057) (lf 9150404811357684154414) (lf 1319057) (lf 1319057)) (node (lf 181425459003467) (lf 1157560357721391178) (lf 181425459003467) (lf 181425459003467)) (node (lf 9298226494919463764140) (lf 1044943972181000260) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3490133)) (node (node (lf 4228243471) (lf 8855419042361449857082) (lf 4228243471) (lf 4228243471)) (node (lf 14027432137) (lf 84665750994956) (lf 14027432137) (lf 14027432137)) (lf 13798732086666477846582) (lf 3506557)) (node (node (lf 3825655849) (lf 17247535112) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139035) (lf 1125977980356149262) (lf 138003542139035) (lf 138003542139035)) (lf 9445872513899808129212) (lf 8855364982673246896156)))) (node (node (node (node (lf 1188989886728896521) (lf 8043555122140730982430) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4228341811) (lf 10805198860) (lf 4228341811) (lf 4228341811)) (node (lf 14832853197) (lf 1044919782925025306) (lf 14832853197) (lf 14832853197)) (lf 1056881)) (node (node (lf 2080612379) (lf 9371873823335123632168) (lf 2080612379) (lf 2080612379)) (node (lf 1515681) (lf 1157554857747251238) (lf 1515681) (lf 1515681)) (node (lf 66528037642313) (lf 891803991187963942) (lf 66528037642313) (lf 66528037642313)) (lf 3326259)) (node (node (lf 1384489) (lf 9371873826633658515502) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 84664140267528) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986913395) (lf 1062977062656868434) (lf 7986913395) (lf 7986913395)) (lf 3178857)) (node (node (lf 11879702701) (lf 9298239987019668127816) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262711230546) (lf 135247849472012) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 113643749955258445145505848) (lf 9298077826646756917264))) (node (node (node (lf 113811198713999) (lf 7896134291938117009438) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124077) (lf 1157559254183215118) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 1098962979259039770) (lf 17114587355) (lf 17114587355)) (lf 3211529)) (node (node (lf 119859250954395) (lf 9297942734051098345516) (lf 119859250954395) (lf 119859250954395)) (node (lf 118211393167559) (lf 141303619682354) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063176) (lf 108857154650162) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440961)) (node (node (lf 127555698237606) (lf 9371765743541136310324) (lf 127555698237606) (lf 127555698237606)) (node (lf 5302181903) (lf 91262820859912) (lf 5302181903) (lf 5302181903)) (lf 68727329415221) (lf 3457393)) (node (node (lf 3959873587) (lf 8855401038958056620110) (lf 3959873587) (lf 3959873587)) (node (lf 14967038151) (lf 693632413443768334) (lf 14967038151) (lf 14967038151)) (lf 69827243696187) (lf 6715326497336932417564))) (node (node (node (lf 114359947894926) (lf 9372026940224896368670) (lf 114359947894926) (lf 114359947894926)) (node (lf 4228341815) (lf 1157554856941944858) (lf 4228341815) (lf 4228341815)) (node (lf 2105567) (lf 5503336484) (lf 2105567) (lf 2105567)) (lf 3424537)) (node (node (lf 10671579279) (lf 9371873825534146887724) (lf 10671579279) (lf 10671579279)) (node (lf 99135164195684672269221896) (lf 108862456348742) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1639371844329504812) (lf 137447141425202) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3457353)) (node (node (lf 59927477723173) (lf 9150666024534118629430) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465225) (lf 111056177938440) (lf 5436465225) (lf 5436465225)) (lf 9298262528114529304756) (lf 3539321)) (node (node (lf 65424767508519) (lf 9298239994716249522262) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885001) (lf 1098956382189010958) (lf 16711885001) (lf 16711885001)) (lf 68727732084845) (lf 8855220867485170778140))) (node (node (node (lf 116560313417880) (lf 9297978760649094119464) (lf 116560313417880) (lf 116560313417880)) (node (lf 17114325167) (lf 8657715236) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 134148203888676) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 160531650773029) (lf 8043618181331607306286) (lf 160531650773029) (lf 160531650773029)) (node (lf 129207314784459) (lf 141303082745938) (lf 129207314784459) (lf 129207314784459)) (node (lf 7583948847) (lf 134148203888708) (lf 7583948847) (lf 7583948847)) (lf 3359067)) (node (node (lf 97318524477583) (lf 9298239979323086733370) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 1062934181702746124) (lf 14027399313) (lf 14027399313)) (lf 140204444672215) (lf 3408255)) (node (node (lf 3825639449) (lf 8657715208) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967399051466) (lf 891797393312612378) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 69827243728991) (lf 8855401011470265925660)))) (node (node (node (node (lf 42334217707533) (lf 7379517371482252951582) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254873651) (lf 141303619682316) (lf 8254873651) (lf 8254873651)) (node (lf 1826911) (lf 1125984577425653786) (lf 1826911) (lf 1826911)) (lf 2105585)) (node (node (lf 6107144219) (lf 9371900844932887904296) (lf 6107144219) (lf 6107144219)) (node (lf 2105505) (lf 17247535154) (lf 2105505) (lf 2105505)) (node (lf 1621361844068098120) (lf 1098969576328806438) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3506485)) (node (node (lf 26940786663433) (lf 8855401021365870575662) (lf 26940786663433) (lf 26940786663433)) (node (lf 120960239378634) (lf 127550328242184) (lf 120960239378634) (lf 120960239378634)) (node (lf 8255365235) (lf 1099008059235991634) (lf 8255365235) (lf 8255365235)) (lf 3178861)) (node (node (lf 11879686313) (lf 8855365009061525962828) (lf 11879686313) (lf 11879686313)) (node (lf 134155184308437) (lf 108857154650124) (lf 134155184308437) (lf 134155184308437)) (lf 136905641238745) (lf 9298239956233342550032))) (node (node (node (lf 113261375783055) (lf 7896161313535881281566) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094074909) (lf 84665751052314) (lf 4094074909) (lf 4094074909)) (node (lf 17114587343) (lf 9076861018447473901594) (lf 17114587343) (lf 17114587343)) (lf 3244301)) (node (node (lf 10478164998020239958042) (lf 7600896322462261133356) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117661570236615) (lf 141300532297796) (lf 117661570236615) (lf 117661570236615)) (node (lf 9150666052579047833768) (lf 1107994367903711282) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567)) (node (node (lf 163831125229612) (lf 9372026952319524274228) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912858267791) (lf 4563812360) (lf 114912858267791) (lf 114912858267791)) (lf 66528305913909) (lf 3178869)) (node (node (lf 11289920815357227335731) (lf 9298140911126400680014) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5973401673) (lf 78070828793870) (lf 5973401673) (lf 5973401673)) (lf 13946297033705831219258) (lf 8043492070646436053020))) (node (node (node (lf 417819) (lf 7379481348182792060968) (lf 417819) (lf 417819)) (node (lf 4228309023) (lf 1157562553523453978) (lf 4228309023) (lf 4228309023)) (node (lf 2105565) (lf 135247849472036) (lf 2105565) (lf 2105565)) (lf 3391773)) (node (node (lf 1318945) (lf 9372026947921477763116) (lf 1318945) (lf 1318945)) (node (lf 1044953874766045382) (lf 1157554859894734918) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 139104396091565) (lf 1126027458379579442) (lf 139104396091565) (lf 139104396091565)) (lf 3195211)) (node (node (lf 15839133869) (lf 8043681238323460374586) (lf 15839133869) (lf 15839133869)) (node (lf 5436448785) (lf 135247849734152) (lf 5436448785) (lf 5436448785)) (lf 66528440377431) (lf 3277179)) (node (node (lf 11437512784544570728486) (lf 9372026973210245202010) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 67626206978123) (lf 891790797048430606) (lf 67626206978123) (lf 67626206978123)) (lf 114852675792889672658288700) (lf 7822239228152575868956))) (node (node (node (lf 14429905055) (lf 7600959370658021179432) (lf 14429905055) (lf 14429905055)) (node (lf 1056829) (lf 141303619682340) (lf 1056829) (lf 1056829)) (node (lf 15906709733) (lf 1126034055449444388) (lf 15906709733) (lf 15906709733)) (lf 3227943)) (node (node (lf 30239724216359) (lf 9371783754641110941742) (lf 30239724216359) (lf 30239724216359)) (node (lf 128657491853515) (lf 141304022384722) (lf 128657491853515) (lf 128657491853515)) (node (lf 201219084238894) (lf 9076707920249398837318) (lf 201219084238894) (lf 201219084238894)) (lf 3408225)) (node (node (lf 104465417232526) (lf 8855355999663247949896) (lf 104465417232526) (lf 104465417232526)) (node (lf 6107603027) (lf 129749620129804) (lf 6107603027) (lf 6107603027)) (lf 136905775308983) (lf 7600761199080276983824)) (node (node (lf 8120639513) (lf 141303619682312) (lf 8120639513) (lf 8120639513)) (node (lf 1126020867820175514) (lf 1098962979258662938) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 8523800639) (lf 9298140883638609985564)))) (node (node (node (node (lf 1171471) (lf 8043618172535514284062) (lf 1171471) (lf 1171471)) (node (lf 138001528610971) (lf 1157516373229092878) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376054863) (lf 891797394118197274) (lf 6376054863) (lf 6376054863)) (lf 3318163)) (node (node (lf 50031738740763) (lf 9371909852132142661672) (lf 50031738740763) (lf 50031738740763)) (node (lf 178126521434181) (lf 111055640870945) (lf 178126521434181) (lf 178126521434181)) (node (lf 136905372803303) (lf 111055641018418) (lf 136905372803303) (lf 136905372803303)) (lf 3522871)) (node (node (lf 57727112224777) (lf 8855419035764380090414) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523139655) (lf 84665750994952) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332403) (lf 1126034055449444434) (lf 8255332403) (lf 8255332403)) (lf 3211631)) (node (node (lf 16174686377) (lf 9298122895628379537484) (lf 16174686377) (lf 16174686377)) (node (lf 52232641470535) (lf 1044946171204288524) (lf 52232641470535) (lf 52232641470535)) (lf 2056315) (lf 8043492068447412797464))) (node (node (node (lf 9346855575561) (lf 8855401012569777553438) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107741) (lf 141297579491354) (lf 8389107741) (lf 8389107741)) (node (lf 778329) (lf 91264028819492) (lf 778329) (lf 778329)) (lf 3244303)) (node (node (lf 14832345243) (lf 8855337969871575646252) (lf 14832345243) (lf 14832345243)) (node (lf 1646665) (lf 17247649860) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 1062960569982206002) (lf 16846250187) (lf 16846250187)) (lf 3260741)) (node (node (lf 1417261) (lf 9150485880549023481910) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 127550328553480) (lf 122609439662223) (lf 122609439662223)) (lf 139104933028053) (lf 3252619)) (node (node (lf 64324987412517) (lf 9372062995410194464846) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901717) (lf 747675608972312590) (lf 8120901717) (lf 8120901717)) (lf 140204578660539) (lf 7822176177757792567324))) (node (node (node (lf 1286297) (lf 8855220874082240544808) (lf 1286297) (lf 1286297)) (node (lf 8523341855) (lf 4563697697) (lf 8523341855) (lf 8523341855)) (node (lf 1777825) (lf 127550328700964) (lf 1777825) (lf 1777825)) (lf 3359007)) (node (node (lf 270353) (lf 7600878309163263246382) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 141300800831562) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167116) (lf 1108019656671526962) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3457357)) (node (node (lf 401455) (lf 8855364999165921312826) (lf 401455) (lf 401455)) (node (lf 14027448525) (lf 78070828613644) (lf 14027448525) (lf 14027448525)) (lf 69826975260727) (lf 3391869)) (node (node (lf 135802505322663) (lf 10805583884) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033349713947) (lf 1044913185855520782) (lf 50033349713947) (lf 50033349713947)) (lf 139105067245757) (lf 9297996768450533867548))) (node (node (node (lf 14362787992) (lf 9371846801737359360040) (lf 14362787992) (lf 14362787992)) (node (lf 1564857) (lf 91268122558502) (lf 1564857) (lf 1564857)) (node (lf 16577798375) (lf 91264968441894) (lf 16577798375) (lf 16577798375)) (lf 3522857)) (node (node (lf 100617059377319) (lf 9298059828740921819182) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162635) (lf 1157562558757945448) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194609) (lf 1107994367903809606) (lf 7584194609) (lf 7584194609)) (lf 3514795)) (node (node (lf 3288719405) (lf 9371873840927309676616) (lf 3288719405) (lf 3288719405)) (node (lf 7718264915) (lf 1062940778772611084) (lf 7718264915) (lf 7718264915)) (lf 9372063017957968232630) (lf 7379454313390888255504)) (node (node (lf 16711622839) (lf 17247272972) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 747682206042079258) (lf 6241869853) (lf 6241869853)) (lf 1153061709118619870) (lf 6420223629252828135454))))) (node (node (node (node (node (lf 40133852274697) (lf 8855193846986918133790) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622809) (lf 17247535116) (lf 16711622809) (lf 16711622809)) (node (lf 6241755165) (lf 891797393312727066) (lf 6241755165) (lf 6241755165)) (lf 1056895)) (node (node (lf 10330573028833030774792) (lf 8855364989270316662824) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548449) (lf 91270270304294) (lf 1548449) (lf 1548449)) (node (lf 15503777959) (lf 1125991174495420454) (lf 15503777959) (lf 15503777959)) (lf 3326251)) (node (node (lf 126455515512999) (lf 8855364992568851546158) (lf 126455515512999) (lf 126455515512999)) (node (lf 59928820162629) (lf 1157562559563251828) (lf 59928820162629) (lf 59928820162629)) (node (lf 1153054011328954544) (lf 1107996566927065162) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3260771)) (node (node (lf 3288670225) (lf 9298122893429356281928) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158341) (lf 127550328553484) (lf 64327135158341) (lf 64327135158341)) (lf 66528440295513) (lf 9371765723749927010320))) (node (node (node (lf 1216014782356914191) (lf 9298059819944828796958) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 137451571470490) (lf 141296774299662) (lf 137451571470490) (lf 137451571470490)) (node (lf 8523603999) (lf 909811792627712026) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 102265185861787) (lf 9372080988917983051816) (lf 102265185861787) (lf 102265185861787)) (node (lf 179225630408775) (lf 17247649842) (lf 179225630408775) (lf 179225630408775)) (node (lf 136905372803241) (lf 135247849619506) (lf 136905372803241) (lf 136905372803241)) (lf 3350935)) (node (node (lf 101166882300070) (lf 9298276001523035996206) (lf 101166882300070) (lf 101166882300070)) (node (lf 6375989323) (lf 3355738120) (lf 6375989323) (lf 6375989323)) (lf 2007157) (lf 3342703)) (node (node (lf 3959857203) (lf 9298276018015710412876) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 135247849734156) (lf 135804250415303) (lf 135804250415303)) (lf 68727732068411) (lf 8043618169236979400728))) (node (node (node (lf 82209907429036952849072140) (lf 9298140884738121613342) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 84671053053978) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 4563812388) (lf 1827037) (lf 1827037)) (lf 3522833)) (node (node (lf 10551960966121102983182) (lf 9371864818334892130348) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 57729259986953) (lf 141304022384708) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 129749620506674) (lf 68726792233005) (lf 68726792233005)) (lf 3227975)) (node (node (lf 7315234853) (lf 9371873831031705026614) (lf 7315234853) (lf 7315234853)) (node (lf 999912930287337614) (lf 5503483912) (lf 999912930287337614) (lf 999912930287337614)) (lf 9298276040563618513076) (lf 3449251)) (node (node (lf 134153036562613) (lf 9372026969911710318676) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384969) (lf 78070828908558) (lf 14564384969) (lf 14564384969)) (lf 9298289549712696230074) (lf 7600842270470639566876))) (node (node (node (lf 1745053) (lf 7822239234749645635624) (lf 1745053) (lf 1745053)) (node (lf 12819292335) (lf 141300800765988) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1107996566926999588) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 29140078370853) (lf 9297978763947629002798) (lf 29140078370853) (lf 29140078370853)) (node (lf 181425459019851) (lf 1157562556744679498) (lf 181425459019851) (lf 181425459019851)) (node (lf 9298240007367613317292) (lf 111056177938500) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539285)) (node (node (lf 516143) (lf 9150566947541339553850) (lf 516143) (lf 516143)) (node (lf 16174948557) (lf 84666958954508) (lf 16174948557) (lf 16174948557)) (lf 13798705064518622036022) (lf 3539325)) (node (node (lf 3825655833) (lf 141300532297736) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356811) (lf 747682203089272858) (lf 138003676356811) (lf 138003676356811)) (lf 9445872510601273245884) (lf 9298086840443081441308)))) (node (node (node (node (lf 1188989886728962057) (lf 7600842271570151194654) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 4228341787) (lf 17247649804) (lf 4228341787) (lf 4228341787)) (node (lf 14832853149) (lf 1062934181702942746) (lf 14832853149) (lf 14832853149)) (lf 2105599)) (node (node (lf 32437673631771) (lf 7896161319033439420456) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105529) (lf 1157560355305472038) (lf 2105529) (lf 2105529)) (node (lf 66528037642281) (lf 909818389697478694) (lf 66528037642281) (lf 66528037642281)) (lf 3375413)) (node (node (lf 26940786663461) (lf 9150539919346505515054) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 3355541512) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255348851) (lf 1099005860212703314) (lf 8255348851) (lf 8255348851)) (lf 3211625)) (node (node (lf 11879702697) (lf 9372026963314640552008) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262711230532) (lf 137447141163020) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 113643749955257345633878072) (lf 9298086833846011674640))) (node (node (node (lf 113811198828687) (lf 8043708244528061857822) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124061) (lf 1157560353694859278) (lf 4094124061) (lf 4094124061)) (node (lf 14967070879) (lf 1107970178647998490) (lf 14967070879) (lf 14967070879)) (lf 3293449)) (node (node (lf 119859250970779) (lf 9371729710346070769708) (lf 119859250970779) (lf 119859250970779)) (node (lf 127007486189767) (lf 141303753916466) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052579048063144) (lf 1044943972181000242) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473729)) (node (node (lf 127555698294953) (lf 8043618184630142189620) (lf 127555698294953) (lf 127555698294953)) (node (lf 6375989263) (lf 91264028819464) (lf 6375989263) (lf 6375989263)) (lf 64329148440629) (lf 3482023)) (node (node (lf 63225878470707) (lf 9298122896727891165262) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650887) (lf 747675606019506190) (lf 16577650887) (lf 16577650887)) (lf 69827243499579) (lf 6862900449926877265948))) (node (node (node (lf 936845490254913678) (lf 9372080983420424912926) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228341807) (lf 1107970178647597082) (lf 4228341807) (lf 4228341807)) (node (lf 1826977) (lf 127550328553508) (lf 1826977) (lf 1826977)) (lf 3490073)) (node (node (lf 12819095707) (lf 9371927868729675431980) (lf 12819095707) (lf 12819095707)) (node (lf 99135754527527676485877768) (lf 108860308865094) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1639378441399271468) (lf 1062977062656868402) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3490121)) (node (node (lf 59926403915789) (lf 9372026953419035902006) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 127550328815624) (lf 7583965263) (lf 7583965263)) (lf 9298276040562678857908) (lf 3187075)) (node (node (lf 34638307680295) (lf 9372026971011221946454) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711884953) (lf 1107963581577969678) (lf 16711884953) (lf 16711884953)) (lf 68727329366109) (lf 9297942725255005323292))) (node (node (node (lf 12282224793) (lf 9371765736944066543656) (lf 12282224793) (lf 12282224793)) (node (lf 17114325151) (lf 17247649828) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 135247849734180) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 160532187643941) (lf 8855274920576303972398) (lf 160532187643941) (lf 160532187643941)) (node (lf 129207314800843) (lf 141303619682386) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523472943) (lf 135247849734212) (lf 8523472943) (lf 8523472943)) (lf 3539291)) (node (node (lf 105015105872015) (lf 9372026955618059157562) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948497) (lf 3355738124) (lf 16174948497) (lf 16174948497)) (lf 140204444672183) (lf 3441023)) (node (node (lf 8120639541) (lf 17247649800) (lf 8120639541) (lf 8120639541)) (node (lf 999920078253801626) (lf 84667898560538) (lf 999920078253801626) (lf 999920078253801626)) (lf 8523833439) (lf 9298122869240100470812)))) (node (node (node (node (lf 1206988891270283277) (lf 7600878300367170224158) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8254873627) (lf 141303753916428) (lf 8254873627) (lf 8254873627)) (node (lf 6376087639) (lf 84667898822682) (lf 6376087639) (lf 6376087639)) (lf 3187075)) (node (node (lf 50031738724379) (lf 8855401018067335692328) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445588753034933305504) (lf 108856349179937) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361844068098088) (lf 1107976775717765158) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359031)) (node (node (lf 31338833174537) (lf 9150548926545760272430) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472298815690) (lf 134148203315208) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7986896979) (lf 1108015258624950354) (lf 7986896979) (lf 7986896979)) (lf 3244397)) (node (node (lf 11879686289) (lf 9298086866831360507980) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 1044943972181000204) (lf 1761367) (lf 1761367)) (lf 9445854497302812229816) (lf 9372026932528314974224))) (node (node (node (lf 927837191354318991) (lf 8043735266125826129950) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107765) (lf 88521021210650) (lf 8389107765) (lf 8389107765)) (node (lf 14966972575) (lf 9076897047244492931098) (lf 14966972575) (lf 14966972575)) (lf 3293453)) (node (node (lf 85837127663781805736280076) (lf 8043618180232095678508) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 126457663258823) (lf 141300800766020) (lf 126457663258823) (lf 126457663258823)) (node (lf 9150666052578913616040) (lf 1126008766681628722) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178821)) (node (node (lf 19998818348) (lf 8043618185729653817398) (lf 19998818348) (lf 19998818348)) (node (lf 122609439695047) (lf 108856349179912) (lf 122609439695047) (lf 122609439695047)) (lf 68727329169461) (lf 3277173)) (node (node (lf 1482805) (lf 9371927887421373104206) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 1044913185855143950) (lf 8120901719) (lf 8120901719)) (lf 13946306040905085960250) (lf 9371657643955939688476))) (node (node (node (lf 679963) (lf 7600842277067709333544) (lf 679963) (lf 679963)) (node (lf 8523341879) (lf 141298384551972) (lf 8523341879) (lf 8523341879)) (node (lf 1810593) (lf 137447141163044) (lf 1810593) (lf 1810593)) (lf 3473693)) (node (node (lf 270367) (lf 9372080991117006307372) (lf 270367) (lf 270367)) (node (lf 118761216090310) (lf 1157559257941311558) (lf 118761216090310) (lf 118761216090310)) (node (lf 132507057627309) (lf 1099008059235991602) (lf 132507057627309) (lf 132507057627309)) (lf 3244363)) (node (node (lf 15839232173) (lf 9371846811632964010042) (lf 15839232173) (lf 15839232173)) (node (lf 7583965257) (lf 137447141425160) (lf 7583965257) (lf 7583965257)) (lf 69827109511255) (lf 3309947)) (node (node (lf 12416639143) (lf 9298276037806919712880) (lf 12416639143) (lf 12416639143)) (node (lf 52232909905995) (lf 9076689875064563744782) (lf 52232909905995) (lf 52232909905995)) (lf 114852675792889672121417788) (lf 8855256896282189807644))) (node (node (node (lf 12215107736) (lf 7896107275837910876200) (lf 12215107736) (lf 12215107736)) (node (lf 466993) (lf 141303753916452) (lf 466993) (lf 466993)) (node (lf 16443580645) (lf 91264028917798) (lf 16443580645) (lf 16443580645)) (lf 3309863)) (node (node (lf 161631296618535) (lf 7600959373956556062766) (lf 161631296618535) (lf 161631296618535)) (node (lf 128657491869899) (lf 1157554862176436328) (lf 128657491869899) (lf 128657491869899)) (node (lf 1974385) (lf 1044943972181098566) (lf 1974385) (lf 1974385)) (lf 3440993)) (node (node (lf 855780697969049742) (lf 9298077857433082495048) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7718215763) (lf 135247849357324) (lf 7718215763) (lf 7718215763)) (lf 135805189939383) (lf 6198817656675055681552)) (node (node (lf 12416639157) (lf 135250735710216) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967331803290) (lf 1107970178647621658) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 115457138711704186634616894) (lf 9371927859933582409756)))) (node (node (node (node (lf 25840603766799) (lf 9297996769550045495326) (lf 25840603766799) (lf 25840603766799)) (node (lf 104466222637210) (lf 141296774037518) (lf 104466222637210) (lf 104466222637210)) (node (lf 8523604055) (lf 8560181047596826542106) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 6107389979) (lf 8855419032465845207080) (lf 6107389979) (lf 6107389979)) (node (lf 178126521466949) (lf 111061479538738) (lf 178126521466949) (lf 178126521466949)) (node (lf 136904835915977) (lf 5503483954) (lf 136904835915977) (lf 136904835915977)) (lf 3359035)) (node (node (lf 57728185999369) (lf 9298140893534214635566) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523106831) (lf 84667898478600) (lf 44535523106831) (lf 44535523106831)) (node (lf 7718199347) (lf 1126035154961088594) (lf 7718199347) (lf 7718199347)) (lf 3244399)) (node (node (lf 16174686353) (lf 8855419052257054507084) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907539) (lf 1062960569982205964) (lf 65427317907539) (lf 65427317907539)) (lf 69827377979507) (lf 8855193843688383250456))) (node (node (node (lf 26939175854093) (lf 9298122870339612098590) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107381) (lf 1157533966220705818) (lf 12685107381) (lf 12685107381)) (node (lf 761945) (lf 891803990382395428) (lf 761945) (lf 761945)) (lf 3293455)) (node (node (lf 990895282853224602) (lf 7600977387255553949740) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 44535120453701) (lf 141302814277700) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1098989367538040882) (lf 1941613) (lf 1941613)) (lf 3293509)) (node (node (lf 3288703013) (lf 9371846809433940754486) (lf 3288703013) (lf 3288703013)) (node (lf 999913480378728646) (lf 129749620244488) (lf 999913480378728646) (lf 999913480378728646)) (lf 139104933028021) (lf 3277175)) (node (node (lf 64325524299813) (lf 9372081009808703979598) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973385241) (lf 9076545759876487626766) (lf 5973385241) (lf 5973385241)) (lf 9372081034555501134042) (lf 8043537106642709839900))) (node (node (node (lf 12147990681) (lf 9150368779262130241576) (lf 12147990681) (lf 12147990681)) (node (lf 12819325111) (lf 10805084196) (lf 12819325111) (lf 12819325111)) (node (lf 2105553) (lf 129749620391972) (lf 2105553) (lf 2105553)) (lf 3408159)) (node (node (lf 1319071) (lf 7822239238048180518958) (lf 1319071) (lf 1319071)) (node (lf 50033081294923) (lf 1157552661139882058) (lf 50033081294923) (lf 50033081294923)) (node (lf 9298240007368016167084) (lf 1126034055449444402) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277139)) (node (node (lf 4228243495) (lf 9298086856935755857978) (lf 4228243495) (lf 4228243495)) (node (lf 14027448521) (lf 1044913185854963724) (lf 14027448521) (lf 14027448521)) (lf 65428660084791) (lf 3416479)) (node (node (lf 16577388711) (lf 141300800765985) (lf 16577388711) (lf 16577388711)) (node (lf 67626072629275) (lf 1062927584633438222) (lf 67626072629275) (lf 67626072629275)) (lf 139105067180253) (lf 9371783744745506291740))) (node (node (node (lf 14362787998) (lf 8855355982071061905448) (lf 14362787998) (lf 14362787998)) (node (lf 1564849) (lf 141298384650278) (lf 1564849) (lf 1564849)) (node (lf 15638257863) (lf 1044926379994791974) (lf 15638257863) (lf 15638257863)) (lf 3162411)) (node (node (lf 127005338443943) (lf 9371846805035894243374) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710789) (lf 1157559260491448428) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279994892218925104) (lf 1126008766681727046) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539297)) (node (node (lf 3288719401) (lf 8855392028460266979400) (lf 3288719401) (lf 3288719401)) (node (lf 12470512453668972429395) (lf 4563812364) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 9150697582724241866934) (lf 7600815242275805528080)) (node (node (lf 12416622761) (lf 3355713548) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 8560036932408750424090) (lf 6241820749) (lf 6241820749)) (lf 9445881521099733975230) (lf 7379454321087469649950))))) (node (node (node (node (node (lf 40134926016521) (lf 9297915704756752678942) (lf 40134926016521) (lf 40134926016521)) (node (lf 1531963) (lf 141300532297740) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 909811792090644506) (lf 8389369885) (lf 8389369885)) (lf 1056893)) (node (node (lf 1777817) (lf 9150512894450206359592) (lf 1777817) (lf 1777817)) (node (lf 2105533) (lf 141298384912422) (lf 2105533) (lf 2105533)) (node (lf 1108013067185733798) (lf 91264968589350) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3162419)) (node (node (lf 126456052383911) (lf 9150512897748741242926) (lf 126456052383911) (lf 126456052383911)) (node (lf 59929625468997) (lf 1126035157578367094) (lf 59929625468997) (lf 59929625468997)) (node (lf 9445818463007429755056) (lf 1126010965704982602) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3309923)) (node (node (lf 7583703081) (lf 8855419050058031251528) (lf 7583703081) (lf 7583703081)) (node (lf 64327403610181) (lf 129749620244492) (lf 64327403610181) (lf 64327403610181)) (lf 66528440295481) (lf 8043618164838932889616))) (node (node (node (lf 1216014783430656015) (lf 8043699237328807100446) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 137451705688218) (lf 1157552657113350158) (lf 137451705688218) (lf 137451705688218)) (node (lf 14967070935) (lf 1044919782925287450) (lf 14967070935) (lf 14967070935)) (lf 3547567)) (node (node (lf 119857371906203) (lf 7600842279266732589100) (lf 119857371906203) (lf 119857371906203)) (node (lf 179226167279687) (lf 141302814277682) (lf 179226167279687) (lf 179226167279687)) (node (lf 132506789159081) (lf 137447141310514) (lf 132506789159081) (lf 132506789159081)) (lf 3375425)) (node (node (lf 1044936280432255142) (lf 9372062977818008420398) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 52232104534031) (lf 4563697672) (lf 52232104534031) (lf 52232104534031)) (lf 68727597867123) (lf 3408241)) (node (node (lf 63225878454323) (lf 9372081008709192351820) (lf 63225878454323) (lf 63225878454323)) (node (lf 14564384967) (lf 137447141425164) (lf 14564384967) (lf 14564384967)) (lf 68727731871803) (lf 9372026936926361485336))) (node (node (node (lf 82209907429036952849072136) (lf 9371927861033094037534) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12684992669) (lf 141297579606042) (lf 12684992669) (lf 12684992669)) (node (lf 1827033) (lf 108856349179940) (lf 1827033) (lf 1827033)) (lf 3358995)) (node (node (lf 10551960982613844549658) (lf 8855364991469339918380) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 57729259970569) (lf 1157536168196784198) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639378441600868428) (lf 134148203888690) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3293511)) (node (node (lf 7315365933) (lf 9298113876334496874550) (lf 7315365933) (lf 7315365933)) (node (lf 1712209) (lf 127550328700936) (lf 1712209) (lf 1712209)) (lf 9298276040563618382004) (lf 3473785)) (node (node (lf 1499191) (lf 9372081013107238862932) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 1044913185855258638) (lf 16711885015) (lf 16711885015)) (lf 9372076526007534436538) (lf 7822203199355556839452))) (node (node (node (lf 14295670941) (lf 8855256902879259574312) (lf 14295670941) (lf 14295670941)) (node (lf 17114325175) (lf 5503221793) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 127550328815652) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 1315079681447624741) (lf 7527109347266800336942) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 120410416455883) (lf 141302814277714) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523751503) (lf 127550328815684) (lf 8523751503) (lf 8523751503)) (lf 3359063)) (node (node (lf 385039) (lf 9298140900131284402234) (lf 385039) (lf 385039)) (node (lf 14027432081) (lf 891797393312530444) (lf 14027432081) (lf 14027432081)) (lf 13798732086116386258998) (lf 3359103)) (node (node (lf 8120639543) (lf 5503197192) (lf 8120639543) (lf 8120639543)) (node (lf 138003676356763) (lf 84665751076890) (lf 138003676356763) (lf 138003676356763)) (lf 2089087) (lf 7896161312436369653788)))) (node (node (node (node (lf 24740957921293) (lf 8855220868584682405918) (lf 24740957921293) (lf 24740957921293)) (node (lf 8254906427) (lf 141302814277644) (lf 8254906427) (lf 8254906427)) (node (lf 16980353229) (lf 1098962979258777626) (lf 16980353229) (lf 16980353229)) (lf 2105597)) (node (node (lf 50029859676187) (lf 8855392010868080934952) (lf 50029859676187) (lf 50029859676187)) (node (lf 1450145) (lf 1157562554328760358) (lf 1450145) (lf 1450145)) (node (lf 62129453998121) (lf 9076707902657212792870) (lf 62129453998121) (lf 62129453998121)) (lf 3391797)) (node (node (lf 22542605918217) (lf 9298113871936450363438) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629963) (lf 4563501064) (lf 130306960629963) (lf 130306960629963)) (node (lf 7852679251) (lf 1108013059601662034) (lf 7852679251) (lf 7852679251)) (lf 3309929)) (node (node (lf 11879702673) (lf 9372062992111659581512) (lf 11879702673) (lf 11879702673)) (node (lf 16443449557) (lf 108856349327372) (lf 16443449557) (lf 16443449557)) (lf 136905775554793) (lf 9371909838938003128336))) (node (node (node (lf 95668115996815) (lf 9298086841542593069086) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107771) (lf 1157562552718147598) (lf 8389107771) (lf 8389107771)) (node (lf 14967038159) (lf 1125984577425915930) (lf 14967038159) (lf 14967038159)) (lf 3326217)) (node (node (lf 1286173) (lf 8855247897879028072492) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 141304022384690) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 1062958370958917682) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506497)) (node (node (lf 3959808045) (lf 8855355988668131672116) (lf 3959808045) (lf 3959808045)) (node (lf 114912858300615) (lf 91264968343560) (lf 114912858300615) (lf 114912858300615)) (lf 68727597867093) (lf 3506545)) (node (node (lf 7717969971) (lf 9371909873022863589454) (lf 7717969971) (lf 7717969971)) (node (lf 1108007568621101254) (lf 78068681310222) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 67627683373115) (lf 7822131141761518780444))) (node (node (node (lf 936845490254913678) (lf 6715398561528040243240) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228341791) (lf 1107970179386490906) (lf 4228341791) (lf 4228341791)) (node (lf 1810649) (lf 129749620244516) (lf 1810649) (lf 1810649)) (lf 3522841)) (node (node (lf 122606218076303) (lf 9150666019036560490540) (lf 122606218076303) (lf 122606218076303)) (node (lf 128107132035271) (lf 141300532396102) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057873069) (lf 1099005860212703282) (lf 132507057873069) (lf 132507057873069)) (lf 3539273)) (node (node (lf 12617908397) (lf 9372062982216054931510) (lf 12617908397) (lf 12617908397)) (node (lf 5436465169) (lf 129749620506632) (lf 5436465169) (lf 5436465169)) (lf 2023543) (lf 3219847)) (node (node (lf 65424633258023) (lf 9372081014206750490710) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 1125977980355887118) (lf 1794139) (lf 1794139)) (lf 68727329366077) (lf 9371729701549977747484))) (node (node (node (lf 14429708441) (lf 8043618178033072422952) (lf 14429708441) (lf 14429708441)) (node (lf 516153) (lf 141302814277668) (lf 516153) (lf 516153)) (node (lf 1990891) (lf 137447141425188) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 160532187676709) (lf 9150422825756193669166) (lf 160532187676709) (lf 160532187676709)) (node (lf 119860593524939) (lf 135248588226642) (lf 119860593524939) (lf 119860593524939)) (node (lf 201219084517422) (lf 137447141425220) (lf 201219084517422) (lf 201219084517422)) (lf 3318163)) (node (node (lf 104465417232550) (lf 9298276008120105762874) (lf 104465417232550) (lf 104465417232550)) (node (lf 5839167571) (lf 111055640756236) (lf 5839167571) (lf 5839167571)) (lf 136905775440087) (lf 3506559)) (node (node (lf 3825541145) (lf 141302814277640) (lf 3825541145) (lf 3825541145)) (node (lf 1126021967399051418) (lf 1044919782924910618) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 8523833407) (lf 8855419025868775440412)))) (node (node (node (node (lf 1207006484530069517) (lf 8043600158137004769310) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 94905178124558541550665754) (lf 141304022384652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087631) (lf 1044919782925172762) (lf 6376087631) (lf 6376087631)) (lf 3219847)) (node (node (lf 3959676955) (lf 9150548923247225389096) (lf 3959676955) (lf 3959676955)) (node (lf 1459212463857270853) (lf 108860308766770) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621357445551554600) (lf 1125991174495682598) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3424567)) (node (node (lf 57727112241161) (lf 9298122879135705120814) (lf 57727112241161) (lf 57727112241161)) (node (lf 129757137731789) (lf 78068681129992) (lf 129757137731789) (lf 129757137731789)) (node (lf 7986896947) (lf 1126029657402867794) (lf 7986896947) (lf 7986896947)) (lf 3309933)) (node (node (lf 16174686381) (lf 8855392030659290234956) (lf 16174686381) (lf 16174686381)) (node (lf 48934106587207) (lf 1098987168514752524) (lf 48934106587207) (lf 48934106587207)) (lf 9445854497302006923448) (lf 9372080975723843518480))) (node (node (node (lf 113261375897743) (lf 9298113863140357341214) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094009373) (lf 84671052791834) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 9224480007033692536858) (lf 17114587295) (lf 17114587295)) (lf 3326221)) (node (node (lf 10478164998020239958028) (lf 8855274919476792344620) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 126458200129735) (lf 10805198916) (lf 126458200129735) (lf 126458200129735)) (node (lf 16846266603) (lf 111056177938482) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 19998916652) (lf 9297996782744185028662) (lf 19998916652) (lf 19998916652)) (node (lf 113813078204559) (lf 111055640870920) (lf 113813078204559) (lf 113813078204559)) (lf 13724936103172250681396) (lf 3162487)) (node (node (lf 31339638579237) (lf 9150666037728258162766) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401625) (lf 1062927584633061390) (lf 5973401625) (lf 5973401625)) (lf 140204713140467) (lf 6715371533333206204444))) (node (node (node (lf 679987) (lf 7822203205952626606120) (lf 679987) (lf 679987)) (node (lf 4228243487) (lf 10804936740) (lf 4228243487) (lf 4228243487)) (node (lf 1777873) (lf 111055641018404) (lf 1777873) (lf 1777873)) (lf 3490077)) (node (node (lf 270365) (lf 7822230230848925761582) (lf 270365) (lf 270365)) (node (lf 1044953874766045382) (lf 1157560357452955718) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 139104127590605) (lf 1108015258624950322) (lf 139104127590605) (lf 139104127590605)) (lf 3293515)) (node (node (lf 129754989985965) (lf 8043699252721969889338) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436416017) (lf 78067741605900) (lf 5436416017) (lf 5436416017)) (lf 69827109511223) (lf 3342715)) (node (node (lf 135802102669479) (lf 9372063014101892137072) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626341195851) (lf 909805195557945358) (lf 67626341195851) (lf 67626341195851)) (lf 114852675792886373586534460) (lf 9371765730346996776988))) (node (node (node (lf 14362591384) (lf 8855337967672552390696) (lf 14362591384) (lf 14362591384)) (node (lf 96718788214909369626001440) (lf 137449758998564) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443613413) (lf 891803990382493734) (lf 16443613413) (lf 16443613413)) (lf 3326247)) (node (node (lf 161631833489447) (lf 8855337970971087274030) (lf 161631833489447) (lf 161631833489447)) (node (lf 1679437) (lf 1157559260223012968) (lf 1679437) (lf 1679437)) (node (lf 7584194665) (lf 1062958370959016006) (lf 7584194665) (lf 7584194665)) (lf 3473761)) (node (node (lf 104465350049934) (lf 8855365006862502707272) (lf 104465350049934) (lf 104465350049934)) (node (lf 6107619411) (lf 91262820859916) (lf 6107619411) (lf 6107619411)) (lf 9372063017957968363734) (lf 8043492064049366286352)) (node (node (lf 12416639145) (lf 137449758998536) (lf 12416639145) (lf 12416639145)) (node (lf 6241869909) (lf 747682203894595610) (lf 6241869909) (lf 6241869909)) (lf 140204578889951) (lf 9372026939125384740892)))) (node (node (node (node (lf 43433863553039) (lf 9371783745845017919518) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451705696443) (lf 141296774184974) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376054815) (lf 9002902905366661087258) (lf 6376054815) (lf 6376054815)) (lf 3416479)) (node (node (lf 120407194837147) (lf 9298239969427482083368) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630279) (lf 111059332055090) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 127550328700978) (lf 136904835915945) (lf 136904835915945)) (lf 3391803)) (node (node (lf 89464347826477860678582280) (lf 9371927869829187059758) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 52232104534087) (lf 1062934181702746120) (lf 52232104534087) (lf 52232104534087)) (lf 16577896691) (lf 3260783)) (node (node (lf 32439284441139) (lf 9150666036628746534988) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 127550328815628) (lf 65426781003847) (lf 65426781003847)) (lf 69827377979483) (lf 9297915701458217795608))) (node (node (node (lf 44531361898509) (lf 9371909846634584522782) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107373) (lf 1157536165243994138) (lf 12685107373) (lf 12685107373)) (node (lf 729169) (lf 91264968343588) (lf 729169) (lf 729169)) (lf 3326223)) (node (node (lf 1302559) (lf 8855355984270085161004) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 141303082745924) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930637) (lf 1107996566926999602) (lf 68727060930637) (lf 68727060930637)) (lf 3342661)) (node (node (lf 7315267629) (lf 9371864823832450269238) (lf 7315267629) (lf 7315267629)) (node (lf 936862535504150670) (lf 134148203626504) (lf 936862535504150670) (lf 936862535504150670)) (lf 136905641074869) (lf 3375481)) (node (node (lf 11363464596172608782372) (lf 9298122900026426048596) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8120901705) (lf 78069889384462) (lf 8120901705) (lf 8120901705)) (lf 9372081034555501134010) (lf 9297915703657241051164))) (node (node (node (lf 14295474329) (lf 9297942731852075089960) (lf 14295474329) (lf 14295474329)) (node (lf 12819325103) (lf 8657600548) (lf 12819325103) (lf 12819325103)) (node (lf 1712289) (lf 108857154650148) (lf 1712289) (lf 1712289)) (lf 3440927)) (node (node (lf 1319069) (lf 7896026214343152943150) (lf 1319069) (lf 1319069)) (node (lf 1486237360290627659) (lf 1157554860163170378) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8855504637150434525356) (lf 1126035154961088562) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3293523)) (node (node (lf 3154436111) (lf 9371873833230728282170) (lf 3154436111) (lf 3154436111)) (node (lf 16174948559) (lf 1062927584632881164) (lf 16174948559) (lf 16174948559)) (lf 69826975031351) (lf 3441021)) (node (node (lf 1107989974287311014) (lf 17247076360) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 104576584825608357357961242) (lf 1098956382189273102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067180221) (lf 8043699236229295472668))) (node (node (node (lf 1253401) (lf 9298077839840896450600) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 141298384797734) (lf 1564833) (lf 1564833)) (node (lf 15638257831) (lf 1062940778772709414) (lf 15638257831) (lf 15638257831)) (lf 3195179)) (node (node (lf 127005875314855) (lf 9298077843139431333934) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 1157560360003092588) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057856721) (lf 1044946171204354122) (lf 132507057856721) (lf 132507057856721)) (lf 3162467)) (node (node (lf 7583703087) (lf 9150539933640156676168) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 108856349179916) (lf 1744981) (lf 1744981)) (lf 9372063017957162926262) (lf 8855193839290336739344)) (node (node (lf 16711622837) (lf 10804936716) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 8707610884998695272474) (lf 8389369941) (lf 8389369941)) (lf 1153061709118423230) (lf 7600815249972386922526))))) (node (node (node (node (node (lf 40134926082057) (lf 6862963501421172195358) (lf 40134926082057) (lf 40134926082057)) (node (lf 8254890043) (lf 141300800765964) (lf 8254890043) (lf 8254890043)) (node (lf 14832853205) (lf 84667898675226) (lf 14832853205) (lf 14832853205)) (lf 1056889)) (node (node (lf 1269787) (lf 9298086847040151207976) (lf 1269787) (lf 1269787)) (node (lf 1515697) (lf 1157552658723962918) (lf 1515697) (lf 1515697)) (node (lf 1908841) (lf 1044926379994939430) (lf 1908841) (lf 1908841)) (lf 3227955)) (node (node (lf 126456052433063) (lf 9298086850338686091310) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928551661581) (lf 1157562559697469558) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 9076861044835752968266) (lf 1990771) (lf 1990771)) (lf 3342691)) (node (node (lf 7583703057) (lf 9371927884122838220872) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045637) (lf 134148203626508) (lf 64327672045637) (lf 64327672045637)) (lf 113643749955258445950812216) (lf 8043681215233716191248))) (node (node (node (lf 1216014783430770703) (lf 9298077834343338311710) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094124085) (lf 1157554856136638478) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 1062934181703204890) (lf 14967070927) (lf 14967070927)) (lf 3178761)) (node (node (lf 981886983952629915) (lf 8855220876281263800364) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 179226167328839) (lf 141303082745906) (lf 179226167328839) (lf 179226167328839)) (node (lf 136904835670185) (lf 909835981346619442) (lf 136904835670185) (lf 136904835670185)) (lf 3408193)) (node (node (lf 127555161366694) (lf 9372080992216517935150) (lf 127555161366694) (lf 127555161366694)) (node (lf 5302214671) (lf 5503221768) (lf 5302214671) (lf 5302214671)) (lf 66528306159669) (lf 3441009)) (node (node (lf 7717953587) (lf 8855392031758801862734) (lf 7717953587) (lf 7717953587)) (node (lf 16577667287) (lf 693632411296284686) (lf 16577667287) (lf 16577667287)) (lf 69827243696219) (lf 6346391615862070296604))) (node (node (node (lf 96767761850510) (lf 9298239963929923944478) (lf 96767761850510) (lf 96767761850510)) (node (lf 1564735) (lf 1157552657918656538) (lf 1564735) (lf 1564735)) (node (lf 1827025) (lf 111055640870948) (lf 1827025) (lf 1827025)) (lf 3408153)) (node (node (lf 10551960982613844549646) (lf 9298086849239174463532) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 99135754527527676485877828) (lf 108857154650145) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1639378441600868396) (lf 135247849734194) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3342663)) (node (node (lf 7315234829) (lf 9371900852629469298742) (lf 7315234829) (lf 7315234829)) (node (lf 5436465229) (lf 108857154650120) (lf 5436465229) (lf 5436465229)) (lf 9150688575524852891828) (lf 3506553)) (node (node (lf 31339772796967) (lf 9150666042126304673878) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 1062927584633176078) (lf 14564384921) (lf 14564384921)) (lf 2072701) (lf 7895990175650529263644))) (node (node (node (lf 1745077) (lf 9150404808059149271080) (lf 1745077) (lf 1745077)) (node (lf 12819226783) (lf 10805198884) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 129749620506660) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 1315079681447624741) (lf 7600896323561772761134) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 129206509478091) (lf 129753177489490) (lf 129206509478091) (lf 129206509478091)) (node (lf 8523751471) (lf 129749620506692) (lf 8523751471) (lf 8523751471)) (lf 3424599)) (node (node (lf 3154436111) (lf 9371927876426256826426) (lf 3154436111) (lf 3154436111)) (node (lf 16174948553) (lf 84667898478604) (lf 16174948553) (lf 16174948553)) (lf 140204444672231) (lf 3383707)) (node (node (lf 3825639465) (lf 10805198856) (lf 3825639465) (lf 3825639465)) (node (lf 138003407790235) (lf 84666959036442) (lf 138003407790235) (lf 138003407790235)) (lf 8523833463) (lf 9371900838335818137628)))) (node (node (node (node (lf 42333143965709) (lf 8043591150937750011934) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959840795) (lf 141303082745868) (lf 3959840795) (lf 3959840795)) (node (lf 14832738461) (lf 1107970178647736346) (lf 14832738461) (lf 14832738461)) (lf 2105593)) (node (node (lf 3959660571) (lf 9298113868637915480104) (lf 3959660571) (lf 3959660571)) (node (lf 2105521) (lf 10805084210) (lf 2105521) (lf 2105521)) (node (lf 66527500509225) (lf 1044926379995054118) (lf 66527500509225) (lf 66527500509225)) (lf 3424565)) (node (node (lf 57727112241189) (lf 9371900848231422787630) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298815690) (lf 5503025160) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7852679219) (lf 1126027458379579474) (lf 7852679219) (lf 7852679219)) (lf 3342697)) (node (node (lf 16174686383) (lf 9372081006510169096264) (lf 16174686383) (lf 16174686383)) (node (lf 16443482325) (lf 5503483916) (lf 16443482325) (lf 16443482325)) (lf 136905775554777) (lf 9371927853336512643088))) (node (node (node (lf 113260302041231) (lf 9371873817837565493278) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094074925) (lf 1157516374034399258) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 8707908122574102265882) (lf 17114587351) (lf 17114587351)) (lf 3178765)) (node (node (lf 51129237069837) (lf 8855256905078282829868) (lf 51129237069837) (lf 51129237069837)) (node (lf 127008023109831) (lf 108856349327393) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150634525732254580904) (lf 1098987168514752562) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522881)) (node (node (lf 163831125229612) (lf 9298239976024551850036) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912858300559) (lf 1044926379994693640) (lf 114912858300559) (lf 114912858300559)) (lf 68727597867061) (lf 3539313)) (node (node (lf 7718002739) (lf 8855419053356566134862) (lf 7718002739) (lf 7718002739)) (node (lf 5973401685) (lf 891790796242845710) (lf 5973401685) (lf 5973401685)) (lf 13946306041455445950522) (lf 7895918118056491204636))) (node (node (node (lf 114361021759633) (lf 6862972514117985091624) (lf 114361021759633) (lf 114361021759633)) (node (lf 4228309039) (lf 1157560354500165658) (lf 4228309039) (lf 4228309039)) (node (lf 1810641) (lf 134148203626532) (lf 1810641) (lf 1810641)) (lf 3375389)) (node (node (lf 8191210140627843104910) (lf 9298239971626505338924) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107668906183) (lf 1157552660871446598) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091597) (lf 1108013059601662002) (lf 139104396091597) (lf 139104396091597)) (lf 3162443)) (node (node (lf 129754989985965) (lf 9372080996614564446262) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436448841) (lf 134148203888648) (lf 5436448841) (lf 5436448841)) (lf 69827109511283) (lf 3244411)) (node (node (lf 65425170161703) (lf 9150666044325327929434) (lf 65425170161703) (lf 65425170161703)) (node (lf 51133398278219) (lf 78070829056014) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672658419804) (lf 7600878299267658596380))) (node (node (node (lf 14429905049) (lf 9371783751342576058408) (lf 14429905049) (lf 14429905049)) (node (lf 516145) (lf 141303082745892) (lf 516145) (lf 516145)) (node (lf 133056612319460) (lf 1108015258624950308) (lf 133056612319460) (lf 133056612319460)) (lf 3211559)) (node (node (lf 1368103) (lf 9297996778346138517550) (lf 1368103) (lf 1368103)) (node (lf 128656686547147) (lf 141303753916498) (lf 128656686547147) (lf 128656686547147)) (node (lf 201218144714798) (lf 909835981883523142) (lf 201218144714798) (lf 201218144714798)) (lf 3375457)) (node (node (lf 96768768655502) (lf 9372062984415078187066) (lf 96768768655502) (lf 96768768655502)) (node (lf 63228026200147) (lf 5503221772) (lf 63228026200147) (lf 63228026200147)) (lf 136905775440055) (lf 3539327)) (node (node (lf 8120639529) (lf 141303082745864) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029609626) (lf 1062934181702828058) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8523800671) (lf 9150566931048665137180)))) (node (node (node (node (lf 1207006484530167821) (lf 9297978755151535980574) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 138001394393243) (lf 141296773922830) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376087583) (lf 1107970178647883802) (lf 6376087583) (lf 6376087583)) (lf 3252619)) (node (node (lf 6107160603) (lf 9298122875837170237480) (lf 6107160603) (lf 6107160603)) (node (lf 178125984563269) (lf 141300532297778) (lf 178125984563269) (lf 178125984563269)) (node (lf 1621361843598065704) (lf 108856349327410) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3506487)) (node (node (lf 57727649128485) (lf 9371909855430677545006) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 78070828613640) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 1108019656671526994) (lf 8255332435) (lf 8255332435)) (lf 3342701)) (node (node (lf 11879653521) (lf 8855401037858544992332) (lf 11879653521) (lf 11879653521)) (node (lf 65426915254355) (lf 111056177938444) (lf 65426915254355) (lf 65426915254355)) (lf 9445854496202495295672) (lf 8043483061248158040088))) (node (node (node (lf 1187857) (lf 8043744273325080887326) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 141297579343898) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 91262820859940) (lf 778333) (lf 778333)) (lf 3211535)) (node (node (lf 12684861595) (lf 9371783753541599313964) (lf 12684861595) (lf 12684861595)) (node (lf 126458200178887) (lf 8657715268) (lf 126458200178887) (lf 126458200178887)) (node (lf 15906726091) (lf 1044946171204288562) (lf 15906726091) (lf 15906726091)) (lf 3227973)) (node (node (lf 19998916654) (lf 8855337975369133785142) (lf 19998916654) (lf 19998916654)) (node (lf 122609439694991) (lf 5503336456) (lf 122609439694991) (lf 122609439694991)) (lf 13724936101522781667380) (lf 3211639)) (node (node (lf 33538661834789) (lf 9298239990318203011150) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973385289) (lf 747675606824828942) (lf 5973385289) (lf 5973385289)) (lf 140204713140459) (lf 7600815248872875294748))) (node (node (node (lf 150638596341786) (lf 7895990182247599030312) (lf 150638596341786) (lf 150638596341786)) (node (lf 8523341871) (lf 17247387684) (lf 8523341871) (lf 8523341871)) (node (lf 2105561) (lf 5503483940) (lf 2105561) (lf 2105561)) (lf 3522845)) (node (node (lf 270361) (lf 6863008546213539004462) (lf 270361) (lf 270361)) (node (lf 127557846040777) (lf 1157562556476244038) (lf 127557846040777) (lf 127557846040777)) (node (lf 139104127393965) (lf 1126029657402867762) (lf 139104127393965) (lf 139104127393965)) (lf 3342667)) (node (node (lf 1433647) (lf 8043708259921224646714) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 78068681129996) (lf 7583965201) (lf 7583965201)) (lf 66528440148023) (lf 3375485)) (node (node (lf 12819292327) (lf 9372081028500401651824) (lf 12819292327) (lf 12819292327)) (node (lf 67626072694859) (lf 9076707889463073259534) (lf 67626072694859) (lf 67626072694859)) (lf 139105067245805) (lf 8043618171436002656284))) (node (node (node (lf 117659959279768) (lf 9298059825442386935848) (lf 117659959279768) (lf 117659959279768)) (node (lf 1564861) (lf 141304022384676) (lf 1564861) (lf 1564861)) (node (lf 134156258181349) (lf 909818389160411174) (lf 134156258181349) (lf 134156258181349)) (lf 3506473)) (node (node (lf 161631833538599) (lf 9150485876150976970798) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535388921925) (lf 1157560359734657128) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194641) (lf 1098987168514850886) (lf 7584194641) (lf 7584194641)) (lf 3490145)) (node (node (lf 1450033) (lf 9298086864632337252424) (lf 1450033) (lf 1450033)) (node (lf 7718232147) (lf 91264968343564) (lf 7718232147) (lf 7718232147)) (lf 9372063017957968363702) (lf 6420223621556246741008)) (node (node (lf 12416639129) (lf 2416189452) (lf 12416639129) (lf 12416639129)) (node (lf 6241869901) (lf 747682205102555162) (lf 6241869901) (lf 6241869901)) (lf 140204578889919) (lf 9372080982320913285148)))) (node (node (node (node (lf 43433863667727) (lf 7896107270340352737310) (lf 43433863667727) (lf 43433863667727)) (node (lf 1126004373065261210) (lf 1157533965415399438) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523604047) (lf 9076689881661633511450) (lf 8523604047) (lf 8523604047)) (lf 3449251)) (node (node (lf 120409073885339) (lf 9372026945722454507560) (lf 120409073885339) (lf 120409073885339)) (node (lf 47834058006599) (lf 141300800766002) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474212521) (lf 129749620391986) (lf 128108474212521) (lf 128108474212521)) (lf 3440955)) (node (node (lf 128104984289447) (lf 9150666020136072118318) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302214727) (lf 1125984577425457160) (lf 5302214727) (lf 5302214727)) (lf 16846332147) (lf 3285391)) (node (node (lf 3691421747) (lf 9298239989218691383372) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315822162) (lf 129749620506636) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 69827377979451) (lf 7527046284777389129752))) (node (node (node (lf 26939175854089) (lf 8855419026968287068190) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107357) (lf 84667898535962) (lf 12685107357) (lf 12685107357)) (node (lf 729121) (lf 1044926379994693668) (lf 729121) (lf 729121)) (lf 3440913)) (node (node (lf 34636696870927) (lf 9150503889449974857772) (lf 34636696870927) (lf 34636696870927)) (node (lf 57729259987013) (lf 141303619682372) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930605) (lf 1126010965704917042) (lf 68727060930605) (lf 68727060930605)) (lf 3162439)) (node (node (lf 4094009381) (lf 7822347328837284118582) (lf 4094009381) (lf 4094009381)) (node (lf 999913480378728590) (lf 135247849472008) (lf 999913480378728590) (lf 999913480378728590)) (lf 134705544077493) (lf 3408249)) (node (node (lf 11363716799950966136882) (lf 9150666041026793046100) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5973286937) (lf 891790796242960398) (lf 5973286937) (lf 5973286937)) (lf 9372081034555501002938) (lf 9371702679952213475356))) (node (node (node (lf 14295670937) (lf 9371729708147047514152) (lf 14295670937) (lf 14295670937)) (node (lf 12819325087) (lf 17247535140) (lf 12819325087) (lf 12819325087)) (node (lf 9445732885817342951584) (lf 111056177938468) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3490079)) (node (node (lf 1319065) (lf 8855256906177794457646) (lf 1319065) (lf 1319065)) (node (lf 181424653697099) (lf 1157559258209747018) (lf 181424653697099) (lf 181424653697099)) (node (lf 9298240007368015970476) (lf 108857154650180) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3424597)) (node (node (lf 385063) (lf 8043735281518988918842) (lf 385063) (lf 385063)) (node (lf 14027448465) (lf 84664811470860) (lf 14027448465) (lf 14027448465)) (lf 13798732086666477846614) (lf 3473789)) (node (node (lf 3825655861) (lf 141298384551944) (lf 3825655861) (lf 3825655861)) (node (lf 121510733373595) (lf 1107963581578231822) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513900345000124) (lf 7896134290838605381660))) (node (node (node (lf 1261056277933719577) (lf 7822347321140702724136) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 2105535) (lf 1157533967026012198) (lf 2105535) (lf 2105535)) (node (lf 16577781959) (lf 1098969576328544294) (lf 16577781959) (lf 16577781959)) (lf 3244331)) (node (node (lf 127005875364007) (lf 7896134300734210031662) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625469003) (lf 1157562559026380908) (lf 59929625469003) (lf 59929625469003)) (node (lf 132507057856689) (lf 1062960569982271562) (lf 132507057856689) (lf 132507057856689)) (lf 3195235)) (node (node (lf 3288703017) (lf 8855401035659521736776) (lf 3288703017) (lf 3288703017)) (node (lf 48933972369477) (lf 111055640870924) (lf 48933972369477) (lf 48933972369477)) (lf 2039929) (lf 9297942718657935556624)) (node (node (lf 12416524441) (lf 8657453068) (lf 12416524441) (lf 12416524441)) (node (lf 6241820701) (lf 9076545766473557393434) (lf 6241820701) (lf 6241820701)) (lf 1153061708849987774) (lf 7895963155152276619294))))))
set_option maxRecDepth 524288 in
private def p23764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1902375c6250dd519663b3865890f3053426d46138cc6184c37ec6fd08c11cde3a6873689c7183c30583ab0ae9039646186110c1e1834305845b08ae1144224828f051603941698af31c0638144c5898d09c611d426c84b5096e04ac43c83e9091637644c344e388ae116c16984e315e60a3c145812b13dd381636482c51c09380e0728af308ae116c16986110c1e182c147828b13c22ac455d82c313162634245812b10f12bce22b845b05a6184430784731c0212c2271c6110c1a182c4c784bd13150396271847308f6184430784ab09520ae40728af28f431844306860b1c0638244eb40e582121844307860d09be1e8426c8139036611b42a0837d1c2e295c0728a909c2f3784072805514d5378602a8ab881cb03946f0829895e7230c5798dc689c7230c2718e1313de2bce57984bd1c0d2bce308860d0c16275c2598e0293df116c22b82d70c22183c30589ef15e627544c58e15891e227a709c28f051604aa708c14d09bd27be22d845705ae183c3058af3157a27bc1628e0d1319383e56082fb15c1383624588789c1700144f64e098982234a703c60d0c1618444eb845b05220a3c142804f02aa1e5446980110982283a701c6110c16380a702c2c1159d380e25e84c311a13806308860f08b6115c147828b02460b4c23e84a89bff192c03f4dfd83b615e26fdcaa900aa2baa6fcc55108c137de14b89a19bc203aa461c28f0c16138c30689a50c2226841428155118612fc6e74df59a7e11826f9c1cd00b537c65728055154935865528051148d278e2de8af8929b11846b082de927b0a5c49dcde101d11e86308860f0c1a11d42a1846d09b11ca6310872889c71834308878309bf138c23284de8f070a3c393c285029912ce1478285029d12c6259846309611b264f189e1057e27b22a5c72b0d9115162a584670a8919e6147828b0249187e312867880b7016c3058611129618344a7861f127a12f46e3461f80b6116c2288314887b0a6402ecd4d0d7d016e49d84bb0c16183c4a68611129618344a7860108ae114402d843b087a0ee41e089470f420e44291805d0faa08e42ea87590c3a37a43928783030e13ea02dc60d0c16183c4a6894f08ae114402d85230a5a0e444a3405b927612ec305860f129a18444a5860d129e180422d8291051e016c3ea8405047237c42ea82730eb2187439284fb06ae013c3c1405b8c2224ec25d860b0c1e25344a5860100b6162c3a0861f0e4e37a43c18929830e0d5c27d42338466175202dc1f103d61e8402d89289be308e4202858b0baa37be39f8ded8eb61d626f5cd2f026937a622d8291051e013a6f3c29b1bcb1af433580ec9bc7362407a4de18cd2377e37686ba8c9b18943264ddb88b6376a6eec28f051611bc24181249277182c307894d0c22252c244893b08b6121c6edc45705ad376657c8adb07ae2b926ebcaa504222be26eac0930b4a29426e9cb0304222aa26e8c2970d671184359874b0df9373e507814114dd37360af8a889b970c7c56b4dc9843a02aa6e3cae91b8b01545534dc3819202926aec2fd1ab9370607980090cda189e3a586269b0319d46c082a49b7f182c218845e9b7b11042f987650ddd28065008a030525141630885049b771a9c13a4d2d88c234b4099457d89ea13ba2bcc57908d615f2435c6250df5213622086510eb61bc212bc86b04ae21326dcc0dd081e02ea37bc6230dee11023b2c7670ec91a363ad868c94b7297c52d82929b6f12d42704db5894e165a6d9c4b509b936c6121814c94eb29d453b82928d1f1d0c3474daf8a4211ba6d6c47108dd36ae25a846e9b53096c10d4d5985be356409a4da78642337a3a9c6ed0ea535be2308d6f01e5369669286d09b47009c338c6710c731ce431c469b8ece1a6a6d0c75b0ca1367e13a87290e561aaa6cec6050c12131a6cdc7390e9d366622086e90ece1bba372c7670dc9365e33d87118e961c426cacd5905c1364e308860d0c1626ec27389b69b2318346a388fc9a7735f415146c58dda1b1230bc6171a75363e0ae81369b1b03cc6c5c0eb1b1335943364d7b8c22183c6bd461b8c361a0a6c3c683052e186c35e4d8585c6356409b4d539aa60a8a6c1c61b0ce9360630d86c68c6f1d3431b4d7f8642352a6bec6c50dda19ca4a4c6110c1e123424789489af7123424789c69a97352c23046d38e721b4a335c61b0cd535e60768d779aca19ea690cd211546014c51b46dd8dda1b726bac011141d1b6e38f86da9ae7057c0994d7188c235be337874d0dfd348602a8d209adb043c0754d6b82ce03da6b4c51b15dd359e18f8ad49acb1d2c331462f8e9618ba6b1c61905c1358669586d29abf15744924d4b8e0a355c1714d478c2218346a58d469abb0b846adcd4f052d35663408d578dda1b52691ca63021e2b6a30cc6d508c21864382461582be18546914d55863e0b8c1538d539a7a1b426a8c2e10536353e3678d4d8e961aca6a5c6110c1a130426189209a93145454f4d47915212f445346158cfa185433780f29a8b0bec14d4d43828603b26a0c461054e34fe37f8d3d8e9a1b0269dc67f026934e62308d2d026d34de39c867e9a5334a409b4d358c2e34ce38084609a63348c697c4611a5b19fc695c7390e0134a607b8d278cfa34963a6866e9a47057c09b4d2180a2291268fc15f150903e607c81249a3b116c22b82a905a1) (q (ReplayFast.packedGroup 6 0xc4c27a8af908fa11e40b68b07120a242448085530aaa026447f88d900e2202a189c6110c1a13bc3d089b70e32130c3a6867d026509b60ab828504fe088423484630c221834189826d09b2136c17a8db90f910c4e228844907de2b8c51e821302be012c540893b12ad09b6228844907de0a1413f82210c22116c2598313123a057c0258957067624ec1368a2f130f0f6c4b049578c1a182c4ab895d0b3a256a48ec611025a084c0af8a49145e11f4241893b018628ec18f88c4862712cc0af8a8d090624ec6e58312914f182c01e891d0b4a23c2452c8a709ca22924bac2df0daa1bb4340896b82ca04ca49dc45b0892120c19d493191d2167447748e1857e0a5a469cd9502691f2609c80410daa1bb434088d280830b64228844907de0b8416f8041009713ac274803a8083184402584e511d61f242d5804091a702ec09a48d18bce2b82189ca1508d2118c308860d08b6114426d831315fe0c0443748bb88c234fc151486f9186184430689910fe7139445d84bf13251f6e479897909ce25d23e6c48302d9020e06a81ed01051e963048185091a13ea3d0c4ef05be1c866ab87208f2b10a42ff4793885e0eb23c1c8e11abe244a026c36b033601323acc3610812117a39fc60d03fa14ec2c947278472174a21ac471086a09ac2ff85fd0dd7148423c8daa8d9b11044c380c68cc303141ee86eb0cc102d606c800f080602d2320c1f107820b56220864100fd039629085bc807b1834305829108b60a3c142804f0f2a03940a6860b0c1a269446980110079039622d828f0522013c072860d0c22115c228828504fe0c4418a84b705aa0cd4018816d09060acc16b847110f10b56305860d08b60a3c148804f05aa1e5234ccd8101e9195649d829881cb1a6450e80e514521834305845708a2195451146a7829a0c4426f46998d32183430580e50522116c22b8451051e01343ca8039072227145018a110706282a34cc9e101ca27c4306860b08ae11444f5865587220e0c4e242d588ae116c16986110c1e1834305845105aa12c47008471062a381c4d246438c861ac4366408181ae0202328c51d08e611e4237464788b6112419f42d580761834305845b08ae0a3c145812b05aa228c6ec898e81cb1e0c32380e4807b1844306803d1185191e22d845106220c5425b809c8c3b101411c85d501621d84139c6f90ca909be23d82d684db1844306846308d2120c23d84db150e13d4544406180c21fcc3ed80990f650186030881d011a259a061c4f5148d02ee05d8213041e2ab205dca51042228da04ec6110c1a01be23a84da80d7367c27d40678076183c305896f091621ba030c09301162112025c60b00961f3202fc2130269012e306860b124e24746ea88f08083024c528403f950e2bdc0e68aa48077010401d803f142100ee305861100761fd4307860d00c2018c2a2403f807e182c308845b051e0a44027879300821144142803b0fea02ec22b89f1007228a402587a50006262c188831505a612dc19a82f3013a00ba025c60b0c2200ec02c87f48083182c308803b0fea18344eb860f13aa14b42978e08807f182c308845b051e0a4402787930e4e230c308860d0c16234426f87a11ae900f626f87a1141d00ee306860b0c22275c202803b0c3a180430789d50eb200f425d8233126208e42ea852d00ce270a01ec03b0c3a194401e803f0c161844142828f02aa051c468403f8c161844142828f02aa373c468403d8c16184430689d70472101406a80b48077182c30880d50c1e2754323803b0f4a0f040f8807e8077182c308845b05220a3c01d804f0f2500ee305860f0c22275401d89cb07661bc432d860d13ae101406a8601007e09b40f2805b00d6212420e8441018e010401e89dc807f1cfc30586110c1e275401d89cb076600fc37886a70cb618344eb8239080a0354300828504fe09d434c85870aae016c0358849083a0934220896b0436021c70580c30082277201fc6110c1609cc0c1889f0c16183c30889d50c021a6401f858a8077182c308803b12621cfc353860d13ae08e406a860f13aa180422d8291051e01b4037884900b6079412882750d32017c02789c30f260ee40c1858b113e00fe2438e1280771a9c32d86470c1a182c30889d70472035430789d50c02116c148828f03d637fc3d28ddb08720ecc4e5806d00de212402d825104ea031c00c804b0f2600fc308860b04de00ec063806d109100fe30586110c1e27546ed83b3139610e43238dff0f4a07ac353865b0c1a275c11c80d50c0201b4037884900b6094413a80c7007e2772705c6f10cb61834305861113ae101406a860f13aa180422d8291051e155c02d806b1092107422080c3003200f402587929bb7182c307861113aa07ac30689d70a5e180439f858b090e182c307861113aa0a3c1458ddb025627ba6ffc1eb01aa0f0403f46498e861922354c6a904e9188e06b87470c4637fa704c9c300ca24c2370c6230dc11a66306860b0c22275c30789d50a5a14bc4e1805f1261189631286988d271d9c349464b8df2192a701c17d09f529f653e8e03057e38160af8a869c07057c53f4a7d82be29f26ecc48d1c152bce567831f15b52ac60ed8576846714bc11946c99c0a1b2455882c3157527be308860b13de122470a49ef8c22182c706898a930f196437746418c921d0c37946218c42) (ReplayFast.packedGroup 6 0xfbe142827f043a088430583ef090219fc36080ff0c8e28ac50d88a70bce0844478464788ae112432346c184420fbc24084570892235c427828f04fe05c43608a2a91af0884142827f043a0fbc33f848108ae112442788a788b611241a08a1b04221d52427c3ad0ae519fe2408457089228b4323c3ad0c8d15ce064807a87df0a1413f821d04421844305845b08920a3c0b6867f07de213c2b9864714320d0450d815f04222372427c03f04420a1413f821d051e05b433f83ef08f237c4308860f114e235c47688eb091619e442748d788d2118c308860d04da084446b859f1242246c27284f5120e2a9c17284d891af183c305845b08ae00ec492848911c9229e110828504fe08740af898714310fbe01f8221050a09fc10e828f02da19fc14581dd114e1b04555821107de239a360c45708921b02453c27f051e05b4142821d044200fc48c815f0bce286453d88d7042224dc17280fa8cff28b4480867f114d239616888fa914f115c224828b04fe077458386c1875a016a33fc9870ae6191e06480a300b201d2110c6470cfe120405d83131a7219fc32380bb09061b04142827f0442184430684510892229c27389690b3a0fb44b048a7890e183c305845b08ae00ec4b78489114d215e489885709162442453c2d112a519fe360828f04fe05b4243828504421844307828b017619fc47688eb09160494427475580961844305895909ce2572360c6c108fa3582341c6830b661a8c3aa46c1850a09fc11086110c1e182c147816d11ca11e423f8af9148e38145438acf042604dc45388f111d619f40e284e50e9a15e4360880c91cb0a3c13f816d050a088401f80bb0c8e24dc1f7867f82be19fa46bc03b007a11a423186110c1a136446184bd1b990fbe13f828b03ba11a423186110c1a182c47888ef11d6235c2ce88e905ca136447284bd07dd24de30588e71232179c025895c91cf184430588dd91ce23c427288ea8e071c0c23042918522116c147804f005d155e308860f0aae252449b848b1271229e57c8a47042634a2433caad00aa2bc233fca2f00a229ea323ca5100a22ab22abc6110c1e2194433848910c101066b880f4807f010423484630c22183401f8a2115c6155c23e848112762b6c57085110bce00ec27a8add09b604e446e84610e021ce433f88a70261155e308860f051e09fc0b68a8102be155c23c847f15b619e43e68d2310a22164244885a8aaf2a040af828f04fe05b4571860f0c162b842f3803b124a155c23d897915b5155e22d84490aad00fe020845b08920a3c13f803f08f2120423f816d0676019c323498b8c1a182c48489070b3e16746c248859106221424488709143183c30589ef114124060af8a8c8c8f0a3c13f816d0c2218343058a2d144a286450f815f063e242448389030b3e12ce27a84b3144d00fe0208647007e240407f898a931f179c278498b850a09fc10e89878192028c498c05900e5240649d806680b7183c305805a91e7184430789051206122447948dd82ae019a3c1c9ad09ce26a201fc0410c8e116c224828f04fe05b401f847b0aaf0cec033405b8f06016c2aa855311b9016e305860f0f06016c2ab891680cf032401a403f9202019c01f8931051e09fc0b6860f0c16179c01d892512f3122c33c885e92630a3c13f816d1202019c01f86110c160a2c142827f043a0774555821111e223ac46b84e509ea12cc1f7403f95ee179c01f491d8da213c438cc74d0e3100fe145827f03ba00fc02d40679232381413f8901050a087433c815f14f6179c10880669233057c5454901951a057c48046478c1e182c22d8457051e09fc5168647145605c42f3803b1232057c0258a19137211f42418a2509120b444bc4919807611ac23484630c1e182c4928909063e287c23d8a250916377442f489589122252480ca8d160e2ab40e6851511bf35c407b48d18e0e118237fc6ff08c1229e1088a9e901b0e4c153480b93a6227424789888f9b116c22b82d0896711a423186110c1a136426d82f5027235621f7ca8915fa073455343138a221464555426d8b56169401e40fb819202aa061c5a90b4600f2020c26d008102664ab89b30b3e26c2020c45108920fbc142827f044218340208ae3147a084c04c8adb018624c445340c3851e09fc0b680fb090223440334099851e09fc23e847902da12cc5704041850a09fc110846908c61844306828f0132030c26c84db05ea36e409c81330d021bb436a82df05c201041ed816d063e120c51d40c38132114422483ef050a09fc1108611051e030c23d848308fe05b445385e715fa2bdc52784f50426261a061c09908a211241f7828504fe088422d833b018604dc4ab867f0e721c0418984608f930c7c56843138c160a3c13f85111ace12040b688e90b4e23c2061c28504fe08841478213149228ec18f8313018611f423c816d149e12ce2f388a681330a1413f822108d2118c308860d051e026457f84d909b60bd46dc813902661a0437686d505be01043e68dca81330a1413f82210c220a3c04c81370d021bb436a84b308f6120c57c816d09ea23aa259c6110c1a116c224833b1b96256c4ac84bd05bd0266528845108920fbc308860f051e09fc259847b090611fc57c816d160e13d448c803b123e02642a98555101a244403888de8967183c305845b08920a3c13f833b1b96))) (q (ReplayFast.packedGroup 6 0x162630385888167035405940b181aa02c22f9c6030be5161e30385868087036402144fb8c1213ea03fc0d700fd174630285d08bab18142ea45cf8c0a173a2e9c6050ba5195e35886568d471be4365465f8df2197a344c6a30d1118d635186348c5b1a8c31646338dda18ca315c6ed0c551b6639586d88dcf1d0c37346df8e861b7a34ac7430d291a763ad869c80af1d9c02b46e98ece1ba2384c71f0e651c1639c87128c631ce431846fb8e9a1c2a314c74d0c511bd63a587308de71d2c38444618e0a1182220c6fb08811bc637a84408ddf1bcc22046ad8de21102355c6ef088109d635682748c8b1aac13a40578c8a015a062c0d30189011606c8044818f034c0634489897212221a9c3530f491e563058794910b182449444e3807e138a435c04b1b25013e070804e80930384024404781c2011a281c6110a05140630885008bc718342f145978c1e165a2ffc60b0bfd165630785948b27183c2c940cf81b6033a2fec60b0bf917ee30585fa8bf3182c2fc45e18c1a17822efc60d0bbd0136070804c848b09146dc46af84ea110443586ae90b7015461b485782861c1a352c275042a1a6c35248538d4a09d23e6c2750d621aba3a9c0c9005d1d4607d8be88e37043c07a434386861c6c66e851b1a351c6e28b8519198d0d0e28985150a22332219ec4611a561c6a0bac343088e0cf20b7c16f04f605d23a0c2fb052d1cee2388473112a2b42383c61301d11b56307860b1bf91aee2dd83cd1a9519e62d987530da919d628b866f8a322a8a21ec43d0545191e02e829681cb183430580e48133255c13680988c7b2b6402a8a9e8c77172457a40998c1a182c04c45578bce00ea244c60d0c160f9c29085ba890b0afc1ccc3830531039e0dc80e6872b1a8c31e42af9b4603da156c6ed0c75072e37686bb0535016e02d867e838f16042b1405b80b60aba0b9c71f0e7503f638f875080b715742ab403f807e03f4241847b0cf100fe01f80fd0906059400c827f051e05cc23f847b08d20ab402d8af7090a0c9c57082f303960e6202dc0fd08f6120c23f803f003209fc1478173038e0594156805b0c1e182c5438a8b090a12241ca4399807e03f42418165003209fc147817308fe11ec22d84570732016c57b82d704411216308860f10a62414245890280b70ab401f80fd090605940e38393003209fc14781730c1e182c02d81c51ad619d43518707090a12246fc892489131844307855309ca247a242c60f0c1624242a989048733183c3058a8715162a342f3839580762494245885e855b00fc07e848302ca071c1c9801904fe0a3c0b9847f08f611ac234860d0c160c5c1558221150e2bdc02d81c501ee19d433786a30e9a1c8c33e84f11b1e179c10289e28523015455541c781fa120c147847b051604940e341cb87ce34820e3c03f01fa120c0b2801904fe0a3c0b9847b038e0ab41ca41c7807e0064241827f051e05cc23f847b0516191c57b81dd00b503f601f801908ae1124147827f038e11f424083ad02e2072c472816505220ca456a805b01fa1f341104291807e071c24081cb02ca11f4472828f04fe00640b8844908b60d0422b82d111e5072e14781c704fe00fc00c817108ae112424083ad08b60d0414881cb01fa012c194805b15a9072e224845b007e00640e3834108ae12041d6828f04fe05c4148847d03961f3415741cb86522b3a0e3c1c7007e006413f828f02e611e43e68679072a071c23c86790f9a00fc0b381ca872b37c4110c60f0441072e00c827f051e05cc224845b068218443078a8710b61f6c33f81cb09ce215a0e5c6110c1e22120e3c03f0032183c305860108b6115c224828f051609fc1d681dd090a0d040b9848702ca016c56a8a8b15562bbc19488ff11b2242448283950732071c0e584890b1216643a085f30e861daa47bc21b11e30f9c2dd48ed80aa29ea472cacf15ee0e74572485b865229fa244c60d007e0574483860b12122c1c28b859f07df34bc6c7422184420fbc42d848910a10abe30782af11c923ae69e867c91cf050c09a48958b922b4a157c60f055e35ec44a48e5855e260424588728e03184c07645b18a16172423085b11b361c023edc6110c161f6a46ecd3b01ed1b0636086c291af1ce438d46638e96198c074474f8a22179c3a748a7897a230a450c6b30535226e15c8109096121661ed82e290af123c4da474f8b6634d43a747838c22183c4c289cf091e226a110c6110c1e0882360c7390e3613c2259c9b9120a139c4da42918c22182c3c188fe807f0a3c13f8291090205b423f84790c1611ac234860d007e16f410285bb08b61124142821b07ce0cec033845b08920cec3088a19144a287c510815f063e12cc48142af8c221b02148c2af0906182c23584690c1a00fc2dd85bd08b61124142827f04360f9c050833b0522215a157c60b08d611a4306803f0b7616f442b8859051e09fc0b6828b050a077410d80a1006a0abc2b948598c1611ac234860d0b7616f422b844905160a1413f81dd043602841d6807a90af288c02a8a1a90171844307860d1015213e36282a68d83224c6bd897e8cff183c305803b13de2284246898c8c8f1844307885687df122c24688f68443247c42c848f11e900fe110803f051e09fc1f7848308fe05b433f864704fe0a2c0ee8a191456286c2f38df28cff28b4323c33500cd) (q (ReplayFast.packedGroup 6 0x119c23a814d09be0b942dd8527140a29845698a8715ad149e2938af9141a29b45438af48aa305043834527851e0a2c142827f0aa22a2c2938a009517149c55f8ac3150f050428587068aa30a3c145828504fe296c293c2bf007e183c30582970d6a34f437d82a1092e0e4c2ba85270aa23742293c2970d7a19ac5398b011ba2149c0754a7d896e184430689df851e0a1443c422188b600fc22b82d10206277c1108e050d922142110c45708b60b4430882210cfe29f427388748c8f0afc32349ed80ba0a8a323c6470545277e01f810308ae116c16889df13d9294e308860d051e0a1417a8e1093db294c536815f0441277e54389ed021e277a543c10d02322a1a544c1f90b29033e01580ce94ff063c2804a7b82de29760b8818b0209033e13380ce94b313d4528c3970991293e2c08492948f0ae425641139a6634dc36988d70225291601a802f031b06340274a41873a0a9a51ecc131477014464d4a37873a2752517c31f05bd28b60af8d6e9457014c5e14a219bda36ea50fc0551751044e0898132943b073407a4a0b848606241494a09941628241494a1b948a290414949f7827234b24f8c3ad00e90f1e03983c7075927be5de82c1162927ae6cc83dc93c7071407a49e180a22e024eec0511785273e0288cc092ff0c8416f4959873a0a924abc35d05651d0616287409293015463f4911828e00521c5c147127106f61c586d682270b7c26084ee822306f4088811312223172391c61b0e45244618f89cb18ad044e0de8111022630f424184611bbe315c4ac89ca8227057c0de811108c2377c62b82fb1396044c18b8c6508f6255a481c47b056506f669986d302861c1469b8133139e0bec0b2815f026a08140888c85179e06f466f831f05c60f3407d8c9b041e304a2f2c2fb0bc923fe1318170837b120c0de47518b8616f413287948e4f07e42c9471380a2312230bc6170ccd1bd60a181bc8d4301445f5469f87260a92347c31711fd198620b86608bcb272c23083171bbe23fa2e0c2b90e250e5e38886fc822304441cb848b9a6611843698ddf12fd0f6623e83d8887f1184190884e87b304840e98104872f0bec088c11112350c8e18f894c839f01545d6411b80aa2daa088c111028634cc37e8d371aca04cc0ab81cf028611846ab8d330e0a34dc09986fd1aca1bfc37d811b087e03a4084848a8237050c09989cf05f6055c6ce8323073a0e5c1ec8aaf02363382245c4610286355c69987051a6e04cc4e78135040a055c37e8d650dfe1cdc69e8103020211a423581c5091627544a4443f82ae0f662418910873713d424a42ff823e040a17cc0b901490b2628f847308dd073e23e891083930ab434041bd9a66240c37e414580a604f602a8c028223044417c85c10b32057c08981bd00a61bfc2308d330e321cdc6ab8d370e0a0b8416f8133026e0f3409e8147028a081417f860909ca15940e681cf0392085434d89f710a506f61c9815f08c234cc21f8d571a6e0b8416f8137079a0f6418b8327040a0adc23d82c882230be42cc85c105f606f417d8a5914ba057c1cb839b02222c9214ac2b9052917060a186f105f3170461c82fb08c234cc6ab8d3705f117060a184611a66355c69b87050266273c17d89b08b7f0a5c2aac0150c6a1af229ac2b7056a13b618b82b90f4910fe0af84611aae0b7c18f84611a66355c69b82df05c204dc19383cd07b208143a88bae822713d437f84611a661c646ab8d370e0a13b41708137098a17941e682050b8e0b6a088c6ff1a6635bc6928d37022204cc0a281128717186c09942ff898a13b42e385e505b7170423685be85932fb407d8bb2837b057c6998d370266051409e813708c21b7402986fd0dea1bfc38c8d2505fe130426184ef059213b416d860306f601546b780f7042a07842aa86a10d3e1a6c370868f10a606f421f853507151bc66998d371ae5161608680e8880337d44ea43d382ca34b2191c3d306460b8a17cc2df05c20c5c19383cd07b21c9c5d542c982c617c4276411b89ea04d409984c70992092c0ac8401045a0be435786f10b0a152c248849302360b224eac31f054d273e16f84e90991056e693813282270bfc17c89cf01ee03d40ad81130d5d273e0e781c90d5d1c9e3938be293970bec4a649b9895a12a410083c50b2526ce10280fa9363015463949a9837203b24d2cd4f05bd263608a8d6e930f34cc0ae8d37026526160868d6e93030afc152497f85360dc41704979879a0b824b7c15d0265257616182a492b30c5c4abc2b305721d024a9c1c50212041210bc21704320a4a4a4c301172516d62da846e92770e0c14a49398072005249bc1431225122e2b285630bca16f407485c70916131a494c2c10549246e02a8c428e271c4c159491980aa3112489c11901d124460818905821203a20bec17d0d51240e69b8d650e992406319868091ff0acc15c829691e7041c0828157021223960998d7701d1236633486810e99225617d87a59ab60b7a3b3c6b70e0a132a3adc61b0e9b03a43a5c1330e87042439cc15702051cce02a8c7c8e63014c5fa472b8b8e13cc262472780ce03ec0ab871f840a04da389c31705bd1c2e18082de8df31ca4378466181a61982320c0d70c8110d630584348c3b035430e40838776020a376c6050e4d08ce30382328d97182470146b18c1e36d22c5c6070b15) (ReplayFast.packedGroup 6 0x23c43378396862713d45724221862623c44be82210a2e183c01f860b08ce15dc0e28a1511da284c5284a178e0a132250ac60f007e182c2338ab09427139c46f4221813a0a3c142814f044122d62e489be844323c42cc897d0c220a1413f8221097a167c10e88b48443119c01f860b0c1e0c4c2bb897d0c22183446784e71a8e076c110431391e225f4189889b0bce2b041838a12913700ec25e803c86270c4c308860f142a179c01e85c90c7611cc55f8a710dfa35946a680e911360a5a31dc03b09ea183c306863b157629b437e8d651a9a03b414d81b306fa151250ac313142118ee01d803d09ea18ea508c6fd14b21c4457b84cb08e6172458048f191e23482506ca0d0a2a35a2506caab0a262a8a478c8f110cd28166b88d6a91e3119c232860d0c1623c234cc10d0d31280e0e48026903b167440e49f98df60e6a4fbc301140925c6308860d12e212fc4b949df82062a024bec09d1b8d24ee04e828f05160a1413f8aff028629d2491cdcf0286051c4fc490b95c60bec561464f9216193a48fc307140d242e32c80c491ef0f5c57448f595ea34ca46ac03f062e0aca455c211026d1f6e306860b0fb512ce28584b290f3043c07947db8b7616f41e682051b091c7e01f82b28e1f1b0c15146db8a121182271c46709c51a9e08780e90b433624079455f9b061c3a299c47508dd06f60de82de89bf00fc147827f020a05b204ec09d0d4d0b4e69781308187030c2d08d8484430a3c13f816c813b14cc26f822105a622ac25b809d0abe18443068aad0a1e1bf46a686db08ce136457882f512751b6e26f8221013a14cc169855f1be2115c22d82d111562ab428786db0b022c1c23086c515ae00fc307860b0d3e15d236dc5230c1e115c228839115e20e0c4be4221813a1c7c11040e5850a09fc0724221896e1834305828504fe0884244c8f70b79088625b822102ae184430684670db50396072848904351b6e4fb84da89bf0274285855f0a660b4c11081570c22183436d84df05ea1bf46a682970fb623d40a08d2c8db7027428582210272055c69646b9857e22ea2afca5f013a08840ab8a030282157c36d8ac28abf142c6964533896e1844306828f050a14cc23388788a671ae446a8ac3013a142c1108157121611c42af85e70a65157e55d86ff0e6e1c6401f84f1062e0adc1c985330b02157a485c4b717c5235635c86db9572027425b860d0c16143437e8d650db6119c2dd83e700a628e236dc09d14be12dc308860d09b604e44d48a908d73027411084b702ae00fc147827f02e20cd415982b705de0bcc15c839305ea0f3414b86b70d7234dc36d837b051e0a2c142827f14d62824452c14102651b261c188a08d07379414b409d813a37ea33fc683026d12ce28c8aa8813b12dc1478285029a0272110c60d0c1608844ef86a7096e29f4259847509c62c0433f8d331a6e235c452833511aa28a43648b02914b12cc53e847514e20a3c142814d114a284246ac317066a28a44c7467f8a262baa259c67f0442277c2598a7d08e2138c57b467f8cfe1c7e287850d154519fe50b822113be12cc29986fd1aca353438f870101d206cc0dc81090a46115c228839115460e0c46a8299057219fa38fca170442277c25985330c221834147828b050a09fc09c814109be0bd414d8383141114ce2718ac0896714243538221007e1bf438186f302e614cc38f858109660cd448f810702060714084856109ce293a38fca7d08e21a9c1108165151a2892299ca7d0a12285c69988d711a2186c23889df0d4e12dc14782850a661c7c0a68a0d114b0504452471f8c1a182c18b898f15f21b2638f85bc8a67142450b8d3311ae234430d85810d9212cc4c785330266050450a45338c1a183c4918a170a461a9c25b89df0c22182c22b84510b760b941c884df121604e42998700942f29f4238822113be1a9c25b860d0c160a3c145828504fe2b3c539850911a234cc30d88d714da160436484b3066a285c0b28137131e08142de8a7494fb29f43534be3807e11ba0e3c509038d2ece22b845107212ebe0b380f291ab183c30688d486f714341c1837a9757143c37e4b9382be03ca57acd370da604dc02582e295c30a1413f80711b912b566f686ac95a71acc14c4ad180aa2a2a567c9df09c60882259c6c90c22183c30584b2958b139449049bf80aa2aa24bdcde115210a462f382908cff1844307867f09ce26fc446848f12f52abe1d582b6953f0eac15a49df88ce1834308846d13bd2a3619a8de900612356485890d0a5e2352545caef0bce2bc2514c16514512a1e22d84510621294e57c85e715ed28666f180e8924b0c7c6a982de84430b4c110491f82ca057c50c48a58c22182c452463f808a07c41e0863f0c92020247dcd37026d1b2602586110c1e182c48f84e51249149e56d8ac5057e2aca110c45708b60b44224822106761b2429348ab95ae2b0c15f8af88b4316842d3803c8d4f1844306845b08a20a3c14286a684430b4c1108285051e053422b845b05a2184430585270fb623d40a088a58e0e229445548f5851e0a2c142827f14da296c15f8a608fb70a3c145828504fe283450282bf14011c1e02586110c16231427388c88a4f184430587db009623d427288fa85a700fc308860f08b6115c23882d30951088618b84b70c221834305828f050a294c110810914fa)))) (q (q (ReplayFast.packedGroup 6 0x266441385530766106c069825914e62bdc2c484730e7a1d243b287cd0be605242598a108053045c110809d0c1e183422d845100520c3c4d140298c22183c258811704420274306845b08a200a418789728053137c16384f5022e00f427384f70226030c14e8221077a00a4351874704420274306845b08a20c3c23b887d0a4607bc2c54029813a183422d845108920b2c187899311fa21f419f8029000a1e22163c1170226030c14e84df0442119c01f86110c1e183430589d3136e22740f783030a9a15d415484b11312202c1de8adb0b121d142a582c705ba267a163c34f05f60b1a181c45b044218343088117022626dc30789d3007a030c26f809d08a20c0c239830f133e383c2a989c90a7e347417d880b15750c0e308860d05ba267c306860f0c22274c01e8221013a11dc70784b10aa60aa44e442dd84422a1a08bc1130186137c1108467013a1844307845b08a20c3c293811708ee12c416e803b091e11044ce89910552265c2a98b010b9214941818b068883088417d8e0f157e179c28484411215123e01f86110c1e182c22b84510aea0aa41c889b51322269c17d852d157d045e26f81170226149c16ec4bf097a116c1108451013a0c3c46181bd89ce06f208bc4730a4e116c1108451013a0c3c08980c309be119c01f86110c1e182c1478285022e0b742ba897b05f6053c6f8899d10f6264445e848f055225c216ec60b0c1a119c23285bb079a149c22d822108a20274187811309be0b7417d8e0f0882145454842dd80761844307899d10f60b7436786d31a9a34cc2a78af70be22b0208bc03b08e6149c22d822108a2027418781130186137c308860f0a8a294c08b82210bce166c2ce8e0f1429151601d847308b60884228809d061e184422483e90a8a2aec57c82fb0b3a266a2a2c451044211241f48467007e182c30785750076116c04e830f0c2215142ce81179586242c53b899d10f6045c2f8c48f052d151630889af05521e0a29fc22108e6352426f822115b6044c01f8d3311ae277c2be4527844218f2220c60b0c1a119c23286ba8607182c306846508ce16f410285bb079a23d2089c221013a1844306845b08a20c3c08988c3060613944cf41138226137c182c28f05160a1413f82fb06022802181c4df08b60884228809d061e149c01d8113062e030c2338465007e1834305828f05160a1413f82b305720c0c52d82970d6e377c36984610b3629dc4bc85ba8607116c1108451013a0c3c308828f050a053c11bc1431179045e0f785230d6e377c38284610992166c2a7823701c624b429f899507fa0ee42e88def0b0d044e18b80c309be088401f86110c1e1834145828513b6298c089803d09ca107c4e9889d05660ae4559811715b611cc56f8bb3138214c40e1892e822f1844306845b0442114404e830f133e0c0c182860f13a607bc243811708ee11041be853f053224bc35b80e30e0a131a220c5230c1a183c30889d3007a18044e08545077206cc37b84410e8e161c2a785f10e0205243e6411389be088404e845b08a20c3c089852789ca229a098c50d15b1044e1108a6309be044c0a58a06822702741478285029e0884559845b08a2027418784df0c22247c45e40c389be0274110846708ca1844306860b08b6115c1478285029e030c2dd85bd079a0814089804b09c6050c38381310d0219ec69b8d571aca1cec69980ed0a52149a39dc31f13ee0b82271ca63063e2982089c285051e02740a7822108b6112419d84df0c2218342288113118e26dc260830f1325044e142828f013a053c110845b08920cec26f845109c60a14147809d029e088422d84490676137c3088451118a12f408940c3850a0a3c04e814f0442116c224833b09be1834305827f0186298c57181430e76231c464859f043a22c239dc4df0442030c531814315c60a14147809d029e184422d84570e0e1724293cadf08e60b44579852709ea22e2383c6110c1a1cea061c285051e02740a784df0c221834061804b063e372c5308143026634dc383873b807a139446747078442137c39d8af31a6613d42cd803a81870a14147809d029e088422d84490676137c22880c30e0e21ac271c4c302270c3c43740c3850a0a3c04e814f0442116c224833b09be184430680c31276231c46284bd0379030e061811309bf0274110846708ca116c224828f04fe2b74271833b0f9223dc3ed8aff1316137c0b68a2503b62bf2512c98f0a220cf247bc09d007e055c0818dcc89c702742718afd11ee2bfc5128a291a6523de04e84e315fa088456e88f70e9e02741088aa691ef027447b4a39813a3712514c09d04422b7423384650c1a182c2dd85bd079a081457a4a25813a145455349df82ae057c4ef4a158c320b721cbc3970995284e24680e88cdf00fc307860b156118ee3378afc844318ec110897d028629aa478c09d124519be0a18a728c7708844be80550286295a189c03d0c2218345628906844323c44be8221007600f444d84f50b920c4c28b863b11e225f4110803b09ea00f42e4831308e626fa189cae508e62baa110c97d11e20884337831308ca00fc5098ae509ea132417a8a6b05de0c5c69986fd11ae359427780e902ae042408781031509284e4be88f1044219bc147828b050a09fc2398ab915d61724265830714110c4e285859b15d6131c23983128cdf) (q (ReplayFast.packedGroup 6 0x196014821680b700a43ac404b8052117a01fc029052500ee1118277044900a602d803b0096147c4df897d013a1844307828f050a053c04c80290b0213d449188cc8053030c01d84b901ca28344be86fd1aca00a401f86110c1e019452b8aa5028624142554099851600ec025851f050a070c147809d029e030c25c80e5141a25f437e8d65005200fc308860f15560c1453980e70372042445684ab09ea2bda032c05500b7030c01d84b901322b34224845701ca0eb4025851f15d602745748a0d0dfe1c6437d8aef00ca2b942c0803f0c22183c145827f0226124c24889c702120ae414f805b0afa1ce40ee4099818600ec25c804b0a3e2bac04e8ae901ca283437f87190df62bbc0328ae50b02044c24882b90e3e235419a857d02ca288a032c60f0c2200fc01484ab02120274061803b09722ba4025851f15d603945518a0d11a219ac535814301cd012e061803b09721834305828504fe122201ec8eb054500ee032803d0076219c061809d0c160a3c142804b0132110425f8123029e2324172826c82470274032803d0076026425f828504fe0874305828f05d1012e02584f71a6634dc04c8065007600f425f8132813328e404c4065813a01941758aa680cb026403282910a3a219c09188b50625048e148809909ee00a401f86110c1e139427a82d3061e048c6eb84a908c20ae415042d390ce13dc2cf82d285430e4c36282a100aa0eac54b43138626030c032846d09ee34cc38288d7098a13bc1bdc2f5067b0c5c1774313861e13dc2738d330e0a04b4263412381860194187846d09ee048c6eb84f51a661c1446b84c5098e0bd41778317025a15f2091c60f005200fc308828f051612ac09186d505210c3e43385ed0bd60a1413f8291043a1844306828f12d2139c27288ef12b605b40b880ef003200ac40d81db0c1a183c4b6854d126a07940e880c70cbe1a5a175c05501310a46148809885a712fc27382d281330bac433809d00ca13dc06186110c1a0a3c142827f15d22a2c28e8aeb043a2a8c2e482110b6225a423083cd09ce139408986c5013223bc5728171066a0c3c56642eb807a00ec433809d0c160a3c142827f15d212fc10e8aa304220ba60a788b68227027408942918522219a173c1311085023604687d880cb0b9c04e806510ce0a1413f8aa7043a08443aa809d00ca219c553821109ee34e2173c09d00ca030c014803f050a09fc553821d08de0bac1738165144e014407d8a4885cf030c014803f08de0bac18b8065013a01445248867042200fc307860b026e19f438c898f15fa15d45708576852b0cf4278426d8c1609b42cf88ca8177185c0764065805200fc237886700ca09b427b80c3050a09fc05d859d0076110425f82e7043a1d5416940bb90ce019413684f701860a3c13f829505d205b405d82e71b2204e416942e9852a219c032826d007e183c3058ab110ce00f42f384f7060a0b4a14ac867007a019413686110c1a0a1413f84e7043a25a205dc86b0625019643380650b9200f42f3803f0c1e182c2d88211155615d41c984f708c22a8c36e837b15210196142827f043a219c01f860f0c1601942ba80bb1556084456880c3005200fc305844112ce0ba423740bb8bce00ec01e8441097e030c014809d007e182c147828508de0ba40a788ca80cb00a4307860d00ca02ec2a0837d10ce0a54548821108a10a5643384f7005200fc308860f08a211841088ddf15560fbc2f38aa511360a54254445189ee219c3a78d331556366c56885b28177219c5808dd30e9d01966fd860f007e182c2bb828504fe0874014860d08a2112414785410a8619bc0b6807109f201941f680bb11d1019603280a289f3057c4768d1e89ef19d443344e393420a6226fc33505e506f627a84c881872a1c04e828f050a055406188f112fa110431e86110379030e061863c837b06f445e44bd884609646de41bd89ca06f2259c9f90dfd127e3ee882501162552049c7a71012024c403448f8c42194a23bc6fb0e6e125c4a9856288b70f5c6b144419136230a1f7c4f50aad0ef608a80f2861f00a4308803f0c1e12a415c82a2860b027431d42dd842234e2163c14311e508de28884608443084428c83ee83df0eac0ee413192ca022c3f840c3851e0a2c142827f01860c0450082fb0187027455e82fd141d00a60618029093e384a061c029051e0a2c095809d0442030c56e8a63028600a4084847315be03a46b281310df9030e0f78285051e02740a782c708b60884228830f08e600a4084803f12f60bec11b82b3062e0b7453880c301d20b7c181cd570cd10b7617d8285051e02740a7845b0442114418788f105b908de46186110c1a116c224833b10de1fcc11b84e2858f02741478285029e088404e8029021207bc22d8451061e11cc57d82c715790b7646186110c1e183446088bf117a1494272894c858f0274537860f0c1a248c50780e905fa19a446088bf1bbe14b414d41ef9c2600a20a4c61301d5045e17e894c822713d457440c3813a050c57d40298442184430784df058e13d401480c309622b6c17d8aba8187137c01483050572137c16384f504422b6c2398ab315be04c42308ddf05320e0c56c4029822e00f416384e709be13d427c811301860884233803f0c1e1834305860108b6112401482dd132623f443e89a3067e0aa401581ef0aea) (ReplayFast.packedGroup 6 0x14e42ef400181b6029c296808b0be201fc25d80dd001a078c0f881e9102a1354407856b00c2010c173860105b6167437687610eae1d94035841b106e15c400085ef000d01ae07080db014e14b4045877501a21bdc1ab85f3000e1534000404380fe116414184530e7e14ec2df85de801b038406d80a70a5a022c3ba822b0be201fc25d845901a2037422e86451b7609d436c8617104202cc00680430d5e1804201849f099e001c16b848700d5010e053852d0116036c41084370032036c053852d011603843ba807f0976112c06e845d04fa0cac415833f06820b6425b82a9055620dc20d80610bfa17fc29085c3089220940078308801b0344296822b1b7602cc3e687630c8a188407080db014e022c3ba807f0976112c06e827d015e010c21b800d001e024c24f84d705ce174c2cc80f88167038406d80a70a5a022c3ba822b00fe12ec06e835106ae127c00384cf09a60b9c049800d016502be32286af0c4202bc021453d880a1752296c0a701b6022440c406b830e0d5c035450586ae1be444244a39b761a340df400781b603743f6808b107d000606d80dd014e112c13e85fb00c2116414485950be2038425184a10a5a141400080070f0d14b606d80dd0f76022c400450593ea179c4f944d5814e13544b142e7814e036c06e82e689ab036c06e860a88ef160423b44bf82821c02224c4b509aa16d2211c48108dd096617a88a084ab055c69c42358e4613c20f6c5e70ac9044e28a8d328107020c099407f80fe029e06d80dd014e044a0aac4730b1a12a2098c32712e9044e13e828305120a3450d8055146503e62fe80c1818216942cf88448183207440c40bf84ea023613980b08107055c016407f8106026c03f408380fe036c06e808301221eaa041c09700ff184422e828d0106037c30887a300fe258c1e081f1097e03743eb80e10f0a036c40c80d10506114c146818706ae023409885e10bc602fc060823502a902fe06f87a301c21e1406d881901ba096405f825504a2018431f88e9126616dc00080f910d903060c3852c811b061c1e081f104720234060852c811b10141ab864080ff12fc30880df0f4603743eb80e10f0a036c40c808d08b20a24068828308a618ec03f81ed03c607a44368933125614142b5896100c20d5c21184490bc6164c08981310a9a254420283bf0979112606f87a301ba1f5c06d881901a2148c29e853b12be04c41ff83bb089112fe308845d051a1824041c50112c101fe30886530c76193406f87a301ba1f5c070878501b620640468459051203441418453051a09d46dd864b0c2e37b44a8807f10da0004041895f0c9e178c2cb8131094210143768961097e05560aa88b280ff1844329863b0c9a023403f465381b6206406e825904a201842b589328c77037430887d701b620641418453046208e4495863b026101fe06f87a301ba1f5c070878501b6206422c80d104ea36ec3258ded0c2e2544089864f12be0eec03f46178c960efc30b464f8a4614e409884050ba1193607087850306061c436850512c118f622c80db03da07a4400880f0a7a044a316c4590512036c3b787630be615342c985230a7218b22b4c44b04fa15a42ff463b8a76178a2f7c0db01ba022c2b5806101c21dd41ab822b08b2034439f87270c02210c16d8523160a17443b085ef0ded15ae225827d0ad617fa316c5d11085185e00180808c23023c30845b7889609f42db86510bfd184606d80dd0c1f02543d8439f8dde1b9c1cf408d8b32112c13e85fd01191836326807e8c171fbc04588408c03022c20288428be3036c06e80df0f32022c3cb450588ba0a342518504811b036c06e806108a60a0c2cc85e10b3a023406d881901ba02243eb459d81b603742d5859f05cd023606d80dd0b3a023440d45ed828203a2244c5c5091117ae06a80d9002517260b284ee8327064c02745c5856a0d6c15b45338a3a14ca2dfc521096a17122d8c2f106b20bca2d0c4b50a3e175c2e1459b858a0464489849505631bec332426f888a111c15b826f056116260a580e883df0a2406d827d01be01cc0f780748ac7036c06f81db00e5157e07080db0aaf0cd40174553821a16842c2454f9b1203a22a5c10d127915162c68542872f172428583968a7f193c058452d80fe19243544527847217420fbc1f70209054e16285810532149c24b415182a20a040a941f585fa16fa00dc01b04aa031a07cc1f5031603e2293cddf0e19149619a82ee89f3120c13682b707860b5a27bc47d0959139e2408dae898b075c083404d809a01241b484ac895704240044493804a18e4387448985ae0ad222fc45f08db0c9c1948ca688bf2efc18f8bc088af10a42dc85fa85171094145445185fa0a5a224cad50ba1110617e83ef934a0a6a189c2c5052d0c3e01c8008860b0d9c28142eb96720ba665582c119390b961d5807885a710c42fe42a18c5a1af2149c2c1052d0a460ff8072851f120c083428b8786016a142c32705c509fe23f8aae82eb09fc1ae8503067605d40cd8433005909fe1ae818f0a0509b624182b2844b11a4231822389c2136c1b18502842f10b4025420185f60b7a0a7c5710e4d048e1e285948227080435840b3880a37b46d085d3042602ca073c115092e157c07a40e5828e2444480813281870f2c2cb409d896a36b204cc12103aa0412014c0291415))) (q (q (ReplayFast.packedGroup 6 0xc48841818302036c06e828304fa087405141818896060234ccac9156a1a64533467f8a2219fa3d5c96f0f4f349c6b5445988b2112c06d80df13e11e8e0ae86a68f33014c550479782be154a3c4c18b020e099c01f418b820a062c08346e1896a1d42348c197009d162e23e8106837f077c0ce81be88730a7c16543b99bde162a0f2c10f057e191c151843d0d7e1b1c69e83fb1aca1bcc6c180eb092e03d411781e5077214c40cf81bf0d221b841c483730dfd07ce0f98438880f175c25a85a10b7a10a420383ea8b67263c2f385b289931324099476f88f611ba38ec10d1b190d761ae8a7e8b6716cc07e871c8c4b1b4438c898e86d70dac28142638c4a1dba0c7c263031e00fa3c3c2fd05c10d9e1b384d883f307cc0fc8542885b10b419f4785859a255c2544783829603b23bac15f11bd1d8e2d8840f06291a6616086988ddb0d6c376412981b204a2093c603024d151623985448e77120439d473988e61ce2167c47b059d175628d85d485cf11ec173475988fe2a7a3aac157004902ae1e6820501551d3628f84b508ea01aa11ec23d04351d2e2eb85ba861f0b1408c830e8023244c00880088e93001400a4747821e28623a2c47d09720b220aac33502a91c7e19a82b68a8b14742a2470f8e1e1c7a39fc5d71b6d1c7e69e8d2505461c7c07941c38972070a2dfc4b90b7d1cf623c8dae8e7707640b581068a030d8c0cc85008e7314742c6854088471474211472f8bae1362393c42f0bf10cce25b8332844b11ac2eb85a10b7a089413d87948cff179c33f471f8212291a135c26b0bfd1c3e27984ee8e1b147c04e46d58bae1b542d045498bae15221c8c1cd1ad501a622c8453072201a2199c32d0666012c18683df05e1087e17e814111a5060613e84530506087c0c047098a2a146c6494707986a144c35446f9866a09fa2bac2131b1d05561598155056d0e8e1d185748b6b06cc2da437f87020dfc35741738e0605cc02146ef89720bca376c44f088e0d841f682ec8a8f14742a3455f897236ba2a3c58d0a8d05562af833502aa149236fc31704fd1b762c685748db3145463546d58b761aee13085fe881b103418a46b1864e0b7a091c1fd02451aa6615851118591a5e663850919891a362888c108cef33cc2388cf48ceb119c23183ab0af519be13482d289a70c1c0a584d28caf055c0e2828e8993365c26446538c9a1692327c14302650ac6158839a8c9b0bec2e043398cae1b8a198c3390662012a325ccf708e633ca322c0ed0c8319a42e0cddf1aae170414b41c387ce0bc2034c0df0506037414481c300d118fe0a1874c8c7b145c659463b8a2604422a7c10f02be153a316c1430b2d0e8e2bd826505a50b3e16783a30569188636f83888c3f1b5c517461d8c6619a230bcc6908ea319a308cc6908e63192307c60f08ea11c4666460f999611cc669460b99ce11d46744607862e2032300cba108e62e722fec3070296005a08ec10f0bd90186030811c8a9f153c43c45f183b623ca2efc5df0df917be0a0874b0bd9178e08e861f0e5d178618388e08bbf353447045d58a1e146468c45d38a1e31e22dfc3e705e516de16085808b6b171c23b45a58286236219ec2f5067a0a8a2cfc2bf0d8e1af4151837b11c1167628d850d1999165e10781348b0327b414945719896045461b42a982320aa22b5c51b0a26328a2b4c2c10545159616281191279134e2308d330dfa377c3828d6509a60a5a29dcbc30a7314645f045378a2e146c5e6452d87061952293c50d0a36313a282c50d0a362f2219dc443089e0cea26bca170d6d135608781191659134e50984c889830afc6b28d4d0de603a447084c1092913461c980ae899f0ae418b826c899b1acc03f42c783b60b1a25ec62b0cd1127e18f8d4a88ef03b426587050ccd115e37e8d651a8511263ca85bc887737d4494443984b600fa201c2fb0645085e17985b1042d0a460e9829102090fce18f843c87e3076c08243c58d7a0a6a1dac2690bf90d5e1078bc286a3057c43c432b8b02179c2b0430985820a62173c2cf074a0ad20e7c1cf176107b60f68bb885b71afc15242ab80fa002a02ec29900ba2562154c0eb0a62125a145c10f037203aa13ac70311a22284384866b0a6e130c0764273857e2b4a115c2110269082e0a18d7911cd07b602a8bb683030fb4000415585160bca0a7c50908ed04a63048504824f034c25e40f98c0e1902070c6050c39034623c81548187101429340c182520a1c093409988f2026205ac147026502ce20286ec815f120c15b40a789060ad2049c203018502461e2814e8117098422b407f858a0a62035c48308dd01863518676808714440f6400f87e6110c1f8400d8902076c0834007885217f2000c0a70002026c00080a70122029c00080db01ba025c3d5400181ba00043eb80a701b6183a000c0a70a5a0034003820b0001001e07080db014e14b4045877500fe182430280071086133c412800f13b1003607080db014e14b4045877500fe112c06e827d0302061c0498007099a134400685fd0bfe14842e1400d81c2036c053852d01161dd40c3800700fe03740c0809309a62094268860105ce08ac25d80c10dda1d8413980b48003036c053852d011608ac2f880d101ba0a0c2298001087210ec1da83bb07820efc41b883309aa20842b4863d00c21f3431685990b3a) (ReplayFast.packedGroup 6 0x4608c86271aca0042073c2c5034e067c0d18055037214c463680e7187a1b4c62e87159bea15a2369c3b50e9e31aa305cb2703722d3a2a5c3170b7d14d60b28d38898304640a444b381060154674850f18ae06e425f8b8e877f12fc5cf42db80aa315a158c50f0c2507d60a5870081070ac41c9847308ea148c02a80830c16319c6848b9f03ea33d415f82a50d7e189c6b28d4d11c22d3408c801083eb020c23a805505622e7c2398d0918ce148c305846508c60eac689851503ea33fc0aa8bdb169a0c3c31486fe83eb118c056c2fd0b821182041c0550562020c5c783bf16de2c3c1c9805502320b140568b9107562e8c28a84b2815b0b1408c84c105b5020e1df805500a2020c6098beb060e052c4054083877e01540568c571686052c02a89131aca020c17a830119c620240e18cec8107052c48986671a6e19a43198939002a2f3c01b80c9010502b60568147060e0efc158839308ca118c02a81f5164e0b1414b86b50d6e34f431882a5127231740aa8bb083eb01542b28801057e2d1c1d58b510a2a2962056c307077e01540a38535060e317c5938741058a1adc0fa86310da600e400b82e1176202b41e68dc28a6b118c02a85651692200415f8b470b821c540de43bf88e601546328523056218040a58ce508ca118c5a58535077e0b0467983ab1a1a14542a5815517b2178e37e862f1271152e23182b908e633941608cf305660c5c632814b19fa170416f86690d9e03a431787488a6b11cc67285230a950ac6239852300aa01443f78807056233945a58535077e152e1838600877f11cc63283bf19c914d616085e2877f118c14b854b0d6e1af46478d370cd618fa158c535101a201c02880550fde0ac462b880f164e205414b86b70c622dbc49c8015176200dc06486d7077e00bc042842707be0cbc0254815860e2dba158c535101a201c02a82b11686244c3348d650c66202467683e703860efc17a8bcf12722e3a158c05100aa1fbc403880f100204641588912900301545878307052e1a0c6a68800901f0afc2f1480d900e014402a87ef08e6304c6128beb16ce0c1c405c5651635201e02880550fde201c0a38b6e9013146437e480780a201540a187ef88e611d4291860b18ce342461387ef08ea1d1a3f7cb4d058a046448986650c520024005807d0dae2f6c01c8b9e8a6b11d402a853519fe11cc6848c670a46182c3f78b9f05fa0d4c67a82bf0bbe069c34147ef88ea015429a874798ce05045cf453588e6015429a8c5719ca338c0a1805100aa304c3a38c85171e0c043f7866901da069c23047ef8c66355c00b82df05c202b418b83cd1b8602bc6d38bce8e8f043c3a387ef01d114d602a853505f60c1c5cb47ef9aca06b437e453580aa14d42f182970d7a353433587ef06a6317c5cb814b0d0620060d386fc8fdf11cc62e8cf3126e2d1a2f1c47308c60ae415a8cf3058a2d1a29ac47300aa14d416082bf169514d6239853500aa33f462f85df035e069c1054535852e123635b86d3145d0efe36b80591b850d4e231853485ab106c3f741d183c203c40e840d781ae0ffc16a427786a6001424685e28103094421080c68007000c0f183bf010105c613b828102e10f0e1e1804a8fe7145c28d8c108a7b143428d8b3c894b08e429e430581aa101456a80b28333066425283048d9b1e245af814717dd0cc621086cc84df012c19883a904dd1fc61b0804a8fdf15742f9417d8c1205f229fc41d0a7d18862e886210eb91fb60b28bb88fbb08ec12e803e88b7145c22d46718a2e19c23edc05500a630123ecc05500a630323ebc119056224da348c31f02be36120adc5131bea256207bc15b01ed0d7e1af86908ae315c4086811918f51f3659882bf16650ba617487c985860b1464b47bb936232123b0c15f11f61b0a336c66d1a4a359407581a70dfd14be624805317c90ee617d82338a1a2282046c08d0ec107ae0f582330a5e0ee23d8c14116f11e9e4a48c908f3f327c17e8cb88f33032405147898282050c5b4473f82362dba2f7c6bd0cd61adc69b85ee8e0f109c13746d7819201d2354c385082a2132337c14101d90ed60ed83ab08fe02bc0538107020a0ed424484a701ba19bc2bc43b5888a0f2406e83b50af11896193862505c51a6638385170d5119c61eb8d4a8c47272c633461d985a084460345a380aa30020c7c4b902a90006000818e842f000410b41f3800207ca2c3c0010f110cce0008332866300041984029800200a2032c00100c9016e000805a8ac700046df404b8002012a01fc001007d03360668a4488bb03b422cc61d1271114e25a84e688970c7c42c43c182720a3623a873e85131a0438a81350996168c2304283862e1d5213ec6d705bd0376290857a81b70df421e406990ba221c00f8804800301a400080db01ba0a0c13e80a50435087e0a080ba83031e9c6c7406980d20a240c0821f151d06061f38180843f01a41e68a9b051227f406d80dd0146081410f8a54851301a43cc8a3283e30ca415141ef804a19c407940df878207c4311858680d301a414e845901b6037c0398075072607142b18069053a0154541869913cd053625a853280d3015456481ef00d2299c4f3814d0cd21a0424181810e9a18fc573414d84fa0a24141828d14122ad4533845d08a6037c3198ddf030205340a0874d15ce0c54183879f052e)) (q (ReplayFast.packedGroup 6 0x71e02a8051005a30640a78317057e0a8c36281c70012139c615851508c1053e0e3805500a200b460c8009029e238435a86bd1a9a34943358beb068e2fe42738c2b069b145437e43478e36043c0cf414f829e02420e3c05500a200b460c8091185a146435c83170bbe053e17a82ee805b014402a80910012053c18b832d066a2ea40b282dd185a00b45fc82751856044e23f855e805b015402882dd185a024424380090906157c0358c2b185200b408986ff1a7218e439b81a9004e071c05e839300e90b7628c82dc829f014402a8091001209fc61585150dfe09d45fc8483015e09b41c982b9029e30a40358c2d0c3a05cc32b8d3880d712e428f806a84eb1454191409180a201546118275183202440418c2b0a2a253437e83171a9a0a5c15c826d068d01d603a82b48123014402a809118450d1e5fc8323839a1dd203ac07505af021416b4283882217ec1ea85e912cd053e39b805500a2071c0a781cd17f109d602a8051072e024617e8b6681071d64276827e805b14542878c32802300b41af8034801300242598011010601540288c2917d6143c0dc8091183209d42388c2509822c6a13acbeb184e0c8c141409197d6118c13a8109020a040c04882b90506309c2388c2502322c6a141c28316cd0246084846305660ad40488b1b02323094238835d096109d60a48bea801312cc008808308ca118c02a805118522fac5fc81b904ea30641a680eb0cca19a43148d251bbe2c6c1a382b9052e00245b382fd0072308c0aa8ba8868f004402a80510eb203d40e68c2a84eb12cc02a8011010601446148beb17f209d41c383850372290c51f8323069a12cc02a80eb0cca19a469e8d251bbe03d40e68346869b043458d4347854a0a8c14b8419068e0e7a191c2c1163509d602a80110106014461481b90a1e12cc19180eb09c6199415c8d2501ea0734615875918320afc13a4323821e09d6612847104ea309a0cfc19f01d508ae18388a083eb04340e6807c81cf0504115407d9bc603aa008c08300aa0d4c00881a3034e06e45d08073828237aa008c32306a612cc2318055002201cc03e8b9f0c9a19a46a1407d80aa12cc1a98323002201f4039808308e22e7408c80eb1aca2eac5d0407d80220c8c1a984b300aa2c3c039c2fd08c60504322401186460d4c07384b301060154680850f172e2d240fa8cff08e233f416281190fde03ac00886650e6a18a4187800b17aa01f406486d700e60e4c1d581c5038e340a191c35301ce12cc041805506463404677850f03720d3467e847119fe2d241608283172d0d362608b4886470d4c259808300aa0c8c1a686d3168e1fbc17e8b90869b12cc1a68397863e191a1a6c4b306a6020c02a82fd069a06e45d0434d89660bf4041835300aa0d342878ba0869b130417e8b0e864712cc02a832305f60bf41a6847117390d3602a8b9e86470d4c0418055064606bc0d3850f1a1611c41058d1086470d4c259808300aa0c8c25d84710cee342c0dc8b9d16960b040a08682864701541a6832319e90d361a984b301060154028839715962b1c3698cf71722052c07684770cd217342e586331bbe355c00b80151a8a1c2c17080b1069a1aa21cbc40309650d4e1a9805518ba12cc0738353072e020c02a84570a1e340430b831f05f6191a22bc2bf18be0efe18f88ba872f01543088c5d0a1e317c632831f08e2188a1a9c0e7096601541cb808300aa14542878d010c2e345c17d83ab06a50e5e62f84630dfa35345b782fd0d1e253219ec2fd0d610cae1d581db00f2024c2bd4283860e0caa073c0e70966020c02a8283067a342c287845716950cf625e83bf067a11c4259808300aa14c45a78b27062a2c3c0e1830702960e5c5a94531877e0cf4238831509660a0c16085310106070c2ea8460897b11c414184b301060154688850f169a115e160853108c10efe23882830966119402a83df05e20bcc17a8317077e16dc5a643bf87be1194178840f01520814179831705ea0a0c259808300aa16dc305820b164d0cf623285b107ce12cc14180830baa1bf42308d650a620b04238808300aa182c5938b0f0f062d32141c0e709660154141861118ba143c632847108c611940aa8c67164e2ec45b7881500721bf431789108507039c259808308ca118c02a8283034e1b4c0dc860b02aa342c5ee84710c023444183814b0bc50a0e07384b30106015414185150a1e1754685864b1a2e070c238875905ea180468882b90657052c341428381ce015422b83bf08e212fc5ce40e78966020c02a80e7067a0a0c40384bd08c6202437e86ff1aca1cdc0758109023213540828b4f076a07141958b50901313045a348078506039c259808300aa143c2ea8b4f03860bd43f744bd88ca118c40381c319f62d4c0aa811917c22e9407584bd061d201e17a87ef100312fc58747ef858a04646fb4283867a12cc041846508c601546348c5d0a1e05545938bb116de00e4162846508c61bf446886271a9a0e5400482970212045417a8c3d05de0a0c081433d8966020c15f87490baa0cf23a4c5bf03860c5c17a86468e830bd40e1453188ca0dee3628ddf05460dec14b433d88ca1bfc2ef8d3d0679039e0d385310d66039a369cc5d037233da298c08300aa182a073c1a70966020c2328055058a01fc14b82f505e2070c17783cd062e039c6348ba10dfa) (ReplayFast.packedGroup 6 0x28607880a1110e049644e84e910b903c642a887f01a713a444640c781a603643b94069823e0d14063801f08ea020428f85d709ce12d42a081fd0e7213dc03b84d9011612ec29185990b7a00a402d8257024a0f2c03480f10c0a049c2ae87b510c209444314127844a2242092c881113213944494123876e0f2208fc01f08ea175c25a84d90e72027c18840f19146157443440c7803e11d42eb84b509b21ce404f851f0daa111c188409f896a147c13b4081803e175c25a847509b210d416840778ea2096c0ee402984ba00a200fc5d708ea139c28f854103fa007c2ca820302461114040826b0bfe099403b40818a3e139c23a85d70a8207f404584b509b2007c09185950b7a0204101824306ce178a040c4c507ce0d8202dc09f0489007e2eb84b508ea1364273808b0486147c2a081fd0b1e047c02d803f0bee16f4262821908120fac273851f08ea175c2a081fd011612d421184d90b1e047c02d8125048600fc2fb85bd04320914262840908ae097c3ee81f3048e153425d85230b3210442128069010203c409383af085203541ff817d018e212c49389d7003e18241a58330818f180c2f9876b0eda1b9c32f86f707420c6c1a580c7108d05f64a089bb120e17cc13181d0824f0ebc1fe87570eca196434986e50be6049c0be80d3018e0f241d081d1063624220bec6050f6621240c4882e824f18144a187d50312252a078c24303fa00fc123852301e20ff43ab87650cb217cc4d6883d122e007c06340f1922a273427589aa8167061c0784081848607f401f82470102078405985f30fce243c4e289c30472074434a80d502f902ce3b4876b1bda1a540e887c501662432040c94711b613ac49f4069824e08942f987690eda37b432f83fd10d220140348081110d089644c88a31112227c3df83af0c0a06261a58304824f224442a84eb10fd047e185830d00960f8c2fa84c480b7147c23a85d70a8212d402d85b30b7902861d783c880b7147c23a84b508de028402d808b0312147c23a85d70a82163c2a684b509b212ec29185990ace11fc2b684c5023e11341f0809f08ae021c188834504a626f44c189cd044a0edc093425381c21f7c3f484e90f8d028602d851f08ea175c2a0858f096a136425d85990322159c23f856d098a047c22683e10142027c22b8311107220a43d7883d103e20ec41883450c12107c128c3b70609064628f84751b55016e28f84750bae150425a844d0b66022c28f84750bae150404381910312163c25a854d09b212ec2918599098a0b441f083e5013e012c22b805b068a09442b7846e84a312641d7825104a6034c20e83c91282238c275894e84a7177c3d4425184a209c412982d508360ebc3b4876b1bda1b9c1d083fd10460a7c41643fd87fa173a138c84b01c21eca128c3af01a6107412883c9018a10a432c83ff0a7e09c43554499893210742508251018a197432f86950eda0b5444881d1121d12863e880e1128912663d680e110690f2630283fd07911136045836784f608f21b0c44d08aa0c4208fc11f06c20d9a1d6c42507590f263568ded0b9d09de22184090da909a6134802881e30784078827685a312d42eb851f0b7a1314204842b01420faa130c409084a012a08fc3c905a1022e14684b508ea175c26d83630a3e1504273808b098a1024130859109421264025811f0856109403d44298fc61fdc27587ca84c3147c2eb808b098a139c25a85bd04760a3420484b508ea175c26d836306220f9c281408b851a12d423a85d709b60d8c28f854109ce09842048429009616442c7808b08dd098614684b508ea175c26d836303fa147c2d0823b04c200fc27f84ed0b661b52276c44509d9178e01f81f304be01da2efc8131022205c20c83490c0a0c122d9c56708dd08961ff83fd0fd5022e25a808b0449140e281827b043512b61fe8620823f12d42eb851f023e0f9421485bd047636a208fc1fd08ea111426285a104ca17d40f98a8903ba13fc08f84ac894f14c45a2810f1655076639c872b01a103763ac83ab08f6076c00683f100f6129c13380dc83ab07640ea803e8af32d540a38bb485a714442d940dd84fe0eac23f80dd05a615e22e6cbaf1a4e25aa2e5cb931a4e35ca037c5d700dd15f60b2896b0e4615f20f4c1e907121834371436b8fa21f942ae87e68337066c1b5454980aa2d0a276c5f509da1652298cb2518b2045461c43cb8832106c44442038796080c2ca425784ae094c127885e85b70b6c62144ed850e140a0d5c1a1035602ea273c51f08ea152203ec10f00f9138e28b86fc898b147c25a874a86b70c1c0a58767053500be1ad8369005d130e2308329109d1306240873b031600fa25ec16b098912ce17d81308963019c303857288ef247414244658d3a08520f9c23b03e5115e213835900950f5623c86dc86bf0c1c0a384ca86bb0c84151403d92d60ca401e4293860e0a4a0cbc4830209011e0cb804686a714542878d1681f3002c07c8496868f08446f5419f81ea21e40d38d8a81eb043c37f86fd1a4a35940cf80f483e30bf43d2402d80a201540168c12838f120c081414f8dfe34f40f8409182ca0b72016c05500a200b460c8091029e12e425b8c2d184e146430e82dd0d7234cc2ef8deb09d6366c26185ae829f0154028802d18320afc0a7831705461afc3638d651b06071c5fc834717d5))))) (q (q (q (ReplayFast.packedGroup 6 0x24da03dc3ab00f5072619781c885670bbc23482b2861b057c3f6430b97b613d45ec4305860a083c1098cb2860b300c1088c20803f1d1c0a3801e85cb050c2e642df9a2613d468642d588f60b2210bc21704c312dc19982ee842f12dc186830b04c2085a157c47108f613f44dc424d8a4a102426f42298b9206062798db2818b057407b8d6b03020abc1148673049a355c17182df082e0fdc06286610cb6015423241d5821a0752135c4a70a6209ac08c8c86832b146c0ca4279860e09e2168c3070553135c14b429f861a0c2c0254263861a098a13ccd87016909de02a8c0c84e31354075426b821a14c2134c0530b45099e029826580aa2f92131c2b3056e0ea43f8425f9936014c600425d91a2095e0a0866b0eb508b615f837a81a7034c2da873884071a0433d86331bbe359400a8297000a03a2049c51f0bb2150a02ec00916d600241168475170e095c116820300ba00245858b7b04ba04645bd807f0d6a349423a848708ce049c04989e316e909761c18b8084af08b423a820300122e245c08b7b170e094e1c1824b1615054e3798d65058a0464154815284a30ea421382b6849704640a94247821e08e60ae8d6e80bb080c123800904722e1c128805d049600245c082bf08ce118c24286b51a7a1bec5c483f103b6042424b857f0d3e15ea128c00916f901760048b7d048e002411c82bf170e2e041c1805c8497080c0048b750012091c11c810f170e2df412586b5090a2e02125cd2501e61bec69e82bf054613a424a424780122dea049c2e5012619d2122c1191459090e15c8758847311d4116c009170908966a282fb0ecd001e23c80068433057c16e42038012080a10ac2c10731080e5c28471170507fe0ab88a483fb0bf432085ec83ef055c0e341e98012183a0f1c3650091076628888d083ab0c1c0a584590b1107460a384c883930cdc02541bf87be012a0ddc1c9004906ae0ff81f6832b143428b8cda832709e40954189828615f20c3c3270af9061625785010951038617d8d45052e0df415c81d8800f1634070857b04ca001a0bec1b9025105de5ac8141176105ce0b481d5098105b60ed807a82530464075412789020caa092c4070005048e1dd81e8823f0c9c23b40f18f921f32066c4470199031e25a80c6803708e400d40e18a3a0f5206bc51b06a5034e2398546818f147c36a40c38a2205ca059c1430cd21a0407480ed026a04cc0f3817b037206ec12586a481430bec0a18d511a8a0f3c35b86bd1a6e1c1433581350266132c07480ed049605ec11685d103ce288204fc5790282050c5ae408d8a2a0442045c30701c902060a0850f0de101de3d581ad0de101b60d586f080d3099c0b6405b821e00a2019c10d005305042e5401f82862dba00ec227049206fc0ce868b0d36085200dc0c3080a0232001c08b0006139c0ca8db08007147c2eb84e7096a007c39c80030b8616f43ca827b1b62022a001c51f003e175c39c84b50006006c262842f0da9006e001851f08ea175c2a084b5003e164439c876f0759000e28f84750bae150427381fd011612d426c801f0e72027c014806d08de11f403b84870976148c2cc801d01420d14223830b0daa16e402d800300360dac1fe875f0e520fac032817709f61fd43e9855d0fd1006e2eb84b508ea136428f801f0e72027c045806d01420c2c22386d5003a12ec29180d28007175c25a847509b2147c2a0801f0b221ce404f801b09ce07f4045806d010200cc36a846f08fa01dc3b7806900060bd409c84bb0a46031c05980d381c2021c1f540c7991a04c45dd40b3806602cc5e98cf102ce0c9c3e140b38066031c5eb831f124a1dc43f087cf01661f0a063c16706521f0a050c5d7096a11d426c851f0a82007c2c88739013e139c0fe804b014211bc23e807700f5028621a842b098901b61b28192803b139c28f84750bae15040fe808b005212d400f873908de11f403b849b09b2164404f801b00d2000c25d801d12ee2504483878b016626da00ec01f0a3e11d42eb8541096a11bc24d84d90b221ce404f801b00d2000c243806d13121e444e489c112420edc1a480050306007421c8643008901b628f85d7096a11d42a0801f0e7211bc24d84d90b22027c00d80690006121c25d806d09d21dfa036c18500da1cb4351834b09d2243448a88f9075e001421c406d869613ea034c4b508ea147c24e846e80370d6422b85630989000e28f84750bae150400f85910e72121c25a84d909ce022c12181fd0976148c2cc806908de1dbc23e849b00ee1e4c2de84c50052016c130834506ca006c036825f007e05dc00180a1111e228c43b88690f7a1e7430183b703c6221c20f80d681430ff425287b880071d743af86490e5213ec43a879b0efa000c432401b803610dc05087251bda173c44384211009028605084210ef6221444140a190061b2c3fc401b80361edc438877b110621fc4438405076e04a200dc0a100360492050c0d310a9006e06383fd07921d5c1db86590ff6214400d877880d3007c28f84750bae150425a8069093611ba034c51f08ea175c2a0801f0b221ce425a84d909ce07f427b8077013e01a4185804b07c6131421a807a80d3147c2eb84e7096a11d42a081fd09b2022c25d85230b32020408f834506ca01a413480c7014222043ff88731116225c21081228143028420c841d0ff9) (q (ReplayFast.packedGroup 6 0x304c0208beb07ca06040d981b083030eec29085990302290c51f83b9044a30a20d8c8d104ae2d9a0c0c09d184d04b669e8568800300041f240c3896a00ee004846e800301041dd8beb000200ec61580c3185903f618f856881870764061866b0c3618fa061c511090e179c0ec86ff0e0619ac39b80fd0302055c2c58103038a0424061856101d603a41d9812d0e9e16bc1e881ea8303076430d88ab0532289201dc00117d601041dd8c13001e30ac34c8c2d180e18740d881c5030206d40db803b148628fc0eb82830bce08dc061874f0dfe34e42e083d10e6e05640b182f70ac20ecc35741b184aa0a3a0c0c211030207140d886850d0e359469b80eb0e8622aa0c0c105051e04240ab80eb1aee22aa000cbeb07761664000822f1856304c51f8a43185206041128c26830330a460c83bb008211c428486db0dfe23446ab87190cd6301c0dc80ed01d604e4084810302ae0c7c51784ef05ea0602117c001077630ac6098c19045e309c18f8c070a2a272a117c51f024a08141d4824283bf355c2d2400197d601041dd81df1856304c6148509000217946134001985230ac60381b9096a11c428488d108c219ac2e080ed01d60bd409c81091b6613840cb810307b2177400041df80822fac1dd874d1826194c613417d982e194c61841798cf20b8a020c17900820f820bcc04117f1054e0dc850f0e0103de37f8d2506a1034628d86f08097184c0be404181ee168c02580f701a21fcc0a983bb04ca0fc4170827709c635946b6810f01d208bc37f8d2500aa21e4020845b0ce228d45188c03049e05e40ef82f7063a0dfc139415381ee054c2d142e18dbe19c214cc31f1805054e07b80d100960eec14c815307e20f5c13f8759062e0ae417186cf1a9a0e643ec429987760a2c0a9c3f107ae1fcc2308d5711a2186c171831f02a50a2e28e858d04fe0eac1d141a5828619ac30d80ed034a04d213ac02d184903de06880f682a730840a98c0281ef03dc0d9cc2d0a32301a07bc61d1a6103460d980d10b4503861b9829881a3038406881b304ca0eec07b85990a4609dc08782750a3628d45188c0b05f602840a1836f01d20c0c1704275821e1bf46b286cd01d10386068804b03660994070828b056209d402a87d906d63022145c521024a08141dd82430a36300c0f28c088487000c1be828a81c3053415887d90706090c56940d18366034413240b39a8a377c05940d1809603441dd80e101ed0ac6286851b181903de3ec82b101ed0386070851b18160ee60a180d281c334cc23086ff0e0a377c69280e1021a2e4a070c0e11639034625a852108e21dbc1dd83b90a1a146c60180d118190ee625a852108e21dbc37f813d070b057c18f840486930df41c1800317e10ac61c183b8836706cc1f24275983a300c158827483cb0c7c0af81e50d4d089617d80b31bbe355c6a2829704020b841c28387069210544f541b38096101c5f540d385f6034c1be82251bce171c0d9854481a3000c068837d05720fca203c521013a309c0af8b1b0286193c6bb8584880b1c64387405780ae214a1ffc10f07d7057c5c98d270c9d038e6bb8d728097038c03680e307c20fac02580e307e21a641ff440180aa2c621ffc1d90c360ff40a98b1887fb043451643f180aa30421f5c26501c7038c615423582be0c7c1f582350b5216b4278872105c508d618f815f0d2204dc2d3823487d7057c69c8d4b0b560a52091c1230015038e02580e317f1054e0af88aa81c72fac0a983eb185a301c0ec861d0c361a2409a80e303610fae28a868c87cb30940168c06879f03a432686688097012c08ec06d1855012e025811d07c22fe208ec11d055e0eea1e0c39d0a261002157c513027a0e74200428b914237ac17a83c084eb306c60e828b1805054e0e68c06823b09d4603404b8096054c03683e104ca144c468866b04ee04741ea427780aa30220a9cc2b0096054c60a8be717ee300428a810f0aa22d8a0a9c04b0776054c13b82af17fa02345fa42af87760abc1d4c515180d0abe0888c2f01ea302a13bcbef011a2f920a9cbf903222fac61485090dfa35940a981b91ada30920a9c5090dfa30240a98b1880970f3c025806d80aa303a025c3bb00da0f3c2d1804b055e0e0c13b42af8a261bf46a68d4501ed012e1f085130dfa353423884b50de204e402a8c0d07060e6417388a105720ad417a82af075213842ed804a87c301545fa43d580aa2d821e7cc2b00da0eec1ea8c27079e04421eac09d17f22fac28386f102822d9a1e7c5150a123032036c5990776148c386806d075e292c5268bf317fe305c618814301420bec3788d7306de36521d7c513022203de02a8c0a80db0eec3868c07075e2fcc5ff8c310286057c03680f6875f14540888b1d17fa2fbc08683ae8797043402043c986fa000a155c07902120aaa1d6c48107590f0e24083f0877b071c0cb8157038a2894061831709a10eee3ed8c22875f35c450e43ad82120fc21d0c515087507ee15c8ad283e7275418f86c081a311e4238855f0a42175c2c680d1024a151425784ff03e608ec0fd85770bee00fa1b5c4611bbe121218dc15f06350d9e1b782e085e30bc42d8840c86c301545e84353884a0f0a1a5c31f022d0d1621885f88663050c0a08b8481c7038c020432b8e6231e218dc2c31a760ef2063c4c50862031a188c64f1aee) (ReplayFast.packedGroup 6 0x26e04d82e2824b059c4c2411b80a232d208ac5130a362f2a079c51f024900ce157803300a2014c5e180f300a2014c0ea40f380a2014c5c0805100a600b45e1805100a632d40798cc1021e0cf46d28bae81e712d4238876f0a0e03be30c833c818305044c340bd8536353c19e40a5861e0a841894081896a1dba019c053023900b60168033014a2c9c0408c65063a2fac2df8317066a0c6c62e4081806600b418e8beb005a00cc052815f07ce070c04081eb18d2143c4d98d38814b00cc0168b6f176205740528081164e00e405e8c65058604546e040bd805a00cc62b802d006612e4160827918ce11c439e8c6b00a207345f5854b11b902960168033176205745b780ef18ba05bc04080a518ca2c9c0608039022a1ddc02881e303862faa052c02d00660574593803900a22fac17385bf03860ccc17a80e518cd02060168033189100b601680a50066046c5c7402d827a16fc0e182f5005a0cd418b8033010202f432385b7169502f65c8805b19e5020609e83e70b7e070c17a802d066a0c5c052803303d602f42db8b0f01022d3a05ecb910da607ca052c02d006603cc64d85bf03860cd465482f5062e16dc59b402d806600b45e78033005a2e3c019802d193601de0a08076805b00cc016813d0b7e070c18b82f50c8e16dc59b8b4b162e05742df831703860bd42db83e7053a0d6c0f58b0f02822d3c0dc868301da379c15e82bb0cca19a41c38d3d0c6e349431982a7004e0e442f5841d15da0e7a016c02d006612e42cc80ef027a16fc0e183e7062e0d640d081ef003e05441788315081e02a40528205017a04bc5ed820b02de06e418688a900361f02097c15d140604ba0f7c033027a16fc0f78bd102ee0ccc173854f17b107be019813d034216fc0f7833305ce07d4117c10f145a06bc30a41f582362e720f7c033027a06841f381c3172203dc679835b03d633e436981f5168d06862df84b904ea32a45c082e705aa0ccc662822f198504f6019802d01e62d9c08dc14103e6069c37840f3805a00cc60340d1977a2cc40d08c9e806703440e182f50b7e0c5c079803300aa310c2db8b2281e703cc019811b0b7e0cd448c411b81e600cc18e84b917d22f9c1ab852517e60bd428986f111420d2436640f38066046c06881c305ea16fc0198055062e03bc5d68c4502ba2c8c01c80e503de313417f857081a30c741328033827a16fc0e183e7062e0344079824700aa00cc598424796f62c3428d83fc81e70bd432385b701e62c2c588851b03d622841c18b1281e70bd42db86470282015459c86f103d614f2068c13d03860bd407985bf066a0cbc1f380d1171a2df428d88a106fa0e0c6e18b95081e000c18a40d181e604f42df833502821e5c0688b3283d712e412382c8827b0c741ea831d027a168c0a084b905c2100209ec0f3063a12e40a0813d06ae07aa1adc1c30b7e0d6425c873d08e20d0618a8443068103ce02a80f285ff0b9c19940f381e6072e5de8b7b06b62cc2079c31d09720dac0e182f501e62d5c0198b1481e7057417f8b0b021a03cc6b7867306e6072a17fc0f7028200a4378810d0a26143417f8b3886d72e9c58c8b6106b7050408685cc83d707ac378435788fe055218ec051005a0c721a8c2c106f50c8e23d8154863b014c62443038a1e2f7217fcb3f0ca22cf2016c02d00a62782016c02d00a628ec25c814100a22cdc170c2c10b0a0dec334422d845a19a2157c05314750a660a18986852b0df432a428380a22cda016c053005909de0ae864e84ab144c28d8cb0805b00b408e847b04a909d66608b8101ee2f0a12ac0511982093e02d8b80848f12e42d882f308d611e406382f1062a170c2dd84430d7500b601684b908de141c02880e382fa2e02016c02d01c60472117c14b03e608bc37840e389720b240c780e283ab2e046618c9b03aa2cda071c47101c5068608682e481c7007c37880e3048e1eac0d08b81198a330c1178c9a848f2f745ed8bcf16b208be295852906b500b6117802d19e508be117818f097211bc283815f139e34e41238356845f063c1178bd902ee153a117c9cf021e03dc172805c83e70504071c0e301d900b6043802d195104760288ca881ef05043d1407b80f6047400083e503e6144c28d80f683e701ec1dd811d045e0f94127851b053a30240f98c00845f01ec000822f0a3607ac23f8c02845f000460c847f00f608bc61540f797ea1204607407b8776118436280f704aa0474000807b180e2fd46018481146e303a12ac0010906047407b807b17e903de12780f7023a01ec604424f97ca047403d41f383ca300a0d9c15f063e1dd423082950d8a15744ea411d800211e408e83bb000211f423c81f3036608bc23086c5146e0c8c603422f83d60ea20f9c00108f611e41dd8c1f055e30620d9cbff07822fe20c0c55b0ab207ca0bec1410de1033e3f981b280f7015413a4041801a076c13f807b0866033a000c18102fa0004020805503b623cc0a08b6082fb0004117817c848705a417f422f87760f04036417d800206040be813c844b147c0928205048505f6000817d0b4506d6193867082fb0eec0be80010d3206d20f5c5130a36303a0bec00100820eec0f5817d0e9a01b43ec838300aa30241258b1883d7000402083bb03d605f61d7817c83d7027428383bb036b11842e082fd07a9060613280018002))) (q (ReplayFast.packedGroup 6 0x14642878515059a2d441638b4c85ff07fc58742f1965a00745a942e38bb61382170c2d9033d0b5e06b819106850b365a7819116a508660a082570b4a0c1c38b86330432132a164c2fd0915093e17e8483049d0ade17e8130855f310c5bd822903fd086600d801683ef234442b861b021207dc05a405b80b6086463642a18a32146c6764299815a2dda145c2fd08b50a1602a8bf8850705041e9427f80aa321213bc141026909d65c781ff91a2154430d810903fd099662b8c3d18d62dbc28a81f2805300a400e8c6483a313d40e840958686064404a424f83fa1704084868103ff07fc0e340e98dfa35946998d3701d2153c099810903ee31e2123c4bb00ba2e945d084b5084509163a68ce8845f330c28a8d1281df025407742298ad633ac28a8c9a841f050c02f4209828e1bc20f2c727068a0ada0aac4b702a9065e24181e5015d064e19682cd04d9062e0c58197032629ea0f2c5c503c907d60b2831083e70bf437e8d4d129a133c14b41ef842201ca0f2c489088a0cfa0f1c2090cc2009a0d6c4830ca5049e06e8126834311ec145413d88f61e1206ac4250e0d025628d8094817f035405f40c382ca1892055c2110a6901d623f83ab0eb21b5c2e282d680530074624802918d607342cc805100ea06845d84075803a312428a802d00a201ec0648b6f18ae0bf469880ab1ac500a6014847f0a420074624827f0eb20c5c15c8c570f4a0bec0618c66805300746248c5d18ae0afc18f83bf0c8e10f428782fb06fa31a40018c66803b04f403a801d005207d20cfc05100f50606107807a827b08bc03ac075003a093a087c141170101d60148cc1003b0154087805b16f6043c03a801d005a0afc029807b01c234f4692898103021c6a070c6b501c21bfa087c10f005232740d48b82821f01d4014802d196e326408782bf16fe32640a0893d0a5a1954183879f079232ea03ac02900ea327402d8b7a80eb00a400e802d027a067c23f83ab0b8a01d402980c900f5067e655805b16f904f609e8029033e06a45c48b830a2609120cfcb0b00522cfc59c8513021e154207ac31f022901f628a8cf880c7018c6e1402980fa00b401480f5029b04343368b9281eb152404380f500aa053458740f580aa2d22014c0291662031608680c4805300b4014819f166e03d465a419f966e043465a8ca908f6026e0fe8b808053067c0868029013606b20d9c2f507dd06b60d680f705f60bf45c241ad896a11c407b82fd16fa1dbc28383fc8053067c086802d00522dfa0cfc19f01ee0bf458541a985fa03da0cfc02d166906061c981c50ae5053604f80c0824b015464c41158dfe352c69e8375054d03de245837306f23542062c02916f501f6062807d005a01ec51d811b00a22cdc07ac10d01370c7c04d8b9281df035c34b40c5818a01f4016807b08f60a0c08680ef013a141c51640ef80a20fac66140c580fa00b408e807a80fb00b4019c05300f5007600e803301a201f4016801d006601dc06280ef00aa07945ec40ef8a1e145402a8bdf17ba11e41dc814d17b5031602a800901ea2f6437f81b317be11e41c2409f828206bc0d380ba80fb00cc03e80c5179d01f6062801d0066027c07781ad035e069c03e821f16b503be07a8bd8813f0314016801d006601dc5e8847b01de141c04e809f16b20bf40d3864481df11ec5ac814105fa19140d18dea8183234423086350cd6377c6ab80c081a301545e740c580aa007203bc05517a900ce00e802d006601dc06280ef02ba01540688b9c81df057407b88a500aa1a0433d86331bbe355c6b280c119c903160ae80c517320346087819e818b03dc02a8cfc80ef007401680330b3201dc06880ef064203140ae81ad035234e2077c02d003a01dc0688055171e05745c8847b161e0434077801f079e2e7a077c09d0a0e2612068c055172d01de03b801c8183050417e878701da005c14d829707ea06e40db80b1076e0ce41c4401d803a03040688bc707fe2f12068c0c101a20cc43d140d1803a03046658277028619ec6b285851671030600e802d01a203045e18bc5021e153c0af813901de04540378505145901be25a828d00de0bd427987a0822b0c5c13f845e81df045451640c1803a09d406880c1021e059c6b7887903de19ca060c0d1003a0c9c077859d01822e0a077c00306fa32741f782fd1705034600e802d178232dc07b8b7e803b060400e8bc702be050c327867b1aca161458a401d827a06040ea81670066166407781250a46034400e83b903c50496092827705321a040f7c3791aae0a12092ccd30a1a049459d401d85ca2cec30a81a1003a1c720f1c10d167503be0778cd51946050c25940ef8a2618ec64f80ef1709060609e80330302078c5df81f317860f045e541e388e212d43b7850707fa2c520c0c471096a078c0f7873d198e059c1908599018a06040d941ef83de07ce23886ea83df07bc1e08cd90a1a03045c441ef80060df419083c1194611045c441e388e212d40f18ca90ede141c07141e388e212d439e832708e212d40f1876f0a0e1bc44a68d3302720bd446b822883d713cc2e441e384aa03045be41a1864e031209ec02d16fe00a40868b34813735f42b4409785fa0f1204ac5130a1a3362019c05313ba00b4029803302360c840ae809b0c6e009c04a80971b09026e33e86d10136363a097c47f0299) (q (ReplayFast.packedGroup 6 0x1d62898cd51712333c27a82bf05a101b61148ca3193a11841ce86c512ba2cc2027c21d001e013c02a8c9700da2df2038ccab05d21f5a036c14104ae1af438b806d195a0644657850d11a101b618381bd053632ac1c18745195d013e029821d00aa003c0368191009e2d84158825c80db12e40088b191802302c160837b0b49013e1f381c7019203ec0b4802b85220192008c4b907ce16fc0e181c70b6200ac17c8314801f00440368075009e01ec007804109060794038811b003205e466340719a0a0064664404f80ea120c036801102aa0cd438f826d05da0ae43768243009e155c018807102ae09440424075825a004403680cf00f601d408e89e1042609dc3408d5700a2112c65a412d802201b4067871300f5033e036801102e608dc51e80cf023a074c234848108fa0bbc1a183170259074e0e9824084b71af414941d383a62782120c34304ba2782067c0cf180e07bc5b34237985a01d60288cc880db0044019806d090600440aa83350e3e09b417686ed0486013c2ab807104ce014c3c488f280db01d4008821d00da014c1ea80738902074a036c24100a60d0c036830500e62d92036c06d073a08dc69986c51a6e24a458c80e7161109060298c11163e308461a839d0741087601a891880eb0044134402f99f634145a982c103e1004603a8011005e06640e48cb5193607ce1278b808393120c00c8d05172e146412e419985e23122017c02f002103fe1978d0e810b315c5b7827918cd016664d8b8106361af42284011843a00440cc80cd04b5004603a8173002232a46648b3719362e04160805906361af4468829300cf0d0c18782ab19850166234848103e6331a008c07502e6032410e830d07be0044240834300b203fc37f80671a7a0c5c0e480850dae0e4c1538cfb03de2e42008c21d07be0324186807502e60a4425e801102ae05a401f80b70146081412081db02da0e9c0918251803e23ca120c3431a7105ce01a8c5c80ff314c5c5824f197d01d60b98483076a032410e807f005e0f34128815700ea0fa4102844f032e0c5c02a82411b0a0b4c65e42419b0a32fa0ebcad304e60baa0e9c1410be105ce0e9848101920034148812b02ae05cc05b80a3040a08ec1208545032a34e20e9c21d019a01641a1805503a631145998b7d0aa2234408c825708fa32aa0e9c1d703a608741e680c9068600d419d80ff00ce1bfc18b8d3d06590cee0e38169007e02dc051820504ba2e2c3a78b8884b70fa42278196838f032400841998676096a066c427019904ae240800d07860a440b4812a82f30f6c10985e702f219fc18b84e902ae09b44e88199038d0cde6618337198100be19a826d090600bc38f433982321542121c47d04850cde3eb8b36865f2d4c3eb8d14865b290459f856919450c7628d863c8637095c5c0430f8baa33242858cc485e70b0c3eb42ef85e60bbc20483ed08560c32096c6b90dfe04b45a5430d888e0cdc52242ff88ea108a178c01918bd0bb613686ed09f10b8e5b6814718c1096e21383e8805f032410e802f07be0d4a0cbc19700cd07ce1bd823683570b040f94079890205b403c81ab0b0d08fe1ce84c2843b032407d8dc3047e087412d893082f3179c28883db02f106160c282ec85c30b040a742ab896e14ca0c6c393031908463a08296806b00d416d82ab04222c9a155c2c1124a0bf439f421180aa2c8a01ac03504ce1c4c5f5418d83b60aac1e14035806a317c09bc055188d018e2df81c3062e0bd42db405981920f1c2b9403585b600d4031805516462dac02c8bac80c72c9c5b78bb100b30b0401c832902ca124a01ac0c905b600d418b832f026e070c1f380631b8602e402c831503921b5c00183a7072603bc6a04137826e063402a8b2718da30f42b482110ec104de09b818d98922c8c16085691a7a038209bc05504ea2c9c63686b90ad2084463286c308fa34dc09b8157002300440814035819200d4066875302ae0634227845502460b8c02a8b2316d60b8462642e3964e2dbc63382e1858209e216bc51b0a2e314a0bcc21302f10b360ed8572858f0724377429f8a361b6213ac5190a3631b2137c05518da02ac5d842658a1a145c63842479b1e349c5d74245858622ea0f9c37b08c1065e0c68752824712dc0e4829f05dd01d607d80c904a201d2041c055003101d61f4840b0145016e28c8b52803300645b78c5705fa016c0418c6a80b7006402d8c5708f62dbc28a80ac80b701d400c8b6f18ca00a402d4075803230f403a80dd18d614545b781f318ad01d600c8c3d05b20b8413280750756065a03fc011038d006600c82e100fe05346428b7705fa05041018565026a323c0d1847b0c8901fe04382f1168614640608b0e803300642878519090601fc16b8247049e0914150407f8906007c479807f049e076c114407f971e06b45cf401984ea093c170807f024603745d184830dfa11846b285c105ea00645ac80c904de2e9416e83bd02ae0042137c2e707b20374238874d096a2e842c981b9027a03b4137813905c5006624184610b820bd437e8d65049e006416380ab17490b1e23884830e9a12d45d081b901da03ac09c810909ba071c08284ff11fd048e16681ad04e901fe163807f19ca093c5ce407f82321bf42a8804b0c4e35946a68b8f025201fc18982c507f6048a166cce7049e2e7a163c48305fe) (ReplayFast.packedGroup 6 0x10667180191935006e008801b007f01041d582cc8037003c0088483031e006c01f8cff0106330a01fc03f003600440078483031e013c00c81ad1935013e6818cb50a2a07dc5cb403f807e006e04680110036013c0418097993e093c5c2408d8022006c0278083001e01ce31d81ad1945013e00d800f0022120c0c7804f1a0e144c46882571735013e00780110906063c00d8055197a144c37a401b801e0044241818f0b32006c0278c5b18de144c0568b70809f003c2cc80110906063c00d863b16e6051c008800f0906063c019800f0022120c0c7851b00a634bc000813302ae071a00dcc6318aa31842898d330c621c141718b6d04560c1c1af8383002e014c00d403f801e0044241818f033100ce0498c46803f000c6574011806600440b9804f0902007c6548cb5063e326c0468b808057000c146837d0365007e027803302e600440158cef19be00fc2878cf7003e143c67b814305f60ee40d28cf30e2e06f201fc03302e600ac027803f1721007e00f8cf4807f120412e402b809e12040198173002200fc015850f00e633a418f8ba1011b095c17e827c80e70044019817300e6013a015c481001a003c0ab81691a7200ac0c0404b99ca012c5a14073803e01ca03ac257012d00fe0078011006605cc027807319c600fc2878d01003f1cec00f800e807f2344335803f1a0206e41d680ea807f000c01f837d04e633f2039c07500e6120418f8b8f019e2e7a03accff028612042f8404f80660044007804f00ea32a465a831f011a03bc001837d193611045c0408d996a326c1a58b8080eb013c0198173001e01d467c8515023a02dc5c840758066013c0b98011011a01d407788d10cd603cc23086c501e904064f289e90d5500ae24f83cd005503d65c7831f0ad22c3a079c14101da06e41a58ce880eb00440198173009e0234007800306fa01d428a8229063e11045d14075801e067c001837d00ea02dc5c78273173902de6998d370bae147c13b8551114a081408481570dc20402046c00f1a061454671808d014734040dc809d897e2e5a046c00306fa09cc67e80750449013e01981730022003c046804f01de02746778cf9022233d204ec0ef11a219ac04e8cff1a02050c4d4408d995232d4661831f1702050c180870b0d9e355c38885a5037a11f4660404f806605cc008800f009e33bc67c808d19e9013e027809d045e08a40d282fb0c3d0276007809d1a26100c675409d8222339c1a58b9e809f148c00785991a0633fc6718515069a23440a18d650de61c4407681b7009e33f427a82bf04e6131c24885830959013e23e8257172d00ce02a809d014600cc6578c970706143445082fd16f900ce02a80a3006600440078c97009e000c1be8475096a0954450822505ea01d4397817503361d4a051c09d0143032407a404f8e76007e027803f003d027602a80330022329c04e800f00060df464c80a101461ad459a86291a7a0b04059c18d0549028e1848b348143000c1be8cbd0a2609cc3ed8075196d024e626863b18a100ce02a8011001e166404980a3014202dc6568caf00662a4c54a80870166325a05bc31f01ea14340778ca119a6120406740b3870602ca050c52300aa028c00780110126166405b8a95152632b431d8cb1090203cc64b82fb0b4a02846ab836681e7050c64b82fb0772296465540b780aa003c0088093019202da067c1df040103261bb83791aa902de07a8092814700d46224093994e024c04eccbb0a1a11846ef8c9907320b0459a40938fb6148c6238cb90b32021c0498513197a120464c809984322dfa049c523188e050c54e8a9911a219ac30d8deb10ae03b4099822703ce058c0ac84a2807f1cec12180990b1a11cc01f81c10125013e079804f0502086a032c24308fa03241ec84bd00ca00fc05b80a280eb175c28f84b508fa090c03a8107020a05ac09080650892168203ac5d708ea147c0fc80650dc1013e07985d70436013c25a80f308ea08f4111404f8bba03cc11d85448057032401580fa803f03240954011801e12e40278173002232a400f80751982027464d80cf01de120418d859e813b12e42308c9b06a22cda03ac47d013a141c18d88d0803f007c6608b3705860cda00fccc308fa326c5c0831b04b62cda008c04f003e00440078129097201d40b98123101233ca094c0cf0da5048e25c80750e8a047636984bf172101d628a850f19f20bfc67b4011809e05cc00f8cf50286003c66f8b91168e0c1c10185650c5a33cc60c847d0021007e0278173001e007c06784b900ea047403dc50f0372184c03d411d9a1633a45d08b4f0282046a067c003071a0e3c09183e3058d01ee0768141173a04a4587407589721d1423e809d0a0e184c03a80ed02822e3c0d58b0e80eb06e4036c25d1741007e00784b9003e01b4240847d00ea145411482df1a1a166c5a8407580f6033c2308351161e134c5a5406d897201b403a411b845a244a067cb4305e6339203ac4b900f601d4042c51f007501ee67381ab169901d642b88d1021219ac30d810301da055c0dc80b5174101b6283803a809f003c10e804f090211f402a806d04aa32ac5be8339166501b625c807500da01ec28980ef199e2e2459f8003057e050408c829480f712e423081d706a20df41c18003167901d6036833100ea1bf42308d4d06a22ce459d85e11615)))) (q (q (ReplayFast.packedGroup 6 0x10e005805100aa010c0324067865215a2032cb6700bb050401e40498a360c0a021cb1b0582304a00fcb4f058233a2005c00b003e01f4622401f8016007c0218c53175a31240248c4707ae0ed40618c508093002c0218b6b003e314c6248517175a120c59180390a5e310c1da8c5103ca179c02e819305ce0124032878f01aa06fa032cc4906ea0dc43c6822b042e313202ecc490a2e312c23082c5077a18ac25540438016007c13a826e8017002c0218bbf003e32a418e809680b3039c0a08d788087002c00f8055008333ec0098b90806705040a9402182960c1c00a40138a3207ba005c01f0066002c5e18bcd0a2e02da005c013001600cc00f8021008207cc65a404180fe037402083d7049e030c5c4404180fe145c1418b7e804300cc009801f0082329428b81ff16f5004e0058033003e010c59b81651992120c5c08141007204cc64d831b0cfa1a0410181d90c6e18cc17a8307198e00840098cc3059e02241308c068087007c019800b0086145c02980dd02ca0b9c1418b6117120f4c5128331062e01c2021cb41194a2e2c05282f5060e014c66b8c11007f0b9c130400b807e00cc241805d0016010c6608cb500b20b1459b40438a2e02740ff8b8316fe046416283d715a603846b18671070218a437d82f7064a03e2005c01f006600fc02e8483001633045c0814101d201b4033400b806600fc02e84830a2e019404681c500e62e0c08c82c508c2138c37f84cd0c561bcc39b838306da002c24b804301bd01ce28b825c80cb01945854071842e02ba032c51703fd017664d8517015100fe019801f171633440a0848311e62d0408c81db06861542019c033007e146402a88d10c36039c5ac403f8066007c02a8be0806700cc00f8055039100ce00f80330122015406e834307a605045d24033812200cc0b2848300aa343c5a98119058a03fc01f83430556175201fcd3903460522019c09100aa33b200fc065003e31145d6805d00e2311c6218c4916d600cc626874d189e0e0c01f4033989212ec06e803280e3311402e8b231886312c1628c471892120c5b58451076a377c049809508c101766248c4302ca2dac02e8c4b164600e40298be50b7e070c17382f506660394626405d989201b4626874d189e149c1c184cd1645007e032805d195201740328c9700e22df40398ca708fa0214656801f00e902160a08073194e11f431d808519620e0c0698cae810b0c1c2f7829a80e732a43a28caf0a1a0e0c2308ddf00e60a6a038c05d00ca2efc0388ca9194e325c04280991959007e1be8383003d0266653846d00d632bc286811716f902160538caa80e3019402e8ca900ca01745df8071195a021404bc28316f9021612a850d09020aac65740738e820512038c07116650176032805d0e9a01cc5e38143177a06b45e08745178a13d42cd8b1480e701743a6852300ca02143a280731986326c0d68cb480e7120c2cc8099012e03740394099997232640298098810b01743a68065010a330c660816506222cda042c05d00ca0ed43a6808519aa144c1418b8480db0c1c0364085828602b40a181f5010a333a056cb3f010b144c1e9405d810a0b64032805d03e60102053c143030d01761da808500ca02b402e8ca3049e2e2202ec63b05b203bc157824f170e01741c182e707b2164c09e81fb014e10b413640ad81de07fc05682ae813b07fc585408580ca021404e8bc301de234430d810f12d5021603280850a0a02de24188d104ae2d5a042c065010a02f465d850d090602da05ec065013a03bc05e805311a2120c12b8b6105ce0ccc2df40bd81de02a4077848304ba02b65c18b8704a62e22054c28316f50216042809d8a42049a042c06501de120c69988d11a6e19ac12b863f170901be64f814312d501ae23a84b5064e0594037813912d604c433e82f50e3207ac397406580d601f4035836100d601545c8806b00aa01946778141056e337a036c16503a10196035836100d601f4035805500da02142408064810b12e4042406597220194141406d80aa01ac0288b470da62e4460c8141038603b417a845880d701ac036805500322f52036c06b00aa2ec45e7806d0e9a1d141858bdb17b2050c2cd8b1680db2f742878bb1090609745ac406b890601ac02a8019008206645a4809d0e9a33fc2d2863300da2e5a04ec019033234040dc850f013901ee17e82fb16e101b6183838a80d701540358165164e01445f585bf062e2dbc01c8025076a0e5414f88d080d70154035874502ca01b4287807b0b7e0b9c1998d39040a028a052c141040625aa03dc74500da143c2418051036101b624180090abe035c036406b80d601ec052404b8a1e012a052cce91a162d3c0288c2903860bd40528ba0814712e41f381c30ec602a2046c48303160a3a03ec05518b901ae004806a80cb095403e403f85fa02f200dcb7f096e2e12008c2e90545003e17e83968003004401f800f0022120c0c780010332006c3a680ef00ca00640ff8b8080cb03bc0518cb4809f1acc1894001802200fc00780110036013c04680cf0106120c04a818f0e9a093c0568b8916160e0c12580531706019400040cf890602540c78055016f234412b8b7e811b004401f808d0022020c15740ad83fe2e1a046c0110906003c0c78124809f003c0088483031e006c3a6891b026e149c02a80ad16d5) (q (ReplayFast.packedGroup 6 0x50413b898700be08145e0802f0775005600e8017002a08d45c540178dfe34946998d3708c2355c15686c502ba261c1908d7f06ba25fc6c78d6b175e229409f813b004e0fdc20b82bd057609240f089ff13f61aba00ac6fd1aca34cc69b84611aae18cc0a08551022e0bf400a80170f0e09dc2c280ed02160c64022808f07f208c424780b08047008c0e5800a8047310c64b801d0046097c598810d0dfe0f2c6b78d3d038a00aa023c4f50551010e16282c906f23572012c025198500160af814704f2022c00285ca807f2e2c28b8b80807b11ec17382610666098a01cc19706ca1d4a017c0fb0f3202e406683e8801b016428d800c8057055c25840258a2e146c66b4023854200ba00fcc3d000300040034011828e0a22005c1cf006a002c62e8007187a004401681988023002c01a8007187a31b40088c69164e312413a816718ba28144c681cd18ca068463540118a16234430d8239140a07845328a690442363c4c38575040e08340bf80568017002c01a891900460044016813700d6007a011c00700220b5c0b7805502ce2c8c5b58039004a008c6b7402598a611cc23d81a118a207942f38781008e013200fc05505b62c8c5b58c4d00f600e400f4011802200b409b852700aa0b6c1648b6a804715c4591401f82ba0392008c011036a0154629401180aa311c6278265006a3114008800718860e0c02984611bbe2f94516829b16460bd401f85708023234430d8b6b189a059c05a400b90b6001e00580070069003628c8d048013146c02d40078012001c5e1800d0012002c16c829d08be0192006c009000e2f040058009000e010c58a8bc313de2ef40068bcd0a6e138c37f815b0c4e34f40598bca800f002c0048007003e0c8400882c103e20b042b48d3d01c22e02008c3210021007e0508b36801b16fc03981c2800f001c00480430016007c00682c1004600ac01e848105560164012403d86860b82011c02300fa0b82006c00b1932326c25b800d08ea0124211802f047e328a006c329194214341228461193a1b1423e82a714820e4c651816d03b600340658a5c80570a74001802b01b5008e160829d005615a435f8d4d042201c200fc00b166a2cdc25b801f00460bfc29e401f865211843628a41054e2cfc1c981db001a05c403c400780160024003832100ce007c0328cc2803f0c8403a801180ca326a003c03d0012002c0088007003e00bc194804a80b332d428b8cbe80970b042b48d3d01c2012a017cca50a2e326a00fc32900de001e14e8b35005e0174230814f0652120436280f1000e2ce2008c03d0012010c00580770016016414e802b0e8a070c1748011003e0bd435f81190c8e1bcc1cd8c9e80ef0a740158b3516761d140c48b38807b0024021800b007a01dc03ec195061d01de194806f16622cf459b8b3b00ba0e0c1158b0a807b0a740158077009601bc286803d19a501be2308d330d8a34dc2b4806e80ef2cc459e8b37166a0e0c28682590385019e59b80658192045202ecb370a2e2d0202cc03d1971012e01e8cc2805f0d0c59b823f167d00ae18b85bf08d9008e59b8513167d007e01e8cca801300bc004801f0086002c0158023010e01545e780c116b100ae02e804b0a362f3c160831f124a00ac17d8bda8097118436280fd01a100be004801f0086002c02a8bd5162e2f3c0178b59004607bc5f0402f80921d1425c8bdb17b2050c08d40238a3614e2004c00b0012015419082d9053a008c02c8ced005e2e92011c00b0086007c00480550642021c2cc804b004600ae0d381af043e02ec09c802b171d012e2cc804a80470c844a688d108c210fc6a583950d8a104c1fb835d07ba008c1d8834f0dd2036408086ab0ad22ada025c0870096069c0d7821f04162e7a025c16506422534468849f0a6a0e541fb81e28013007c005804b00aa002468280598a320192004c00900aa016425b84230686019623080ab0d8a33b40338b5280b301540b2805905ba2d4a02cc05502ca00f416e8d1480970154005801f00860164024804b19c601945a4405980aa0a7402c83e70b7e070c25c85b10681016667f803d1691012e001837d0092338c1848b48809311d41f385bf08a6031a012c2c108c21b1431580b2800f163423982ab0a3a0a9c15183930572001c1d18184803f002c02c801f00ee012402a8b17063e11843628569179d007e0058055004a007c287804b069611843628067161d012e28781b906422d0c37e88d108c2012c6b283950d8a11f4075835d021200143aa8102803f002c012832100aa007c67481f11741009602a80590016338c6808b490a1e0b82011c02500460584330407385ea0c5c2c040598086002c039807d00aa2f745f081b900b22d6203ec1c305ea01545e78b1717ba0b040dc81770d0501ce005807300fa06e402a807f037217541708b0f00b22d4a03fcced00b22e3a03ec0730baa01540558d1880e7010c00580730a1e06e40e182f50b7e0c5c02a880100fa16dc5c7407d82821172039c04303860bd40058055169e33a400f8ba1052e00e40a0855480bb015458b40438086002c0398ba718022c64160805d16c101d619082c1112901c665d8cb5042a326201ec14312d600f4038867b000a198a039c0431456010c0058053166e2e0401c814100e30ca40b281bb12d5019635a8d3d00cd010e0218051143d) (ReplayFast.packedGroup 5 0x102025c02918b9012602a801e808b000c0514007800e07b201ec8d10cd6186c33781a304ed004e009801a807300146394033800a30da017cb290aca31ea013c7530072065c1b482b28013002402e401b8036325200cc513009d003e00c8c78800700cc02a8001006600ec0078471096a31cc00183e70b7e070c39e82f5002a1b240638c7e800700ec6398b750066005c17e804500060df401d8b7518e6005c17e80270066032445040278076009c0008b750076009c0008c73096a003c01582d50f4e00cc01786c905fa00f400b40338076003c23884b50002012402580330b7e321439e8709062e1c54596404b800200ec63c40498076009c63c403b803a00b4014819902e500a602a8004801f0004007802900aa0014007c00f053a00040138c7918e631ec0178b29099a0df41c1800318fd00be63c8049002a04bc63f402585062dd2007c001001e00ac00e89190051003e0128001005e31cc63d803b002e003c5ba403b8e9231ca017c0550002009401981c305ea16fc18b8c850c8e323a014c02d005200ba019c03300aa2dda019c01700aa007c01987a7190a000c1be802705fa123414d4027896a009c025852108fe00ea025c0270002012c0c887a70e1201342df81c302aa0ccc17a803d074a002c15a88d103720ae433580eb1ba209aa026c0270002012c3848017009a015414c404d800209fa025c0270002012c04180168097009c000847b0e1212d41f384df00961e9c468800b0cd606e402a8271191d012e2df83e7018d009e0008026809314342e940458f4e0e0c119404382861ec200bc017191500fe01a8c3a805f322c00e8c5e805731d4013c0551911009600e803480370154641401780aa31da00ac5130a363202006c32b00a20a12002c00d000a00541fe8b0a802b00140be800d8036001400e801500fa0d0c28b847f001a0aac0128017004e0b940868b40802f007437c8342801b006c0028017002a007402e810d001a0d0c23f851703fa2e2a00dc00501c6001400b801d002a01f41a1847f00362f0c0158cb505560752015c015000a005c00d8bc302ba00746648b37021a091c2d485ad023d006e00e83430df200741a1847f196a2cdc086809a802f2cc40628005802a3124005815f16d6001401682d704122c8c626898d096e0c8c6254005988600545b58c47164600146268c490592010c283850d05ae312c0f48080802b005c00d801502fa2df2011c14111c9006e00a8c45003a0c746544017988a00560118035002e005437882d90286050400d81ab1615005e00b8034804f14dc29d4017803a00fc0a0815f0aa6017200acd331a6e007400a8cbf16fe))) (q (q (ReplayFast.packedGroup 4 0x4400b800f0976004c0088017060e03da008c043053a0c1c00c8007066a00740ab8031006e008431886330cce1adc699801101da0a6c00d852b002a1e9a00ec3070266074413c82030572240c5974019860e05944b5806d014a008c07282790d0219ec0c183551bbe359414d80ed076e079c03082ca802b00d400c84b90a4a093418a818f08c612e4292833500020d8c1b280150aae01a40184019803a0004016802a802b12e4000802d002a007c005803f187230fc292811305ea310400c8b20802b00e4000802d18fa31cc5ba8c7918f6004c2698113002900e6000802d0082010c01c4041800200b40094039805a0004143827b02261c240ee8d3311a234dc335800102a203b42cb8135005a08140ce8045115e2ff427a8bfa806b00b400084b905aa0074015c29d006a004e00e802b0026015401c801d0056004c02080150a1a1e9c00b8517003612e43288c7b057e003400181c318fa0bd40a18046808300e453c801d0056004c00b8d330c6234dc02084b9096e006c63e820f0286215c38081e716ea08ac13b88a50bfa0e04113820d02f602fa020c1ab1651004e00b8c7916ee01445fc8013190a018c596402b805600f663c803d013e2dda01ecc79007a2dda015c02b00aa2dd2015c1a913610076000802b0096001402a8005003a) (ReplayFast.packedGroup 2 0xcd40134003807a003c399800300222dd2001c03d001a000c00d851702820d1c00680030036001c00b803d051631ca003c013001e004463e84b718e62dd40a08015000e149419182f5005d0056008800d007a003c63e80030036145c012401180aa00f2007c7bb002201540078b7480232ddc007c4bb0026)) (q (ReplayFast.packedGroup 1 0x2c0048b5311a2186c0738b0e80170154001400580760002001c005000300040018007800200cc02480050052001c1788172800f05cc00580050d42) (ReplayFast.packedGroup 0 0x38001000605340028003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23764 : (runProg 6 (evenMask 217) (s23764,get4 s23764 0) p23764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h74 h75 h85 h89 h105 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have good : Claims4 f s23764 := ⟨⟨⟨⟨⟨⟨Z158,Z5203,Z158,Z158⟩,⟨(R u96 Z1457 96),(R (R Z6062 u70 70) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2362 48),(R (R Z7434 u89 89) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3264⟩,⟨⟨(R Z590 u11 11),Z5391,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1649 96),Z6420,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2616 113),(R Z7586 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3524⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5561,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1934,Z6704,Z1934,Z1934⟩,⟨(R Z2890 u119 119),(R Z7800 u105 105),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3769⟩,⟨⟨(R u32 Z1215 32),Z5776,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2141,(R (R (R Z6985 u70 70) u89 89) u105 105),Z2141,Z2141⟩,Z3054,Z4825⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5272,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1516 u85 85),Z6140,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2410 48),Z7460,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3335⟩,⟨⟨Z660,Z5416,Z660,Z660⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6506 u89 89) u105 105),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2671,(R (R Z7694 u89 89) u98 98),Z2671,Z2671⟩,Z3595⟩,⟨⟨Z1024,Z5582,Z1024,Z1024⟩,⟨Z1990,(R (R Z6793 u68 68) u82 82),Z1990,Z1990⟩,(R u113 Z2930 113),Z3824⟩,⟨⟨Z1258,Z5813,Z1258,Z1258⟩,⟨(R Z2214 u11 11),(R (R Z7019 u70 70) u105 105),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3111,Z5001⟩⟩,⟨⟨⟨Z360,Z5304,Z360,Z360⟩,⟨(R u96 Z1549 96),(R Z6322 u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2471 48),(R Z7499 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3395⟩,⟨⟨Z740,Z5479,Z740,Z740⟩,⟨Z1822,(R Z6564 u98 98),Z1822,Z1822⟩,⟨Z2750,(R (R Z7712 u89 89) u105 105),Z2750,Z2750⟩,Z3644⟩,⟨⟨(R u21 Z1101 21),Z5685,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2028 u119 119),(R (R Z6838 u68 68) u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z2993,Z3860⟩,⟨⟨(R u74 Z1352 74),Z5848,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2261 48),(R Z7120 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3155,Z5088⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z5353,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R u96 Z1602 96),(R Z6368 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R Z7541 u82 82),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3467⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5529,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6624,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2785,(R Z7735 u98 98),Z2785,Z2785⟩,Z3713⟩,⟨⟨(R u21 Z1162 21),Z5743,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2067 112),(R (R Z6935 u70 70) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3021 u51 51),Z3878⟩,⟨⟨(R u32 Z1418 32),(R (R Z5992 u68 68) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2331,(R Z7157 u105 105),Z2331,Z2331⟩,Z3208,Z5168⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5217,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1477 21),(R (R Z6074 u70 70) u105 105),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2376 112),(R Z7438 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u9 Z619 9),Z5396,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1653 96),Z6432,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2645,(R Z7598 u105 105),Z2645,Z2645⟩,Z3561⟩,⟨⟨Z989,Z5565,Z989,Z989⟩,⟨Z1948,(R (R Z6716 u68 68) u70 70),Z1948,Z1948⟩,⟨(R u49 Z2895 49),(R Z7818 u105 105),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3793⟩,⟨⟨(R u96 Z1229 96),Z5784,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2159 u10 10),(R (R Z6990 u70 70) u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3077,Z4874⟩⟩,⟨⟨⟨Z336,Z5286,Z336,Z336⟩,⟨(R u32 Z1521 32),Z6160,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2430 112),(R Z7471 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3352⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5429,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1796,(R Z6524 u89 89),Z1796,Z1796⟩,⟨Z2675,(R (R Z7698 u89 89) u105 105),Z2675,Z2675⟩,Z3616⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z5597,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨(R u55 Z1996 55),(R (R Z6807 u68 68) u89 89),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z2953,Z3829⟩,⟨⟨(R u9 Z1266 9),Z5824,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u75 Z2233 75),(R Z7075 u105 105),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3118,Z5061⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z5309,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u32 Z1573 32),Z6332,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2475 112),(R (R (R Z7515 u82 82) u89 89) u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3434⟩,⟨⟨(R u75 Z761 75),Z5487,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1840,(R Z6574 u105 105),Z1840,Z1840⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7717 u89 89) u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3656⟩,⟨⟨Z1113,Z5702,Z1113,Z1113⟩,⟨(R u48 Z2035 48),(R (R Z6856 u68 68) u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2997,Z3864⟩,⟨⟨Z1369,Z5858,Z1369,Z1369⟩,⟨(R u112 Z2285 112),(R Z7125 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3163,Z5111⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5361,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1607 96),(R (R Z6375 u82 82) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2511 113),(R (R Z7549 u82 82) u105 105),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5537,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1905,(R Z6636 u105 105),Z1905,Z1905⟩,⟨(R u55 Z2797 55),(R (R Z7751 u98 98) u105 105),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3733⟩,⟨⟨Z1180,Z5748,Z1180,Z1180⟩,⟨(R u112 Z2074 112),(R Z6941 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3031,Z3882⟩,⟨⟨(R u32 Z1425 32),(R (R Z6003 u68 68) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2342 u105 105),(R Z7402 u82 82),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3223,Z5179⟩⟩⟩,⟨⟨⟨⟨Z263,Z5248,Z263,Z263⟩,⟨(R u21 Z1484 21),(R Z6092 u70 70),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2401,(R Z7443 u89 89),Z2401,Z2401⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u9 Z625 9),Z5402,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1657 96),(R (R Z6496 u89 89) u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7615 u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3569⟩,⟨⟨Z995,Z5573,Z995,Z995⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z6725 u68 68) u70 70),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R u49 Z2904 49),(R Z7824 u105 105),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3810⟩,⟨⟨(R u96 Z1238 96),Z5792,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2183 u98 98) u105 105),(R (R Z7002 u70 70) u105 105),(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,Z3092,Z4899⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5292,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),(R Z6305 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2435 112),Z7481,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3375⟩,⟨⟨(R Z694 u10 10),Z5456,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6536 u98 98),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2679,(R Z7703 u89 89),Z2679,Z2679⟩,Z3620⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5649,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2010,(R (R (R Z6829 u68 68) u89 89) u98 98),Z2010,Z2010⟩,Z2962,Z3842⟩,⟨⟨(R Z1276 u17 17),Z5830,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u48 Z2247 48),(R (R Z7088 u82 82) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3130 u53 53),Z5068⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5330,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1578 32),Z6348,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2479 112),(R (R Z7520 u82 82) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3452⟩,⟨⟨Z777,Z5505,Z777,Z777⟩,⟨(R Z1865 u98 98),Z6584,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2775,(R Z7722 u89 89),Z2775,Z2775⟩,Z3663⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z5712,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R u48 Z2045 48),(R (R Z6867 u68 68) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3002,Z3870⟩,⟨⟨(R Z1385 u11 11),Z5865,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2303,(R Z7138 u105 105),Z2303,Z2303⟩,Z3181,Z5131⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5374,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1635 32),(R Z6392 u82 82),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u113 Z2549 113),(R Z7565 u82 82),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩,⟨⟨Z941,Z5541,Z941,Z941⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6652 u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7774,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3759⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5757,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u9 Z2090 9),(R (R Z6954 u70 70) u82 82),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3035,Z4760⟩,⟨⟨(R u32 Z1432 32),(R Z6020 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2346 u105 105),(R Z7408 u82 82),(R Z2346 u105 105),(R Z2346 u105 105)⟩,(R u55 Z3229 55),Z5185⟩⟩⟩,⟨⟨⟨⟨Z300,Z5263,Z300,Z300⟩,⟨Z1508,Z6120,Z1508,Z1508⟩,⟨(R u48 Z2406 48),(R Z7454 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3326⟩,⟨⟨Z634,Z5407,Z634,Z634⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6501 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2659,(R (R Z7689 u89 89) u98 98),Z2659,Z2659⟩,Z3579⟩,⟨⟨Z1005,Z5577,Z1005,Z1005⟩,⟨Z1978,(R (R Z6782 u68 68) u89 89),Z1978,Z1978⟩,⟨(R u49 Z2911 49),(R Z7831 u105 105),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3820⟩,⟨⟨(R u96 Z1245 96),Z5805,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2200,(R Z7010 u70 70),Z2200,Z2200⟩,Z3105,Z4932⟩⟩,⟨⟨⟨Z354,Z5299,Z354,Z354⟩,⟨(R u32 Z1535 32),(R Z6312 u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2457 48),(R (R Z7491 u82 82) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3385⟩,⟨⟨(R u74 Z704 74),Z5469,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1818,(R (R Z6544 u98 98) u105 105),Z1818,Z1818⟩,⟨(R u113 Z2724 113),(R Z7707 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3637⟩,⟨⟨Z1095,Z5669,Z1095,Z1095⟩,⟨Z2021,(R (R Z6833 u68 68) u89 89),Z2021,Z2021⟩,Z2984,Z3854⟩,⟨⟨Z1316,Z5836,Z1316,Z1316⟩,⟨(R u48 Z2254 48),(R Z7100 u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3147,Z5081⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z5336,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u32 Z1582 32),(R (R Z6361 u82 82) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2483 112),(R (R Z7525 u82 82) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5524,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1871,(R Z6604 u105 105),Z1871,Z1871⟩,⟨Z2781,(R Z7730 u89 89),Z2781,Z2781⟩,Z3675⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z5728,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u112 Z2058 112),(R (R Z6894 u70 70) u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3012,Z3874⟩,⟨⟨Z1404,(R Z5879 u70 70),Z1404,Z1404⟩,⟨Z2313,(R Z7152 u105 105),Z2313,Z2313⟩,Z3191,Z5146⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5381,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1644 96),(R Z6407 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2603 113),(R (R Z7581 u89 89) u105 105),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3515⟩,⟨⟨Z967,Z5549,Z967,Z967⟩,⟨Z1927,Z6672,Z1927,Z1927⟩,⟨(R u55 Z2844 55),(R Z7780 u105 105),(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z3763⟩,⟨⟨(R u32 Z1203 32),Z5767,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u9 Z2102 9),(R Z6966 u70 70),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3048,Z4789⟩,⟨⟨(R u96 Z1446 96),(R (R Z6048 u70 70) u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2352 48),(R Z7416 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R Z3258 u119 119),Z5194⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5204,Z159,Z159⟩,⟨(R u96 Z1458 96),(R (R Z6064 u70 70) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2363 48),(R Z7435 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z591 u10 10),Z5393,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1650 96),(R Z6422 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2617 113),(R Z7587 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3525⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5562,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1936,Z6708,Z1936,Z1936⟩,⟨(R Z2891 u119 119),(R Z7801 u105 105),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3771⟩,⟨⟨(R u32 Z1218 32),Z5777,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2144,(R (R Z6986 u70 70) u89 89),Z2144,Z2144⟩,Z3060,Z4848⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5275,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6144 u105 105),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2411 48),(R Z7461 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3337⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5417,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6508 u89 89) u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2672,(R (R Z7695 u89 89) u98 98),Z2672,Z2672⟩,Z3613⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5584,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u55 Z1991 55),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z2946,Z3825⟩,⟨⟨(R u9 Z1260 9),Z5814,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2223,(R (R Z7020 u70 70) u105 105),Z2223,Z2223⟩,Z3112,Z5007⟩⟩,⟨⟨⟨Z377,Z5305,Z377,Z377⟩,⟨(R u96 Z1556 96),(R Z6323 u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3399⟩,⟨⟨(R Z746 u11 11),Z5480,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1828,(R Z6568 u98 98),Z1828,Z1828⟩,⟨Z2754,(R (R Z7713 u89 89) u105 105),Z2754,Z2754⟩,Z3645⟩,⟨⟨(R u21 Z1102 21),Z5686,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2029 u119 119),(R (R (R Z6841 u68 68) u98 98) u105 105),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z2994,Z3861⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5849,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z7121 u89 89) u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3156,Z5107⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z5356,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u96 Z1603 96),(R Z6372 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2506 113),(R Z7544 u82 82),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩,⟨⟨Z894,Z5530,Z894,Z894⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6628,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2786,(R (R Z7741 u98 98) u105 105),Z2786,Z2786⟩,Z3715⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z5744,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u112 Z2070 112),(R (R Z6936 u70 70) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3023 u51 51),Z3879⟩,⟨⟨(R u32 Z1419 32),(R Z5996 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2335,(R Z7398 u82 82),Z2335,Z2335⟩,Z3210,Z5170⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5227,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1480 21),(R (R Z6076 u70 70) u105 105),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2378 112),(R Z7439 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z621,Z5397,Z621,Z621⟩,⟨(R u96 Z1654 96),Z6444,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2646,(R Z7605 u105 105),Z2646,Z2646⟩,Z3563⟩,⟨⟨Z990,Z5569,Z990,Z990⟩,⟨Z1953,(R (R (R Z6720 u68 68) u70 70) u89 89),Z1953,Z1953⟩,⟨(R u49 Z2898 49),(R Z7820 u105 105),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3794⟩,⟨⟨(R u96 Z1232 96),Z5785,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2162 u10 10),(R (R Z6991 u70 70) u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3078,Z4881⟩⟩,⟨⟨⟨Z346,Z5287,Z346,Z346⟩,⟨(R u32 Z1522 32),Z6164,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2431 112),(R Z7472 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3357⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5430,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1797,(R Z6528 u89 89),Z1797,Z1797⟩,⟨Z2676,(R Z7699 u89 89),Z2676,Z2676⟩,Z3617⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5603,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u55 Z1997 55),(R (R Z6808 u68 68) u98 98),(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z2956,Z3830⟩,⟨⟨Z1267,Z5826,Z1267,Z1267⟩,⟨(R u75 Z2235 75),(R Z7082 u82 82),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3121,Z5062⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5312,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1574 32),Z6341,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2476 112),(R (R Z7516 u82 82) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3437⟩,⟨⟨(R u75 Z762 75),Z5502,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1843,(R Z6575 u105 105),Z1843,Z1843⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7718 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3658⟩,⟨⟨Z1114,Z5704,Z1114,Z1114⟩,⟨(R u48 Z2038 48),(R (R Z6863 u68 68) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2998,Z3866⟩,⟨⟨Z1371,Z5859,Z1371,Z1371⟩,⟨(R u112 Z2287 112),(R Z7126 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3175,Z5113⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5362,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1608 96),(R (R Z6376 u82 82) u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2512 113),(R (R Z7550 u82 82) u105 105),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5538,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1911,(R Z6644 u105 105),Z1911,Z1911⟩,⟨(R u55 Z2807 55),(R (R Z7752 u98 98) u105 105),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3741⟩,⟨⟨Z1191,Z5749,Z1191,Z1191⟩,⟨(R u112 Z2076 112),(R (R (R Z6948 u70 70) u82 82) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3032,Z3883⟩,⟨⟨(R u32 Z1426 32),(R (R Z6004 u68 68) u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2343 u105 105),(R (R Z7404 u82 82) u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,(R u55 Z3225 55),Z5181⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5250,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u21 Z1486 21),(R Z6096 u70 70),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2402 48),(R (R Z7446 u98 98) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3318⟩,⟨⟨Z628,Z5404,Z628,Z628⟩,⟨(R u96 Z1658 96),(R Z6497 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7616 u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3572⟩,⟨⟨Z997,Z5574,Z997,Z997⟩,⟨(R Z1974 u70 70),(R (R Z6728 u68 68) u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u49 Z2907 49),(R Z7825 u105 105),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3813⟩,⟨⟨(R u96 Z1241 96),Z5794,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2189,(R Z7003 u70 70),Z2189,Z2189⟩,Z3101,Z4900⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5293,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1532 32),(R Z6306 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2436 112),Z7486,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3378⟩,⟨⟨Z695,Z5459,Z695,Z695⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6540 u98 98),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2680,(R Z7704 u89 89),Z2680,Z2680⟩,Z3632⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5658,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2014,(R (R Z6830 u68 68) u89 89),Z2014,Z2014⟩,Z2965,Z3847⟩,⟨⟨Z1307,Z5831,Z1307,Z1307⟩,⟨(R u48 Z2248 48),(R Z7089 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3131 u53 53),Z5072⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z5332,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1579 32),(R Z6352 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2480 112),(R (R Z7521 u82 82) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3455⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5508,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1866 u68 68) u98 98),Z6592,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2776,(R Z7724 u89 89),Z2776,Z2776⟩,Z3665⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z5716,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u48 Z2047 48),(R (R Z6868 u68 68) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3005,Z3871⟩,⟨⟨(R u75 Z1394 75),Z5869,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2306,Z7143,Z2306,Z2306⟩,Z3182,Z5134⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5376,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1636 32),(R Z6396 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2550 113),(R (R Z7578 u89 89) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3505⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5543,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6656,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2840,(R Z7776 u105 105),Z2840,Z2840⟩,Z3760⟩,⟨⟨(R Z1199 u119 119),Z5759,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u9 Z2093 9),(R (R Z6957 u70 70) u82 82),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3045,Z4768⟩,⟨⟨(R u96 Z1440 96),(R Z6022 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2347 u105 105),(R Z7409 u82 82),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3234,Z5186⟩⟩⟩,⟨⟨⟨⟨Z308,Z5266,Z308,Z308⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6128 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2407 48),Z7455,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3328⟩,⟨⟨(R u9 Z637 9),Z5408,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6502 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2662,(R (R (R Z7690 u89 89) u98 98) u105 105),Z2662,Z2662⟩,Z3589⟩,⟨⟨Z1009,Z5579,Z1009,Z1009⟩,⟨Z1984,(R (R Z6786 u68 68) u105 105),Z1984,Z1984⟩,⟨(R u49 Z2913 49),(R Z7832 u105 105),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3821⟩,⟨⟨(R u96 Z1247 96),Z5807,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2201,(R Z7011 u70 70),Z2201,Z2201⟩,Z3106,Z4948⟩⟩,⟨⟨⟨Z356,Z5301,Z356,Z356⟩,⟨(R u96 Z1546 96),Z6316,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2461 48),(R Z7492 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3388⟩,⟨⟨(R Z721 u70 70),Z5473,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1819,(R Z6548 u98 98),Z1819,Z1819⟩,⟨Z2734,(R Z7709 u89 89),Z2734,Z2734⟩,Z3639⟩,⟨⟨(R u21 Z1096 21),Z5671,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2024 u119 119),(R (R Z6834 u68 68) u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2985,Z3855⟩,⟨⟨Z1325,Z5837,Z1325,Z1325⟩,⟨(R u48 Z2255 48),Z7105,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3152,Z5083⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5337,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1599 96),(R (R Z6362 u82 82) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2484 112),(R (R Z7526 u82 82) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3462⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5525,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1873,Z6608,Z1873,Z1873⟩,⟨Z2782,(R Z7731 u89 89),Z2782,Z2782⟩,Z3703⟩,⟨⟨(R u21 Z1159 21),Z5730,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2061 112),(R Z6895 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3015,Z3875⟩,⟨⟨(R u75 Z1406 75),Z5922,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2315,(R Z7153 u105 105),Z2315,Z2315⟩,Z3192,Z5147⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5386,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1645 96),(R Z6408 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2604 113),(R Z7582 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3517⟩,⟨⟨Z969,Z5550,Z969,Z969⟩,⟨Z1930,Z6680,Z1930,Z1930⟩,⟨Z2866,(R Z7781 u105 105),Z2866,Z2866⟩,Z3764⟩,⟨⟨(R u32 Z1206 32),Z5770,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2104 u33 33),(R (R (R Z6982 u70 70) u89 89) u98 98),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3049,Z4791⟩,⟨⟨(R u96 Z1450 96),(R (R Z6057 u70 70) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2359 48),Z7417,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3260,Z5198⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5206,Z160,Z160⟩,⟨Z1466,(R Z6068 u70 70),Z1466,Z1466⟩,⟨(R u48 Z2364 48),(R Z7436 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5394,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1651 96),(R Z6424 u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2626 u119 119),(R (R Z7590 u98 98) u105 105),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3553⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5563,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1941,Z6710,Z1941,Z1941⟩,⟨Z2892,(R Z7802 u105 105),Z2892,Z2892⟩,Z3773⟩,⟨⟨(R u32 Z1219 32),Z5779,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2150,(R (R Z6987 u70 70) u89 89),Z2150,Z2150⟩,Z3061,Z4854⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5280,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6148,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2428 112),(R Z7468 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3339⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5423,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6512 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2673,(R (R Z7696 u89 89) u98 98),Z2673,Z2673⟩,Z3614⟩,⟨⟨(R Z1037 u82 82),Z5585,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1992,(R (R (R Z6796 u68 68) u82 82) u98 98),Z1992,Z1992⟩,Z2947,Z3827⟩,⟨⟨Z1261,Z5816,Z1261,Z1261⟩,⟨(R u75 Z2224 75),(R (R Z7021 u70 70) u105 105),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3115,Z5053⟩⟩,⟨⟨⟨Z378,Z5306,Z378,Z378⟩,⟨(R u96 Z1559 96),(R Z6324 u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2473 112),(R (R Z7513 u82 82) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3401⟩,⟨⟨(R Z747 u11 11),Z5484,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1834,Z6572,Z1834,Z1834⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7715 u89 89) u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3649⟩,⟨⟨(R u21 Z1104 21),Z5691,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2030,(R (R Z6842 u68 68) u98 98),Z2030,Z2030⟩,Z2995,Z3862⟩,⟨⟨Z1360,Z5852,Z1360,Z1360⟩,⟨(R u112 Z2274 112),(R Z7122 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3157,Z5108⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5359,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1605 96),(R (R Z6373 u82 82) u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2507 113),(R (R Z7546 u82 82) u105 105),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5533,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1899,(R Z6632 u105 105),Z1899,Z1899⟩,⟨(R u55 Z2795 55),(R (R Z7748 u98 98) u105 105),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3716⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z5745,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u112 Z2071 112),(R Z6937 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3025 u51 51),Z3880⟩,⟨⟨(R u32 Z1420 32),(R (R Z6001 u68 68) u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2337,(R (R Z7400 u82 82) u89 89),Z2337,Z2337⟩,Z3211,Z5172⟩⟩⟩,⟨⟨⟨⟨Z261,Z5231,Z261,Z261⟩,⟨(R u21 Z1481 21),(R Z6080 u70 70),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2388 112),(R Z7441 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z622,Z5399,Z622,Z622⟩,⟨(R u96 Z1655 96),Z6448,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2647,Z7610,Z2647,Z2647⟩,Z3564⟩,⟨⟨Z992,Z5570,Z992,Z992⟩,⟨Z1958,(R (R (R Z6721 u68 68) u70 70) u98 98),Z1958,Z1958⟩,⟨(R u49 Z2901 49),(R Z7821 u105 105),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3799⟩,⟨⟨(R u96 Z1235 96),Z5787,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2178 74),(R (R Z6992 u70 70) u98 98),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3080,Z4893⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5290,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),Z6168,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2432 112),(R Z7473 u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3359⟩,⟨⟨Z671,Z5439,Z671,Z671⟩,⟨Z1799,(R Z6532 u89 89),Z1799,Z1799⟩,⟨Z2677,(R Z7700 u89 89),Z2677,Z2677⟩,Z3618⟩,⟨⟨(R u21 Z1044 21),Z5621,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2004,(R (R Z6811 u68 68) u105 105),Z2004,Z2004⟩,Z2958,Z3831⟩,⟨⟨(R u9 Z1270 9),Z5827,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R Z2236 u105 105),(R (R Z7084 u82 82) u89 89),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3124,Z5066⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5328,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1575 32),Z6343,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2477 112),(R (R Z7517 u82 82) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3439⟩,⟨⟨Z765,Z5503,Z765,Z765⟩,⟨Z1850,(R Z6576 u105 105),Z1850,Z1850⟩,⟨Z2764,(R Z7720 u89 89),Z2764,Z2764⟩,Z3660⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z5706,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R u48 Z2039 48),(R (R Z6864 u68 68) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2999,Z3868⟩,⟨⟨Z1375,Z5862,Z1375,Z1375⟩,⟨Z2295,(R Z7127 u89 89),Z2295,Z2295⟩,Z3176,Z5114⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5368,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1628 32),(R Z6380 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2515 113),(R (R Z7551 u82 82) u105 105),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5539,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6647 u105 105),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R (R Z7753 u98 98) u105 105),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z3756⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5750,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u9 Z2087 9),(R (R Z6951 u70 70) u82 82),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3033,Z3885⟩,⟨⟨(R u32 Z1430 32),(R Z6008 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2344 u105 105),(R Z7405 u82 82),(R Z2344 u105 105),(R Z2344 u105 105)⟩,(R u55 Z3226 55),Z5183⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5253,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1489,(R Z6100 u70 70),Z1489,Z1489⟩,⟨(R u48 Z2403 48),(R Z7447 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3320⟩,⟨⟨(R u9 Z630 9),Z5405,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6499 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7617 u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3575⟩,⟨⟨Z999,Z5575,Z999,Z999⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R Z6737 u68 68) u89 89),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨(R u49 Z2908 49),(R Z7826 u105 105),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3816⟩,⟨⟨(R u96 Z1242 96),Z5798,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2191,(R Z7006 u70 70),Z2191,Z2191⟩,Z3103,Z4903⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5296,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),(R Z6307 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2437 112),Z7488,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3380⟩,⟨⟨(R Z697 u10 10),Z5460,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z6542 u98 98) u105 105),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2712 113),(R (R Z7705 u89 89) u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3633⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5661,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2016,(R (R Z6831 u68 68) u89 89),Z2016,Z2016⟩,(R Z2968 u50 50),Z3850⟩,⟨⟨Z1309,Z5832,Z1309,Z1309⟩,⟨(R u48 Z2249 48),(R Z7090 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3132,Z5076⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z5333,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1580 32),(R (R Z6358 u82 82) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2481 112),(R (R Z7523 u82 82) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5514,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1869 u68 68),Z6596,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2777,(R Z7725 u89 89),Z2777,Z2777⟩,Z3668⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5720,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u48 Z2048 48),(R (R Z6887 u70 70) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3006,Z3872⟩,⟨⟨Z1395,Z5870,Z1395,Z1395⟩,⟨Z2309,(R Z7145 u105 105),Z2309,Z2309⟩,Z3184,Z5137⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5378,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1642 32),(R Z6398 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2553 113),(R Z7579 u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3506⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5547,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1924,Z6664,Z1924,Z1924⟩,⟨(R u55 Z2841 55),(R Z7777 u105 105),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3761⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5764,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u9 Z2096 9),(R (R Z6960 u70 70) u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3046,Z4779⟩,⟨⟨(R u96 Z1444 96),(R Z6026 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2349 48),(R Z7412 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3249,Z5189⟩⟩⟩,⟨⟨⟨⟨Z310,Z5267,Z310,Z310⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6132 u98 98),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2408 48),Z7458,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3331⟩,⟨⟨Z648,Z5413,Z648,Z648⟩,⟨Z1765,(R Z6503 u89 89),Z1765,Z1765⟩,⟨Z2663,(R (R Z7691 u89 89) u98 98),Z2663,Z2663⟩,Z3591⟩,⟨⟨Z1014,Z5580,Z1014,Z1014⟩,⟨Z1988,(R Z6788 u68 68),Z1988,Z1988⟩,(R u113 Z2921 113),Z3822⟩,⟨⟨Z1255,Z5811,Z1255,Z1255⟩,⟨Z2203,(R (R Z7016 u70 70) u105 105),Z2203,Z2203⟩,Z3108,Z4950⟩⟩,⟨⟨⟨Z357,Z5302,Z357,Z357⟩,⟨(R u96 Z1547 96),Z6320,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2465 48),(R (R Z7494 u82 82) u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3390⟩,⟨⟨Z724,Z5477,Z724,Z724⟩,⟨Z1820,(R Z6552 u98 98),Z1820,Z1820⟩,⟨Z2748,(R Z7710 u89 89),Z2748,Z2748⟩,Z3641⟩,⟨⟨(R u21 Z1099 21),Z5679,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2026 u119 119),(R (R Z6836 u68 68) u89 89),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z2988,Z3858⟩,⟨⟨(R Z1328 u10 10),Z5841,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2259 48),(R (R Z7118 u89 89) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3153,Z5086⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5338,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1600 96),(R (R Z6363 u82 82) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2485 112),(R (R Z7532 u82 82) u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3463⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5526,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6612,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2783,(R Z7732 u89 89),Z2783,Z2783⟩,Z3704⟩,⟨⟨(R u21 Z1160 21),Z5731,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2064 112),(R Z6896 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3018,Z3876⟩,⟨⟨(R Z1408 u89 89),(R (R Z5956 u68 68) u70 70),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2318,(R Z7155 u105 105),Z2318,Z2318⟩,Z3193,Z5160⟩⟩,⟨⟨⟨Z565,Z5388,Z565,Z565⟩,⟨(R u96 Z1646 96),(R Z6412 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2605 113),(R Z7583 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3519⟩,⟨⟨Z971,Z5557,Z971,Z971⟩,⟨Z1931,Z6684,Z1931,Z1931⟩,⟨Z2878,(R Z7797 u105 105),Z2878,Z2878⟩,Z3765⟩,⟨⟨(R u32 Z1210 32),Z5771,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2136,(R (R Z6983 u70 70) u89 89),Z2136,Z2136⟩,Z3050,Z4795⟩,⟨⟨(R u96 Z1452 96),(R (R Z6058 u70 70) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2360 48),Z7418,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R Z3261 u119 119),Z5200⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5211,Z161,Z161⟩,⟨(R u21 Z1475 21),(R Z6072 u70 70),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2375 112),(R (R Z7437 u89 89) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z618,Z5395,Z618,Z618⟩,⟨(R u96 Z1652 96),Z6428,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2628,(R Z7591 u98 98),Z2628,Z2628⟩,Z3557⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5564,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1943,Z6712,Z1943,Z1943⟩,⟨Z2893,Z7810,Z2893,Z2893⟩,Z3774⟩,⟨⟨(R u32 Z1221 32),Z5782,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2153,(R (R Z6989 u70 70) u89 89),Z2153,Z2153⟩,Z3075,Z4863⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5283,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1520 32),Z6152,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2429 112),(R Z7469 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3351⟩,⟨⟨(R Z667 u73 73),Z5427,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6516 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2674,(R Z7697 u89 89),Z2674,Z2674⟩,Z3615⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z5586,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨(R u55 Z1993 55),(R (R (R Z6799 u68 68) u82 82) u105 105),(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2950,Z3828⟩,⟨⟨(R u9 Z1264 9),Z5819,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u75 Z2225 75),(R Z7071 u89 89),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3117,Z5058⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z5308,(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨Z1572,Z6328,Z1572,Z1572⟩,⟨(R u112 Z2474 112),(R (R Z7514 u82 82) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3433⟩,⟨⟨(R Z749 u11 11),Z5486,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1839,(R Z6573 u105 105),Z1839,Z1839⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7716 u89 89) u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3651⟩,⟨⟨(R u21 Z1105 21),Z5692,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2032 48),(R (R Z6849 u68 68) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2996,Z3863⟩,⟨⟨Z1362,Z5857,Z1362,Z1362⟩,⟨(R u112 Z2275 112),(R Z7123 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3158,Z5109⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z5360,(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨(R u96 Z1606 96),(R (R Z6374 u82 82) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2508 113),(R (R Z7547 u82 82) u105 105),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5534,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1900,(R Z6634 u105 105),Z1900,Z1900⟩,⟨(R u55 Z2796 55),(R (R Z7749 u98 98) u105 105),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3719⟩,⟨⟨(R u55 Z1167 55),Z5746,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2073 112),(R (R Z6939 u70 70) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3030,Z3881⟩,⟨⟨(R u32 Z1424 32),(R (R Z6002 u68 68) u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2341,(R (R Z7401 u82 82) u98 98),Z2341,Z2341⟩,(R u55 Z3222 55),Z5177⟩⟩⟩,⟨⟨⟨⟨Z262,Z5242,Z262,Z262⟩,⟨(R u21 Z1483 21),(R Z6084 u70 70),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2389 112),(R Z7442 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u9 Z624 9),Z5401,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1656 96),(R (R Z6494 u89 89) u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2648,(R Z7612 u105 105),Z2648,Z2648⟩,Z3566⟩,⟨⟨Z993,Z5571,Z993,Z993⟩,⟨(R Z1971 u98 98),(R (R (R Z6724 u68 68) u70 70) u105 105),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u49 Z2902 49),(R Z7822 u105 105),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3800⟩,⟨⟨(R u96 Z1236 96),Z5788,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2181 74),(R (R (R Z6994 u70 70) u98 98) u105 105),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3081,Z4897⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5291,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1530 32),Z6300,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2433 112),Z7474,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3372⟩,⟨⟨Z680,Z5450,Z680,Z680⟩,⟨Z1808,(R Z6533 u98 98),Z1808,Z1808⟩,⟨Z2678,(R Z7702 u89 89),Z2678,Z2678⟩,Z3619⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5648,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2007,(R Z6812 u68 68),Z2007,Z2007⟩,Z2959,Z3832⟩,⟨⟨(R u9 Z1273 9),Z5828,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u48 Z2243 48),(R Z7086 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3127 u53 53),Z5067⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5329,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1577 32),Z6344,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2478 112),(R (R Z7519 u82 82) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3451⟩,⟨⟨Z774,Z5504,Z774,Z774⟩,⟨Z1852,Z6580,Z1852,Z1852⟩,⟨Z2774,(R Z7721 u89 89),Z2774,Z2774⟩,Z3661⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5707,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2041 48),(R (R Z6866 u68 68) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3000,Z3869⟩,⟨⟨Z1378,Z5863,Z1378,Z1378⟩,⟨Z2300,(R (R Z7130 u98 98) u105 105),Z2300,Z2300⟩,Z3179,Z5130⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5372,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1629 32),(R Z6384 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7559 u82 82),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3500⟩,⟨⟨Z936,Z5540,Z936,Z936⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6648 u105 105),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7769 u105 105),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3758⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5751,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2089,(R (R (R Z6952 u70 70) u82 82) u105 105),Z2089,Z2089⟩,Z3034,Z3886⟩,⟨⟨(R u32 Z1431 32),(R Z6012 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2345,(R Z7406 u82 82),Z2345,Z2345⟩,(R u55 Z3228 55),Z5184⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5256,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1502,(R Z6116 u82 82),Z1502,Z1502⟩,⟨(R u48 Z2405 48),(R Z7451 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3322⟩,⟨⟨(R u9 Z631 9),Z5406,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6500 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7688 u89 89) u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3578⟩,⟨⟨Z1002,Z5576,Z1002,Z1002⟩,⟨Z1977,(R (R Z6741 u68 68) u105 105),Z1977,Z1977⟩,⟨(R u49 Z2910 49),(R Z7830 u105 105),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3817⟩,⟨⟨(R u96 Z1244 96),Z5803,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2192,(R (R Z7009 u70 70) u105 105),Z2192,Z2192⟩,Z3104,Z4916⟩⟩,⟨⟨⟨Z353,Z5298,Z353,Z353⟩,⟨(R u32 Z1534 32),(R Z6308 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2456 48),(R (R Z7490 u82 82) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3384⟩,⟨⟨(R u74 Z703 74),Z5463,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6543 u98 98) u105 105),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2713 113),(R Z7706 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3635⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5668,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2018,(R (R (R Z6832 u68 68) u89 89) u105 105),Z2018,Z2018⟩,(R Z2971 u50 50),Z3852⟩,⟨⟨Z1312,Z5833,Z1312,Z1312⟩,⟨(R u48 Z2253 48),(R Z7096 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3133,Z5080⟩⟩,⟨⟨⟨(R (R (R u9 Z429 9) u10 10) u11 11),Z5334,(R (R (R u9 Z429 9) u10 10) u11 11),(R (R (R u9 Z429 9) u10 10) u11 11)⟩,⟨(R u32 Z1581 32),(R (R Z6360 u82 82) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2482 112),(R (R (R Z7524 u82 82) u98 98) u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3458⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5521,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1870 u68 68) u98 98),Z6600,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2780,(R Z7726 u89 89),Z2780,Z2780⟩,Z3670⟩,⟨⟨Z1148,Z5727,Z1148,Z1148⟩,⟨(R u48 Z2050 48),(R (R Z6890 u70 70) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3009,Z3873⟩,⟨⟨(R u75 Z1403 75),Z5871,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2312,Z7150,Z2312,Z2312⟩,Z3189,Z5143⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z5380,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1643 96),(R Z6400 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2574 u82 82) u98 98),(R Z7580 u89 89),(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,Z3514⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5548,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1925,Z6668,Z1925,Z1925⟩,⟨(R u55 Z2843 55),(R Z7779 u105 105),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3762⟩,⟨⟨Z1201,Z5766,Z1201,Z1201⟩,⟨(R u9 Z2099 9),(R (R Z6964 u70 70) u105 105),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3047,Z4785⟩,⟨⟨(R u96 Z1445 96),(R (R Z6045 u70 70) u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2350 48),(R Z7413 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3250,Z5192⟩⟩⟩,⟨⟨⟨⟨Z320,Z5271,Z320,Z320⟩,⟨(R Z1515 u89 89),Z6136,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2409 48),Z7459,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3333⟩,⟨⟨Z654,Z5414,Z654,Z654⟩,⟨Z1770,(R Z6504 u89 89),Z1770,Z1770⟩,⟨Z2670,(R (R Z7692 u89 89) u98 98),Z2670,Z2670⟩,Z3593⟩,⟨⟨Z1022,Z5581,Z1022,Z1022⟩,⟨(R u55 Z1989 55),(R Z6792 u68 68),(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R u113 Z2924 113),Z3823⟩,⟨⟨(R u9 Z1257 9),Z5812,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R Z2212 u11 11),(R (R Z7017 u70 70) u105 105),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3109,Z4957⟩⟩,⟨⟨⟨Z359,Z5303,Z359,Z359⟩,⟨(R u96 Z1548 96),(R Z6321 u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2467 48),(R Z7495 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3394⟩,⟨⟨Z738,Z5478,Z738,Z738⟩,⟨Z1821,(R Z6560 u98 98),Z1821,Z1821⟩,⟨Z2749,(R Z7711 u89 89),Z2749,Z2749⟩,Z3642⟩,⟨⟨(R u21 Z1100 21),Z5680,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2027 u119 119),(R (R Z6837 u68 68) u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2992,Z3859⟩,⟨⟨(R Z1330 u10 10),Z5847,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2260 48),(R Z7119 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3154,Z5087⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5339,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1601 96),(R (R Z6364 u82 82) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2487 112),(R (R Z7539 u82 82) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3465⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5528,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6620,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2784,(R (R Z7734 u98 98) u105 105),Z2784,Z2784⟩,Z3710⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z5733,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u112 Z2065 112),(R (R Z6932 u70 70) u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3020 u51 51),Z3877⟩,⟨⟨(R u32 Z1414 32),(R Z5980 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2330,(R Z7156 u105 105),Z2330,Z2330⟩,Z3207,Z5166⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),Z5390,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1647 96),Z6416,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2615 113),(R Z7585 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3521⟩,⟨⟨Z980,Z5560,Z980,Z980⟩,⟨Z1932,Z6688,Z1932,Z1932⟩,⟨Z2879,(R Z7798 u105 105),Z2879,Z2879⟩,Z3767⟩,⟨⟨(R u32 Z1212 32),Z5775,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2138,(R (R Z6984 u70 70) u89 89),Z2138,Z2138⟩,Z3052,Z4824⟩,⟨⟨(R u96 Z1456 96),(R (R Z6059 u70 70) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2361 48),Z7421,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R Z3262 u119 119),Z5202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23764 ok23764)
