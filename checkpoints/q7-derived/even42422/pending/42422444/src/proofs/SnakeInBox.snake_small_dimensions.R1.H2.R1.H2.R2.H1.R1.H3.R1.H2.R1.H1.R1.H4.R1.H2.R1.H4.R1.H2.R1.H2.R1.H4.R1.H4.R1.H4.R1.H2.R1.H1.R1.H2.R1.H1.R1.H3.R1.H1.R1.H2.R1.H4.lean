import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s21549 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 7600869289869380583448) (lf 1204357) (lf 1204357)) (node (lf 1531963) (lf 90163309215777) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 7748524313849688014884) (lf 14564384921) (lf 14564384921)) (lf 9445872513900345000124)) (node (node (lf 7674638256168252833928) (lf 6641611587432091074604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105521) (lf 1157560360003092588) (lf 2105521) (lf 2105521)) (lf 14967038111) (lf 3277107)) (node (node (lf 105014032031887) (lf 9372080996614564446262) (lf 105014032031887) (lf 105014032031887)) (node (lf 130306155323595) (lf 137449289400442) (lf 130306155323595) (lf 130306155323595)) (lf 16846250187) (lf 3506553)) (node (node (lf 130304812884109) (lf 9396142113) (lf 130304812884109) (lf 130304812884109)) (node (lf 8929206034056162730178) (lf 16375513138) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 9150688575524852891828) (lf 6198817656675055681552))) (node (node (node (lf 92918464454789) (lf 9372062965723380514840) (lf 92918464454789) (lf 92918464454789)) (node (lf 8389107741) (lf 141303082745906) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139035) (lf 909835989533900868) (lf 138003542139035) (lf 138003542139035)) (lf 1056889)) (node (node (lf 118209782161559) (lf 7527109346167288709164) (lf 118209782161559) (lf 118209782161559)) (node (lf 117111747289221) (lf 1098953083654619144) (lf 117111747289221) (lf 117111747289221)) (lf 1827025) (lf 3342661)) (node (node (lf 1319057) (lf 9298276008120105762874) (lf 1319057) (lf 1319057)) (node (lf 8707854109071898083468) (lf 107761669881924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057627309) (lf 3539327)) (node (node (lf 11879702701) (lf 17248206870) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406084) (lf 137452242026566) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144050661371822294) (lf 9150359758868735950864))) (node (node (node (lf 95118293082253) (lf 9372062967922403770396) (lf 95118293082253) (lf 95118293082253)) (node (lf 8523341855) (lf 111063962533921) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 945864780781600838) (lf 6241869901) (lf 6241869901)) (lf 3457297)) (node (node (lf 972878685320454280) (lf 8855274920576303972398) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 117661570228418) (lf 108861987061830) (lf 117661570228418) (lf 117661570228418)) (lf 1990891) (lf 3359063)) (node (node (lf 1026919682631049348) (lf 9372081014206750490710) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5436465225) (lf 13557219350) (lf 5436465225) (lf 5436465225)) (lf 69826438094895) (lf 1135014318682636312)) (node (node (lf 134702591025317) (lf 14094180434) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 16509747310) (lf 135804250415303) (lf 135804250415303)) (lf 69827377979483) (lf 6862891440528599253016))) (node (node (node (lf 95668115996815) (lf 6862972508620426952734) (lf 95668115996815) (lf 95668115996815)) (node (lf 466993) (lf 17248632942) (lf 466993) (lf 466993)) (lf 16980353181) (lf 3473695)) (node (node (lf 1279072875734892573) (lf 7822338320538517733428) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 14564270217) (lf 1163314) (lf 14564270217) (lf 14564270217)) (lf 16712081637) (lf 3285391)) (node (node (lf 1384585) (lf 1107974028146950152) (lf 1384585) (lf 1384585)) (node (lf 14027399313) (lf 16510042230) (lf 14027399313) (lf 14027399313)) (lf 2007157) (lf 6420151563962208682000)) (node (node (lf 16577388695) (lf 141297311399958) (lf 16577388695) (lf 16577388695)) (node (lf 9076798002144061472918) (lf 10335666226) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9372081034554964132026) (lf 7822131139562495524888)))) (node (node (node (node (lf 9463472261) (lf 9297969744653746339864) (lf 9463472261) (lf 9463472261)) (node (lf 138001528610971) (lf 945846087204503585) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885001) (lf 945866983428735012) (lf 16711885001) (lf 16711885001)) (lf 69827243729007)) (node (node (lf 115459056910483) (lf 6862999537914772619308) (lf 115459056910483) (lf 115459056910483)) (node (lf 1630403) (lf 137447141654561) (lf 1630403) (lf 1630403)) (lf 778333) (lf 3506487)) (node (node (lf 8191075032088930599054) (lf 8855355991966666555450) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 112713566560397) (lf 1062939681543258148) (lf 112713566560397) (lf 112713566560397)) (lf 68727060930605) (lf 3244411)) (node (node (lf 1062952877965025420) (lf 2105486) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8929206034056095482002) (lf 115461874925636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8523817079) (lf 6862900443329807499280))) (node (node (node (lf 92919001391241) (lf 7600770212876601507868) (lf 92919001391241) (lf 92919001391241)) (node (lf 16980091067) (lf 141303753916466) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 9076689904751377694788) (lf 138003676356811) (lf 138003676356811)) (lf 2105593)) (node (node (lf 819742003801809042) (lf 9150422824656682041388) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7822338331541218279556) (lf 107761670127684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1810641) (lf 3490121)) (node (node (lf 160531650773029) (lf 9372081006510169096264) (lf 160531650773029) (lf 160531650773029)) (node (lf 114912858300559) (lf 1098987170259959878) (lf 114912858300559) (lf 114912858300559)) (lf 8855504637150434525356) (lf 878296495001272336)) (node (node (lf 11879686313) (lf 17248321572) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269653364932) (lf 16376217716) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1144050111280234678) (lf 7822320286348798918672))) (node (node (node (lf 112710479093893) (lf 7600815249972386922526) (lf 112710479093893) (lf 112710479093893)) (node (lf 17114325179) (lf 1157554859894734918) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 9076897071433748742214) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 102814874558611) (lf 9371864819434403758126) (lf 102814874558611) (lf 102814874558611)) (node (lf 12101460473106039095304) (lf 9396142130) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 2007269) (lf 3490139)) (node (node (lf 1491118) (lf 9372063014101892137072) (lf 1491118) (lf 1491118)) (node (lf 7583965261) (lf 134150485868566) (lf 7583965261) (lf 7583965261)) (lf 13577380161132323012656) (lf 878304192522305566)) (node (node (lf 134153036562613) (lf 2105454) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804653068499) (lf 738672809643114518) (lf 135804653068499) (lf 135804653068499)) (lf 1702428837122097210) (lf 8043483061248158040088))) (node (node (node (lf 1187857) (lf 6862999530218191224862) (lf 1187857) (lf 1187857)) (node (lf 1564861) (lf 141304023040122) (lf 1564861) (lf 1564861)) (lf 8523604059) (lf 3260709)) (node (node (lf 121506572230797) (lf 9371900851529957670964) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314784459) (lf 14094024786) (lf 129207314784459) (lf 129207314784459)) (lf 16711983273) (lf 3457393)) (node (node (lf 11342749833) (lf 2105484) (lf 11342749833) (lf 11342749833)) (node (lf 1522266157846528083) (lf 13557334052) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 68727329169461) (lf 7822104113566684741648)) (node (node (lf 3825541145) (lf 107762945310788) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 1098986071553638468) (lf 5973401673) (lf 5973401673)) (lf 68727732084845) (lf 7379472332187444281368)))) (node (node (node (node (lf 13221601413) (lf 7527109335172172431384) (lf 13221601413) (lf 13221601413)) (node (lf 1126004373065261210) (lf 1157560355171254308) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794139) (lf 945864778902454322) (lf 1794139) (lf 1794139)) (lf 115457138711704186097745982)) (node (node (lf 47832447000599) (lf 7822230229749414133804) (lf 47832447000599) (lf 47832447000599)) (node (lf 46734412161093) (lf 9396355080) (lf 46734412161093) (lf 46734412161093)) (lf 761937) (lf 3440961)) (node (node (lf 1318945) (lf 9298086856935755857978) (lf 1318945) (lf 1318945)) (node (lf 130306155323533) (lf 108861181182002) (lf 130306155323533) (lf 130306155323533)) (lf 1639371844329504812) (lf 3441021)) (node (node (lf 11879702671) (lf 10805690418) (lf 11879702671) (lf 11879702671)) (node (lf 12544308438262711230532) (lf 135253084520516) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 7986667575) (lf 7895918111459421437968))) (node (node (node (lf 756688309946753156) (lf 9371657643955939688476) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12684992669) (lf 945863679390810145) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 1098989372907094084) (lf 138003407855771) (lf 138003407855771)) (lf 3416479)) (node (node (lf 963870386419851410) (lf 9371909854331165917228) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1630279) (lf 1261708) (lf 1630279) (lf 1630279)) (lf 2105561) (lf 3162451)) (node (node (lf 95119098552453) (lf 9298140911126400680014) (lf 95119098552453) (lf 95119098552453)) (node (lf 122609439694991) (lf 1108000966584483922) (lf 122609439694991) (lf 122609439694991)) (lf 8523751535) (lf 878288798956634136)) (node (node (lf 16174686377) (lf 13154656324) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003847) (lf 14093762642) (lf 65426781003847) (lf 65426781003847)) (lf 13872528070710259286072) (lf 7822347307946563190800))) (node (node (node (lf 918820095555379332) (lf 6862963501421172195358) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226783) (lf 1107994370789785670) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 1108019656671527022) (lf 14832853197) (lf 14832853197)) (lf 3391773)) (node (node (lf 120409073901723) (lf 9371927869829187059758) (lf 120409073901723) (lf 120409073901723)) (node (lf 110514274869385) (lf 111063963107398) (lf 110514274869385) (lf 110514274869385)) (lf 15906676933) (lf 3440993)) (node (node (lf 11879653541) (lf 9127862280) (lf 11879653541) (lf 11879653541)) (node (lf 14027448525) (lf 1261618) (lf 14027448525) (lf 14027448525)) (lf 1153054011597390000) (lf 878300894926897196)) (node (node (lf 1499191) (lf 16510099574) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 9076689879462610255894) (lf 135804653068487) (lf 135804653068487)) (lf 140204713140443) (lf 9371648634557661675544))) (node (node (node (lf 79724190736521) (lf 7896017198347805163550) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548473) (lf 141301337931858) (lf 1548473) (lf 1548473)) (lf 8523604047) (lf 3424553)) (node (node (lf 990895282853224602) (lf 9297996782744185028662) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1053955576194228418) (lf 16509943926) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 16711753897) (lf 3277173)) (node (node (lf 1417261) (lf 107761535320097) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 135250937036836) (lf 120410953392339) (lf 120410953392339)) (lf 136905641320629) (lf 9371630615761105649680)) (node (node (lf 12416639145) (lf 13557252225) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 108861986816070) (lf 8120901717) (lf 8120901717)) (lf 139105067245805) (lf 7895981166252251250712)))) (node (node (node (node (lf 22541666230281) (lf 9371846792941266337816) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094124061) (lf 141300532297778) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 13556891698) (lf 138003542139091) (lf 138003542139091)) (lf 1153061708849987774)) (node (node (lf 100615582834835) (lf 9150395803058917769260) (lf 100615582834835) (lf 100615582834835)) (node (lf 117111747322053) (lf 9127706632) (lf 117111747322053) (lf 117111747322053)) (lf 663585) (lf 3195205)) (node (node (lf 270353) (lf 8855419042361449857082) (lf 270353) (lf 270353)) (node (lf 8117504253868195217548) (lf 134149948997682) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127639757) (lf 3408255)) (node (node (lf 7583703087) (lf 10805690478) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206611) (lf 129755660517446) (lf 134705007206611) (lf 134705007206611)) (lf 140204444672183) (lf 6346436645261274316816))) (node (node (node (lf 900812294652559497) (lf 9371765730346996776988) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4228341815) (lf 107762944950340) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 9076897070334237114436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 119307280507017) (lf 9372080991117006307372) (lf 119307280507017) (lf 119307280507017)) (node (lf 118211393167559) (lf 1654924) (lf 118211393167559) (lf 118211393167559)) (lf 9445732885817342951584) (lf 3293523)) (node (node (lf 810742502202318980) (lf 9298239993616737894484) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 999913480378728590) (lf 10335993878) (lf 999913480378728590) (lf 999913480378728590)) (lf 69826572574767) (lf 878300893584719896)) (node (node (lf 168229171806259) (lf 1654945) (lf 168229171806259) (lf 168229171806259)) (node (lf 103367511432038939215052822) (lf 15838593132) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16712130777) (lf 6198808653873847435288))) (node (node (node (lf 96217938927759) (lf 7895981169550786134046) (lf 96217938927759) (lf 96217938927759)) (node (lf 516153) (lf 141301338685522) (lf 516153) (lf 516153)) (lf 16980353237) (lf 3522845)) (node (node (lf 981886983818403986) (lf 9371765743541136310324) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14027399365) (lf 135249326424174) (lf 14027399365) (lf 14027399365)) (lf 15369543845) (lf 3539297)) (node (node (lf 11879653513) (lf 945844441561317384) (lf 11879653513) (lf 11879653513)) (node (lf 14027432137) (lf 14094123090) (lf 14027432137) (lf 14027432137)) (lf 16846348531) (lf 5756068777307456864272)) (node (node (lf 16577405111) (lf 17249026170) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002144061571270) (lf 945846092036718628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204578660539) (lf 6641539518842936737816))) (node (node (node (lf 114908697043081) (lf 9297996769550045495326) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515697) (lf 1126015363751493665) (lf 1515697) (lf 1515697)) (lf 17114587355) (lf 3244331)) (node (node (lf 10551960982613844549654) (lf 9371873831031705026614) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12249124504285802504260) (lf 10335928370) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 136354744303784) (lf 3408249)) (node (node (lf 130304007577741) (lf 115459526590546) (lf 130304007577741) (lf 130304007577741)) (node (lf 133604958691475) (lf 1654834) (lf 133604958691475) (lf 133604958691475)) (lf 139104664461525) (lf 7822122127965194256400)) (node (node (lf 16711622837) (lf 141303619993716) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 135250265948270) (lf 8120901657) (lf 8120901657)) (lf 139104664527037) (lf 7379481339386699038744))))) (node (node (node (node (node (lf 1597573) (lf 7822230218754297856024) (lf 1597573) (lf 1597573)) (node (lf 8254873651) (lf 891802890870751265) (lf 8254873651) (lf 8254873651)) (node (lf 14564368585) (lf 9002902910864219226148) (lf 14564368585) (lf 14564368585)) (lf 9445872513899808129212)) (node (node (lf 10403111059) (lf 8855220876281263800364) (lf 10403111059) (lf 10403111059)) (node (lf 2105505) (lf 1157562559026380908) (lf 2105505) (lf 2105505)) (lf 17114587343) (lf 3309875)) (node (node (lf 122606218076303) (lf 7600959380553625829434) (lf 122606218076303) (lf 122606218076303)) (node (lf 114912724082829) (lf 882795696448110628) (lf 114912724082829) (lf 114912724082829)) (lf 137454793089226) (lf 3539321)) (node (node (lf 846773498580074636) (lf 10805674094) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043744303020015894674) (lf 16509747250) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9298262528114529304756) (lf 6346391609265000529936))) (node (node (node (lf 110510650499205) (lf 9372080980121890029592) (lf 110510650499205) (lf 110510650499205)) (node (lf 12685107381) (lf 10805428274) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 8707755023276515573828) (lf 122610245066955) (lf 122610245066955)) (lf 1056881)) (node (node (lf 100615985488019) (lf 7600896322462261133356) (lf 100615985488019) (lf 100615985488019)) (node (lf 125907840311429) (lf 1163404) (lf 125907840311429) (lf 125907840311429)) (lf 2105567) (lf 3162439)) (node (node (lf 1351717) (lf 9372062984415078187066) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 1107993270003089476) (lf 1695823) (lf 1695823)) (lf 130307497500845) (lf 878285499884830736)) (node (node (lf 11879702697) (lf 1319066) (lf 11879702697) (lf 11879702697)) (node (lf 990910679573217476) (lf 14094516306) (lf 990910679573217476) (lf 990910679573217476)) (lf 1144050661371822262) (lf 7822230214356251344912))) (node (node (node (lf 112710479126669) (lf 6420223629252828135454) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819325111) (lf 111063963279430) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 9002956972751445442630) (lf 8389369947) (lf 8389369947)) (lf 3490065)) (node (node (lf 87421711769747) (lf 9297996778346138517550) (lf 87421711769747) (lf 87421711769747)) (node (lf 1646665) (lf 882795696313892900) (lf 1646665) (lf 1646665)) (lf 1925315) (lf 3424599)) (node (node (lf 12282355881) (lf 9298239996915272777818) (lf 12282355881) (lf 12282355881)) (node (lf 7583965263) (lf 115458787917846) (lf 7583965263) (lf 7583965263)) (lf 1974385) (lf 878288799225069596)) (node (node (lf 134702859460773) (lf 17248698450) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441649815) (lf 16778215534) (lf 119311441649815) (lf 119311441649815)) (lf 69827377979451) (lf 7379400274593406222360))) (node (node (node (lf 113260302041231) (lf 7379481342685233922078) (lf 113260302041231) (lf 113260302041231)) (node (lf 466977) (lf 141303620386932) (lf 466977) (lf 466977)) (lf 1826911) (lf 3490079)) (node (node (lf 1279072875734892573) (lf 9371864822732938641460) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 7969930299079227113608) (lf 13154500676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175112393) (lf 3375473)) (node (node (lf 11879653541) (lf 9530605601) (lf 11879653541) (lf 11879653541)) (node (lf 16174948497) (lf 11006263332) (lf 16174948497) (lf 16174948497)) (lf 68727597867093) (lf 6641512492847125954576)) (node (node (lf 1107989974287310998) (lf 1157560354231730198) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798001593970114710) (lf 891820488694218820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298289549712696230074) (lf 8043492068447412797464)))) (node (node (node (node (lf 11074084997) (lf 9371756720948718764056) (lf 11074084997) (lf 11074084997)) (node (lf 104466222637210) (lf 1157540563961659428) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564270233) (lf 945846089083928612) (lf 14564270233) (lf 14564270233)) (lf 69827243663455)) (node (node (lf 1237015) (lf 7379508371979579588652) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 1157560360539963508) (lf 1663171) (lf 1663171)) (lf 778329) (lf 3391803)) (node (node (lf 8191210140627843104918) (lf 9298077849736501100602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 130306960629963) (lf 90169483837476) (lf 130306960629963) (lf 130306960629963)) (lf 62129722466349) (lf 3375485)) (node (node (lf 1062952877763625100) (lf 88520753528854) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 129755526299716) (lf 1744981) (lf 1744981)) (lf 69827109511255) (lf 7379409277394614468624))) (node (node (node (lf 110511187435657) (lf 7895918118056491204636) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685058221) (lf 141304022384690) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 9224263857341322543172) (lf 122610245001371) (lf 122610245001371)) (lf 2105585)) (node (node (lf 963857191877664914) (lf 9297996777246626889772) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8412634141899923931268) (lf 108861181755462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2105565) (lf 3457357)) (node (node (lf 160532187643941) (lf 9372026965513663807564) (lf 160532187643941) (lf 160532187643941)) (node (lf 114912858267791) (lf 1126008768024232006) (lf 114912858267791) (lf 114912858267791)) (lf 9298240007368015970476) (lf 878297594512916496)) (node (node (lf 11879686289) (lf 1318962) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269854716100) (lf 16510435446) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2039929) (lf 7896107262643771342864))) (node (node (node (lf 112711552835717) (lf 7895963155152276619294) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292335) (lf 108862456578118) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 1062964968163213394) (lf 6241755165) (lf 6241755165)) (lf 3424537)) (node (node (lf 120407060603027) (lf 8855364992568851546158) (lf 120407060603027) (lf 120407060603027)) (node (lf 114912455614661) (lf 1062957273595084868) (lf 114912455614661) (lf 114912455614661)) (lf 1876165) (lf 3318163)) (node (node (lf 1384489) (lf 9372081028500401651824) (lf 1384489) (lf 1384489)) (node (lf 5436448785) (lf 135249997512726) (lf 5436448785) (lf 5436448785)) (lf 13577380161132188794928) (lf 900827138461597726)) (node (node (lf 134152768102564) (lf 16375513121) (lf 134152768102564) (lf 134152768102564)) (node (lf 135804116164807) (lf 9076536757075279380502) (lf 135804116164807) (lf 135804116164807)) (lf 1702429936633724986) (lf 8855139800492854706200))) (node (node (node (lf 1225023082331373585) (lf 7379508364282998194206) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1564849) (lf 1062964968028782625) (lf 1564849) (lf 1564849)) (lf 6376087583) (lf 3309861)) (node (node (lf 121508719730843) (lf 9298239976024551850036) (lf 121508719730843) (lf 121508719730843)) (node (lf 129207314800843) (lf 15838855276) (lf 129207314800843) (lf 129207314800843)) (lf 15369576617) (lf 3482023)) (node (node (lf 3959808045) (lf 10805788812) (lf 3959808045) (lf 3959808045)) (node (lf 185823237144659) (lf 115459727441956) (lf 185823237144659) (lf 185823237144659)) (lf 1675405039931916340) (lf 7895891089861657165840)) (node (node (lf 8120639529) (lf 108862456938566) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 1107993270808395844) (lf 8120901719) (lf 8120901719)) (lf 114852675792889672658288700) (lf 7527046284777389129752)))) (node (node (node (node (lf 13221798021) (lf 7822257240352062128152) (lf 13221798021) (lf 13221798021)) (node (lf 137451571470490) (lf 1125990074983677985) (lf 137451571470490) (lf 137451571470490)) (node (lf 12765696389844770185298) (lf 108859033698354) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 115457138711701987074490430)) (node (node (lf 47832447049751) (lf 7896017206044386557996) (lf 47832447049751) (lf 47832447049751)) (node (lf 178125984563269) (lf 10335879176) (lf 178125984563269) (lf 178125984563269)) (lf 1056861) (lf 3506497)) (node (node (lf 270367) (lf 9371873833230728282170) (lf 270367) (lf 270367)) (node (lf 130305886822541) (lf 13557153842) (lf 130305886822541) (lf 130305886822541)) (lf 1639378441399271468) (lf 3506557)) (node (node (lf 12819226767) (lf 108861181181985) (lf 12819226767) (lf 12819226767)) (node (lf 119311307530437) (lf 137452107808836) (lf 119311307530437) (lf 119311307530437)) (lf 140204444672243) (lf 8043492064049366286352))) (node (node (node (lf 900803498022609028) (lf 7379454319987958022172) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16980091053) (lf 945863684692525124) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 945863681269973060) (lf 138003407790235) (lf 138003407790235)) (lf 3449251)) (node (node (lf 10330573028833030774806) (lf 9298239971626505338924) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 47834058006599) (lf 11007000612) (lf 47834058006599) (lf 47834058006599)) (lf 1777825) (lf 3195219)) (node (node (lf 99517145063557) (lf 9371927887421373104206) (lf 99517145063557) (lf 99517145063557)) (node (lf 122609439662223) (lf 129751902437484) (lf 122609439662223) (lf 122609439662223)) (lf 7584211023) (lf 878294296514854936)) (node (node (lf 16174686353) (lf 13288128545) (lf 16174686353) (lf 16174686353)) (node (lf 47834326425623) (lf 134154512400466) (lf 47834326425623) (lf 47834326425623)) (lf 13872528070710125068344) (lf 7896161305839299887120))) (node (node (node (lf 918828891648401540) (lf 7379472335485979164702) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 17114325167) (lf 1157560357452955718) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 1126034055449444462) (lf 16980353243) (lf 16980353243)) (lf 3440925)) (node (node (lf 837756402579759250) (lf 9298239972726016966702) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14027399367) (lf 945864782794866758) (lf 14027399367) (lf 14027399367)) (lf 15906676901) (lf 3473761)) (node (node (lf 12416524453) (lf 17248092168) (lf 12416524453) (lf 12416524453)) (node (lf 14027448521) (lf 13154598980) (lf 14027448521) (lf 14027448521)) (lf 16577896691) (lf 1144021519950659638)) (node (node (lf 65424633258007) (lf 17248993398) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976533143) (lf 1098960780236013590) (lf 122609976533143) (lf 122609976533143)) (lf 139105067229403) (lf 6198817661073102192664))) (node (node (node (lf 97316511015049) (lf 7379535385880762466334) (lf 97316511015049) (lf 97316511015049)) (node (lf 1548465) (lf 1157559258746617938) (lf 1548465) (lf 1548465)) (lf 8523603999) (lf 3457321)) (node (node (lf 8117414157133615939724) (lf 9371783759039157452854) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1053962173263995074) (lf 16778379386) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 136355549839560) (lf 3309941)) (node (node (lf 7315234853) (lf 108861046964257) (lf 7315234853) (lf 7315234853)) (node (lf 118211795902611) (lf 137449960325156) (lf 118211795902611) (lf 118211795902611)) (lf 139104664576213) (lf 5829873768000938803216)) (node (node (lf 12416639129) (lf 17248632986) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 1107994370320023622) (lf 5973385241) (lf 5973385241)) (lf 139105067245757) (lf 9150359763266782461976)))) (node (node (node (node (lf 40133852274697) (lf 9371864807339775852568) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094074909) (lf 17248632882) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 115456103563314) (lf 121510733439131) (lf 121510733439131)) (lf 2105473)) (node (node (lf 118207768879251) (lf 9297969755648862617644) (lf 118207768879251) (lf 118207768879251)) (node (lf 112713432342661) (lf 738665113061720072) (lf 112713432342661) (lf 112713432342661)) (lf 106390194915959185433296928) (lf 3227973)) (node (node (lf 1319071) (lf 9150666026733141884986) (lf 1319071) (lf 1319071)) (node (lf 8707800064226900869260) (lf 135249460641842) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 130307900154029) (lf 3441023)) (node (node (lf 3288702993) (lf 134151224279156) (lf 3288702993) (lf 3288702993)) (node (lf 134704470319301) (lf 13288456262) (lf 134704470319301) (lf 134704470319301)) (lf 136905775308983) (lf 7822176171160722800656))) (node (node (node (lf 86321394720901) (lf 9371864809538799108124) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228341807) (lf 141300398407748) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 9224480030123436720196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3383707)) (node (node (lf 828750302635278472) (lf 7822230230848925761582) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 963883583378350274) (lf 15838838892) (lf 963883583378350274) (lf 963883583378350274)) (lf 1925349) (lf 3342675)) (node (node (lf 1026919682631073957) (lf 9372081013107238862932) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 999913480378695822) (lf 90170020102166) (lf 999913480378695822) (lf 999913480378695822)) (lf 62129856700463) (lf 878304192119652376)) (node (node (lf 1482805) (lf 1654913) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 135255768875116) (lf 119311441748167) (lf 119311441748167)) (lf 16712114393) (lf 6346382606463792283672))) (node (node (node (lf 113810124972175) (lf 8043555122140730982430) (lf 113810124972175) (lf 113810124972175)) (node (lf 516129) (lf 129755928952865) (lf 516129) (lf 516129)) (lf 14832803997) (lf 3359007)) (node (node (lf 981886983952621714) (lf 7822257255745224917044) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14564270277) (lf 10067492886) (lf 14564270277) (lf 14564270277)) (lf 974959) (lf 3244397)) (node (node (lf 1450153) (lf 1157554855733985288) (lf 1450153) (lf 1450153)) (node (lf 16174948557) (lf 15838953580) (lf 16174948557) (lf 16174948557)) (lf 16577880275) (lf 5829855753602429288464)) (node (node (lf 12819292311) (lf 882787994900373526) (lf 12819292311) (lf 12819292311)) (node (lf 8191327264458147414166) (lf 90170289143844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9372081034555501134042) (lf 6862900447727854010392))) (node (node (node (lf 114910844559501) (lf 9372026940224896368670) (lf 114910844559501) (lf 114910844559501)) (node (lf 1515681) (lf 1157562557281550418) (lf 1515681) (lf 1515681)) (lf 14967070879) (lf 3309867)) (node (node (lf 1288081174635479071) (lf 9371900852629469298742) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1495245659191222340) (lf 108861987078214) (lf 1495245659191222340) (lf 1495245659191222340)) (lf 136355549610152) (lf 3424633)) (node (node (lf 103915460010125) (lf 141301338177618) (lf 103915460010125) (lf 103915460010125)) (node (lf 133605361377491) (lf 14093533234) (lf 133605361377491) (lf 133605361377491)) (lf 9298276040563618513108) (lf 7895909104260166680592)) (node (node (lf 12416524441) (lf 135250736005238) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 891802890870865956) (lf 14564384981) (lf 14564384981)) (lf 139104127525053) (lf 7527055291976643887128))))) (node (node (node (node (node (lf 1597587) (lf 8043591147639215128600) (lf 1597587) (lf 1597587)) (node (lf 11585104751533025091634) (lf 111061681578020) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885013) (lf 9076689887159191650340) (lf 16711885013) (lf 16711885013)) (lf 9445872510601273245884)) (node (node (lf 14161207443) (lf 9297942734051098345516) (lf 14161207443) (lf 14161207443)) (node (lf 9445588753034933305504) (lf 141303619682414) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 14966972575) (lf 3326259)) (node (node (lf 105014031999119) (lf 8855337977568157040698) (lf 105014031999119) (lf 105014031999119)) (node (lf 121509793849541) (lf 891802895702868004) (lf 121509793849541) (lf 121509793849541)) (lf 1941613) (lf 3187075)) (node (node (lf 1062952877965025444) (lf 17248125038) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8929188018558074372242) (lf 108864805060676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9298276040562678857908) (lf 6420178585559972954128))) (node (node (node (lf 92919001325701) (lf 6198817663272125448220) (lf 92919001325701) (lf 92919001325701)) (node (lf 12685107373) (lf 17247879218) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 891820485741428804) (lf 138003676356819) (lf 138003676356819)) (lf 2105599)) (node (node (lf 118208171532435) (lf 7822257251347178405932) (lf 118208171532435) (lf 118208171532435)) (node (lf 125908377182341) (lf 90169484083236) (lf 125908377182341) (lf 125908377182341)) (lf 1826977) (lf 3211591)) (node (node (lf 29140078370853) (lf 9372080998813587701818) (lf 29140078370853) (lf 29140078370853)) (node (lf 12322920488879407095878) (lf 111063963123782) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 9298240007368016167116) (lf 878287698908119056)) (node (node (lf 11879702673) (lf 11006148641) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854716114) (lf 15839346796) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1117028513516011702) (lf 7379517363785671557136))) (node (node (node (lf 112711552868493) (lf 6862945487022662680606) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819325103) (lf 141300801781830) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 9076743949046417866822) (lf 6241869853) (lf 6241869853)) (lf 3522833)) (node (node (lf 102815008792731) (lf 9371783754641110941742) (lf 102815008792731) (lf 102815008792731)) (node (lf 40136939708425) (lf 891802895568650276) (lf 40136939708425) (lf 40136939708425)) (lf 133056612303042) (lf 3359067)) (node (node (lf 1425576) (lf 9372026973210245202010) (lf 1425576) (lf 1425576)) (node (lf 5436465169) (lf 129752439291926) (lf 5436465169) (lf 5436465169)) (lf 62129856946225) (lf 878296495940796446)) (node (node (lf 103366442524836) (lf 15839010924) (lf 103366442524836) (lf 103366442524836)) (node (lf 135804250415255) (lf 137455329034356) (lf 135804250415255) (lf 135804250415255)) (lf 68727731871803) (lf 7600761203478323494936))) (node (node (node (lf 113261375783055) (lf 7527055295275178770462) (lf 113261375783055) (lf 113261375783055)) (node (lf 401441) (lf 141303754604662) (lf 401441) (lf 401441)) (lf 6376087639) (lf 3178789)) (node (node (lf 1279072875734892573) (lf 8855392017465150701620) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 120410416455883) (lf 13288718406) (lf 120410416455883) (lf 120410416455883)) (lf 16175112361) (lf 3408241)) (node (node (lf 101716168319113) (lf 10805690508) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728595) (lf 107763145932836) (lf 1728595) (lf 1728595)) (lf 68727597867061) (lf 6862873421732043227152)) (node (node (lf 8120639543) (lf 141298251284516) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 1062957274534608964) (lf 1777753) (lf 1777753)) (lf 9372076526007534436538) (lf 9371657641756916432920)))) (node (node (node (node (lf 13221568645) (lf 9371765728147973521432) (lf 13221568645) (lf 13221568645)) (node (lf 137451705696443) (lf 1062939679260966945) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711884953) (lf 1098968476817408036) (lf 16711884953) (lf 16711884953)) (lf 69827243663423)) (node (node (lf 30238650343447) (lf 7527082324569524437036) (lf 30238650343447) (lf 30238650343447)) (node (lf 1728707) (lf 1157562559563251828) (lf 1728707) (lf 1728707)) (lf 778273) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 8043708259921224646714) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 121509793849485) (lf 1107975677817045028) (lf 121509793849485) (lf 121509793849485)) (lf 68726792233005) (lf 3391869)) (node (node (lf 8707709976289488437388) (lf 10805788814) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327135158341) (lf 13154238532) (lf 64327135158341) (lf 64327135158341)) (lf 69827109511223) (lf 7526983229984559317008))) (node (node (node (lf 110512261177481) (lf 8855148809891132719132) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685058205) (lf 891820483057057825) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 945866985576218692) (lf 138003407855819) (lf 138003407855819)) (lf 3318163)) (node (node (lf 963870386017198226) (lf 9371783753541599313964) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8412670170696942895236) (lf 115458251522130) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1810593) (lf 3539277)) (node (node (lf 160532187676709) (lf 9372062994310682837068) (lf 160532187676709) (lf 160532187676709)) (node (lf 122609439695047) (lf 13557153902) (lf 122609439695047) (lf 122609439695047)) (lf 9298226494919463764140) (lf 878304191582781456)) (node (node (lf 16174686381) (lf 2105394) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 16778870906) (lf 1761367) (lf 1761367)) (lf 13872528070710259515480) (lf 9371846788543219826704))) (node (node (node (lf 112711552966797) (lf 6420241643651337650206) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819292319) (lf 141300532625478) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1098993765584846930) (lf 8389369885) (lf 8389369885)) (lf 3490073)) (node (node (lf 102815008776339) (lf 9298086850338686091310) (lf 102815008776339) (lf 102815008776339)) (node (lf 119310502125765) (lf 107761535664196) (lf 119310502125765) (lf 119310502125765)) (lf 1876133) (lf 3375457)) (node (node (lf 10920724719606218129416) (lf 9372081032898448162936) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7583965257) (lf 137449020801046) (lf 7583965257) (lf 7583965257)) (lf 16175177937) (lf 918841536971112478)) (node (node (lf 134153036538020) (lf 16375881844) (lf 134153036538020) (lf 134153036538020)) (node (lf 118211661586583) (lf 82470754467862) (lf 118211661586583) (lf 118211661586583)) (lf 140204713140467) (lf 9150287705672744402968))) (node (node (node (lf 10035389090458612408328) (lf 7600869293167915466782) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1564833) (lf 1157554860700041298) (lf 1564833) (lf 1564833)) (lf 6376054863) (lf 3326245)) (node (node (lf 846764701413228684) (lf 9372026952319524274228) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8634058124478226456770) (lf 1163374) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16712081577) (lf 3506545)) (node (node (lf 483373) (lf 90169349013537) (lf 483373) (lf 483373)) (node (lf 185823505580115) (lf 129753378816036) (lf 185823505580115) (lf 185823505580115)) (lf 1675407238955171892) (lf 8043465042451602014224)) (node (node (lf 8120639513) (lf 108861986971718) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 1126007669317910596) (lf 5973401625) (lf 5973401625)) (lf 114852675792889672121417788) (lf 7600833261072361553944)))) (node (node (node (node (lf 882795696314450053) (lf 7822320290746845429784) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 137451705688218) (lf 1157562554194542628) (lf 137451705688218) (lf 137451705688218)) (node (lf 1558312547588472923) (lf 1098987168514752562) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 9445881521099733975230)) (node (node (lf 1252047979033116695) (lf 8043591158634331406380) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 178126521434181) (lf 108860778528776) (lf 178126521434181) (lf 178126521434181)) (lf 761889) (lf 3547567)) (node (node (lf 270365) (lf 9298113878533520130106) (lf 270365) (lf 270365)) (node (lf 130306960629901) (lf 129751902421042) (lf 130306960629901) (lf 130306960629901)) (lf 139104396091627) (lf 3359103)) (node (node (lf 104465417232526) (lf 13557309582) (lf 104465417232526) (lf 104465417232526)) (node (lf 134704738771155) (lf 13557612614) (lf 134704738771155) (lf 134704738771155)) (lf 136905775538391) (lf 8855148803294062952464))) (node (node (node (lf 900812294115631236) (lf 6641602571436743295004) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16980091037) (lf 1157540566109143108) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 9076861041537218084932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3482023)) (node (node (lf 84628054252200188107210760) (lf 9372026947921477763116) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5839069255) (lf 13154484292) (lf 5839069255) (lf 5839069255)) (lf 2105553) (lf 3227987)) (node (node (lf 99517413499013) (lf 9298239990318203011150) (lf 99517413499013) (lf 99517413499013)) (node (lf 999913480378728646) (lf 1108015260235645036) (lf 999913480378728646) (lf 999913480378728646)) (lf 7584210991) (lf 878296495538143256)) (node (node (lf 168228903354419) (lf 13288874054) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426781003799) (lf 135254024044626) (lf 65426781003799) (lf 65426781003799)) (lf 16712130805) (lf 9372080975723843518480))) (node (node (node (lf 918828892453732493) (lf 7527046288075924013086) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 17114325151) (lf 115462277578785) (lf 17114325151) (lf 17114325151)) (lf 14832853149) (lf 3473693)) (node (node (lf 981871590655615122) (lf 9372026949020989390894) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14564270279) (lf 1062958373106712646) (lf 14564270279) (lf 14564270279)) (lf 16443547845) (lf 3490145)) (node (node (lf 11342749833) (lf 88521021915144) (lf 11342749833) (lf 11342749833)) (node (lf 16174948559) (lf 13288816710) (lf 16174948559) (lf 16174948559)) (lf 16846332147) (lf 1144046259834699888)) (node (node (lf 11437512784544570728470) (lf 16778215457) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804653068439) (lf 882795697253416996) (lf 135804653068439) (lf 135804653068439)) (lf 139105067163867) (lf 6346391613663047041048))) (node (node (node (lf 114908697059465) (lf 7527109338470707314718) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548449) (lf 1108000967859552338) (lf 1548449) (lf 1548449)) (lf 14967070935) (lf 3506473)) (node (node (lf 990895282853224588) (lf 9371846809433940754486) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1053962173398212802) (lf 82472902443030) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 136355549839528) (lf 3252619)) (node (node (lf 97318390243469) (lf 108862456823878) (lf 97318390243469) (lf 97318390243469)) (node (lf 133605361361107) (lf 13153894450) (lf 133605361361107) (lf 133605361361107)) (lf 139104933028053) (lf 6198808649475800924176)) (node (node (lf 16711622839) (lf 141303083122796) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 115459056582738) (lf 8120901705) (lf 8120901705)) (lf 139105067180221) (lf 9371720692151699734552)))) (node (node (node (node (lf 40134926082057) (lf 9371909843336049639448) (lf 40134926082057) (lf 40134926082057)) (node (lf 8389107765) (lf 115459526115378) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 134148204118066) (lf 138003542139083) (lf 138003542139083)) (lf 1056895)) (node (node (lf 100615985504407) (lf 9371756731943835041836) (lf 100615985504407) (lf 100615985504407)) (node (lf 117111478853765) (lf 74774173073416) (lf 117111478853765) (lf 117111478853765)) (lf 1827037) (lf 3260741)) (node (node (lf 1319069) (lf 9298239979323086733370) (lf 1319069) (lf 1319069)) (node (lf 8707854109071898132620) (lf 891820487888912452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104396091621) (lf 3473791)) (node (node (lf 7583703081) (lf 135250735906934) (lf 7583703081) (lf 7583703081)) (node (lf 134704738771141) (lf 134153707094086) (lf 134704738771141) (lf 134704738771141)) (lf 135805995245751) (lf 6641602564839673528336))) (node (node (node (lf 95117487743109) (lf 9371909845535072895004) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228341791) (lf 1157559257807093828) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 1062960576022282310) (lf 1810525) (lf 1810525)) (lf 3408145)) (node (node (lf 972878685320454294) (lf 7600896323561772761134) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 113263121064130) (lf 1146990) (lf 113263121064130) (lf 113263121064130)) (lf 1990885) (lf 3391829)) (node (node (lf 1026915284316102788) (lf 9298239994716249522262) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1712209) (lf 107762206408726) (lf 1712209) (lf 1712209)) (lf 8523735119) (lf 918841536568459288)) (node (node (lf 64325255864371) (lf 2105546) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415315) (lf 137454792163436) (lf 135804250415315) (lf 135804250415315)) (lf 9445854497302812229816) (lf 6420169582758764707864))) (node (node (node (lf 113811198713999) (lf 9297933719155262193694) (lf 113811198713999) (lf 113811198713999)) (node (lf 499769) (lf 141303083516012) (lf 499769) (lf 499769)) (lf 16980353229) (lf 3408159)) (node (node (lf 156134677938205) (lf 7896044232040197341236) (lf 156134677938205) (lf 156134677938205)) (node (lf 13490495625) (lf 1261710) (lf 13490495625) (lf 13490495625)) (lf 909383) (lf 3309933)) (node (node (lf 12416524425) (lf 88519813742600) (lf 12416524425) (lf 12416524425)) (node (lf 14027432081) (lf 1261678) (lf 14027432081) (lf 14027432081)) (lf 16846315731) (lf 6198790635077291409424)) (node (node (lf 16577454263) (lf 111060741005334) (lf 16577454263) (lf 16577454263)) (node (lf 9076798002144061571222) (lf 107762474844210) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9372081034555501134010) (lf 7379409281792660979736))) (node (node (node (lf 7674638256168252850316) (lf 6641602578033813061672) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105529) (lf 141303082762348) (lf 2105529) (lf 2105529)) (lf 14967038159) (lf 3326251)) (node (node (lf 10551960982613844549654) (lf 9372026953419035902006) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1495254456089575501) (lf 10335928430) (lf 1495254456089575501) (lf 1495254456089575501)) (lf 16846266603) (lf 3449251)) (node (node (lf 130304812884133) (lf 129751768203297) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410953375891) (lf 15838576690) (lf 120410953375891) (lf 120410953375891)) (lf 9298276040563618513076) (lf 8043483056850111528976)) (node (node (lf 16711622825) (lf 141303754211446) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 882795694300626980) (lf 14564384969) (lf 14564384969)) (lf 9445872513900345131228) (lf 7822203197156533583896))))) (node (node (node (node (node (lf 13020315780) (lf 8855247886883911794712) (lf 13020315780) (lf 13020315780)) (node (lf 138001394393243) (lf 141300801503268) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368537) (lf 9224263839749136498724) (lf 14564368537) (lf 14564368537)) (lf 2089087)) (node (node (lf 14161240211) (lf 6715425585324827770924) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 141303753916526) (lf 1614019) (lf 1614019)) (lf 17114587295) (lf 3359031)) (node (node (lf 7010483411371519295630) (lf 9371846811632964010042) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 130305886871749) (lf 111061681422372) (lf 130305886871749) (lf 130305886871749)) (lf 68727060930637) (lf 3219847)) (node (node (lf 1062946280693858444) (lf 1319054) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8929206032956583854226) (lf 13557596228) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2023543) (lf 6641539514444890226704))) (node (node (node (lf 110511187370117) (lf 7379409283991684235292) (lf 110511187370117) (lf 110511187370117)) (node (lf 12685107357) (lf 141303619682354) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 9002902928456405270596) (lf 122610245066907) (lf 122610245066907)) (lf 2105597)) (node (node (lf 118209782210711) (lf 8855274919476792344620) (lf 118209782210711) (lf 118209782210711)) (node (lf 8412670172896167502018) (lf 9530605618) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1810649) (lf 3424585)) (node (node (lf 1315079681447624741) (lf 9372026963314640552008) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912858300615) (lf 1062958373240930374) (lf 114912858300615) (lf 114912858300615)) (lf 9298240007368016167084) (lf 878288798419763216)) (node (node (lf 16174686383) (lf 11007172644) (lf 16174686383) (lf 16174686383)) (node (lf 1098997070630109380) (lf 1654894) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1144050661371592886) (lf 9371765723749927010320))) (node (node (node (lf 95118293049477) (lf 7379454321087469649950) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819325087) (lf 945864784204152902) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1098987168515080262) (lf 8389369941) (lf 8389369941)) (lf 3211543)) (node (node (lf 120407194837147) (lf 9298077843139431333934) (lf 120407194837147) (lf 120407194837147)) (node (lf 12101460473106039095364) (lf 111061681405988) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1941733) (lf 3391835)) (node (node (lf 1491112) (lf 9298276037806919712880) (lf 1491112) (lf 1491112)) (node (lf 5436448841) (lf 10067230742) (lf 5436448841) (lf 5436448841)) (lf 13577380161132323242064) (lf 878297595452440606)) (node (node (lf 1098981675520925860) (lf 17248911468) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631495) (lf 7305649325995941199894) (lf 122609976631495) (lf 122609976631495)) (lf 69827243499579) (lf 7895909108658213191704))) (node (node (node (lf 113261375897743) (lf 7822203200455068467230) (lf 113261375897743) (lf 113261375897743)) (node (lf 96718788214909369626001440) (lf 137452510461985) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 6376087631) (lf 3227941)) (node (node (lf 103914386186381) (lf 9298113875234985246772) (lf 103914386186381) (lf 103914386186381)) (node (lf 129206509478091) (lf 1654926) (lf 129206509478091) (lf 129206509478091)) (lf 16711983305) (lf 3441009)) (node (node (lf 12416524453) (lf 1319052) (lf 12416524453) (lf 12416524453)) (node (lf 50033618231379) (lf 108862657576996) (lf 50033618231379) (lf 50033618231379)) (lf 66528305913909) (lf 7379382255796850196496)) (node (node (lf 8120639541) (lf 17248239666) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 107762475188292) (lf 5973401685) (lf 5973401685)) (lf 2072701) (lf 6641602569237720039448)))) (node (node (node (node (lf 11074117765) (lf 7379535382582227583000) (lf 11074117765) (lf 11074117765)) (node (lf 1126004373065261210) (lf 141298250924068) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9150562459341049888920) (lf 107759522054194) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 115457138711704186634616894)) (node (node (lf 47830836387863) (lf 7600869300864496861228) (lf 47830836387863) (lf 47830836387863)) (node (lf 1613893) (lf 1157562559697469558) (lf 1613893) (lf 1613893)) (lf 761945) (lf 3375425)) (node (node (lf 8191210140627843072142) (lf 8855364999165921312826) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 130305886871693) (lf 107761669537842) (lf 130305886871693) (lf 130305886871693)) (lf 1639378441600868396) (lf 3416479)) (node (node (lf 1433647) (lf 17248239758) (lf 1433647) (lf 1433647)) (node (lf 12544200349672429731908) (lf 134153572876356) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 66528440148023) (lf 7822131135164449013776))) (node (node (node (lf 110512261243017) (lf 9150296715071022415900) (lf 110512261243017) (lf 110512261243017)) (node (lf 16980091061) (lf 141300801765444) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 1062960575888064580) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 963870386419859607) (lf 9371864818334892130348) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8412670172895966150788) (lf 134149949194356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1777873) (lf 3457359)) (node (node (lf 99517413531813) (lf 9372081008709192351820) (lf 99517413531813) (lf 99517413531813)) (node (lf 113813078204559) (lf 115458251276370) (lf 113813078204559) (lf 113813078204559)) (lf 9298240007367613317292) (lf 878287699444989976)) (node (node (lf 11879653521) (lf 13153894433) (lf 11879653521) (lf 11879653521)) (node (lf 65426915254355) (lf 129756465823826) (lf 65426915254355) (lf 65426915254355)) (lf 113643749955258445950812216) (lf 9371864802941729341456))) (node (node (node (lf 774704907479523460) (lf 6641602572536254922782) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 17114325175) (lf 1157559257941311558) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 1108000964973805650) (lf 14832853205) (lf 14832853205)) (lf 3375389)) (node (node (lf 120407194820755) (lf 9298140893534214635566) (lf 120407194820755) (lf 120407194820755)) (node (lf 13490512069) (lf 1098986070614114372) (lf 13490512069) (lf 13490512069)) (lf 16443613413) (lf 3408225)) (node (node (lf 1333096279248805896) (lf 10805641224) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 7583965201) (lf 11007115300) (lf 7583965201) (lf 7583965201)) (lf 16175177905) (lf 954870333990141982)) (node (node (lf 1098981675520925860) (lf 17248977012) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116164759) (lf 891795196973989910) (lf 135804116164759) (lf 135804116164759)) (lf 140204713140459) (lf 9297861658262689251352))) (node (node (node (lf 10035389090458612408328) (lf 7822230222052832739358) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 2105535) (lf 115459526344786) (lf 2105535) (lf 2105535)) (lf 8523604055) (lf 3408169)) (node (node (lf 990879889489084556) (lf 9372080995515052818484) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 981897982156300482) (lf 16375726196) (lf 981897982156300482) (lf 981897982156300482)) (lf 16174882985) (lf 3178869)) (node (node (lf 163831125229612) (lf 141298251169828) (lf 163831125229612) (lf 163831125229612)) (node (lf 185823505596499) (lf 11006754852) (lf 185823505596499) (lf 185823505596499)) (lf 139104933028083) (lf 9297843639466133225488)) (node (node (lf 12416639157) (lf 13557309594) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 945864783734390854) (lf 5973385289) (lf 5973385289)) (lf 114852675792886373586534460) (lf 7822194189957278826520)))) (node (node (node (node (lf 1122313) (lf 9298059816646293913624) (lf 1122313) (lf 1122313)) (node (lf 1548349) (lf 107762944606258) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 1107994367903711282) (lf 121510733439179) (lf 121510733439179)) (lf 1153061709118423230)) (node (node (lf 87421443301523) (lf 8855247897879028072492) (lf 87421443301523) (lf 87421443301523)) (node (lf 178126521466949) (lf 115457848393736) (lf 178126521466949) (lf 178126521466949)) (lf 729121) (lf 3178821)) (node (node (lf 270361) (lf 9371900854828492554298) (lf 270361) (lf 270361)) (node (lf 8707854109071898132676) (lf 9530359858) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057873069) (lf 3383707)) (node (node (lf 3288719401) (lf 115459526606930) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785989) (lf 115462009143366) (lf 121510330785989) (lf 121510330785989)) (lf 140204444672215) (lf 9297870661063897497616))) (node (node (node (lf 900812294652502148) (lf 7379517370382741323804) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 9298010295745849426076) (lf 1157554859760517188) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8191345281055680184474) (lf 1107993268392411204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3514795)) (node (node (lf 10330573028833030774792) (lf 9372062976718496792620) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1468220762757857351) (lf 13288702022) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1712289) (lf 3277139)) (node (node (lf 125906229502117) (lf 9372081009808703979598) (lf 125906229502117) (lf 125906229502117)) (node (lf 8191291231262545068174) (lf 134149948997742) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826572574799) (lf 878297595049787416)) (node (node (lf 168229171789875) (lf 1654817) (lf 168229171789875) (lf 168229171789875)) (node (lf 103367511432038939215151174) (lf 137453047332946) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905775554777) (lf 5829873772398985314328))) (node (node (node (lf 918828892453707908) (lf 7822194193255813709854) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 516157) (lf 115462278226002) (lf 516157) (lf 516157)) (lf 14832804045) (lf 3490077)) (node (node (lf 981886983952629915) (lf 9372080992216517935150) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 13490512009) (lf 1107994369380499526) (lf 13490512009) (lf 13490512009)) (lf 16443547813) (lf 3514795)) (node (node (lf 1384613) (lf 111061480046600) (lf 1384613) (lf 1384613)) (node (lf 14027448465) (lf 1654938) (lf 14027448465) (lf 14027448465)) (lf 16443662547) (lf 1144052856904466556)) (node (node (lf 12416639127) (lf 16778535034) (lf 12416639127) (lf 12416639127)) (node (lf 135804116066455) (lf 891802896508174372) (lf 135804116066455) (lf 135804116066455)) (lf 139105067032763) (lf 6420178589958019465240))) (node (node (node (lf 97316510998665) (lf 7822257243650597011486) (lf 97316510998665) (lf 97316510998665)) (node (lf 2105533) (lf 1157560358258262098) (lf 2105533) (lf 2105533)) (lf 14967070927) (lf 3522857)) (node (node (lf 1302559) (lf 9371864823832450269238) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 90170289405988) (lf 1679437) (lf 1679437)) (lf 131956697792680) (lf 3375481)) (node (node (lf 130304007577765) (lf 13557309580) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410819158163) (lf 13288128562) (lf 120410819158163) (lf 120410819158163)) (lf 136905641074869) (lf 7379400270195359711248)) (node (node (lf 12416622761) (lf 17248239726) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 134150754304110) (lf 5973286937) (lf 5973286937)) (lf 139105067049149) (lf 6641611576436974796824)))) (node (node (node (node (lf 84122371432581) (lf 9372026936926361485336) (lf 84122371432581) (lf 84122371432581)) (node (lf 8389107757) (lf 141301337702450) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 135247849963570) (lf 121510733373595) (lf 121510733373595)) (lf 1056893)) (node (node (lf 118208171548823) (lf 9371765739143089799212) (lf 118208171548823) (lf 118208171548823)) (node (lf 125908377247941) (lf 1062924286232985608) (lf 125908377247941) (lf 125908377247941)) (lf 1827033) (lf 3293509)) (node (node (lf 1319065) (lf 9372026955618059157562) (lf 1319065) (lf 1319065)) (node (lf 8707854107422429315212) (lf 945863683417456708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091597) (lf 3506559)) (node (node (lf 7583703057) (lf 10805755926) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206597) (lf 135253218738246) (lf 134705007206597) (lf 134705007206597)) (lf 140204310192311) (lf 7822194185559232315408))) (node (node (node (lf 112709673787525) (lf 9372026939125384740892) (lf 112709673787525) (lf 112709673787525)) (node (lf 8523341883) (lf 1157560357318737988) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 8707809067571555745862) (lf 6241869909) (lf 6241869909)) (lf 3440913)) (node (node (lf 7969822190145161576584) (lf 8043618181331607306286) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 117661167575234) (lf 16778363002) (lf 117661167575234) (lf 117661167575234)) (lf 1876163) (lf 3424597)) (node (node (lf 1026919682362613892) (lf 9372026971011221946454) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436465229) (lf 108861718052886) (lf 5436465229) (lf 5436465229)) (lf 8523735087) (lf 963877532842246168)) (node (node (lf 64324987412517) (lf 14093533217) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 16375513198) (lf 119311441748119) (lf 119311441748119)) (lf 2056315) (lf 6641530511643681980440))) (node (node (node (lf 113811198828687) (lf 6641611579735509680158) (lf 113811198828687) (lf 113811198828687)) (node (lf 499745) (lf 13556891681) (lf 499745) (lf 499745)) (lf 14832738461) (lf 3440927)) (node (node (lf 156136825421853) (lf 9371783757939645825076) (lf 156136825421853) (lf 156136825421853)) (node (lf 14027399305) (lf 11007016996) (lf 14027399305) (lf 14027399305)) (lf 974919) (lf 3342701)) (node (node (lf 1515689) (lf 1157559253780561928) (lf 1515689) (lf 1515689)) (node (lf 16174948553) (lf 16375824500) (lf 16174948553) (lf 16174948553)) (lf 1126035163149394130) (lf 6346364587667236257808)) (node (node (lf 135802505322647) (lf 1157554856673509398) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 108861986488370) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9372081034555501002938) (lf 7526983234382605828120))) (node (node (node (lf 7674638256168252850312) (lf 9371765736944066543656) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1450145) (lf 1157559260491448428) (lf 1450145) (lf 1450145)) (lf 17114587351) (lf 3162419)) (node (node (lf 87421577519247) (lf 9372062982216054931510) (lf 87421577519247) (lf 87421577519247)) (node (lf 114912724082885) (lf 135250266144886) (lf 114912724082885) (lf 114912724082885)) (lf 15906726091) (lf 3473785)) (node (node (lf 130303739076749) (lf 141303083008108) (lf 130303739076749) (lf 130303739076749)) (node (lf 133605361344659) (lf 901170) (lf 133605361344659) (lf 133605361344659)) (lf 9298276040563618382004) (lf 9150287701274697891856)) (node (node (lf 16711622809) (lf 141304022646906) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 909835987386417188) (lf 16711885015) (lf 16711885015)) (lf 9445872513900345131196) (lf 6862999526919656341528))))))
set_option maxRecDepth 524288 in
private def p21549 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24bc3d785650a5e238a3d7c6270c5614ac28286251256186c40d883b00821ebc08c819f069e152c37686370c8601aa40dc6250c4e24bc30d8115101b113411085ef0e2618dc32b80e28dd318d4374452f8c4e09f4315852b02fe09dc2b081ce808f189c315852b0a0a18a4312892d125e186c258828304fa09dc40680471076002406088391036238c1fc81ed1996158400781ce8a5714bc25d852a907318a4312892d03ce189c49785650a0a186c258828304fa2034023883b0182332c1fc881a901b14143148625125a189c497861b096212ac141827d04ee1e9c005813511c6030407a856503ce206c41d83f919951e9e140827703051af61408277030919de315862909ea00bc27945858c5218942d1457f8b0a12f42bf4671898e13ca31ec00f000d18ce004800684c318e433b406f80de273c03786250c5223fc313890104fa09dc2b281c911b101be315862900de09821a4c62b0c52098626484f280df189431588fd0c4e240403788f70a0e09844e3434389920eaa0f5c083000d01be13089c700de005c13086250c5623f43138901096a12c4255850903d6227c66287a706860c8402688390c7a23ec33883490c6519c603780170c4a18a447f84b1050609f41fc86708c67189c31289010442113408c862911fe186c319463d8c4e18944808221089a046431488ff0c36158c1f886338b66203437c43438c4a189c48081eb0c5223fc30d828f053223ec2b183f1088e16cc37c86310d7a0e42037c2610c4a18ac47e8627120212d425583430a12141c44f88f703d618cc4798321008a01343d388390232067c226822100de18f4406c6310ca203920f5c6250c5223fc258828304fa07b40f5867181822032319c6250c5223fc47d83f10c4e24042b1862b11fa0d0c28388f70a12227c130861b050209dc2d986fb0c6618fc3388cc512be1e9c264819f0b0a01bc660818c8ce3189431488ff11f60fc431389010ac6186c2d986fb0c6618fc31588fd0686141c47b8509113e098425a84ab11ea01bc16e832080df01143d3811900dd0d0e13086250c5223fc31588fd0c4e240430d895b05ae0b7447a83430dce18cc37d81eb0ce223ec2b183f10b6519c6312862911fe09844ad81eb05ae0b7431588fd11ea0d0c37386330ce223e41fc880d005e053c43f41eb83d607b443f802f101923e6130895b05ae0b74312862b11fa23d41a186e70c661bec31488ff0c3612c425585b3069315841d5434384c2189431588fd0c3612d425584a30a960d241a1834f11ee23e43d3832100e20cea47ac19d033e21fc01687a691e70984312862b11fa189c480829911ee141c16e895a8ea7067c037c34f00dd098626388f30c4a18a447f862b0c4e12c425585250ea609841f883f511f623d4666c29907451b960cf834f0a9509863a9862b0c4e23cc29285270c4a12ac1418277199a098441c804d01e9098628286250c5223fc31588fd0c4e240430d84b1050609f422682210bde332c386826103d607b4318887f101a1b94060854b005e0d3447a4ccd8c4a18a447f8627120212c425585610ac60e9447d4ccb844211342d985ef19931be4663c70f0e19331625a82830502011404047538ea632e6314862b09e93216350866d02591b2e335869f8d961a7a3a9c62b0c4e23cc29386250c5223fc480875304fa33146428cb8998b155c26248f389fa189413b826f13b208344d6820311e5330e0ce854a998304bc27a4cbf8c5232f631584f299772a341018a269973236465bc565139d32d646b86f899672a2c26d8a849963080c6344caf841a036a656c0ff01a932ae1e682c09953021c0034ca78c4a120c25c4c9786b2325a38ac71501c9329608e80f0993f03240034c9d89363274368443f8c3a10fc2e3849b193e183a651c5371943126c49b8c9f8e0e1b3264ac11d08aa3252348c2670d22327631986fb0b61326e08e822704860a1264cc1a10311325e14c82e2992b11dc25c4337850e0d4c23b8c93066e12e41728403055d324e2278451055d26a64d489a705090cde1a9833709710ab614382ac9923154c2d14337859a0cda647c5590b41323610181b8991718cc37d47158936194438786ce8dab18dc36a849a8e0f1c5c38a46478e0e191a644c4cb0559321e2ac84c4990b04bc11581c6990713f4640c4c7098902ee08f80ba820f046c0834c7f89fa131263ec243041531ee14480068d670dbc3598646817f047c20580be98f3047c05f42bb85120aea309c61d08e2184a49bc61d0c25235e387865091ab1ad4384c6f50e111b0638b86c085830a2416046b986da18b635c856d0c5a1bca463c62b0c4e189449b85391269220e3138883118d232631586270c4a235c46a8507119119f625a84ab000e003400483208c5f18bc33e4c77801a001a359c7070d6519b6317866c98d718ac3138c6a98eb0a2c0088309055d31ce34b86b098e315942b181b718ce0db2637c6cb0d711ade37086b698db0b3c2794c6b860e1492634c36f0372319e35c86cb0d053196545838d147d318e008800698c319fc332c7050cc922160df81b68d031b8434048838c56189c44288828d2f1c1434b4c5f8c5218941e585a098bb01c403248858c56189c285850d11a5220e44285071105316e13b826f04151a9638386a48cf31bd433c4c598986130462bc3cd071131561a6819d0a91) (ReplayFast.packedGroup 6 0x38c1a484c90c5600b427a40e38ac2189c3128629129a186c14184b104fa030441181370116038a09bc349099206341678cb9099204dc13e827702ae07120c6c3490c4e1894141827d0962030441184b505c6063410f444d8c5218942d0421f8962128c1ed86290c4a04d42a985a0826b189c312827d04de078c10f890081e3154c048c4c9098901be09a80f1051218ac313806f0106024443d42a1879a02aa048c44d0c52189c13e8277000e0a8400981c50afd01be09a8651012201bc13e826f089a078c2a9862909aa189c2bd82991979163e144800d05a20aaa048c1350122063422680470d7a189c315844d0a56271a226c4b509560c6419084ff0cb5063626a868681230744386828304fa12c405e8277095603d409a8561014a18a431284a307ba063410f858f0a12113442080911079163e3148625116e22c4048c58f012111360e8870d0962128c1ee8561026a09dc255828301ea09f405e818d043e045c30d880c843f189c312883b012225020c6c0a50c52189c312861b0fea1f444108823103a20e410f844d03ca14241f5859d0bdd04d60c682770502060c14480f1026a001c04180870c52189c13e826f135a26844e1887f00de078c2a986cb071615ea43fc1d103a61c344e940e3822e07b41fc80e30165195e36b8656907f154c26248398c52189443f4135826a004c09b40918122278a078cc5b01e11946023862b0c4e194218ec4d509890636140827709ae133c0c640f985121312078c4ab051218a431384a310720c7421d84390ce2155c07c84d70afa15ec1bb8007026a20fc078431d895609dc3138625096a0a042aa85dd0a0213f418e818901e121ee02386518a56194241fc4b509560ba432d832105461a1a07cc2770502060c05286270c4a2494456850901f225fc174865a9073263c4f982890c52189c25a84ab065e0bbc17a84bb098213fc15e857b05320c8240fc289010a155c62b47558c4e189425584a3087610dc27e855d0bb919c64ff820313cd196e3158627099e149a328c6bd138d193614082770c7704bc0c1463787e218c608a81ed1071029605289688b3b33242d7423986e20e8a07cc2770502060c078c62b0c4e011c29586bd12fd038e32686370e0216ca052c6270c4a18ac4a586291292236440f811707f207b411c88f30472038c312862b014a21ec46c881f022e1d54255828304ee03c464f859d000e247c38580cb047a18ec4a2865b08d603e22cec6270c4a18ac4a58629129222e44768565043a038c3aa861b193e001c48f80cb128a110c2e285ea8473189c312862b129618a44a488b911da159407180a510f6236440f81ed07f21d5430d827d04de022c047808d127e01bc0f185870b3a16bc37c86310ca219c441f88f9000e021c47a823909aa15f2338c117089a19c247cc4ab050609dc07846738dd619ca47bc117107122e613e8277025e0712386c6290c4a3242343c6290c4e0e6c2ab857a8c971bf432540e384fa09dc007801101c6132431cc1c5026d038e31386250c56252c314894904fa09dc47b40a58c561894313894b0eaa18a44a4827d04ee09bc05280e303c6028c003800f002207144768565139e132409b40e38c4a18ac313894b0eaa18a44a484b5096209f413b80e3000e318c0078009038a23b42b282390ab6317c17189270c72132445c8a4e847318a431384b1095623d41d1857e81c7189431585870c52252446c881f03da0fe408b86271296186c343883f11ea1134110856101c632d42d740a58c4a18a405285a30aa623d2052c06f0c4a18a4315894911b2207c0f683f9022e189c4a5875509560a0c13e8277014a001c007801113a607142c788ed127e159411c808b0e1a03c4479c83f089a19c432480b28e1b03fc4c442398962128c141826f021e0f840a3814900be0af42758137139d029631286290c56252425884a3050609bc11c858f127e02941ee8087021508e6312862b11b2207c25884a30472020c04389e307ba23e211cc4a3050609bc11c810a8d0f12ac1418277018603c211cc08b0c4a18a4315894911b2207c0f683f90c4e252c30d84ab050609dc13788f501e2158441f85af089a088437b86f90c7618c4343870d03aa17ac11c88f291eb189c312862b129618a44a4827d04ee072447a48f9812224fa47bc1cf11eb32dc47648e3899613ca46cc8d911c618ac31286291292026c04c8083127e01bc2d3858f13f9238e471862b0c4a1d5400348f38b7e084448f48e389620a0c13e800901812366141827d096202f245cc95f058a28f2338c22101c9190631586290ce118d631a8640916b1c5c32d4839816e192407246cb8c52189c31285530b42168c2be83ad03a206ec1b58c6703691af631586270c4a1af441c894a824f049c3658294915f13042bd489f89ae04fa43fc8210b1e207241dc6290c4e18944a6858f128120e628588b88d7b18ac31285070a1a22d231cc62b0c5212d425882e309e5011e09780470c4a18ac4958627125e18e428486bd115d1e9e16e82aa8c8b1b2c0954639808e271a297c6390c8904de3148627096212ac2be857f0aae0e8a097c4cd0c5618a40ab84f4808f011c29786270c5614ac31487a7025e04dc27a40478a5e011c3d384d302ae04fa3d3c6270c561e9c295481b85261ebe36581288c93194438786488a5f18a4312892d0c4e)) (q (ReplayFast.packedGroup 6 0x9dc31c49d393b218244e94cdb857213ca47cc8f914c223e4522c4dd14893366374871c99af05540a24cd589fa176a669c4ff061e0bc247cc8f909fe18ac3148627096a12c41408277098e13cc293852509ea0b8c1878169030523e626888f899a315945424ccf89fe0bc2665c231031133260af8146998b069c2a84cc384a20432660c02f03f6030265fc55d0862021c1c3470f8e1e019a65ec1a5010132e60ab8c59028e04fc0f78cb78496078a65ac1010326019a654c1d1028d32660ab8146992f10c4043894899270a346544c918216019a4bdc22b03420a124bcc97b12f20a12644c38d0ad931ae1ec80aa98c7101c05e41ad835a1542630c3550579317e0b381c1113d316e1b582c3075a0afa62cc157028924c61a8833885bb0b744984c5789ee069c4a04c558496065251ec47f0c3127ce2f285db045218124f3c14309f5278e0fa85bc935b0b4c15e49a183a606e24c7c1d10de9262616882be92d3252c1c3495f8bc61814134861892a70e6c4a6c3851297000415749498aba0e224a2c15f0289250e0af81d7028d25061aa8550927f056c0a2493b8aaa0242493c1d3124d231e16e88c692670b2c15e45e1859e0af22efc5e10982177a498c00d118d24be32380948d5f1abc368492d859e0afa495c3ff0b7924a614384cb0989249e0df81b4924b05cc096491f82aa04e2489c149028a0404104c1f103c5081e10382090509243e23082350d791b4e0a881448ad715ac369867e8ea70e2c0dd858087630ec41da8bc68e2f03fc40e870f80c60644040470598de19aa37ec1bf0deb06d4378cc6102591bbe0c78144863b0a1c2aa831c8dd70e341b546d785121b5a370c36b18e60a5a36bc00f03d51b2604387528d2b045438a443f847e10fa10fc3f3043d18de2248636816f0fcc05b4379822e0de22d9c6210b6516c631085b08b5b18842d640dd822a037206fc11501bd039608a80e48c1f187430746118c3a18422d7c6210b5d01ae08c806a8a8f188c2a3454b8c46152a059c117016502d608b80b48bd7187c2f545ed8c3e17b232cc6950cb11aa636b86c88d1b1b5c35446638dae198a342c68d0d091abe37586ae8d571bac35546c38dfa1b0a35fc6fd0d7d1a9e37e86a68d8f1c3c363468b8e1e1a2a362c7170d891b6e37086f08db31bd436d46d38e0a1bba24dc6d909351b46369849a8d9f1b4424d46cd8d9e126a349c6cd0935099e3498266921b0a1c63140fb822603ea036c11900d903f608980fc91a3140446847af869a1eba386c11d0e191d5e31287568f4f04843d346cb82421b2a2cec0110b39073e08f81ce8c370a1c30d4901844a3262226c287089904de08c813681c3111407046e58c461b9247fc287192523f62018c96918f0a1c644453b8a76231a040c121010101fe090807e85570a1c155407d824201f2077c11d01dd03b608e80ec81e7047407942f185160bc2087c11b021d042e08d810a8aa318ac2a842a9850e0aa2157c287055d0e16146838487070a341c14381851a0e0247dc62318a90a9e14382a6857f0a2415f42bd85120af21c3c28d070d0e26146838885db0a2c17642f585160bd2060c11f018102f608f80bc85df0a2c17742f385160bca47cc4ff18d5181631386048c33189430c45bd8c5216f247ac08518b1042608d8108821b046c08646178c4a185a30ac6250c29180e31386028c03189c30045ff8c4e17fa2fec6270bf919de14386768c7f047c31f468f8d1e099a479c0ff00c523be038805291db020c07f80da91c7050c27a47f5810a078a09ac6270c4a04d23dac7b5101a1fd246cc0a50c56189c46c47f58c4e18943fa48d9921e170c49a48d5801207aa468c6270c4a10cc2ac85da916f18ac31484b5096213ec27a84c7099619f417148b1885e0bd243fc6270c4a10b42ed487b8866176a420c62b0c4e02944a185c3123120f653883b313c120ee28380468b97172c46a836e9073020c07f80b0904714ec3158625121e14e448948219182170c469481d81fe019a406c5c70b8a038a3fac7b51266170c49847b58c4e189448689130b8224422bcc62501c623442e288c48a77150429d80a4816f04540f480b68ae715cc2bc84c48f5f188c66140f58966129c11680f48f4f06ac03e475788f218623a9c28d01b60e24240810e8e1b002407746fb86b2114425c45498c461522365c36100f91af608e80f48d0f06ac0c44677801a132c3d3463f814207cc0e7461b89a20aaa226c4d1055d08661fe847d06a612e2070c115043203821bcc3ed011e02ca1b9c1190896039214ec1bf16ed073e20080bc826b15642ee40e38c4e189407184b1026a12ac1d5893b0c52253413e82770c36273a09ac13501c6189c3128629129a0a0c25a84b1050209f413b800d0022004c04081cf01821ed44778823139e254c2b3801b12760a7449441358c4e18943ab800701c6189c3128629129a0a0c258827d04ee19dc4e782dd0182208c31f80e3096212ac1d2837906e6021422681348cef132c65f465b8c5618a4328c2cf11c5190e3d782948c7f24ec30dc567039223ba2f7c55b18bd16761848050869312c425583aa843f112447b418d8dda1b5c3214137833e0d3c03540e381c613243138625026e19dc411413781c6005c2b086270c4a18a44a680a50c36045c0f683f90b661bec37e863f026e1d4c3da41378c52) (q (ReplayFast.packedGroup 6 0x234c49c893518ca16842d1850f149e0ae44f3450f8c4e18a4315894704fa09dc2b381c711d50d26071862b0c4e338c46642a585460a0c15280e30bd213244e742a5854a0a8c1418211069218bc298850f0ce313242f48a728c5f084436f86850b8718a431284bd0b46074450f84c9099a06d453981bf14150d2615282a305060d242e1880d0b82144c36f862f0a6a05ba2e1c4bd0c4a18a42d083ad06de1ad436c85130c52189425e85a303a216841d685e90b8631a42648a26869301bc14082770dee0a8c2df82830c5609dc13783490a0e170c10688a6869318ac313853111650a961518283042216fc152834319be18243158627096212ac2648a8b0bd2132c51f83a1071a14c449c4343814a141c07142a589b629dc15284c915150a962f485130dba1a7c2658a3f071a0a5a151c2a30976189431384bd0bb62762151c2a505460a9426d89fc85470a8c54742a58822084425e86290c4a16842d183ad03a20a9453d8a2b06de1aec34281b5025e285426481bf15190a9625d8134850701bc14189df097a18a431284db150216841eb88f8850701bc14186c8854712f425d86270c4a21ea141c06f13ea12f41088a6d0c5218942d188d103a22a0c5108203097a0a0c03781b90d0631bc26584c906d628dc1c68a7e850701bc3148625075a0ed42d08a80842301bc108882313e9084625d84bd096212ac1518283054a14c425d86d7054a0d0c4ff826f04ee084403786250502038c28485e9115a061426b89f8868712ec40f42a5854a03dc1a484bb0dae09dc137834304222284172867100de18ac313828104ee2474484850d0dee229a450c4bb0dae09bc13b80f706860844052862b0c4e19c448e89190b8227fa152c4bb0dae01bc313828104ee0a9441189ff099213344fc818513ca17a40b9885c90470a941a1c4bb0dae09dc137842f010e32ba152c2a5097a12ec25884ab094609bc08582a3885e021c14f8c93070e0a8c1a146c989b62a02141c4bb050627dc14fc42f05e50a0e1a482a509761b5c25e86290c4a12c425182f705ca27dc0438389070e0eb41c5829f05060cbc4f083e11476168c0e886c901ee0a5c49786988d9309dc1378cae850712d4255806f097a0d241728087070e0a7c19082a5097e0a0c251826f021e1b2406a8049193d1bde2668184869312ec36b84bf04ee09bc4588211097612fc45886d700de1bdc1a484bb097e22c440fc6d70ce119f601f808086930a94251826f097612fc458810b0dae12f4037862b0c52189425a84b109560a0433e8823032a018c17a82f1064201c401f800706fa168416082e311460d2426484cd114205cc40f48a39206241233ec4bb097e22c44fb42a589761b5c25f828104ee09bc04282a5116232ac10888a3121619c433e819513ee208e41188bc8cfb12ec25f84bd00de18a43138625096a12c425582f1000e19f4190803f05c6019445b81431392168c46789030692142407185371221240e4818537120d242e25d86d7097e0a944588085121612fc003800f09922282485c8a309760a9403784b50956229619082f0914712ec36b84bf054a22c403786f789b2135428586f7114309dc140806f030a09bc108862b0c52189c312827d0ce2071c45188ad114e22a445588890a6e3342285c30905e10a9615283cd079e021425884ab09960d0c13b826f09761b5c10684bd00de18ac3148627050209f41c3842f05ca19c426484cd038e061428588a51112229c45488a11156159c2838a7e8a1701bc31389c9119e142c47cc4dd1491233e4e980a48a17142c284890a869301bc5248a37058a256a152c085097e12f41c28007054a132404284bd06920e12465c03109d600ca43fc12f03091bde4bf817312dd193637b87070c1d18ee005863a8c831824542463b82aa04f2037c06f05861902037c62b0c4e0a0413b864d09a201bc2938525062618ea037c6290c4a1304315864d09a213d4037865b0286168c43f88c189be136c526464d91960bdc3268a2f0c5218ac26384f500de050c097814b0c9a189c31288cf02e2149c26085a31181233e326881b140d232e314862b098e13d403781430c4e189429284c10b461934460ca6509b6298233cc69b0cf205ba45fc697052921fe3268a64826b09dc137813511a2082a36bc55d10fd193627f862b0c4e1b5c26384ff0c4e18ac292830f0c9921060f1814690430cbc0ca406f898e01ba40fc4db142101be03784ff137a03e447c4369871a0da23aac531119501be03784fd137a23e4372c289190101be03789d88daf131c293406f80de272231cc62b0c4e20822bcc627108214e42bc88be8b0b008c040418d8dca063409b45798a72233a037c5bf04ee09bc1068cdd137a23e431586290c4e189426d806f0af217bc2c285a103a20eb450d8a591962170429a853111a515e60378a29040614d43158531118101be09785bf11f212ac251806f0bde10d429a857880df189413e8277145201bc50882031516071c0df88de80df18a44de84cf0c4e15ec47c827d04de052403781e30c7212c425586d70eaa207c1d14ce38a6e234a29ac53f0a6a029266ec65b11f1270e26d8a8a919f170c46748c5871a270a45ec8bd0c56189466e88c4937b26f425e86270c561304292830f0c9a149a670c4db14ed337e53b860914f52a3e26d8a8e99bb14dc460463984fa) (ReplayFast.packedGroup 6 0x8f430f811308d6110c2e280fb0cba22d4663868b0d1e17ac0de820484ef02f40608677074e0eac04283cf0ab6113c1c4426f87ae0b0210cc64901650856266813a84270b6c27c421182fe003c669830f00ba014a103c45108ae0e1a0f2c05700a206ac03f415f82be07640a34047808e25ea0eac047040d073602386fa8397011c10c41c7808e0cda09ac047192904be0238c9a824f011c25c40e3808e0a12052c21304d20852037c1cd04e2072a023c06f008e136c0718a7c808f12d40238501026a02942aa806f0c52189c140827d04ee2a1c5458a29025e06140e38283142206fc37088990ac6226a071c2110c5618a402384f3058613d40a58127014a155426d88c1144a2a1432d812f1476283c1c6817301c5049e25a80470a021b5c09a87b481c706fc09340a5896a011c28086270c4a09dc13785db0bba10cc105404793b201bc312828104ee09bc0ea80a501c608340238a7d06922892023c27704de011c0f2820d0aa6075407180a513b201bc312828109b62a0451483498a12080c1a441e584ee09bc10681e5197627640ea80e303ca01bc2f48203144107960ea80e3014a01bc312828104ee079453f8509069321fc45641e58c5218940ea892301c614ec1b284b10956158c1d2891683ab2764037862b0c4e09dc137820d0b92075451082030dd601bc0ea89d9008e162451082030a76154c53f85c904ee09bc106862b0c52170463885311235075602385890b9209dc137820d0aa6276425a828103ca07542f484dd0a6a14f45278639104223620f2c5310b9107560f281d50b9209dc137820d13b2080c3aa41e58c5218ac10884f50b1218942d381d513b220342e4827704de083403784b5050204bc0a18185069215e41728535110507564ec85c90c1a182c13b826f0b12083429d8365096a084431586290c4e0a0448e85390a6e230c4888195065e017c43c88e30c4e18a449085870c4a12c425185a711e20f6c0f2808b03aa03f433186888b9309dc13780470b1208342a9853b06ca276403786290c4e189425884ab14fa2a1451285e9040617bc48a85c907420eb432d85a7149a078441e45ef950a12d4108838b071a28ec63a89848b93084431586290c4e27640238589144a080c13b826f041a01bc53e8553150a17a429d84f306ca130425a84b1095624541b583a10d6a0a6438485c908220bca2c4c9d3150e16242f789d300de29f4314828104ee09bc10686df10fe22a22f7c9d913a6080c512453b808e276403787050a76155c2ad86410bde29f43048a808c83190454545ef8e0a011c29d855b13b217bc10185e90ded17be2f78a248def04bc13b826f008e14ec10687050ab62764037862705020614455817305061824507453b8e0a2764037804704ee09bc5368a710a76154c539820d143e080c37b4705808e276403780e30e0a154c2ad8a730bd229b2382c7050f6b3384538470581c6011c4ec806f0c52189413e827704de155c1068705144229fc101812f1246071c2b288de8e0b011c2ab80e313b217a465945ef8c1228a229dccdf14e1011e03789c7008e2722299c70506d9011e25a828b042213144ec85ef082212d413b826f0a761704052804705ce083429987b48a7727642f7880d0c56189c13b826f0a76083448e453b8a62038a1a4c53b069117be4ec85ef0bd2038c304827704de083431486250dee080c51485a10eab0844315862909ba14c429e8a1919b6236237bc5e901c618ac31386eb8a6224722f7c2110c52189c31285ef0b421baa2f7c2110c52189c2f786eb938615ec2be838b03761b86108862b0c52137426d8a5309ea13cc32d812f02960b0c51f8a110506049a2f7c3ad13b218a431285a303a21b845138cb114e617bc26e8a4e8c7318e405246e18c52084431388b90af9191632282948dbf18ac31486271242142448d46dd871a1b82364c08708620352338c0e509b304dc1a1c6350ca9011e1a18046850701bc14144b589b229840378a5d0c4e12c4255827d04ee04bc32d8a07145e12d426d8a650bde15642a98a590742286c5348a63038e17a40df838d11cd12d625a84ab00de196c18b82110c5618a427984f514c2297431284db0a6a29942d185a102860ae4464853d0ea918be1e68388854b07442d14211854a13ac26682108b870024477421180de084452e8a0702e62984152814b099613245178a63025219ac3348c6f0d0219c415f83ad09b629942f786eb0b8513665228a60854b136431780e30a6218bc3648671097a18ac31486270c4a24d436e82a50b411b76313862b0c5e1b2449a86710c4e18a4315894701c6084453284fb0b160ae449e462f8ce218bc10886df0dba29a42f484c914c51b7e26c821109b6299236ec6250c4e12ec25e85dd0402176c20882110c5216842d185ef075a074452c8c6914351b2626584b5042212ac03783170c5e136436f86dd0d911b7e29e80e28dbb14dc41d46c98a7a0292338c211148a1362317c06f04222972287c681036913661088a60854b0ae427d421184222722151c66502590a0e54081731421084610882830546143c33880e30a62143c10884c914e60a94141862b0c4e12c42558173141613641d08a35118a24e2287c2a30506132428785e9139d143e25584c90962084426583a1099a0a8c25e862b0c52189c31280e30c12137429a85310a7a)))) (q (q (ReplayFast.packedGroup 6 0x2bba46fc4a9095e0d4c15582a909aa0e9246cc1e10291234e229860091a3003c0bf813c919f09e413981c4919b18cc03e48c988f2185a462c60519061802461c1ed0b6123061eb82be917b171c45e48bf8ab2320a2aec55d098922f611f860e8c5b06fc316836a8bdf178c2ef85590bdd090627f830f05e501ae4f484b3096e0904171806a9173196407248b78cba22ce46b80e4915b13242da84f2915713242da84f48d2307b41fc86909153046c08e80d71345229e66385ec914718840f683f91939228618480110a160bcc38481c7055521ee40f81268eaf0af416082c3075a1d5a413c1150232044c3b9802b104d21e623a83da906f031c22a80f29067029c240810a90330fa4236849a902f0e741cf8126902b0c1c17947ad82e6066a3d5c2bf06a60b023d2c401080e0e023bbc22b038913f62ac84fd0bc91a8e35182b68ecf0bcc1a882f48eab13f42aa85f10bc51bc600682a88d93000465646498516021c458842f0c8b13041c440c98002032402b464386120bba320c50113e5145e1a8855d040e15744a48517070d17661e582c08b870cdc23b82f281bb03744dc4535859e132c27b436982ae13da17ec121023a09d425b84ad04fe0c5c02a83690309086e000805081bb048408e80dd0b3a170c17e40dd81ba0b9417e85d904360ac425984b70b860024171853500d51766090811d00a2170e26e89828a6b0b1426e895c86d3048408e800f00a10d2e158833a85fb261c11c89b484af09fc136819481bb0374090811d04ea09fc27f82e904ae259402a8051001e0612150c38d0eaa0da206ec28b05fa0a8449d84ad094a03741b28439023a046c1a580d30432261a1a5c27504da08321a1c3b518d10bf620880dd05e20bdc1508121023a16744d8864913990a86090811b00c6259212ec1e1015109661d282a684af048408d80628473048408d8221865e018a10dc4dd14710866090811b023a000411040dd81ba048408d811d0432095c11c821a84af09ec13a827f04da25e4217896a843712cc090811d04ea12dc13f859d0436061418784ff00a21c2400482e300d6095c4f4842f1465095e120842f148e0b144ac424193d60b144aa421b8242046c08e821b00a908e6007822180a2086e1728062843303744cb842f1319066e37881b681bf0b1403540dd93de046c08e827504da295c04386c90a6902ce08d811f010a0a82046c5b50af901ae090811b00d61e2c08f8767023a1ddc43c800104da037406f8239011a1ea44cf844907e602a40cd80b301fa268c23980d304321eb2059c65d0cbe235c32580e504ba02ca10cc59f0c81066e12b82590432039206fc11b023a1762046c11d024201ac3bb88790002037411c87a9089209b408d878b023e1d9c04687a501be193c45a85c30f5a11cc12080fa81bb048408d878b023e1d9c05587ab011e267a035c9670012003c43c800104f609d413f826d129e26c44d4822100320d2c17e849108921914321821b033601ac1a180dc85fb00044b3800904420d2c08d811d05fa176606a89a28697253c00c811b023a047c41388330696050c0548837011a267a17ec9670012253c1108019001e21e417e434b8242046c030898685fb26c413a827b04fe09b44d48121023604744c380df00c6195435582fd103605c402a82e513710bf6090811d04ea09fc17b834b00aa061428282fc84430474000811b13460354110842f13710886000811d0236268c06980d5023e1f0c43c89b10966129425689c107462054224838d01be195c38982210bb210d2110c5bf0bae205c11085ea8bb3047c08e87c310f212cc25683a3102a112406f811b023a00044d180d50866034c08f87dd094a0484136898700c6176430b887a8bb3047c08d87dd04da193c45a80fb08e620642ec861e910713242da84f890ff08ec13346a3917e1a8a43dc241103108e625984ad047121e600889668dbf057436f80388cb70d5c32d41f783ee07bc0a3483d81fe23b4041883b81a615c622a86bc83f30b5c15e418b89ea07e42b881c8830f061c139818a904709e413881ef027e04e4269818887c7067c1a7854887bf0f8c24f83de9043121c087481f88060fec15f480d878e0b020bec49d09520ce20bdc17d02ee038a0bac17502f6038a3dac1a500a51d5e1b5875598e60a52384c32f05e11c16663866e8df7140464346f787660daa375c1550016133462c813f0c761b860a3824b03de011a36fc1f3028d1b5e12a848702191ad622986028d17093c30b413382660512344c15703ea051a32dc1a500ba01f2324c38d0a79190623c85d90c2918e615e82c10b5f11d42d7462b88be1af20b2c00b02ca04fa314c00b02aa0c7a313c457024d0c7e09e822b027d0c6e18f84a906351896005891e8c3f120c30b460d858a0a4a2f7c4830c3107ee0fd80a88b9305840a245c38b3e1d5a2d7c3fd0399162618282cd024d15e612680a70902043a2b2c15709f1158e090811f00160554018453d852e14ee639836c8a6b083406945318902042228bc3fb097311f409344b5885a0bca068c24708f6034408544b180e200242e1805104623292255c50105e5128e2cd89e288d702141e7855b0709110e04e80bc83cf079c2b285ae869311fc127859f0c290cde1838cce850b10340ff80c0850706cc0404281881a02f213ec5170aa1081600486bc837b) (q (ReplayFast.packedGroup 6 0x26a62638c3e933b1374619499b88aa01424bfc07112fe11ec0314999834a038a4cbcb9b1323136c5cf498b871a2e724c3c4cb130b13745c6498389ba302a4bfc07118ba018c128c251021525be4ad8b668a7b12ec17a82f108220bdc29e495b89ba2dba49ec07b09962b8a48acca5009a2452497cca50086245622a82f291d702ec05e840b0069239e1fd83a29083127425383da862b0c54093418183f205840a28147094606023dac173025a19ac34f8c6f0db7316c14a4667879a0afa2f2c80d024e0c9c17845dd80f20ce22edc32d1019167e00082d7006d01ee037807a8adb0474090804e8a671a0c442448387f60eaa216c12d0a261b6433344258a6604aa09acc6706d501ee09a84c7051e01ec4738483085a106657884db1659056e135827902b6210203dc42d15be01ec4ad41b5895e0f8203dcae112aa239c1c584bd00f60e1c0da84190db506d657088e712aa06d41c58cbf0db506d61c584bd11ce01ec1c2838715c211d421d8955084a07440ee859f0bba06d4139867f0cca23ac0a5856c884b12f4497407b92b6239c570895500020e2c25e807b095210941c0845508a2015c0f2817102c232a437a4425810e12f41be86db125e12f425d859f0bca176c1148c7c80f70e2c4738087010a25545708987084a000414784bd0f6a24544a4895503a207740da86f50cfe05c433288eb029605140ca827300f63294027491591ce2b844aa8087097a0df436d8915125f051c0a4815b09d2065412985a2922b12f425d859f0bba179411485da8db7245436d84dd03a22ccc493c1730de91ed618b87b4884b12f41e48381084a245426e8b2c8f6b057c25e8127077a16e42d2840f03a207740a286f5032a05c43da49098486038a216c8e7130e12ec216897b09d6203417982f1082e0c9c093480d86062422275c32d101910b656f88e7071612f44aa8ae109d60e1c2168939122908260a4820902891a2e0b0814689d7239c4aa8987071612f425d895b124e0e042168423082e24bc09385b90d15103e27581610176103a497c00109760c0c178892f0db60d5c0e8805302e21bd2493c37d077a0bcc18684b891cf240c574486f848621ba472c4bd11c923761138ca48baf175c46e48e58776207c1c248dd8452180225cc2f50ece12e20fdc1d703f6051a437c2450291200e24e849f0755181625484af0755138e46e8869011e1ffa25ac1f301790636401808f10dd060615c860512fd04d62638181127a0a3c25e8adf090625bc350866d0d0a25ec25a88eb029605140a38955025a05c409a818d0f560c5c22b8451070106364bd89e304960f340f1827912fe0af40fc82d3124e01fc103845f0002013a09ac17112aa05144bd8483097a063416083a90f5604d402a81a500fd04d609a838108b60eaa0c6c17112f6051c4f1814504960f340f1827912fe0af40fc84e305a6249c03f805508b6118447388e111ca1e8c286818c92ab2554577497f8572250427d48eb825623ac4aa8b18896b0a3c25e84bb096a0c0c18683ab124e0b041728380924f0f341e38127133a266c4c58927132112d6178832d096925ee1dd82d5057d25be147848309760a5c14a82f705860afc15e83c707762b9c25ac2f3064e105c093899d09b62662241c4bd07960afc16087ab09ce0b542d285a103ba120c30f8339096a0c3421683ab070125ae0b98c8483030604573493581ce038a287c12b0a1e19a2497cb1109ba2c5a36dc4bd028e052427485a50b460f24320c2530c2d18160d384fa8bbb12f425d860518fa17722f4c4530bf915b60ca8144830324d449e892f051e15b42828cd3048211dc20b8955067612bc1ab8355075623940c687a282f306040bc80e28adb24bc320856d164e1374599456d92aa25ac17b82970d3a1b6c2b685e915e525ae25d829f15f21eb41018b0092b72b944a7c4df15e124f649e894f15d11ae633686850d71253e4a78ae692ab06fc570494f929e2bba4a9c1bf0d71253e56f84bb129e1a7435b836d06d610441d682f305ea1d9c15f830d065a0b544c38126929f131c14a82c3057e0eb4575862d15c125260a384e90b4914ee29d8294928f19ac34186b9928e04aa34bc69d0d6e1bda151c4bb05ee0bcc208836d0d721ac428682a28c5b06fc1b5862d0d62199434b812d0a1a0a5a491c69f18de248a4a3c14b195206d249ecae51273137457649359652137459b492f960a1374585492386d60ad414a4641897a12ec320842d05ea1d9c241833a8d17168434585a492430b541e182be923f113c22b82f2923b021456d491b877e0e1248cc4bf0c65145e21684b50a2e0bd248bc6650cfe22121d4c2d7057d0e9e1d484a7074d24565958b271223080c3d6490b8b7213ea484c30d024d241e21c88a8920b16bc17a4641885a12d4120830d0c81240e1c68aee9033104440c48a385e218e631c82f490330bdc1794691822e1a4213bc40704ed10fe234843e8683045c451421d868220620dec21d03791626165858891bf0d4446f482383e2208a2e1c3070b85084e265821291f313544a948c387f2230a40ac4ff102918be042862e888707cc221427d834209f225ac50109691596266856491630a3445848d189a62342419c24d1065208612a88208dd7158c37544a387fe128a141c36305050a060ff828091e3102c66048ef86ae01f2475c12b037e) (ReplayFast.packedGroup 6 0x2e9c2808aed065e0af416082c30c52104417782f706b2206c4d0c14b028e05142cd8639998a13d2314c3ad071a0e2c260840f06de1ac43328129025a052c0dd814703a2166c658858118a5181e5b080831695172e26d8b0c876b05240a3832f13c2064c15e861713410c563148b6f15be18a418a83b5065e08e431c82bd0582130428083ad07fa2dcc26d8b7113c2172c20882ef101a2aca2e5cb6309b62dc41018cb10b9607443038147134313c42d141e588b60792314c62907691c2619782bd05a60b0438484c107fa08e44f085b5024e15ec20f845d05dd2366370825718b110e625484a106b210e417743b596d200042078505051e236209ac3b5026a26820fbc56303ed0c7e2078001063d27fe2a9890486470c8c5a349058b6a1602384c239065e241438449f58aa616d42d04315862a27d4314c40f00023164370826d04fe08e40ca43158c520c524fac629081e00044fa49fd81160c7a31dc16905ae18ec2cf49f593ea30224fcc32f13c20af416989ee93ef0b4c2a849f594ae1b824f7c80d024e27ae20f82ee8c770a0427c4629881e0214043850500022d3c18fc1570dc2051c09f813d063e09b425b827b039206b445581e283ef18a466b81550c76051c09f81a1049607dc07149d993721b8662c8157027e1b8409e48d982ae23624cdc5a50b42276416048f18492186246cc13f027a0c7c0a3814503ee06840c4824b05fa05d2137c99b04dd1076280841c84df23c413740af815e23644cd826f090a330a2aec5010ab9279611880ec939f0f5c1e58088934f2c6c26d8b16933709bc057805f11b11ed60df87b484a7094c30f495389b62eea478c8f111b102be0f083d7015e2302478c1e107ae23041968cc3015f051c47880ae927b13c42d2440f881e0a8425d84cd134e2d9c56f863916d10c564cd8bd886230c4418a47138cda1a144a9440f8e26021c4f2840f12791c4e207871313ca048c1478561139e10a44c149e99762021c5ae49cf939e2ab24f3c4db1769279620782a116aa0a840438b9693c30f44199c3330581251e21982408e27251c20780870e2524f64c1842915b9249607380568d5310cc179440f8d522494263840f17492496214840f098e2baa354c4c7081e0a845cc44298976267220ec5db085210742f2418183020ea2207c925127a2de4354840f065e2b8249ec2a116ed249626689248bb70bd42ed82f2924b249449e499d847218e236dc6bb0d421b6a492c925133a0a8425d8b67134e18e456f4925871a0a8425d862d075a249434f8819052a0b0c15f8b94924b06fc335892490331a7c63786af852e20641b643258d5e0c924efc5a513b3093c30f493d927a132425d82a1173a273431c8aee93a70b544c3c3c1057d18e6384832f0c7114be297849a8dbb0ecc36e48cb810e2d42150c4dd11960a8460c48cb9196261a4e3c4c9138d232e46582a1133b13345b448cb91960a844c1cb57010e2e8a465c4c713060df40b9899d037e0a8c465499d854224f24c1c2a113060ecc150862d1279266e0438b6a9247266c49180851671266e04389229307131c5d2497f96ae020c5a0496b89ba2e9a4a3c4c916bd24f62648ba892472d0c0418b588f4b1214085471389922eca354c4c917011a961c686f6854313741508abc806f00c4365803689631aa438942a3871a248a150c4cb0546021c1508b5285471e94150c2a3010e0a845a842a385420a8c5bd42a1899a132415084b105ee0c3c352808716be2d3c0df8a9316b625ac30646a589920a8417b84b105462ecc4c181bf0d4a1a7c4a3492f8866178a470c4dd16b91e96151899c8d4b183454b45e789ba306a216c43305e90ade2f3842c8547137415184cd056d1a8e0b089148a7b2cec0418b4e8a772d240418b5e86fb2d6c0418b448647020c5ae42b789920df4150892f09620adc207899a856f0cc4191830f05ee137426f853d0a760a4c35086850cda1a6435282b70766254c5e9808317ed14ee25e8a23183a2a7460f880d071a27242dc86a3179a0eb429d453d89ba0b1415a8aa1153e18b454e440f871a14f21bec4c9096213746068a9b13922f240418bda85430a8449784df09ba12ec178832905e611dc10c87a500ba0df45a3808511b2313a1bec4df09ba022c5d88bc106fa0ddc20b815f028a049c274840e8543132449784b1054114ee0f085a485430a844c342a389962e32150c4dd0542131c5dc42a189760bcc208893d0a76137c26e897f051e0d9425d82f105e610443d2806f074e01741508b4713a606fc1c682a311c1274e46c8c5085430ecc1508bbe92ff137416282b5154218b61c6862c8a77137454e853b183924f626e8c0d153614ee1c682c50a7500ce01980310586052c40d492f899201ec25d84b1125e0c24571492f80020bcc17887a506ae01fc0f28273019624ba48ac1e1028d232e335812c8f4b00043d2805300a208c448a44b1800212ec258893d00e21e94465811f12fe0bd4198880d05c2058401a499b89ba2efa4bfc2e5019e018a3d2c00105e6032c02844b1927a12f425d80710962266c04488cb023e25fc17a83310f4a20324bfc2e512fd273e03d8b1e933712ec03884b11196047c04b80b900c60cc440648cb8002232a258c07100020bcc4cd84b093930b141c68696938f132c61846978d2e0a524e1c49d09520cd24dec4c91885))) (q (ReplayFast.packedGroup 6 0xffc1ee46d98516140449d46b18b6a13240b08145115613e41af8cc48d53000c37046a58a020a2c64342b78516001a046c5530119032606486a5056e032436c431f8a02155418f453d8a021aa2064c53d09ba137c0648bc0885b140421640c9881e032400286fb12d614f615b8b950a7a0adc5bb453d8d62032404582b7081e2d9c00286fb0a791ac6064840f0a02001426285550df60adc3588c4909b6311a064c0c90d5e0adc0648ba08be32f5c0418bc68a6707740c981488547137460f416f89b6304a064c16f0d4a05bc064867a84230d6c0d840c9854605bc26e85330422103c5b780c90db514ce0b7821102de137410182a30982103c2f885b50a6607445d381b909fe1a0c5dc8c6f12221d4c37b4533898205242d185a508fe1902151c16f0cf60a8c2078005098a05bc26e82110aa61b6a151c40f000a05bc26e82030546084441f8bbe85470a8c29945f189ba17c45df46db881e00045b78bbf03ee1b844e4895c8d6f052c27b46a589ba0c8a2f8c6a50e261aea108c4df0be105be15b816f16ce1b6c15b816f16ce2e5415b840f0002236462c86e1042225d20b7c2b71736264415b8b770de62e6448881bf173a06ec35b84c1081e0d9414785b5120a05bc20184af115a1c2627c81b183621542379c2b70d6e13fc5ca46b7856e1adc5bb46db856e000420789fd0db32d540418b3e8d6f265c15b840f000a20fc5ce8b950d630e34389869c8d5f13745e1469d8d421aec357469b89fe03c21a1c1d306851a6627f85508cf713745bf466d97a2136c5e7464789be136c5cd463b973e17c626e8bc0856f0d9404485f116f213fc15b46298aa618a2316c0890be304a45be431f8be20c7a2a2c2550c310c7e2c1857d123e1512044c089063e06f44ce8af109b62bb218fc129063e13fc0dec1bd1755181e1c687130db5167e19682c0813718ec1d481690136167a21bc437115114f60008cb886fb055c09e431f92a62ee20e6c55302dd032600086e118b2055c25b813d04fa22aa044c0c9039a13fc4ce808915d107360448129175d03264c1808993a60df40458089019214f44ce8607039a259406e8240839b0c7c15e82c105ea0bc41e881cc8c0f26740948aea8a7b103c00280c9098a154c1be808b011214f44dc8ba9071a1b6c3428001040622143708b688a7b274c2078005098a154c2ac8129177a275c5e2838d0eae2eb418fc327065a049c1858311883e0bca064c37d063e048c31684ff0c8e057c4e9808b0112103c30384c1051e080c4dc8ae715722784188853d02de2ea41d3838d037e236c43780c9044a0832323c62d09fe103c3038bac8c5b18b4281812906fa022c04489d3138a2bac4fc8aba8c5b04a4002840f0df62e9229ec0010eee24940e2431f82520c7c5b684ff16d10c7e18f84ff081e00044ec431f86fa022c18f437d86fa248a29dc6c107710df6207800506fa13142a985590a7a16044bf8b4d0a760e340df88190d721a0c37986bb036e32242e2836c8c5316d44cd437d86fa13fc4bf437d82520df2303c0050ab231fa29ec5810a79083e13684ad04ea083c483453d881e267c00086e10a79160604180ae8a8b10141d143b588fe185a0b7c5b5120a15f422c83a2825304a4465816e862b136c58d416f825205bc5bc82b7933a2b820b7c12916fe05bc26d8b8282df04a45bc8ae10a0204a45bd84c10a0a103c18a832f0eae0e2c1c68709170104a6207800502de131409485450ab60ed415b45458252260c0b7899d15d105be094816f076b136c4f44315865e0ed415e82c10b3620cc21c8067198a238a0b7c4c102520c5420789830a0205bc15bcbb5010e2d820b7c16f010e0f2c56e82a5865e0b020b7cbb715d224444f08239065e06ec0df82bd05820ff41698127139e2ecc20f890508ae0bba094c16f0252136c3038ba682df0adc2808129062a0a940b78911037e136c5df42a5862a05cc15b8501098204a42c385450116074c37a81bb09b60d94282840f054a0af4160875707fa0e2c1ee85830b021274301826904e2078c27881468a8b04a426d8322856f04a40dec4db174d04a60de812917562674578416f978a0e3415b4129862a05cc2078005098a154c2ac85450c522064335867b025a04a40df814b178a0514101818f02dd18a62078005098a154c4ce89028c0f26745764545975a2ea4137c1bf122106f6137860715e2022c1b28bab17820cbc15e82c1037a0ff417b83dd08ea0bba15bc7b5062909be1378757062a05cc26082b70c5a1bf41d681d1057e24f40a342b7862a05cc282840f056e14041978aef098214442da82b90a27277c2d042b789822ea428185110b6a0ae464785a50b9e07442be81bb0de90a965d3832f15d909be1c6838b062a05cc2608505081e18a413782a5056e0bdc289832f120616d42888581057206ec4c785a48a270c54282840f057a0b0417782d3075a10441b786b10cca268409442b7862a0e2c0b984c1081e06f419789030b6a16042bd81bb056d14462da88ad09f206c44a041bd862a0af416082c3075a06f2152c4c11752140c2da85810af606ec2e782a50de909be0af84c1024625fc1378b490b6a16042bd822f038909be041826e837b05cc149881b0d321a6c350869d0296191c36c866d0d0a1adc0a385110a2604b41b781d10a8a06e40de80948c530c540b98505081e) (q (ReplayFast.packedGroup 6 0x45c0178731193d01361258998805f0134487802f0052007c02680ef02f605b4121893d027204fc2698cca82db07cc089840708b602f435e8099046205b2121c17b01de00bc015801f009a014c463863f03e6044c22a86bd04d208c4113874510b2217442b885101961fd442d824312ea0d9c2e2835d06320c8418f8a7888ab18fc0f984a708be115407580bd01320e0c12184b18356060a121c11310b2214c42a885b132e215a0bdc0ef005e00ac014801f009a18fc0f98053045a242407a862b0ae212a422d80bd0de202641c181c5022212c434387a702f6090c41e44b18226215c09e84d712e903be0178029003e01340f9805302e203bc11680f5017a071409e84bf03d503be017802b0052007c026863f022615a411384b110d621c4434816b10be196c43682bb01dd15a6017804d03e61af431584a708b602f404c874a8963089c0b88139022612c43778844896305c409c816b0dde044c42388431096196c15d884901df0acc4b9402f809a18fc0f980530232044c00b8791005e1e1407780eb0462089c11a822d0f061e243cb87870962101c2b4800d001600941d18781192e04945098203140115a608981190f0e1e0c393849504ca098c12f80cb0f26050c2e28781027204940798507829a1c142f644b1822604643c387970e4e125412f878f0ad21d1c06587930b8a141c25885ea8197032c0034747822604643c3800b004a1e04377c1251349141e24a848d0b8a0d9c20940ef8496044c08c879102221af431585711032038c22d84610f1a1e4c3ca81a10f1e1fd43cb8507140d00be026863f03e6046408987470d7a129c05e80990dde1e2c013802f01dd1bbe35e845b0c560b0c37886ee8e8f08c4113878302d61e22377c11302321e4435e857108b61e3c1c189a081df07cc47580990e9d013602981f30c7e013407780090232044c377872703d6327c4758789028605ac3c246ef80a607cc31f804d01de039c0888113005601dc021812f01c6092c377874902d61d1a377c11310c21bbc00481f30e9a213420388d501791d361c58291055226ba077c0090232044c3c1874510b200ac02188d51926001c42988550196318c42d88570552265a026c053001218fc0f9811902260134020878d0e4e1e4446a80bd0816101c3c582a919261e3c14889db14620ecc15f8a2c80a7046408980530e9a218c077800900e201843c1818f034208c44c140ef8e9a218c0f98119022603b40778231094e1e0c3a280bd003e263a431c74d022e0464089875b0faa01044f2474d80a6045c08c81130e9a0024038875b00c21d3c0f98099028623aa3a6c74d01dd1d3e08c81130e4e001a3a6c45f08b6129c43181f30232044c31f897f017a02643a587270f1e1e44003800d004e26843c5474b8226007c01582a912e21d2c3a782910e9a001a3a7c74f000d1d2e3a5800690c7045c08c81130eb6277c3ed816b0fae196c077845f0fbe03bc17b845505de26da430c87302d6218a426c87702d6219a377c86502d621d2079c17312d9014e492805300521bbc079416d8e8a001a079c05311ba01dc492801f01e6044c4c1826902da0654426416d80a62374492801f00ee260c13481f3025e044c0ca816d10c1260e0f981110226329407184a7049602f43a3898e8feb0e0c1c0855b0fe9237607680ef04e612a403e405381e60464089878300a603b41348273044e1e240b581950f09014e08c811300a61e3422f800901e61e0c393892503e623743c4816b0f0a050c4c180069423089c105405381e6002417b8052940f14ac1b38a6a81e724940f98119022608c4079872701da002465284a7131e02f2492c1170232044c3ad892501e708c402087a7095203ca492c1190226045c3ad87d5124a1f6c0b58a070fad1e9e02087a69417045c0898a0b141f05ac3eb48db8086236a505c1190226045c3ad8a07834a31524fec49d01dd27e62e38a88919b01c403b88cc93bf089c076470d849a031c23d845502161c344ae49d9806207c449149d78f4e273e25486bc93671f1c01187c305760acc4d948cd849a041c08680a3094223324e5c10d093a23724e2c6170b4123661b188d893430464089845f08aa1e343c9899785220d9c518498f8132001a4c1c09911d525fe31f81f301de129c22a80bd01320e0a4bac9bf135e0e344e5495d8146001a491c23101c606a4491495388b60e9249ec1ab035e04e249dc0c5124b089c63e4923835600c2484c22d0d79241e1cc88ca920b045c08a811902261edc00f87728b83045c08a87c90f9e17043e8487b83de2422369c1910da51ace43d833a8973247c25c40958d66025247cc3df07ba0ff415e47a580c21e9403248e388c203ca46dc45f01e523660d9807c9197155c1c348198496069c071427d82ae133409d827d18b11ed61e180c10151180629485250466116430044b987f612e23bbc44f06e2239a3abc44f07f611d409345af855a0abc2d783868ea711dc0934627855a0aac1fd862685a70b4c63084f2899f0c24155431f899e0c7a21cc3530871062e25e818a8abb0a2c2ae45178a02145a354c4cd0d510236264808c8b8713fc2e145e58aae23e22edc5e50856176a2f2c5db083e1792389c2d709f11bee1af81ac8de70d7c1fe82e28db71b6c26486f28dc3133437046f38302131c36dc1f907520b5c0b0847d09f2) (ReplayFast.packedGroup 6 0xbc08a811702261edc2bc87c700621cbc4ae4031822a045c08c87590932125c00b800b0012008401188d90f721f0c01887bb0486131c27b403191b21f2c0d5818711de14143e287af05661bb434682c8805f045408b800302321d6408987b70e5e016c3e2802f0146029c4d98006805f045408b800302321d6408987b700b21ef401787bb02d61f041268073022200c4071822304520344038872f03c6051431280210486001c066810b014a121c2ac8cd48063045408b800302321d6408987b700b21ef401787bb02d61f04397827103de07c43df87b9024a31f4066800700162692017c115022e0464001875900e200bc1388138805f045408b800302261edc12681190eb201cc08880e304561efc11287c104661f3c02c80710e5e125c24a825f04b612340f181450b0e05540108187000e1414017810b019e1f242e285ed0e161c443838c8b0c1e079c3e885990f9900be08a811702261edc08c875900b61f1402c87bd08f6121c27e87d10b8215045444003805e093407780030146030c18f4003805e0934001822d022207bc0718037009a06ac49d8053022e00c42214037806e014c017822d022e046449d824d022207bc0718455124605ea01bc22d03de00c600581c48007014c077802f092a0994131825f022e046400b80f50c4a00c41138235006e000c39187630ebe1d943ae876f01e60494386814d0eda19bc2e288a6800700dc00181a9005d00de018822701ea014c08b8119006d000e0188235044e09cc07a862500a6045c08c8003006f050c0bd80210885000e017857900a603bc24a826504c6097c08b8119002e00dc001870d01961d8c3af87650eda1d743b780f3024a1714283403181ea189402980ef005e093408b8111106e1134018857901da038c0ac812f001a08140d0849d094e116c230810f070607840b485bd0366008c26484f681db093413c81f103ae060a018c0ef00a603b4017844d106e03d4312824d022e044408c81030a1a07d40f881d90a8a0ec402c87630ebe1d943b680310eba1dc410281250b8e11842ef8a128763113441b8117023205ec02d83b08a1b038c261c15903220512065c8d900fa1b2c477835d05de0aec2958243019505a608b81190eda1d7c3b2876b0ed21dbc121836712ea17143aa8a78825f04bc0b481a508ab068c01841a1805e03bc029844d106e03d408b811102320034102862b08b611841c1857f12ea1da43f78813009a008c0d0444d818a03b21d8c1170762110e097816982d2001a1d8c117001a0814011862b08b61184177857f076225c40d0880f10220a4440943b18fce1fcc3f487eb0fde159c1488c308343045c4b8816b0ff61fe414887fc8307043c24e84a1040a01f4018417b8ec21d7c0b5876481eb0444017824d01de08c407a813984f2060c005882280a700bc126811103e6014c07ac23101c605640d0814480a700bc04e813901de03d4088817b092e09941318119002e014c3ce8729000e009422182810f32101c3d0879f0ace16cc130c14f04c21c0a029c0ef121e03bc01780f502720ec43128243018e04440bd844d00a503d607a844280a7093404e8119000e003401280270c7e110c1408145057e127c203857f021e0e0c4ba805f0f661ea43cd87a300a61ec2226c28b098612fc14385270a5a117c1ad8318876300bc077824d013a0c7e4fe810a848703cc4be41a980b205120bdc02903e605ec026814482f709cc0a2844300b212bc03e40ef805e093408880ef03e602740bd807100ee24d4083417b805e03bc09c809d03e600241268111023205ec08580c501ce18cc39680e311d606a40d1872902d61caa0bdc02f01de05b604e849f096904e604e824d0186110c24f810a81df0024017824d022e046407780710e4600c400380a30186042c242814318b903be017824d022203bc0208077008604e407180e7046a041c08680a3123211ec24282ef119a045c261873d0e6a1d04296850d14b504e601780ef008215e4004811703de07c409c816d0186001c64982890e7e1cd43998739024a280c50481d903ae0ecc1d88bca82db09340eb810682d31cd40b58736825f1cec00340ef801200bc1268117022204644ec80310ebe050c3b0816b12761d92065c1170fda1fc43f482b31481014e092817a805f045c017811302321d6c06580410faa01c402980090e62327c50587da819704640898117005e1d6c3988053022203bc005882302da1f5411886870356038c269812f049e1f6c3f28169027e032c3f185c703921d544ea416982d203ba0b6c0ef0016044c08b802f0e62014c0b68c9f0fb6050c507416d82e203bc00588230232044c08b802f0eb61cc40298111027208b402687d702d6327c3ed40ef8226045c01780ef04861f540b68227045a1f6c3ec816b0fae050c37787d282db014c0178113022e03bc12187d502da1cc464f8053005e044c08b80ef04861f540b680f302321d6c39881110fb605ac3eb804d03de07c43ec87d3024a28340658c9301b6282406486bd0c5625c422d844c848708c40c1416d8226045c08c875b00421f4c006897102da08b437787d882f70acc501416d822e044c08c875b00461f74102862b02d903be08c8113022e00bc3ad8273035606943ea87d702d61f6c077800d004608144b8862b0fba05b622d87df05221f82077c0530226))))) (q (q (q (ReplayFast.packedGroup 6 0x31d40e3864284870d5c02641a98ece0f34197832d0706247c0d4423988120d4c088422b87a20b02018c0310219086e12a8616805f119c19f802e8433066443f406d833e01b20e4c27304f20722023c24b008d083e07f80aa82bb0354113820c823f07841eb82c1057e05240a384f1023e094c2d3415982b20574071420b86a20b64155420588fa0aac1a881e683e7074464640338aae0e6c019403585ae00d20f8c501133900ce1c280330b5d079e0198626808b00cc02241d5806620620e5c0330971071e0198756836700cc43d41a980661aca0d0c0330bb5063e01986a8831300cc3704183806627ba0bdc033114505e6019841c82eb00cc28b4171806620320b6c03302f105a6019881682ab00cc450414f806605d2093c0330b11011e0198046824b00cc0ea41218066072a08ec033038d046e0198ca6822300cc09340e38066038a07ac1e1129103c618384d101e103ce081870e81bb00cc22783a307961eac3a982c0816703fc41c80a3815607cc06040338166046c08e827504da037406b80d5006603d44bb84ab041900ce08e80330242028c079859d132903ce4b280a38066028c18489668147028c4dc8033023a04842ce823912c903c616782a681db003415b40cb860e13fc29240b384ea09b4105816c80d70f2c496403380d626e4076803280d705c407989b91346053c4d589c10166046c08e89b91346034c10080d508220a2c4d8803305ee12dc256834300d60c8426389b50dba274441f89cc80d702cc1a189b9051600cc4d880cb05ee05a42b6806b01e226d436e89cc81e703cc08d811d024a268a079c9b91346053c4d880890221037e2de856480d726c44b080df14a100ce4d889671372055401980f30a7a263411c806a82ab268c13a817104da08340aa417182e2021c4d14171936203244e041118222285a0b6c0dd1151053e043814e82d300240b480f2829f046c08e814e82d3032c2b6415582360474069414f885e035208fc5590b4902ce059899e8223032450e40f382420474004805081bf12cc25b82b101bd00ce090811d0ada00cc02840b3816626aa06fc2e301bd02ce08880f30166021408d811f0152078452884db14950536266837c825f0c1c30d411181e6021408d811f0152078408840f3829e04bc0aa80830542053435280f282ab05540a7c12f0562053c04184df13f5055608d811f04b9053e25984a50236047c635412f825e268c08d811f010602a405581d1075a046c08e814f06de104406a414f8236047435d868503720804069412f948e04bc53a84db14dd0536252820e82730b3c460412f8236047c2c083d70155049606e80d48223137c4e840f3894a09d4256826d01e503d6090811d043503ce105843681df07841ec40cb851e046c08e8275096e12b41368033063203bc17288a9019609ec13a827f04da0324079808712f103ce454827504da082a077c27504fe00cc0c4851b095a12dc147831901ba0bd2065c0d50415012e1ba84c480670a3c019817f05fa012c0b882f70242046c2b180cb056e08e403082190192063c454820101de291c4ac86790c1903be13a826d1926082a065c257019503b613a826d05d2140410688a881973164019c04b05ee09d413f8185061e146c29185210065028e2528121023612dc19a8062806705c45028033140a09d413680a3051203e400380c914ae021c1bf820b1151028e4ab828f096612dc1718a43058a1adc40d40338242047c019409d88fa0f7204cc40305c501e632d803880ef051c0d1814880e717fc35a89070c05014e2008407070901360d78080808b0fec22c8126806309340568108805f1104014c6cd0d8e1052001c02f008a00c4014802f008a02740f98119022a098c1328497000609340f1858700a623ac001802f008a02740f98119022a098c1328497049a078c2c38053006201340038c630ef2050c03284850216324c067863f0efa1dec1b389be80a7005c012801f05021dd43bf82610b6101363928029805206a2022c031005e07cc00181150232044c00b8773120a1d0c4138029005601c40398075009a092c32d8829000e02640f181150226209424c849704ca098c022882d0aa2131c27c814f0b3619d4415868d05660b22022c587022a044c04c849704ca098c022814f0dce19cc47d86ff0a6e16c44188599105d013608a8003022600bc08c877300520512022cc8b022a044c24b82630b620a0441740318062258a01bc5370a9233643084031805e00dc018824d013a12140874031822a000c089802f02321dcc01488270062005c08a8113104a126424b826504c6053c33a868d056a0b22018c037005e000c24c849704ca098c08a81190226005c022802900f200c44138825105611f40a786750d1a0d2c1644037806e04540898003005e00c431f882a808b1dcc2bc877a806f0eb4160802f000604540898037104e20a41598992806f00bc018c24d013a05b4087402f8006045c08a811902261edc3ac824d005e15e43e38031006e043c410810708f6121402680530f76011417789dd00ee0b0452040778766324c52a4053822e000c08a81130f6e00bc1268037020e15e43e38821021e121402681190eb201dc02981950f79014e0188117022a044c3db872f02d61f040668006809b045408b87c50fa204643ac88d90f9614dc4c040378006) (ReplayFast.packedGroup 6 0x45401680b50032222c1fa83470d9e1a9c17b8609068203ec3f38893080e224414882b5058d041e11a8233045e20d408a802d016a0064445801d11320fd41a386930e0e0bdc1148889047e09cc307858b1126154402285f50a3a22441538291172503f608a8469058902de13985fb0aa101fe119822f0032222c00e889907ea00b411a8835022a08a44448587016e044422e845908a601fa05bc587046608bc00c888b003a22641fa802d016a08d441a811504e6154428285f50a3e14744468347016e03ec449846f0da20d0435587e7080e224414882f881f708cc1178019111622341a3802d008a100444882a70fce0a441a0860b172502de119822f0032222c44683470452222411f802d016a08d441a8115194211bc038c893008a224415382911719007613984e1046608bc3a8801d098a14542a8401d846608bc3a8802d00e22274276887d0032222c11a8835022a08a4444856f003a161c2dc85950222224c22e845908a60fa403fc88d112222541a3843e803b08cc1178235106a09c410b85bd03fe10143f38891003a07a410f407189c209a403f8070816b08bc119875104d2188c30e8621112e227444c807109c201fe2dc86150b9a173c262407184d204442fb8616805b08cc1178019111608d441a8229042e09cc24e849f005a223403f80710c46187444b889d090e046c23c80d713e21a64176407f893e1274119822f04e20fbc1fa83e907ee224444c88930fce15d419a83d5079231e433b83a080e3118c08a82c4805b08bc1198229111208d441a84630032222c08a821704e600b4427823d00e21c8403f80b509360d341a540b5845e08cc1148235093e1274445861d113a046c23c847f111e035c44982b3057627b203fc49f08c608cc114822f111209c41f783f507d2224444c8893066a11d423f8587112a22742e3860e80e3085c45c402d822a121c2428481113a223c449861d11720872015c017003603043f34019846a08cc11788350452085c05b802b0f3a006407281110c9e1b1445a87070cb2222441a8463022a097444982fd109e11ec2438485112a2274447861d047e171c307834508260ebc24d4019845e08cc015879d046a20d410b83e50812102c44c87e703da23dc1178233046a20d410b840b0fce006443e80e50caa18d409b84ef112d00ae11a8233045e20d408a82291112085c139802b0fce00b41f2840907fa2264449862103da18c400b807f01ca194c32b864b06f2213c02c8881047608641338897032e13bc43e402d845e08cc01587e7016e08d4114821704e604440388081002e00b443e81e9106a23dc07283ed0c9e224c45a825c80e302dc088822f04661d4401587e7046a20d410b80fb002e008c016807110fa07a410f8891016a18cc0438ccd00ad02d6119822f042e08d441a826901ca193c32988b50c9603f44278481020e224c04583ed016903f62318233045208bc18c40fb816e08bc119802b046a08a410b827300fe03ec0888835121a0ccc45b825c81f702dc0888463045e08cc3f38235106a08a444482170002015c07e889107e603943278653116a1afc12e889306660a3c1898391071e15841b385fd112a174423d889d109e08fc07d433386660b8a12ec4631112120417e884e81fb099419988fc805709c4205802a816f08d4119822f106a08a4138821704e609a424e84a708ba17dc22c845301ca194c32580fd005620d444887e7016e020403f80570002004406c82e316ae0cbc17740b7802e00b405b887c81fb222444a8055157e171c049c617113900ae01580c0811f08cc117831f0126223c1148889047a08d441a8621022a1d4410b8273087a123c224844b088a2244446889508ee0b940e381111126101c20187e71116023c0f680fd0cbe22d4325868f04ba005c00d801d0f3a21f4040807f007e0174003888106ee066421a88970baa174c27284c4863f08cc114822f111208f411a883504d2128418f844b088a223444a835d06b60d443ce8897111e03ec33086e907c614dc44e833f8ba2185a18fc33d046608a41178235106a188408a8271063222d434983f507d60fe444588930fce0d640e7831f1119024e1198229045e222411e809306de193c45a80fa812708bc119833f112608d441a844901260fec448436f845e08cc11a8835042e03921a5c8970687147c2a8433f846608a41178889047a08d441a821701f6197446b80e5045e08cc11a88350452222411e80fb0cbe1b0c1f582690892111444888950126127c20384030fce222c04782b30772161c2c5889d0ba21852049c233045e08d441a8445112a10f40888233045208bc444823d08ea11e4449889d07d6162c19f86130e3e198c07e808b0126023c44384b50fcd0cfe1198229045e08d441a8621022a09cc29b88970aa2147c446844b067e1a4c45a8318866b15d42de431f811608cc114822f111208f407e865d11ae08d441a82170896039218cc88905fb08f407d42c5868e1c5214cc27904e2273c040427f897622ba087c247021d09ee243810a817f009c05f4097812e318a13ac6c903d509b622b83590221099622b88fd05320d6408883c711cd07fe20681ff0b79098e08b83f90da909862cb8a3c80db0d3c036425f958a05cc56a425d811e02d212dc55b07920e2212bc8c50ba6234a08ec33709a2205408e812e84a7)) (q (ReplayFast.packedGroup 6 0x2264310849b043a119c4498371112900ae00c84af067a08d4119822f106a04541388623005a2254222802f06ba0d641a8879d1116223c233803711260fa415986cf0d4e00ac1644037846608a41178889046a20d4016889501c208cc117802d112a00640178351111e119c1ac888b046a20d42228623095e0cf408a8229111209c4134864f11ae1c1c36683f511320cd41308587117a2272017c233045e223411a8835005a22542228217008a226401786710f3900be134822f046608d441a80190942188c0168895006e227408a836106ae222c44783f5005e16fc30b4045846608bc01b889d005a0064257827104d215d419a82610b2612bc25483a507560e2426582d900020aaa01bc233045208bc4448235106a00b444a8445003212bc2548271047e171c2348037113215d419a85870c1e1c64363841306ca0e9201bc469046608a411788890b8e08fc11a8835088a188c00c833d022a09c418f884f006e1c7c36a826307d61f9c03f8892806f183c308858b0b1a14dc29c8893110e223c440805f0af100b600c84af095208d4119822f106a08a4444802d113201142df85f50be6174444e823f006e2234225807111260dc41d24037867a0d741a8879d111e067c2388036808b08cc117802d11320064250833d095209a4025835d06b20d443ce888b111e067c1fa80450bfa1414180854b086a1b8c1b283710d82224c159846d076e161c2c5861511390116119822f0032012c1ae802d1132188c25784a1095208a411a8271042e09cc13485f9012610d421d837707360dc418d808f009e002406980c10fce011405a889c812708cc117804b0ea20ba42b9404b846608bc0168899003212842548235106a1d441388269111a112c025808f06e210d430b889d0126122c1fa83f9063e222c3f3884f012e027c05f800681270dc411a8233045e20d4446844b0c46006425784a1067a045404983d905620c9c44784710a6e0c92049c233045208bc444823f046a20d4446844b0c46006419e81150b0e024c175888f08e2328a049c233045e1d442b9408f8bf208cc1178899003212841348893012601c61f5862300320cf42548235046608bc41a81150452222411f80b6809708d4119822f106a2234225802d1132188c2a1801909420cf425481150452222413982690bfa012c30a889d047e131c29484ff086a0dc444983eb0b1611bc18f8ca1109e14dc29c888f1102017c0ca404b8a8612bc25084a90096180425e84d107420dc44e2404b894212a426084ff0c2e10d41b885a0805b188c2a18019095e128419e84a9045e08cc11a8835045222243a8827104d215d419a8587005a17f4263804b0a52130427f8617086a22741b8823f112616a42378071126e14dc29c888f11020d4c0a184f680e3223422581150e3e1b541f682770fcd012e25084a9060214640258434805b09c400c84af066a161c2ba833d095208d4119822f106a045411488890ea216fc2e885d50ba6321c44e892909ce08fc1d0888b06ca0dc444983e908de183c38d871f0d861b541db844b056622341a8888e803308bc1198235106a08a4444875104e209cc00c843d09121244224844b088a22444468895005a227411f8071113210142ba8111066a11dc2c3888f0686225c29b89370e3a1ba42a385490a0a06742f4887d0baa13a46434071846608a41178889005a227411f8235106a00642228895089222440e38893089622342498489087a1d4410b827304d2023c2c5884f08f6044420387e7016a225c03885bf0c9a230a05ac8930b16222411f8691033e06643ce888100b20652038c51f0bd215cc0b48699062d00b6119822f046a20d400c8445112a09a4016404584d208cc1178235106a111444a802d88f20cfa00ec33f11290066119822f0032222c00e8897069a00b405a8235106a085c13480450bea131c2fd86170222227427983e507fe224c2378694808b08cc11780191116007444b834d005a02d411a8835022a085c022889900e2227407d811107ca0ffc449846f0e2903ee01680b5046608bc00c888b046a20d410b845d08b2114c4468891112a0fbc07e407184d2185c30c85f70b720442022c233045e0064445801d112e0d3401680b5046a20d408a821704d20fd4022889d00e2185c30c88950bee161c08880e50ca6235c64586cd118611943f3840111250116119822f0032222c1fa802d016a08d441a8217008a044422e8453111a03f444a4045846608bc02288910452222411f801911160fd400e8897069a00b405a8235106a045410b84a7016e224c20087e70d2a11c4239888f109e03ec443858d118622cc37c40b788de162c36a871f0e02183c2d685bf0ac217f2022c233045e0064445801d112e0d340168459008a0444449840708de162c1a087e680e3114c2e88615115a17f200ec02d046608bc00e8071113901fe04f81ce80e309cc13486170bea154200ec233045e09cc00e83431119007601680b7022201fc119822f003a226400c888b046a20d410b82f700e211cc238846f109e223c4498045080222443f3829101f6221c2c68b91020f132c15340fb8af2016c3ce801b0c6d01c60838235046608bc41a8115005a02d400c888b003a22641fa83470d261c1c17b80b7022208a4444823f04e6154428e80fb126e162c03840fb846608bc2df8235106a) (q (ReplayFast.packedGroup 6 0x44e0d787a4821b0b344c341098a62042424282c0820b089406b40d189b62c8a062c40f16ea103c1508b8501a22e4408f80c51679034620784db1719031e26484c70301031620782dd018a074c0e884c7081e0a8425e80c7184630d40a3814913a613a42d18319159619040bc8c2e818f03140e981d10992103c15084bb018e309c61c89d317d22b3c0d089c6818f103c15084bb037e031c61481730f5a080c0af814917c608046158b1d1842064c03b8433085a00642f740c7881e2e1c2148ae2818b103c06284c9098e2e2c5c781bf124d0316266840f16c9030e27c821109e501f620b8110809f16d44fa85a5049e2322021c7b50161010618b816702c6038a01bc04f022a1efc08c876302261f6401b826904e608c411a87e71012010446c88ef00fa201c250835d0a12043429580c705de296a020c041022a1efc01b8235018a1ffc02781190ec6044c3ec804301ce1b5c661819f1016177c242880505de171c5334041822a1efc01b82310fce031406887fe806f04643b181150f7e013c02080370fee03143ff816b13ae1f9a01bc9cf006d010608a87bf02321d8c08987d90e72010401d81050186001a082c7e7018a1ffc02781150f7e044c3ec8ca5093a330c068c16b0fed031602781150f7e044c3ec80c5048e272a027c1150f7e04643b181130fb2013c3f382310082034422687fe81a3080408c8763022a1efc02787e70082044c3ec8231106e20140d5805b100201643fb84b10d0e134c06880e302020954471880b0bbe15044fc40d182ca0a62027c1190ec6044c3ec80590fee013c0b587fe809f041408c876302261f6402d880100b21fdc08a87bf044e034406288db05de013c154410582321d8c08987d900b21fdc08a87bf01fe04140b58a110ffd0aa652f8541101501de0c882a900ed0b460f080b081eb16d426488ab09f20d7c171400d801a2624168833301ea0af2199c8df1265095e2298256835302140d441cd8992073213dc08704f5012e204804a8167020c05940f3894203ca192c4c90a2100be265802e813f021c04f426588060992130c35904c1038626480e0841f020c10740cb89a2032a18fc011099d07de00581f68137133404d431d899227fa0cec55b033901a6043806884db100c136431b88a6175a117c5b50aa613242bd822f13fd0c662d2847f0b450c5e0e185f9011907fe00081fe862713745f0425384a6071a17fc5a90b462104129848105fb0ffc08840cf819e190a17dc35d19790be626e8abc85d303244c242dd800206245b242c980860c82163c70909e50b161fe836102210aee1e08110853b0ad460a829d17f50ad65b381bf17390ace29d8692856311fc47842ab88a211d408842a983ba0764071412f860e13440978403055d08e61e5832d04720afa148c55b07110a161448089000d09fe215864284f710bc14f82ef09820cb419383870712024c1fd845b022109de1ac826788120b8a0ffc2cf03fd0946031825100c900ce26a80328393072409d426396f62e041c68b7484c3008c33e425d80260622129c4a1095e0f6a124c5d504fd08fe17f8110847b00040f081e88477108c250849d11620bbc27f8320843f0c9c499421d8b8605a41948336843316942d182490769085e1e383970221043e467810e84170d4c1b08062840b0ca417841ff89960afc10282bc813b0afc04e82bc83db09d447682270d7907a605682850b49079e19785e080ef14cc03b80e2839f02a41e280c083670b044998252833f11ec661419d800206661e58197871204de1c2811b85821eac23b844f103e0442087c223036503f620485bc81f713e44fb84f481eb11f40f340e5801a0ea416e858f03f20fec22b847d04160442070c5b50aa627fc22c857c817f13340c784c4816f140418e40b58ab60e1c1c28417077a044204fc42f06120bfc18283930222025c24084850c91025e06d80d5044e18aa049c0d5021e0362047cc4d037e302a03fcc01037e310a034c4bd085e01a41c44071897a0f3c07a4069897a12ec21781cb070d013e12a827a809712bc1ff82bf067501161348273032900de0d2807c805f0b3c2f0892d124211f4193816902220c14153402b872e00b401582b9006e25a4260802e806f0e5c015802d057212ec017c2f3138500b615482a7000212f41c3402b87020e0c25e894a803b132c636853503fa24ac496401b87fa044200cc233045e006400d879d005622441b188970c4609a410b8235106a00b4224833d022a1c54119822f0032006c3ce8357111e1284134801c803709a410b8271046a08bc11980190056006c2508835005e0074447402f86a20d54446889709b20dca00dc835005a224422484af005e03043f380370c46254444b801b06be222a01bc33d0d2900be41a889108920cf408a8017005e225c31186d10c6a01b2017c06911220d7c1ad888b0de2223402a8291156900b6448844907de0fc41f3888b1132224c1a9836106be0984447879d112e227429b80e50caa1ba41f1402b803212bc119822f04e200ac44b835f06b6222c01683f507ee22643f3857504ee0cd200ec47108ce007444e402d846a08cc1178835003200ac44b835b111a112c19e821711721ab4016828f05f500b610b822f046608d441a8019067a00ac44b835b111a112c257835f111622e41aa888f0952045430283a30aea) (ReplayFast.packedGroup 6 0x10bc07486c88333156c1e7823c82e3096c0b840e9863a03a40d782ef077e05920cbc68b03ea17240b086df09f213ec03a84c7198905ee216805f02b714f4219809682ab243407940ef8ab607841e781e88167135425782db0b760b1a054c0ff018200fc054833107b102a607f80b301e603bc0544137866209fa08ec001025e0472065c3070056032c19b409f813e044a094c4ff02ca093c178411382ca0bba087c86f041904264e9815f005a154c31485b5039a168c16981c5045a043c155822f089e0362050c4db1661002600483a90d16166c0514079805a23cc1608063020623e202ec56b036d0026004803187520b5c0fc80310d15002601683a905ae07e436d868b02c21724050800900f100b602e83cd005a0a945ab810900ba0f34016820f057e102c05941098542017602e83cb005a067464982a516ad03e607580d880ab016c02a40d18322044c0a2403182c2172431f8030818f0d741904069810e325c2188cbf01b2116c241405d80d201745d340a3818e0bb2034c97b005a0cbc4ce82a5012607e426083c7040d017602e806909b62eaa03ecc3b186a09bc61c4069810e00b44ce84c100d1017602e802d16ae01ae27f899c80bb00b44bd818116ae0cbc4ce809309d61304103403180ba00e2016c06b057200b40ad8031031101ae0ce8189005b01f4016806b00f900b601680a3057e0b041968126815713fc3724093864e26b203ec0d100fa2cb4049803115e9024e068807d01160004596809315f901f606884db033a2bc2018c001079a04dc3d586671956130419681a9085e00c403e4093812601a60348155085e065c07c8387078e0b9c05540d1858a03440848b7e81fb03f427a410998f603145878129162a13fc07c855b06290346068891d18f5034616280d116162c0c08480c502522c2427f80f90ab6172a084c1990b950346576808b058a0aec63d80c5010e042457980d10796156c4cd85d9047203e414082eb014a0e041cc806f12aa080c27140d1858a31ec06280d10252136c59a84ff01f205ec4bd837f065a067a162c2c518f50ae616282b8857705d415d82c5810e2d5a15dc1750573066420c42a1879a0ea2018c40b0061056e64c8157028a092c0ad81948137026c144800b000d0a3e37582a084c70a3c13141a3858a0aea058c3070161044e0d18112835306a4655412f89a204ba124c3950491067e27f819e84f3117c164404b893e012a0d7c42f035d00ae182802a823f156c08f425386e2094a08bc4cd06d100de08b8036803b0074154894104f216f2049c087033225ec25e855706720b4c176828d010e001c04983c7084e0ae2049c111012600520bec0d1164101ae035817c867316f44f18cc8866b021c20d890682fb24b42f083c702fa24c419c835501960072049c087093a03a420d809286570cac49941ed8862069465f412d825a23e20d2c27508b607b2096c0ff034900a6014812c862f06fc18b40298cd61a7c6378297052a0dac1b6846508820fa41a38028850f0a1c63b4333880a168201ac4d1054d002600481f9075200d423e85dc82eb05d4062855c863b07ac024827486330b84485416b861208140b54317922e04b210ec21d054d0c0657f84df15f50bf60c8893e85c70b8c5f5418182c217240c082d703f2132462b42cb8596136c26f8bf085bb0b745b042ed82c21c4a171c4db17cd0b7626d8b5c85972fcc26e8bf88493156c08f85b7049104de1e6862f010a04da162c1571932057c16281dd00810b160a288ab0b6a13240d380fa80830c5c02080e30a9e22aa15dc4d703ee055c12e80f48543055c27a86f30ac90a4611781c5063906662ad819884f70a2c34d427388ea0bf200dc4750035086e243821a82bb057406d426d84d609cc10642699076036a055c26d057900c601880aa8467156c1c381cb0521085e10b829e816b156c05a8423070d06be0438645053d04861aa8336819713541cd85e502420a9a058c4d109fe032c40a80b10a5105961948164816308cc46940a38162028a0aac42f053e0bbc47a827a8057105c01582ee81630e4c16682a111ca0a9a051c0a3043e055403e832d04d1028e01684bb098225341c98397057e0b2c2cf8110807f028c0584021835e0d7401f802101010ae61c483830aae200a11cc55b0472144a158c06f046d085e2608386805b0ac41e383bb047e0c9c15c821700fa00b2158c933078e0eec11f807d05dd055610f807d05d900460aa8011056d081e03e811105de05c41038087053109ee197827a855f094416282bc855b27cc158895e85570f4415d42a9859e132c16342a180020314156429984a2020465e826b192108fe182823e838f03c410f81c7102909a60158110834b07ac40e8063034a1612123c7ab048e0afa12ac41f05e901f6211807c849f0c2c1808110848f0b5408842318386038a097c307025e205415788ff043a0e92115c5550be615f2112c91f08060442108c55b009e0e220f2c90f01b1074e1ff835d055506ce0118361010106861fe83da822709ac089415982b205120aac0c500020c2463a831f02aa0bbc2c7881f05960cbc19681e502210556062815505d606ca0cfc76705e60c2c088416b818a31d418f850b123e100c0b2c3310221047e1ca83bd0701046608680c500020af41158127022223fc17740c58996031208ac0190bfd)))) (q (q (ReplayFast.packedGroup 6 0xc15b832f054a0af41fe8039014a10e402a80af13c214cc15580d104a2042c06082610366019c177803b007a0374229815f034a0ac403b405585ba00e6001832f057a0a9415b8007006f2784077832f057a0a941fe80930062060c00a401b801a2dba003c2a5065e0af41fe82b700f232d40118007014608241ee803b00b210ac06a4007865e0af415280070035000e0018b9512d6000e01b800316a900de26e800316b9008626e80ba803f03f427b400380062e6c036815f0a66000c01084ff098e09ec02a801f016601d440a85c3060e02c40c084110c2e0a0c16d85b9020e13e4129814b0b4e07440a1806101ee00dc5e68095183500de05e895a804301b4001828b006e2ec401c8633023600845c68a99168e27245df4021851618cc08d81a5009e00841948098809f154c027403980060adc5d8803700da057c00a80b30b92058434586a30d62130c25d807703a200e4093855109ee0b0c011815500c62f3460782630d2d018e03181030222107c07582ef01b20bdc10081b90d061a7c1498acc806f01b4143811b099624342998003056e256c01b81390982030c0b282eb0c3e210408789f50b52017c0e8814502962b2405ec50f037e2efa036c00300da2e6a05dc4df189d02ce15b801f00ea0052036c00309be2f0201bc0b30301000e03685330006057c01b8055851613fc669830f0482131c13d816d0a5a0c6c12b80e700aa034a01bc4dd00da14cc14580030c66046c486800d172e00dc01084110856185c05c829d16ee1ae405e86bb13160db201bc00d172e057c05d85330b0e0ca430f8099074e01bc14e8b77006e1ae435d86a1017a262c1b5836d052e0a5447483e908ca11041a3861d0a7e0acc45d805f031902f661589111845013e3bb804e817306943bb89f48133069404c8324804314cc15b82f505de12ec260804906060c3401080d50322040c09a861702860bfa054c4db185101b626e89908007000c26e800d056e007c03a80150302132c16d80b3102a0c1c20882a707160e74202829d0426052c2128ad2803f0adc07f810f00da03b4261801e80db250c15b8015023602a40c0892909960b9416d80b3043a157a001c4dd09fe097c0c384bb056e02e400b80ed0986031c2e481610d16064c0018197024e00e40f180bd0aa21ac427b84f5074e0a7403780230946166408a889d0fce1e74449889b112e224430e846f07e601b41a784470a5d065e35189908173137427f825f030e12ec15b8015032e0674198832905d602e408785330272017c30b83db028a27d40d8829d00de227444b85391101067600a819d0a66030a0cec4db15ad065e07f8943021e0bac054407580ea131c09381970662059420f819e832f095417a842b0251049e2e481930d160584170819709f216e40f1407582c21a2c01c85c9032603b4662807500be043c093841f04e2059418c81e280eb09544524039895e0b7c03a84b5007102ce2658139016506060c0833102ca08fc188418181e608fc178415585d6017c08740c78d1605842e4819703ea0b7c31c40c3897613fc09c80f30c2e030c177841f018d04e625785b905b60b1a063c879022227d416c8258818713fc25d829b018608fa05cc2eb021e040402f8208803f107c2e48161017223cc17880c70366007c263820f03a613e205cc1650cb60b8405c40c791e6031c17840a982361c5c25780a8826b1a6408885b909e902561d9809480cb08a40f2402180ca00840a2410f81b60354113810e824f083413440f180ce018c17d82ee81cb132c19582cf125a027616383ff0139030619780e500220a62013c40b004e0302077c21f053627ac15540a3858203cc47c401d810a03ba006c11912de0074006800901460ea436c84a30d1500765b1896f003a049c0068b6915ee10b4219853d01e2012e4a3832d0db2024c2808179061a012c4e982d5048e0ab425e82c6803b049c4b7800d09960b3c15e8b07043e017400e86a50552012c04e4127801a049c4b7409780be025a093c1f116d1046e07f81e105a207ec0e74119805a25ba006c95b001a00b45b340e581ca0314076400d801a2d3a078c015050a2c0a006c00d15bd007610f892d003a178202ec1c7102a046c078402f843e24b400ec02f027224840e3801c800f0a2c0418007043e0b0415e83c307a60a6c4f58110801b00345b4896f00ba01ac0c0405d80d6017419782c1057a0ff426d8b7113c2024c0c1401b851603fc0ce820b083e006a02ec015056e18b4561400d92b600345ff81ff121a2b1a006c95b001a13044ce8b66801b049c04180c50002256c0f3800d002204dc63a831f17f630042f8838b0342080c09a8c050a66185c2d085a90b560744646868318de0db4208864311be05a4601829d00b9003604180c5158a0cbc10f800d058203cc08c88f8824f256c1438b67065e0af40aa812713d60cbc10f82bd059a04420f3c1e7180d02e605c803883d30a3404280068243021c21782328197032c09040c38b72030a090c3370b8602c4090833a816724a4059855e834b057c14840e9851a001c07481a4804b0f3c0f08915004a06620e6c557072a246a0cec1eb033a00520e5c42f070e0e241fd83e108fa08ea0e2c28d03d9009601280ac8353072c1c441a5851a10bc07f8097034a085a0cec0ff11da09d4113803b041a091403040e9851a) (q (ReplayFast.packedGroup 6 0x760088157003a00a2032c00f02fe0532014c145128600a464c40618ac20182031c01102ee04c40a28c55028d011e269814511a2051c09e813f1046011a030c01102ae051c00884d3028a092c0ca8177039100ce019805f80020622019c05d006600b418040338dd6055c019802d0045007603881f700390176016805d02ea2c9202ec4dd02ea2cb201ac307072600d202dc0850399008e011821080b304a420b819e80af00ac21783870726027a02ac335085e015408f811280ab10bc043811f02e1014604381ca809f135c0e08167027501360078c5f09ae053c01d814102c608c2025c42f053e025c458403b801e00ea024c6170eee0ccc1d54033802600ca021c4ff024100f61af84f48077053c09e4039899a0a3a00ac083002900960428024806f020c074400d801a0042004c009002100c609180108007000c008402f805a032a008c939002100a602281d5003d006e2da85570af608bc0394011803600445724023877a03d2010c5570352232a008cae1005a2ba45738021005a2a8c00880230112181c5768aef15ba136c57881a500c6154c2da8629009e086c1a4821901b5008e0088ae28043008c588802300421b64589402180462c4c4d386a500422c3c03d8aa680472b94573802d0046008458f86d9005a2cbc014807b0d4a0282014c02d1559008e0148af700462a92014c0210db21404014817912aa1ae401789030d3900be4e9817c80532aa43038aae804714f421684330095008610f802d0a0224a426582cf125a1784017855900ba0272006c67b001a000c0ba896a801b000c006836509ba27a2006c96b0012000c299800d0ab60082006c95b0012000c357800d04de24440dd84dd16ba10bc26e8bbf02be00ea010c4ff0466105c21181290c2e12bc1de83330169006614685570121005607f80d2801300140014007805a001c1518c16800f00b426f816e800b00b431d802d0c8d000e0018005000e0a2445f8008800f001400181f11746001400181f1174a001c00180050012006c0f88b7902e607c43038ba9136e26ec00c4007800e001400181f1170d0026001800503e206f2003c00503fe00141958003000e278408681110a6607c417e815f01c62d5c210812501f1001e001800503e20024486832b05fa0b3c2f082a9099603944a084f703fa001c0a1805f0085001e1958145009a052449686510b36018401b8832800b001c0028b770cf600160028b95000a25aa006c4dd1771001600680c9018a00140018501190e0054010811d00a900860068015018a00140018501190e032402a800d002a031400280030a02321c4b7816b030e097c05b802101160f7c14e806f0dea224c2c88ad6804319b404182ca802b000c06280050a02321c064801509ba137c61b4015818a00142808c8702d6137426f8ad8801b00540068b94803314cc2df82fd02be16d4264802301c608ac1c581bb005100564b5800d801a00f400680030a020a2c00a8c410032141426d8c451352321a00cc00d002a310401c80030a020a2c61f817309b631142ac8533190e1b6417e815f01c626f403f8019062e2fbc100892e802b003401c80030a020a2c01084dd0ab214cc0af86d905fa320c071808f18961eb40b9820117ea0064497400d92de0034001801516ee14045c286d9053a262c35c869c802b0adc001801509ba2d74219842d0a7a012406c80d500be251417e8124802b003400182b7002a238426185010866056c0bd8031020225140ac8559024a01942f1403182b605ec07f8912801b000c280800d0ab224a2006c00305960a1c486817b006d000e001800d00a200c402b806b16f6022461640578c5a2e22028c00303fe00c6003800d801a2d5c001800d00a20cbc15e8439054a01ac02b80c900620164155805b17ba2f94137891117d206ec070405b81922fb202cc00300ae003406482e2806303245ea400d80ae000c00680c9170d00360018051001a00c44f0832f057a0a941fe8cb500d6024c17e815f0556060c071841f030e03c407582ef019a099422e81a50561003600180c900a2015c006832f057a0a941fe8cb5133a13040358083018a082403c83dd00b20d8424e842b11ce0bbc13c80d7041a088c114858316ea2e3426d807c801b00345fe405780a207fc001405180ae01445ca405792d60146001805101920ba45c2405180da000c033805106262f7a028c0c5063e31d42018309000204bc09b807712a60e9402b80510952107c0d58183030a016c0824067800601b4033896f00ea2d54000812f00ee0a744888b9880ef04dc062831f18ea100c1cf816902ca033c105407591c2031463a838b02d6130418f8083026e068426f84dd06462f0437b85330d76185c34281f30b5101b617c8ab680cf1abc5d040558152309201ec5e7182100e64ad8c00806f00e407f8036807714cc17e808d01c608a411a80d880730524104824d006f019c03082430289008e29982fd02be08bc0714007976213745cb4003800600e400380a517622e8c4f38533015e27840858617056e0cbc152822101a20af4157802306c2098404080c105de00ec01e80b908a6057c037823701c5001e001803918f62e8c19782a5000e00dc15e403980722d5c01c8b790006015429989e10c2e00e400d806d170e181c0318ba880db243455c40638992042202ac1bd0073) (ReplayFast.packedGroup 5 0x7403a40118012055c266802300da08540f7801f002200bc2a84011803e00a427c4007805a0094003802d004e2dda003c007004e0152003c01109fe0004010800109fe001c179876705ea0c2c1988165077e01c411284050ac9008602d8020804f002c006806509ba2b22010c05900410096004800d002600045bb401d894206d2003c01d000e105c2118059077e05d42ad846b0056014c03b81df0091007603c801d004a002200ec00b006e00b4146807b1581004e01281e8801700340058013000206243758199005a0b2a009c0011932076c0c4800f0dd609744a1803701fe071403e841b0026083c01f8027081a1592009c02d06f600e413980bf00de140a005c0011932076c0c4800f0dd6133462c825d005a0654022801d002201740d380190066140c1368063035e029c03f40018002003402082f9000300b401880570086017c0ba80790016004c560842f02ae316464c804b0982014402780010069017e01680431555015e0188055805a0a3403d8ad0808700c4020c00f031100c60188118806b128c01c4031805a017c55b803502460024018802d00aa0ad201ac12300ae0024016804300d2020c13d8035036e19fc3328ad1008204ac0a58000806b01a401a408380d2020c01ac2030069020e021803102460024016819b02e6020c12f8055805a01545aa4083805a30f2034c17500bf00b45ca4043805a2e7402b804303a2051c0a5812b0cd21a044428201040600d40ba806916ad010e09180090dfa05cc0168b95005a2d540218b9880af048c004855b0062017c0168ac100ae2b4202cc42300b1006e0ab84d70346006c20188828103075c0ed80e280530d7c2a84023804613340ab801f0df600a40d6402f895e16f2011c4cd005e1a2437d85648003000401140578002015a025c001009501fe000826880430004010401b8002006a03ec00102b900fe000803e80a70004029407b800218f203cc001056d0106000804080ef0004056407580020e12038c0010705013e0008388805f054c027402b805600ba02fc90d0003000402f807500e200b4000818916cd01d602f8123001a021c0168b5480e700b45bb40718312003202fc05f000501be2a6820b022d01b60a881c880cf00b4144807901e60af416083610259018e0ab811704ee13d2030c11704ce13d2027c68909e9011e12e839b034a002201ac02d174100ae27f8307005608142e1811105b600d2020c633051a12fc0fb8002805312bc06f4011802200a40ab80468053018457780110052055c64c8c5900c6011410a804f03aa062c0558ae6805300440078aab00220184577894f02be055c02081dd028d))) (q (ReplayFast.packedGroup 3 0x1b4c55c8ab100d60cbc4ce82a500ce12ec0ab8c990b3603ea002c4dd0002000c0c7807b15790006002800119320032002c001001a001c002801103b2055c26681dd00761374000800b15910016000800d000e006400281a30492006a000c013000232640044013802a0006009800100e500560038011008e001c0088019001200b400a801d035a331413e8133029900760ab86eb099a018200ac02d0012001c008801504d60bf40268aaa802b002400f81f5000e004400e8014803f055c266803d0ac90056016800902ae001c00884cd113e04ec0078ccb18b2092c65b8901032a0054560401d8aae00b40e185770102) (q (ReplayFast.packedGroup 1 0xc04d8189001e2a42002c001000600143758a94800f00040018005000e063c03d8ab6800f00040018289000e01ec5514007802e0004144800300f6) (ReplayFast.packedGroup 0 0x8007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21549 : (runProg 6 (evenMask 217) (s21549,get4 s21549 0) p21549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h5 h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s21549 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4983,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1466,(R Z6357 u89 89),Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z7532,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3207⟩,⟨⟨Z405,Z5418,Z405,Z405⟩,⟨(R u96 Z1656 96),Z6684,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2434 112),Z3559⟩,⟨⟨Z764,Z5707,Z764,Z764⟩,⟨Z1953,(R (R Z7081 u7 7) u13 13),Z1953,Z1953⟩,(R u113 Z2724 113),Z3863⟩,⟨⟨Z1141,(R (R Z6085 u6 6) u119 119),Z1141,Z1141⟩,⟨Z2130,(R (R (R Z7245 u10 10) u74 74) u89 89),Z2130,Z2130⟩,Z2996,Z4768⟩⟩,⟨⟨⟨Z179,Z5055,Z179,Z179⟩,⟨(R u32 Z1535 32),(R Z6516 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2331,(R Z7733 u37 37),Z2331,Z2331⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z548,Z5455,Z548,Z548⟩,⟨Z1756,(R Z6878 u119 119),Z1756,Z1756⟩,(R u112 Z2474 112),Z3641⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5750,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1976,(R (R Z7133 u7 7) u119 119),Z1976,Z1976⟩,Z2776,Z3886⟩,⟨⟨(R u96 Z1229 96),(R (R Z6172 u10 10) u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2183,(R (R Z7264 u10 10) u74 74),Z2183,Z2183⟩,(R Z3046 u115 115),Z4810⟩⟩,⟨⟨⟨Z287,Z5191,Z287,Z287⟩,⟨(R u32 Z1582 32),(R Z6569 u37 37),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R Z7778 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3395⟩,⟨⟨(R Z617 u74 74),Z5538,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6937 u6 6) u13 13),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u113 Z2515 113),Z3716⟩,⟨⟨(R Z934 u81 81),Z5862,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u48 Z2035 48),(R (R (R Z7180 u10 10) u37 37) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2807,Z4116⟩,⟨⟨Z1348,(R (R Z6206 u10 10) u74 74),Z1348,Z1348⟩,⟨Z2223,(R (R (R Z7288 u10 10) u74 74) u119 119),Z2223,Z2223⟩,Z3108,Z4910⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5224,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1636 32),(R (R Z6616 u37 37) u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2390 112),Z3464⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5618,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u116 Z1864 116),(R (R (R (R Z7042 u7 7) u10 10) u74 74) u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u116 Z2665 116),Z3823⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),Z6022,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨(R u112 Z2074 112),(R (R (R Z7200 u10 10) u13 13) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2946,Z4737⟩,⟨⟨(R u83 Z1406 83),(R Z6280 u119 119),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2240,(R (R (R Z7440 u13 13) u89 89) u119 119),Z2240,Z2240⟩,Z3155,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4989,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1508,Z6373,Z1508,Z1508⟩,⟨(R u112 Z2285 112),(R Z7539 u37 37),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3222⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5432,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6697 u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u48 Z2456 48),Z3578⟩,⟨⟨Z772,Z5721,Z772,Z772⟩,⟨Z1957,(R Z7090 u7 7),Z1957,Z1957⟩,Z2749,Z3869⟩,⟨⟨(R Z1145 u85 85),(R (R (R Z6104 u7 7) u10 10) u74 74),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2135,(R (R Z7250 u10 10) u74 74),Z2135,Z2135⟩,(R u51 Z3004 51),Z4773⟩⟩,⟨⟨⟨Z184,Z5065,Z184,Z184⟩,⟨(R u96 Z1549 96),(R Z6528 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,Z7739,Z2335,Z2335⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z559 u67 67),Z5461,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1760,(R (R Z6891 u6 6) u7 7),Z1760,Z1760⟩,(R u112 Z2478 112),Z3658⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5788,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2007,(R Z7142 u7 7),Z2007,Z2007⟩,Z2783,Z3992⟩,⟨⟨(R u96 Z1238 96),(R (R Z6180 u10 10) u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2187 u74 74),(R (R (R Z7269 u10 10) u37 37) u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R Z3051 u115 115),Z4861⟩⟩,⟨⟨⟨Z291,Z5200,Z291,Z291⟩,⟨(R u96 Z1602 96),Z6584,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),Z7794,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3433⟩,⟨⟨Z650,Z5558,Z650,Z650⟩,⟨(R Z1843 u52 52),(R (R (R Z6988 u6 6) u89 89) u119 119),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 (R u113 Z2550 113) 116),Z3739⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5870,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2044 48),(R (R Z7185 u10 10) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z2865 u52 52),Z4212⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z6220 u10 10) u74 74) u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2227,(R Z7316 u119 119),Z2227,Z2227⟩,(R (R Z3130 u53 53) u57 57),Z4916⟩⟩,⟨⟨⟨Z353,Z5236,Z353,Z353⟩,⟨(R u96 Z1643 96),(R Z6628 u37 37),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2404 48),Z3493⟩,⟨⟨Z706,Z5637,Z706,Z706⟩,⟨Z1905,(R (R (R Z7046 u7 7) u10 10) u74 74),Z1905,Z1905⟩,(R u116 Z2669 116),Z3829⟩,⟨⟨(R u116 Z1031 116),(R (R (R Z6036 u6 6) u10 10) u74 74),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z7207 u10 10) u37 37) u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2965,Z4744⟩,⟨⟨(R u32 Z1430 32),(R Z6310 u13 13),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),(R Z7450 u13 13),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3163,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5003,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1516 u85 85),Z6396,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2295,(R Z7698 u89 89),Z2295,Z2295⟩,Z3235⟩,⟨⟨Z522,Z5436,Z522,Z522⟩,⟨Z1723,(R (R (R Z6714 u6 6) u10 10) u74 74),Z1723,Z1723⟩,(R u48 Z2462 48),Z3616⟩,⟨⟨Z777,Z5730,Z777,Z777⟩,⟨Z1966,(R (R Z7119 u7 7) u89 89),Z1966,Z1966⟩,(R (R Z2757 u50 50) u53 53),Z3876⟩,⟨⟨(R u83 Z1180 83),(R (R Z6126 u7 7) u89 89),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R Z2162 u10 10),(R (R Z7255 u10 10) u74 74),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u51 Z3019 51),Z4778⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5072,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1559 96),Z6541,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,(R Z7745 u37 37),Z2340,Z2340⟩,Z3331⟩,⟨⟨(R Z564 u67 67),Z5498,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1765,(R (R (R (R Z6902 u6 6) u10 10) u13 13) u74 74),Z1765,Z1765⟩,(R u112 Z2482 112),Z3697⟩,⟨⟨Z921,Z5830,Z921,Z921⟩,⟨Z2018,(R Z7156 u7 7),Z2018,Z2018⟩,(R u51 Z2792 51),Z4056⟩,⟨⟨(R u96 Z1245 96),(R (R Z6194 u10 10) u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2203,(R (R (R Z7274 u10 10) u74 74) u119 119),Z2203,Z2203⟩,(R Z3077 u52 52),Z4876⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5211,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1606 96),Z6594,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R Z7849 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3452⟩,⟨⟨Z660,Z5580,Z660,Z660⟩,⟨Z1848,(R (R Z7001 u6 6) u37 37),Z1848,Z1848⟩,(R u113 Z2554 113),Z3760⟩,⟨⟨(R u83 Z1016 83),(R (R Z5963 u10 10) u74 74),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u112 Z2058 112),(R (R (R (R Z7191 u10 10) u13 13) u74 74) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2890 u119 119),Z4320⟩,⟨⟨Z1360,(R (R Z6226 u10 10) u74 74),Z1360,Z1360⟩,⟨Z2232,Z7368,Z2232,Z2232⟩,Z3134,Z4920⟩⟩,⟨⟨⟨Z380,Z5241,Z380,Z380⟩,⟨(R u96 Z1648 96),(R Z6640 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2409 48),Z3510⟩,⟨⟨(R Z720 u74 74),Z5661,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1920 u69 69),(R (R (R Z7051 u7 7) u10 10) u74 74),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u116 Z2674 116),Z3847⟩,⟨⟨Z1095,(R Z6061 u6 6),Z1095,Z1095⟩,⟨Z2110,(R (R Z7213 u10 10) u74 74),Z2110,Z2110⟩,Z2976,Z4750⟩,⟨⟨(R u96 Z1444 96),(R (R Z6319 u13 13) u37 37),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),(R (R Z7457 u13 13) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3189,Z4960⟩⟩⟩,⟨⟨⟨⟨Z158,Z5020,Z158,Z158⟩,⟨(R u32 Z1522 32),(R Z6500 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,(R (R (R Z7708 u37 37) u89 89) u119 119),Z2327,Z2327⟩,(R Z3262 u119 119)⟩,⟨⟨Z541,Z5440,Z541,Z541⟩,⟨Z1749,(R (R (R Z6760 u10 10) u74 74) u119 119),Z1749,Z1749⟩,(R u48 Z2469 48),Z3633⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5743,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1972,(R (R Z7125 u7 7) u89 89),Z1972,Z1972⟩,Z2768,Z3882⟩,⟨⟨(R u32 Z1210 32),(R (R Z6154 u7 7) u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2168,(R (R Z7260 u10 10) u74 74),Z2168,Z2168⟩,Z3032,Z4784⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5137,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1573 32),(R Z6554 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2344,Z7766,Z2344,Z2344⟩,Z3339⟩,⟨⟨Z600,Z5508,Z600,Z600⟩,⟨Z1796,(R (R (R (R Z6909 u6 6) u10 10) u37 37) u74 74),Z1796,Z1796⟩,(R u112 Z2487 112),Z3704⟩,⟨⟨(R Z930 u81 81),Z5848,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z2027 u119 119),(R (R (R Z7173 u10 10) u13 13) u74 74),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2796,Z4072⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z6202 u10 10) u37 37) u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2214,(R (R (R Z7283 u10 10) u74 74) u119 119),Z2214,Z2214⟩,(R u116 Z3086 116),Z4905⟩⟩,⟨⟨⟨Z334,Z5216,Z334,Z334⟩,⟨(R u32 Z1628 32),(R Z6604 u37 37),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2386 112),Z3458⟩,⟨⟨(R Z669 u69 69),Z5597,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u116 Z1856 116),(R (R Z7032 u6 6) u119 119),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u113 Z2558 113),Z3764⟩,⟨⟨(R u83 Z1021 83),Z6002,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u112 Z2067 112),(R (R (R Z7195 u10 10) u13 13) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u113 Z2930 113),Z4733⟩,⟨⟨(R u83 Z1395 83),(R (R Z6232 u10 10) u74 74),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2236,(R Z7404 u13 13),Z2236,Z2236⟩,Z3147,Z4924⟩⟩,⟨⟨⟨Z392,Z5266,Z392,Z392⟩,⟨(R u96 Z1652 96),Z6649,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2430 112),Z3521⟩,⟨⟨(R Z747 u13 13),Z5686,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R Z1945 u37 37),(R (R (R Z7071 u7 7) u13 13) u89 89),(R Z1945 u37 37),(R Z1945 u37 37)⟩,(R u116 (R Z2678 u115 115) 116),Z3859⟩,⟨⟨Z1137,(R Z6074 u6 6),Z1137,Z1137⟩,⟨Z2119,(R (R (R (R Z7240 u10 10) u37 37) u74 74) u89 89),Z2119,Z2119⟩,Z2989,Z4761⟩,⟨⟨(R u96 Z1452 96),(R Z6340 u13 13),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),(R (R Z7484 u13 13) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3202,Z4969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4984,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1484 21),Z6365,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2279 112),Z7536,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3208⟩,⟨⟨(R u65 Z443 65),Z5427,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1657 96),Z6688,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2435 112),Z3560⟩,⟨⟨Z765,Z5709,Z765,Z765⟩,⟨Z1954,(R Z7085 u7 7),Z1954,Z1954⟩,(R (R Z2731 u85 85) u119 119),Z3864⟩,⟨⟨(R Z1142 u85 85),(R (R Z6086 u6 6) u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2131,(R (R (R Z7246 u10 10) u74 74) u89 89),Z2131,Z2131⟩,Z2997,Z4769⟩⟩,⟨⟨⟨Z180,Z5056,Z180,Z180⟩,⟨(R u96 Z1546 96),(R (R Z6518 u89 89) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,Z7736,Z2332,Z2332⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z550,Z5456,Z550,Z550⟩,⟨Z1757,(R (R (R (R Z6884 u6 6) u7 7) u10 10) u74 74),Z1757,Z1757⟩,(R u112 Z2475 112),Z3642⟩,⟨⟨Z883,Z5751,Z883,Z883⟩,⟨Z1977,(R Z7135 u7 7),Z1977,Z1977⟩,Z2779,Z3976⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z6174 u10 10) u13 13) u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2184 u74 74),(R (R (R Z7265 u10 10) u37 37) u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R Z3047 u115 115),Z4831⟩⟩,⟨⟨⟨Z288,Z5194,Z288,Z288⟩,⟨(R u96 Z1599 96),(R Z6570 u37 37),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z7779,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3397⟩,⟨⟨Z645,Z5540,Z645,Z645⟩,⟨Z1818,(R Z6949 u6 6),Z1818,Z1818⟩,(R u113 Z2516 113),Z3719⟩,⟨⟨(R u83 Z967 83),Z5864,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u48 Z2038 48),(R (R Z7181 u10 10) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2840,Z4124⟩,⟨⟨Z1351,(R (R Z6208 u10 10) u74 74),Z1351,Z1351⟩,⟨Z2224,(R (R (R Z7289 u10 10) u74 74) u119 119),Z2224,Z2224⟩,Z3109,Z4911⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5225,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1637 32),(R Z6620 u37 37),(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z2401,Z3465⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5624,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨Z1866,(R (R (R Z7043 u7 7) u10 10) u74 74),Z1866,Z1866⟩,(R u116 Z2666 116),Z3826⟩,⟨⟨(R u116 Z1028 116),(R (R Z6029 u6 6) u7 7),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u112 Z2076 112),(R (R (R Z7204 u10 10) u74 74) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2958,Z4738⟩,⟨⟨(R Z1409 u89 89),Z6288,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2241,(R Z7444 u13 13),Z2241,Z2241⟩,Z3156,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4990,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6376,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R Z7548 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3225⟩,⟨⟨Z512,Z5433,Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6704,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u48 Z2457 48),Z3591⟩,⟨⟨Z773,Z5723,Z773,Z773⟩,⟨Z1958,(R (R Z7091 u7 7) u119 119),Z1958,Z1958⟩,Z2750,Z3873⟩,⟨⟨(R Z1146 u85 85),(R Z6106 u7 7),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2136,(R (R Z7252 u10 10) u74 74),Z2136,Z2136⟩,Z3005,Z4774⟩⟩,⟨⟨⟨Z185,Z5067,Z185,Z185⟩,⟨(R u96 Z1556 96),(R Z6532 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,Z7740,Z2336,Z2336⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z560 u67 67),Z5462,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1761,(R (R Z6892 u6 6) u7 7),Z1761,Z1761⟩,(R u112 Z2479 112),Z3675⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5813,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2010,(R Z7144 u7 7),Z2010,Z2010⟩,Z2784,Z3996⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2188 u74 74),(R (R (R Z7270 u10 10) u37 37) u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3052,Z4862⟩⟩,⟨⟨⟨Z292,Z5202,Z292,Z292⟩,⟨(R u96 Z1603 96),(R Z6586 u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),(R Z7823 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3434⟩,⟨⟨Z651,Z5562,Z651,Z651⟩,⟨Z1845,(R Z6996 u6 6),Z1845,Z1845⟩,(R u116 (R u113 Z2551 113) 116),Z3756⟩,⟨⟨Z989,Z5871,Z989,Z989⟩,⟨(R u48 Z2045 48),(R (R Z7186 u10 10) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2866 u52 52),Z4216⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R (R Z6221 u10 10) u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2229,Z7318,Z2229,Z2229⟩,(R (R Z3131 u53 53) u57 57),Z4917⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),Z5237,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨(R u96 Z1645 96),Z6633,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2405 48),Z3495⟩,⟨⟨Z707,Z5648,Z707,Z707⟩,⟨Z1911,(R (R (R Z7048 u7 7) u10 10) u74 74),Z1911,Z1911⟩,(R u116 Z2670 116),Z3830⟩,⟨⟨(R u21 Z1044 21),(R (R Z6042 u6 6) u13 13),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7208 u10 10) u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z2970 u50 50) u57 57),Z4745⟩,⟨⟨(R u32 Z1431 32),(R Z6314 u13 13),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),(R Z7451 u13 13),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3181,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5005,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6397,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2318 u13 13),(R (R Z7701 u89 89) u119 119),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3236⟩,⟨⟨Z531,Z5437,Z531,Z531⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6749 u10 10) u13 13) u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u48 Z2463 48),Z3618⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5731,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1969,(R (R (R Z7120 u7 7) u37 37) u89 89),Z1969,Z1969⟩,(R (R Z2759 u50 50) u53 53),Z3878⟩,⟨⟨(R u83 Z1191 83),(R Z6133 u7 7),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2164,(R (R Z7256 u10 10) u74 74),Z2164,Z2164⟩,Z3026,Z4779⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5078,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1560 96),Z6542,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,(R Z7750 u119 119),Z2341,Z2341⟩,Z3333⟩,⟨⟨(R Z588 u10 10),Z5504,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1770,(R (R (R Z6903 u6 6) u10 10) u74 74),Z1770,Z1770⟩,(R u112 Z2483 112),Z3699⟩,⟨⟨Z923,Z5831,Z923,Z923⟩,⟨Z2021,(R (R Z7163 u7 7) u119 119),Z2021,Z2021⟩,(R u51 Z2793 51),Z4060⟩,⟨⟨(R u96 Z1247 96),(R (R Z6197 u10 10) u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2204,(R (R Z7275 u10 10) u74 74),Z2204,Z2204⟩,(R Z3078 u52 52),Z4883⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5212,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1607 96),Z6596,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R Z7850 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3454⟩,⟨⟨(R Z665 u69 69),Z5582,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u116 Z1850 116),(R Z7002 u6 6),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u113 Z2555 113),Z3761⟩,⟨⟨(R u83 Z1017 83),(R (R Z5964 u10 10) u74 74),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u112 Z2061 112),(R (R (R Z7192 u10 10) u13 13) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 Z2921 113),Z4512⟩,⟨⟨Z1376,(R (R Z6228 u10 10) u74 74),Z1376,Z1376⟩,⟨Z2233,(R Z7392 u119 119),Z2233,Z2233⟩,Z3137,Z4921⟩⟩,⟨⟨⟨Z385,Z5258,Z385,Z385⟩,⟨(R u96 Z1649 96),Z6644,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2411 48),Z3512⟩,⟨⟨Z721,Z5662,Z721,Z721⟩,⟨(R Z1922 u69 69),(R (R (R Z7052 u7 7) u10 10) u74 74),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u116 (R Z2675 u115 115) 116),Z3848⟩,⟨⟨(R u21 Z1102 21),(R Z6065 u6 6),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2113,(R (R Z7214 u10 10) u74 74),Z2113,Z2113⟩,Z2978,Z4751⟩,⟨⟨(R u96 Z1445 96),(R (R Z6320 u13 13) u37 37),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),(R Z7459 u13 13),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3191,Z4963⟩⟩⟩,⟨⟨⟨⟨Z159,Z5028,Z159,Z159⟩,⟨(R u32 Z1531 32),(R (R Z6504 u37 37) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,(R (R Z7714 u89 89) u119 119),Z2328,Z2328⟩,Z3264⟩,⟨⟨Z542,Z5441,Z542,Z542⟩,⟨Z1751,(R Z6802 u119 119),Z1751,Z1751⟩,(R u48 Z2471 48),Z3635⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5747,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1973,(R (R Z7126 u7 7) u89 89),Z1973,Z1973⟩,Z2770,Z3883⟩,⟨⟨(R u32 Z1215 32),(R Z6158 u7 7),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2170,(R (R (R Z7261 u10 10) u74 74) u119 119),Z2170,Z2170⟩,Z3035,Z4792⟩⟩,⟨⟨⟨Z284,Z5164,Z284,Z284⟩,⟨(R u32 Z1574 32),(R Z6556 u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2345,Z7768,Z2345,Z2345⟩,Z3341⟩,⟨⟨(R Z612 u74 74),Z5514,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1812 u115 115),(R (R (R Z6912 u6 6) u10 10) u74 74),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u113 Z2507 113),Z3706⟩,⟨⟨(R Z931 u81 81),Z5852,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z2028 u119 119),(R (R Z7174 u10 10) u74 74),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z2797,Z4080⟩,⟨⟨Z1307,(R (R (R Z6203 u10 10) u37 37) u74 74),Z1307,Z1307⟩,⟨Z2217,(R (R Z7285 u10 10) u74 74),Z2217,Z2217⟩,(R u116 Z3092 116),Z4906⟩⟩,⟨⟨⟨Z335,Z5217,Z335,Z335⟩,⟨(R u32 Z1630 32),(R Z6609 u37 37),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u112 Z2387 112),Z3460⟩,⟨⟨(R Z670 u69 69),Z5601,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u116 Z1858 116),(R (R (R Z7037 u7 7) u10 10) u74 74),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u51 (R u49 Z2586 49) 51),Z3813⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z6012,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨(R u112 Z2070 112),(R (R (R Z7197 u10 10) u13 13) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u113 Z2933 113),Z4734⟩,⟨⟨(R u83 Z1403 83),Z6253,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2237,(R (R Z7407 u13 13) u119 119),Z2237,Z2237⟩,Z3152,Z4926⟩⟩,⟨⟨⟨Z395,Z5309,Z395,Z395⟩,⟨(R u96 Z1653 96),Z6652,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2431 112),Z3524⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z5692,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨(R (R Z1946 u6 6) u37 37),(R (R Z7073 u7 7) u13 13),(R (R Z1946 u6 6) u37 37),(R (R Z1946 u6 6) u37 37)⟩,(R u116 (R Z2679 u115 115) 116),Z3860⟩,⟨⟨Z1138,(R Z6076 u6 6),Z1138,Z1138⟩,⟨Z2121,(R (R (R Z7241 u10 10) u74 74) u89 89),Z2121,Z2121⟩,Z2993,Z4762⟩,⟨⟨(R u96 Z1456 96),(R Z6342 u13 13),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),(R Z7513 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3204,Z4970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4986,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1489 u13 13),(R Z6370 u37 37),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2280 112),Z7537,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3210⟩,⟨⟨(R u65 Z447 65),Z5429,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1658 96),(R Z6692 u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2436 112),Z3561⟩,⟨⟨Z767,Z5713,Z767,Z767⟩,⟨Z1955,(R Z7086 u7 7),Z1955,Z1955⟩,Z2734,Z3866⟩,⟨⟨(R Z1143 u85 85),(R (R Z6088 u6 6) u119 119),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2133,(R (R Z7248 u10 10) u74 74),Z2133,Z2133⟩,Z2998,Z4770⟩⟩,⟨⟨⟨Z181,Z5057,Z181,Z181⟩,⟨(R u96 Z1547 96),(R (R Z6520 u89 89) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,(R Z7737 u119 119),Z2333,Z2333⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z551,Z5457,Z551,Z551⟩,⟨Z1758,(R (R Z6887 u6 6) u7 7),Z1758,Z1758⟩,(R u112 Z2476 112),Z3644⟩,⟨⟨Z894,Z5752,Z894,Z894⟩,⟨(R Z1998 u37 37),(R (R Z7137 u7 7) u37 37),(R Z1998 u37 37),(R Z1998 u37 37)⟩,Z2781,Z3980⟩,⟨⟨(R u96 Z1235 96),(R (R Z6177 u10 10) u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2185 u74 74),(R (R (R Z7267 u10 10) u37 37) u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3049 u115 115),Z4839⟩⟩,⟨⟨⟨Z289,Z5197,Z289,Z289⟩,⟨(R u96 Z1600 96),(R Z6572 u37 37),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z7780,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3399⟩,⟨⟨Z647,Z5541,Z647,Z647⟩,⟨Z1822,(R Z6950 u6 6),Z1822,Z1822⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3733⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5865,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2039 48),(R (R Z7183 u10 10) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2844,Z4196⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z6214 u10 10) u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2225,(R (R Z7291 u10 10) u74 74),Z2225,Z2225⟩,Z3115,Z4913⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5226,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1639 32),(R Z6624 u37 37),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u48 Z2402 48),Z3488⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5634,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1899,(R (R (R Z7044 u7 7) u10 10) u74 74),Z1899,Z1899⟩,(R u116 Z2667 116),Z3827⟩,⟨⟨Z1029,(R (R Z6030 u6 6) u7 7),Z1029,Z1029⟩,⟨Z2083,(R (R Z7205 u10 10) u74 74),Z2083,Z2083⟩,Z2959,Z4740⟩,⟨⟨(R u32 Z1420 32),(R Z6296 u13 13),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,(R Z7448 u13 13),Z2242,Z2242⟩,Z3157,Z4936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5001,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6381,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R Z7561 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3226⟩,⟨⟨Z518,Z5434,Z518,Z518⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6708,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u48 Z2460 48),Z3613⟩,⟨⟨Z774,Z5727,Z774,Z774⟩,⟨Z1959,(R Z7093 u7 7),Z1959,Z1959⟩,Z2754,Z3874⟩,⟨⟨Z1147,(R (R Z6110 u7 7) u13 13),Z1147,Z1147⟩,⟨Z2144,(R (R (R Z7253 u10 10) u74 74) u119 119),Z2144,Z2144⟩,Z3006,Z4775⟩⟩,⟨⟨⟨Z186,Z5069,Z186,Z186⟩,⟨(R u96 Z1557 96),Z6533,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,(R Z7741 u37 37),Z2338,Z2338⟩,Z3326⟩,⟨⟨(R Z562 u67 67),Z5463,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1762,(R (R Z6894 u6 6) u7 7),Z1762,Z1762⟩,(R u112 Z2480 112),Z3679⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5815,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2014,(R (R (R Z7148 u7 7) u37 37) u119 119),Z2014,Z2014⟩,Z2785,Z4008⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z6192 u10 10) u74 74) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2189,(R (R (R Z7271 u10 10) u37 37) u74 74),Z2189,Z2189⟩,(R Z3073 u52 52),Z4867⟩⟩,⟨⟨⟨Z293,Z5208,Z293,Z293⟩,⟨(R u96 Z1604 96),(R Z6588 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),(R Z7827 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩,⟨⟨Z656,Z5564,Z656,Z656⟩,⟨Z1846,(R (R Z6997 u6 6) u119 119),Z1846,Z1846⟩,(R u116 (R u113 Z2552 113) 116),Z3758⟩,⟨⟨(R Z1010 u19 19),Z5872,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R u48 Z2047 48),(R (R Z7187 u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u116 Z2878 116),Z4220⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R (R Z6222 u10 10) u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2230,(R (R Z7349 u89 89) u119 119),Z2230,Z2230⟩,Z3132,Z4918⟩⟩,⟨⟨⟨(R Z378 u7 7),Z5239,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u96 Z1646 96),Z6636,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2406 48),Z3496⟩,⟨⟨(R Z718 u74 74),Z5649,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1918,(R (R (R (R Z7049 u7 7) u10 10) u74 74) u119 119),Z1918,Z1918⟩,(R u116 Z2672 116),Z3831⟩,⟨⟨(R u21 (R u5 Z1050 5) 21),(R Z6045 u6 6),(R u21 (R u5 Z1050 5) 21),(R u21 (R u5 Z1050 5) 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7210 u10 10) u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z2971 u50 50) u57 57),Z4746⟩,⟨⟨(R u32 Z1432 32),(R Z6315 u13 13),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),(R Z7452 u13 13),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3182,Z4958⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5014,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6400,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2319 u13 13) u37 37),(R Z7702 u89 89),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,Z3260⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5438,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6755 u10 10) u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u48 Z2464 48),Z3620⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5736,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1970,(R (R Z7123 u7 7) u89 89),Z1970,Z1970⟩,Z2762,Z3880⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6138 u7 7) u37 37),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2165,(R (R (R Z7257 u10 10) u37 37) u74 74),Z2165,Z2165⟩,Z3028,Z4780⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5089,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1561 96),Z6544,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,Z7761,Z2342,Z2342⟩,Z3335⟩,⟨⟨Z590,Z5505,Z590,Z590⟩,⟨(R u51 Z1773 51),(R (R (R Z6907 u6 6) u10 10) u74 74),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u112 Z2484 112),Z3701⟩,⟨⟨Z926,Z5833,Z926,Z926⟩,⟨(R Z2024 u119 119),(R Z7165 u7 7),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u51 Z2794 51),Z4064⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6198 u10 10) u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2205,(R (R Z7276 u10 10) u74 74),Z2205,Z2205⟩,(R u116 Z3080 116),Z4903⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5213,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1608 96),(R Z6601 u37 37),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2378 112),Z3455⟩,⟨⟨(R Z666 u69 69),Z5583,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u116 Z1852 116),(R Z7004 u6 6),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u113 Z2556 113),Z3762⟩,⟨⟨(R u83 Z1018 83),(R Z5970 u13 13),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u112 Z2064 112),(R (R (R Z7193 u10 10) u13 13) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u113 Z2924 113),Z4720⟩,⟨⟨(R Z1385 u19 19),(R (R Z6229 u10 10) u74 74),(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2234,(R Z7401 u13 13),Z2234,Z2234⟩,Z3139,Z4922⟩⟩,⟨⟨⟨Z386,Z5259,Z386,Z386⟩,⟨(R u96 Z1650 96),Z6646,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2428 112),Z3514⟩,⟨⟨(R Z723 u74 74),Z5671,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1923 u69 69),(R (R Z7064 u7 7) u119 119),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u116 (R Z2676 u115 115) 116),Z3854⟩,⟨⟨Z1133,(R Z6066 u6 6),Z1133,Z1133⟩,⟨Z2115,(R (R (R Z7238 u10 10) u74 74) u89 89),Z2115,Z2115⟩,Z2984,Z4752⟩,⟨⟨(R u96 Z1446 96),(R Z6332 u13 13),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),(R (R Z7470 u13 13) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3193,Z4965⟩⟩⟩,⟨⟨⟨⟨Z161,Z5046,Z161,Z161⟩,⟨(R u32 Z1532 32),(R Z6506 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,(R (R Z7727 u89 89) u119 119),Z2329,Z2329⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z544,Z5442,Z544,Z544⟩,⟨Z1753,(R (R Z6835 u89 89) u119 119),Z1753,Z1753⟩,(R u112 Z2472 112),Z3637⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5748,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1974,(R Z7128 u7 7),Z1974,Z1974⟩,Z2771,Z3884⟩,⟨⟨(R u32 Z1219 32),(R Z6162 u7 7),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2176,(R (R Z7262 u10 10) u74 74),Z2176,Z2176⟩,Z3041,Z4800⟩⟩,⟨⟨⟨Z285,Z5182,Z285,Z285⟩,⟨(R u32 Z1575 32),Z6560,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2348,(R Z7771 u37 37),Z2348,Z2348⟩,Z3393⟩,⟨⟨(R Z614 u74 74),Z5534,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R (R Z6913 u6 6) u10 10) u74 74) u119 119),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u113 Z2508 113),Z3708⟩,⟨⟨(R Z932 u81 81),Z5858,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z2030,(R (R Z7178 u10 10) u74 74),Z2030,Z2030⟩,(R u51 Z2804 51),Z4088⟩,⟨⟨Z1311,(R (R (R Z6204 u10 10) u37 37) u74 74),Z1311,Z1311⟩,⟨Z2218,(R (R Z7286 u10 10) u74 74),Z2218,Z2218⟩,Z3101,Z4907⟩⟩,⟨⟨⟨Z336,Z5220,Z336,Z336⟩,⟨(R u32 Z1632 32),(R Z6612 u37 37),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2388 112),Z3462⟩,⟨⟨(R (R (R Z692 u6 6) u10 10) u13 13),Z5602,(R (R (R Z692 u6 6) u10 10) u13 13),(R (R (R Z692 u6 6) u10 10) u13 13)⟩,⟨(R u116 Z1860 116),(R (R (R (R Z7038 u7 7) u10 10) u13 13) u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u51 (R u49 Z2587 49) 51),Z3816⟩,⟨⟨(R u83 Z1023 83),(R Z6014 u119 119),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u112 Z2071 112),(R (R (R (R Z7198 u10 10) u13 13) u74 74) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u113 Z2936 113),Z4735⟩,⟨⟨(R u83 Z1404 83),(R Z6261 u37 37),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2238,(R (R Z7434 u13 13) u89 89),Z2238,Z2238⟩,Z3153,Z4927⟩⟩,⟨⟨⟨Z403,Z5314,Z403,Z403⟩,⟨(R u96 Z1654 96),(R Z6676 u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2432 112),Z3525⟩,⟨⟨(R Z749 u7 7),Z5704,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R (R Z1948 u6 6) u37 37),(R (R (R Z7078 u7 7) u13 13) u119 119),(R (R Z1948 u6 6) u37 37),(R (R Z1948 u6 6) u37 37)⟩,(R u113 Z2712 113),Z3861⟩,⟨⟨Z1139,(R Z6081 u6 6),Z1139,Z1139⟩,⟨Z2122,(R (R (R Z7243 u10 10) u74 74) u89 89),Z2122,Z2122⟩,Z2994,Z4763⟩,⟨⟨(R u96 Z1457 96),(R Z6344 u13 13),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),(R Z7527 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3205,Z4972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z4987,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1502,(R Z6372 u37 37),Z1502,Z1502⟩,⟨(R u112 Z2281 112),Z7538,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3211⟩,⟨⟨(R u65 Z450 65),Z5431,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6696 u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2437 112),Z3572⟩,⟨⟨Z771,Z5716,Z771,Z771⟩,⟨Z1956,(R (R Z7087 u7 7) u37 37),Z1956,Z1956⟩,Z2748,Z3868⟩,⟨⟨(R Z1144 u85 85),(R (R (R Z6102 u7 7) u10 10) u74 74),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2134,(R (R (R Z7249 u10 10) u37 37) u74 74),Z2134,Z2134⟩,Z2999,Z4771⟩⟩,⟨⟨⟨Z182,Z5063,Z182,Z182⟩,⟨(R u96 Z1548 96),(R Z6524 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,Z7738,Z2334,Z2334⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z557,Z5460,Z557,Z557⟩,⟨Z1759,(R (R (R Z6890 u6 6) u7 7) u89 89),Z1759,Z1759⟩,(R u112 Z2477 112),Z3654⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5785,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z2004,(R Z7140 u7 7),Z2004,Z2004⟩,Z2782,Z3984⟩,⟨⟨(R u96 Z1236 96),(R (R Z6178 u10 10) u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2186 u74 74),(R (R (R (R Z7268 u10 10) u37 37) u74 74) u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R Z3050 u115 115),Z4848⟩⟩,⟨⟨⟨Z290,Z5198,Z290,Z290⟩,⟨(R u96 Z1601 96),Z6574,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R Z7791 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3424⟩,⟨⟨Z648,Z5557,Z648,Z648⟩,⟨(R Z1839 u52 52),(R (R Z6951 u6 6) u37 37),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u116 (R u113 Z2549 113) 116),Z3735⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5869,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2041 48),(R (R (R Z7184 u10 10) u74 74) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2861 u52 52),Z4200⟩,⟨⟨(R Z1355 u89 89),(R (R Z6216 u10 10) u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2226,Z7311,Z2226,Z2226⟩,Z3121,Z4915⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5228,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1642 32),(R Z6625 u37 37),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2403 48),Z3491⟩,⟨⟨Z705,Z5636,Z705,Z705⟩,⟨Z1900,(R (R (R (R Z7045 u7 7) u10 10) u37 37) u74 74),Z1900,Z1900⟩,(R u116 Z2668 116),Z3828⟩,⟨⟨(R u116 Z1030 116),(R (R (R Z6034 u6 6) u10 10) u74 74),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2084,(R (R Z7206 u10 10) u74 74),Z2084,Z2084⟩,Z2962,Z4741⟩,⟨⟨(R u32 Z1426 32),(R (R Z6308 u13 13) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R (R Z7449 u13 13) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3158,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5002,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1515 u89 89),(R Z6388 u119 119),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2292,(R (R Z7693 u89 89) u119 119),Z2292,Z2292⟩,Z3234⟩,⟨⟨Z519,Z5435,Z519,Z519⟩,⟨Z1712,Z6712,Z1712,Z1712⟩,(R u48 Z2461 48),Z3614⟩,⟨⟨Z775,Z5728,Z775,Z775⟩,⟨Z1960,(R (R Z7118 u7 7) u89 89),Z1960,Z1960⟩,(R (R Z2756 u50 50) u53 53),Z3875⟩,⟨⟨Z1148,(R (R Z6112 u7 7) u13 13),Z1148,Z1148⟩,⟨(R Z2158 u10 10),(R (R Z7254 u10 10) u74 74),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3009,Z4777⟩⟩,⟨⟨⟨Z187,Z5070,Z187,Z187⟩,⟨(R u96 Z1558 96),(R Z6540 u37 37),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,(R Z7743 u37 37),Z2339,Z2339⟩,Z3328⟩,⟨⟨(R Z563 u67 67),Z5480,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1763,(R (R Z6898 u6 6) u7 7),Z1763,Z1763⟩,(R u112 Z2481 112),Z3684⟩,⟨⟨Z920,Z5816,Z920,Z920⟩,⟨Z2016,(R (R Z7154 u7 7) u119 119),Z2016,Z2016⟩,Z2786,Z4052⟩,⟨⟨(R u96 Z1244 96),(R (R Z6193 u10 10) u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2192,(R (R Z7273 u10 10) u74 74),Z2192,Z2192⟩,Z3075,Z4875⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5209,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1605 96),Z6592,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R Z7828 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3451⟩,⟨⟨Z657,Z5579,Z657,Z657⟩,⟨(R u116 Z1847 116),(R Z6998 u6 6),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u113 Z2553 113),Z3759⟩,⟨⟨(R (R Z1014 u19 19) u52 52),(R (R Z5962 u10 10) u74 74),(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R u48 Z2050 48),(R (R (R Z7188 u10 10) u13 13) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u116 Z2879 116),Z4228⟩,⟨⟨(R Z1359 u74 74),(R (R Z6224 u10 10) u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2231,(R Z7366 u119 119),Z2231,Z2231⟩,Z3133,Z4919⟩⟩,⟨⟨⟨(R Z379 u6 6),Z5240,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1647 96),(R Z6638 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2407 48),Z3509⟩,⟨⟨(R Z719 u74 74),Z5652,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1919 u69 69),(R (R (R Z7050 u7 7) u10 10) u74 74),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u116 Z2673 116),Z3842⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z6048 u6 6),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7211 u10 10) u74 74) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2973,Z4749⟩,⟨⟨(R u96 Z1440 96),(R (R Z6318 u13 13) u37 37),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),(R Z7454 u13 13),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3184,Z4959⟩⟩⟩,⟨⟨⟨⟨Z141,Z5019,Z141,Z141⟩,⟨Z1519,(R Z6494 u89 89),Z1519,Z1519⟩,⟨Z2326,(R Z7703 u89 89),Z2326,Z2326⟩,(R Z3261 u119 119)⟩,⟨⟨Z539,Z5439,Z539,Z539⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6757 u10 10) u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u48 Z2467 48),Z3632⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5737,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1971,(R (R (R Z7124 u7 7) u89 89) u119 119),Z1971,Z1971⟩,Z2764,Z3881⟩,⟨⟨(R u32 Z1206 32),(R Z6142 u7 7),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2167,(R (R Z7258 u10 10) u74 74),Z2167,Z2167⟩,Z3031,Z4782⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5128,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1570,Z6552,Z1570,Z1570⟩,⟨Z2343,(R Z7764 u119 119),Z2343,Z2343⟩,Z3337⟩,⟨⟨(R Z591 u10 10),Z5507,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z6908 u6 6) u10 10) u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u112 Z2485 112),Z3703⟩,⟨⟨Z927,Z5837,Z927,Z927⟩,⟨Z2025,(R (R Z7167 u7 7) u119 119),Z2025,Z2025⟩,Z2795,Z4068⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z6201 u10 10) u37 37) u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2210,(R (R Z7277 u10 10) u74 74),Z2210,Z2210⟩,Z3081,Z4904⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5215,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1627 32),(R Z6602 u37 37),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2385 112),Z3456⟩,⟨⟨(R Z668 u69 69),Z5586,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u116 Z1854 116),(R Z7007 u6 6),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u113 Z2557 113),Z3763⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),(R Z5998 u37 37),(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨(R u112 Z2065 112),(R (R (R (R Z7194 u10 10) u13 13) u37 37) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2927 113),Z4732⟩,⟨⟨(R u83 Z1394 83),(R (R Z6230 u10 10) u74 74),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2235,(R Z7402 u13 13),Z2235,Z2235⟩,Z3141,Z4923⟩⟩,⟨⟨⟨Z391,Z5261,Z391,Z391⟩,⟨(R u96 Z1651 96),Z6648,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2429 112),Z3515⟩,⟨⟨Z724,Z5679,Z724,Z724⟩,⟨Z1924,(R (R Z7068 u7 7) u13 13),Z1924,Z1924⟩,(R u116 (R Z2677 u115 115) 116),Z3858⟩,⟨⟨Z1134,(R (R Z6070 u6 6) u37 37),Z1134,Z1134⟩,⟨Z2116,(R (R (R Z7239 u10 10) u74 74) u89 89),Z2116,Z2116⟩,Z2988,Z4758⟩,⟨⟨(R u96 Z1450 96),(R (R Z6336 u13 13) u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),(R (R Z7483 u13 13) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3194,Z4966⟩⟩⟩,⟨⟨⟨⟨Z178,Z5053,Z178,Z178⟩,⟨(R u32 Z1534 32),(R Z6508 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,(R (R Z7728 u89 89) u119 119),Z2330,Z2330⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z545,Z5453,Z545,Z545⟩,⟨Z1755,(R Z6874 u119 119),Z1755,Z1755⟩,(R u112 Z2473 112),Z3639⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5749,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1975,(R Z7130 u7 7),Z1975,Z1975⟩,Z2774,Z3885⟩,⟨⟨(R u32 Z1221 32),(R (R Z6170 u10 10) u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2179,(R (R Z7263 u10 10) u74 74),Z2179,Z2179⟩,Z3044,Z4806⟩⟩,⟨⟨⟨Z286,Z5189,Z286,Z286⟩,⟨(R u32 Z1576 32),Z6564,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),Z7777,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3394⟩,⟨⟨Z616,Z5537,Z616,Z616⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z6916 u6 6) u10 10) u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u113 Z2509 113),Z3710⟩,⟨⟨(R Z933 u81 81),Z5859,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u48 Z2032 48),(R (R Z7179 u10 10) u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u51 Z2805 51),Z4100⟩,⟨⟨Z1316,(R (R Z6205 u10 10) u74 74),Z1316,Z1316⟩,⟨Z2219,(R (R (R Z7287 u10 10) u74 74) u119 119),Z2219,Z2219⟩,Z3105,Z4908⟩⟩,⟨⟨⟨Z346,Z5222,Z346,Z346⟩,⟨(R u32 Z1634 32),(R (R Z6613 u37 37) u119 119),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u112 Z2389 112),Z3463⟩,⟨⟨(R (R (R Z693 u6 6) u10 10) u13 13),Z5607,(R (R (R Z693 u6 6) u10 10) u13 13),(R (R (R Z693 u6 6) u10 10) u13 13)⟩,⟨(R u116 Z1863 116),(R (R (R Z7039 u7 7) u10 10) u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u51 (R u49 Z2589 49) 51),Z3817⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z6020,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨(R u112 Z2073 112),(R (R (R Z7199 u10 10) u13 13) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2942 u89 89),Z4736⟩,⟨⟨Z1405,Z6276,Z1405,Z1405⟩,⟨Z2239,(R (R Z7435 u13 13) u89 89),Z2239,Z2239⟩,Z3154,Z4928⟩⟩,⟨⟨⟨Z404,Z5362,Z404,Z404⟩,⟨(R u96 Z1655 96),Z6680,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2433 112),Z3553⟩,⟨⟨Z761,Z5706,Z761,Z761⟩,⟨Z1951,(R (R Z7080 u7 7) u13 13),Z1951,Z1951⟩,(R u113 Z2713 113),Z3862⟩,⟨⟨Z1140,(R Z6084 u6 6),Z1140,Z1140⟩,⟨Z2128,(R (R (R (R Z7244 u10 10) u74 74) u89 89) u119 119),Z2128,Z2128⟩,Z2995,Z4765⟩,⟨⟨(R u96 Z1458 96),(R Z6348 u13 13),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),(R Z7531 u37 37),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3206,Z4980⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21549 ok21549)
