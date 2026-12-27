import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s25570 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3309941) (lf 548875) (lf 548875)) (node (lf 16174686381) (lf 6641611576436974796824) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 7600869301964008489006) (lf 16174948497) (lf 16174948497)) (node (lf 138554908508340) (lf 107762474844186) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 9346855575561) (lf 1143997876692082712) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 7822176177757792567324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 7896161326730020814902) (lf 16711885015) (lf 16711885015)) (node (lf 139105067180221) (lf 115461874925636) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 120409073885339) (lf 1117005965339246659) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 7822194193255813709854) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 7231871349203642138632) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 129756465823826) (lf 3293463) (lf 3293463))) (node (node (lf 26940786647049) (lf 7822230214356251344912) (lf 26940786647049) (lf 26940786647049)) (node (lf 14631403723) (lf 7822338313941447966760) (lf 14631403723) (lf 14631403723)) (node (lf 68727060930605) (lf 129751768203276) (lf 68727060930605) (lf 68727060930605)) (lf 3293509))) (node (node (node (lf 10268844169) (lf 3277179) (lf 10268844169) (lf 10268844169)) (node (lf 33538661834789) (lf 9371756720948718764056) (lf 33538661834789) (lf 33538661834789)) (node (lf 5704933445) (lf 9298086850338686091310) (lf 5704933445) (lf 5704933445)) (node (lf 17114783959) (lf 1343524) (lf 17114783959) (lf 17114783959))) (node (node (lf 5704491033) (lf 774711499381112872) (lf 5704491033) (lf 5704491033)) (node (lf 12416622761) (lf 6862999529118679597084) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357895706) (lf 9371900862525073948744) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544365527102) (lf 129755928952906) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 990895282651873420) (lf 6198790635077291409424) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564857) (lf 7822320294045380313118) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 107761266884616) (lf 778329) (lf 778329)) (lf 3359007)) (node (node (lf 8560118009301034107016) (lf 9298113855443775946768) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 112713566560397) (lf 9371909852132142661672) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 97866064740366) (lf 69826572574799) (lf 69826572574799)) (lf 3359055))) (node (node (node (lf 15944059559947) (lf 3539327) (lf 15944059559947) (lf 15944059559947)) (node (lf 9002857885867424759972) (lf 9371846792941266337816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 7379535397975390371892) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 97867675353126) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118208171548823) (lf 981879282807103532) (lf 118208171548823) (lf 118208171548823)) (node (lf 138001260109979) (lf 7822320292945868685340) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407790235) (lf 9372081013107238862932) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 135255768875116) (lf 3219847) (lf 3219847))) (node (node (lf 999886538786652302) (lf 6641530507245635469328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747322053) (lf 9371720700947792756776) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023663) (lf 8559928838321111941132) (lf 2023663) (lf 2023663)) (lf 3326247)) (node (node (lf 846773498580074636) (lf 6198817661073102192664) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967755) (lf 7822230229749414133804) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 84672461881366) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 918828892453732493) (lf 756688304778575896) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93696104730989123407855638) (lf 9372026936926361485336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068054) (lf 7896134304032744914996) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204578660539) (lf 111061815083046) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119309428007049) (lf 981883680853614644) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107373) (lf 9371927859933582409756) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 82472499068936) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 111063828348996) (lf 3293453) (lf 3293453))) (node (node (lf 98967590600869) (lf 8855193839290336739344) (lf 98967590600869) (lf 98967590600869)) (node (lf 1044953874766045320) (lf 7379517376979811090472) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136905372803273) (lf 107761535320076) (lf 136905372803273) (lf 136905372803273)) (lf 3506487)) (node (node (lf 8781505959783715618958) (lf 7600815246673852039192) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465169) (lf 7896107278036934131756) (lf 5436465169) (lf 5436465169)) (node (lf 1085497268139327664) (lf 97866601611286) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3309929)))) (node (node (node (node (lf 1613961) (lf 3252619) (lf 1613961) (lf 1613961)) (node (lf 8855234388183685070992) (lf 7527055291976643887128) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1522266157712302146) (lf 7527091332868290822190) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827109511223) (lf 130852219371546) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10035389073414974177288) (lf 837755297094647836) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3825655849) (lf 6420241642551826022428) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 9372026953419035902006) (lf 14564368537) (lf 14564368537)) (node (lf 139104664395965) (lf 135253084520516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 981886983952629915) (lf 1117009263874179107) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325103) (lf 6715425577628246376478) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 1114120) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 130857453863016) (lf 3424537) (lf 3424537))) (node (node (lf 89464347826477860678565896) (lf 9297978747454954586128) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 42336231399437) (lf 7822347321140702724136) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749316948012) (lf 137448349712396) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3490121))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 7852171315) (lf 7822239225953552613400) (lf 7852171315) (lf 7852171315)) (node (lf 134704738771155) (lf 8855392014166615818286) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371592886) (lf 137449960325156) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 151738242007064) (lf 1080956277062393896) (lf 151738242007064) (lf 151738242007064)) (node (lf 16711622825) (lf 7822230220953321111580) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139083) (lf 7896161339924160348238) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578889919) (lf 137452510462026) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10551960982613777399830) (lf 6715299469142098378768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1515697) (lf 7896161313535881281566) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 115457848393736) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 59926403915789) (lf 6198808653873847435288) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 6641611587432091074604) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 127552879132686) (lf 69826438094895) (lf 69826438094895)) (lf 3195219))) (node (node (node (lf 42334217707533) (lf 711647908310794256) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925860) (lf 8855364980474223640600) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426781003799) (lf 7527172400960118521908) (lf 65426781003799) (lf 65426781003799)) (node (lf 1121531562716496056) (lf 115459861659686) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 117658348617879) (lf 1135001672419401772) (lf 117658348617879) (lf 117658348617879)) (node (lf 1126004373065261210) (lf 9371846795140289593372) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224362949183415074970) (lf 76974940848136) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 137454926381166) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 7895909104260166680592) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 7527055300772736909352) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 82472767504396) (lf 1908841) (lf 1908841)) (lf 3457325)) (node (node (lf 8707709976289488437388) (lf 7600770210677578252312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439694991) (lf 9150395803058917769260) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488242360368) (lf 90170020102166) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3473761))) (node (node (node (lf 43433863553039) (lf 837753098071392280) (lf 43433863553039) (lf 43433863553039)) (node (lf 101717107859607) (lf 6641539521041959993372) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 9150539922645040398388) (lf 5973401685) (lf 5973401685)) (node (lf 139654822838458) (lf 8781596026274342125606) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 972878684850667656) (lf 1144013269854871604) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058205) (lf 6420223629252828135454) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 6051225685288554807304) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 134153572876356) (lf 3440913) (lf 3440913))) (node (node (lf 1324087979945549858) (lf 7379472327789397770256) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 43435877294091) (lf 8855256902879259574312) (lf 43435877294091) (lf 43435877294091)) (node (lf 1117024664621220008) (lf 127552744914956) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3350935)) (node (node (lf 3288719377) (lf 9297915701458217795608) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 8855355984270085161004) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 9076680872263355498518) (lf 66528305913909) (lf 66528305913909)) (lf 3211631)))) (node (node (node (node (lf 107763146522760) (lf 3375481) (lf 107763146522760) (lf 107763146522760)) (node (lf 1378133375436873762) (lf 8855220865286147522584) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 119861130461395) (lf 7527172397661583638574) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684415537923153974) (lf 115459056353306) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 97316511015053) (lf 1116978477548462108) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639449) (lf 6641611578635998052380) (lf 3825639449) (lf 3825639449)) (node (lf 9150562459341049888920) (lf 9371864833728054919240) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1139548161054572732) (lf 1900648) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1946378253) (lf 1117024657037197379) (lf 1946378253) (lf 1946378253)) (node (lf 12819292319) (lf 7896017198347805163550) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 129751499767816) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 130857722298476) (lf 3244315) (lf 3244315))) (node (node (lf 97318121824393) (lf 7896107262643771342864) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114947140) (lf 9371873823335123632168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 7748308128972945932302) (lf 139104127393965) (lf 139104127393965)) (lf 3260747))) (node (node (node (lf 900812294652559497) (lf 3506557) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 101716973740197) (lf 9371765728147973521432) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 9371909855430677545006) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872496543863466164312) (lf 8781532974780047196196) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 30238650343447) (lf 810742495423397932) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 7822239228152575868956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003676356819) (lf 9298239990318203011150) (lf 138003676356819) (lf 138003676356819)) (node (lf 1148555360443678942) (lf 135254024044626) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 105014032031895) (lf 7822104113566684741648) (lf 105014032031895) (lf 105014032031895)) (node (lf 680003) (lf 9298239963929923944478) (lf 680003) (lf 680003)) (node (lf 1810641) (lf 134149546344456) (lf 1810641) (lf 1810641)) (lf 3227941)) (node (node (lf 90673421238059478307602444) (lf 6715317487938654404632) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 7600842279266732589100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194319) (lf 97866064740366) (lf 16175194319) (lf 16175194319)) (lf 3342675))) (node (node (node (lf 9887797121271134789642) (lf 783705503086960656) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 65425170161715) (lf 8855392002071987912728) (lf 65425170161715) (lf 65425170161715)) (node (lf 119311441748119) (lf 8043681235024925491252) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979451) (lf 137450094542886) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1253401) (lf 1080959575597105187) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9298086840443081441308) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 6124958618387998687240) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 111062620389426) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 7822131135164449013776) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098593320968) (lf 9371729708147047514152) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66527500509225) (lf 90169349013516) (lf 66527500509225) (lf 66527500509225)) (lf 3522863)) (node (node (lf 11142112670088899641358) (lf 9297870665461944008728) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 999913480378728590) (lf 7527091331768779194412) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057856721) (lf 107762206408726) (lf 132507057856721) (lf 132507057856721)) (lf 3162467))) (node (node (node (lf 113810124972175) (lf 954846689523687448) (lf 113810124972175) (lf 113810124972175)) (node (lf 100617327796375) (lf 7895918118056491204636) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 9298059833138968330294) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084797) (lf 111062620389426) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 50029859676187) (lf 1117002666804314147) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091037) (lf 7822176178857304195102) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 8559982879317617229832) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 115462277578826) (lf 3178773) (lf 3178773))) (node (node (lf 12282355879) (lf 7379481334988652527632) (lf 12282355879) (lf 12282355879)) (node (lf 58829979607051) (lf 7527172394363048755240) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255299691) (lf 135249326424076) (lf 8255299691) (lf 8255299691)) (lf 3473729)) (node (node (lf 7583703081) (lf 6715389545532692463640) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 8043735273822407524396) (lf 14027448521) (lf 14027448521)) (node (lf 1675407238955171892) (lf 134150485868566) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3408241)))) (node (node (node (node (lf 40134926016521) (lf 3506553) (lf 40134926016521) (lf 40134926016521)) (node (lf 12483723443) (lf 7527082313574408159256) (lf 12483723443) (lf 12483723443)) (node (lf 1744981) (lf 9371846805035894243374) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 7231871364596804927524) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 936845489248256140) (lf 783713199668355102) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12416639157) (lf 7895990175650529263644) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 9371873840927309676616) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243729007) (lf 2015350) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 121508719730843) (lf 1135043453861691459) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325151) (lf 7822239229252087496734) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 137448081276936) (lf 17114587343) (lf 17114587343)) (node (lf 3440925) (lf 135256305746036) (lf 3440925) (lf 3440925))) (node (node (lf 8560118009301034123428) (lf 7822347307946563190800) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323595) (lf 9298113868637915480104) (lf 130306155323595) (lf 130306155323595)) (node (lf 138554371571884) (lf 9076491716680959082510) (lf 138554371571884) (lf 138554371571884)) (lf 3391821))) (node (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (node (lf 134702322573477) (lf 7822320290746845429784) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854716114) (lf 7379517383576880857140) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775554777) (lf 127554355527716) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1252047977422454807) (lf 918828887084204067) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 138001394393243) (lf 9371765730346996776988) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003676356763) (lf 9371909876321398472788) (lf 138003676356763) (lf 138003676356763)) (node (lf 1148553160883421374) (lf 135255500439656) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 105014031999119) (lf 9371630615761105649680) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953868503918762827842) (lf 7379472340983537303592) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 194620672196642) (lf 9003083039456151584776) (lf 194620672196642) (lf 194620672196642)) (lf 3162407)) (node (node (lf 103915460010125) (lf 7895909108658213191704) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879407095882) (lf 6862999537914772619308) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 132507191861423) (lf 129751902421006) (lf 132507191861423) (lf 132507191861423)) (lf 3391835))) (node (node (node (lf 112711552868493) (lf 954842291477438480) (lf 112711552868493) (lf 112711552868493)) (node (lf 65425170161703) (lf 9298122867041077215256) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116164759) (lf 7896125296833490157620) (lf 135804116164759) (lf 135804116164759)) (node (lf 13946297033705294348346) (lf 7748515307749944885286) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 5973155865) (lf 837768491234181172) (lf 5973155865) (lf 5973155865)) (node (lf 4094009373) (lf 9371900838335818137628) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 6051207670890045292552) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 134152364916786) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 7527028265980833103888) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874766045380) (lf 7600869298665473605672) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16712081641) (lf 7231871351402665394188) (lf 16712081641) (lf 16712081641)) (lf 3309875)) (node (node (lf 105015105872015) (lf 6641584554839210524696) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 7822257251347178405932) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 129752439291926) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3309923))) (node (node (node (lf 113260302041231) (lf 1080947480969371672) (lf 113260302041231) (lf 113260302041231)) (node (lf 7010591510958326464662) (lf 6641584557038233780252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 7822347328837284118582) (lf 5973286937) (lf 5973286937)) (node (lf 14020088509751603462204) (lf 135251876560946) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10404369013426366930954) (lf 1117004865827602499) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341883) (lf 6420241643651337650206) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 90169080578056) (lf 6376087631) (lf 6376087631)) (node (lf 3326229) (lf 134153975529546) (lf 3326229) (lf 3326229))) (node (node (lf 31338833174565) (lf 9371729694952907980816) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416455883) (lf 8855337967672552390696) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792478797) (lf 9002812825677532119052) (lf 68726792478797) (lf 68726792478797)) (lf 3178821)) (node (node (lf 11879702673) (lf 7600833261072361553944) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 9371909854331165917228) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 90170288537626) (lf 139104664330421) (lf 139104664330421)) (lf 3506545))))) (node (node (node (node (node (lf 141841429446666) (lf 3342709) (lf 141841429446666) (lf 141841429446666)) (node (lf 11879653521) (lf 6715398552731947221016) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 7822230230848925761582) (lf 1728595) (lf 1728595)) (node (lf 1135043461982617780) (lf 1261594) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 26939175854093) (lf 711654507528044572) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653868811560468630) (lf 7895963154052764991516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 8855392018564662329398) (lf 14564384921) (lf 14564384921)) (node (lf 139105067049149) (lf 127556503011396) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 120409073901723) (lf 1144027563506122787) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 7822203200455068467230) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 91268592222216) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 134154512400466) (lf 3326231) (lf 3326231))) (node (node (lf 57727112224777) (lf 9371756716550672252944) (lf 57727112224777) (lf 57727112224777)) (node (lf 14631420107) (lf 7896125290236420390952) (lf 14631420107) (lf 14631420107)) (node (lf 62129722466349) (lf 130851279847436) (lf 62129722466349) (lf 62129722466349)) (lf 3342661))) (node (node (node (lf 11342585993) (lf 3309947) (lf 11342585993) (lf 11342585993)) (node (lf 4094074931) (lf 7379517368183718068248) (lf 4094074931) (lf 4094074931)) (node (lf 7852433491) (lf 9371873826633658515502) (lf 7852433491) (lf 7852433491)) (node (lf 17114783927) (lf 111061680865316) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704687641) (lf 810740296400142376) (lf 5704687641) (lf 5704687641)) (node (lf 12416622745) (lf 7379508363183486566428) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 9371909869724328706120) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093884494345342271550) (lf 130855440597066) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 120958896808076) (lf 6346364587667236257808) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564849) (lf 7600977379558972555294) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 8560172030501967134728) (lf 761945) (lf 761945)) (lf 3408159)) (node (node (lf 1417261) (lf 9371900831738748370960) (lf 1417261) (lf 1417261)) (node (lf 130306960629963) (lf 9298239969427482083368) (lf 130306960629963) (lf 130306960629963)) (node (lf 69826572574767) (lf 107761669537806) (lf 69826572574767) (lf 69826572574767)) (lf 3457359))) (node (node (node (lf 42332338626571) (lf 684626310546522128) (lf 42332338626571) (lf 42332338626571)) (node (lf 1098981675520925874) (lf 9371864807339775852568) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426915254355) (lf 7527109350565335220276) (lf 65426915254355) (lf 65426915254355)) (node (lf 1121531563521933528) (lf 107763280150566) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 118209782161559) (lf 1080958476085461027) (lf 118209782161559) (lf 118209782161559)) (node (lf 855787295844221082) (lf 7896107269240841109532) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9224371956933029675210) (lf 9372081014206750490710) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 137454792163436) (lf 3227907) (lf 3227907))) (node (node (lf 999903581552459926) (lf 7379400270195359711248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14295834821) (lf 6641611585233067819048) (lf 14295834821) (lf 14295834821)) (node (lf 1958055) (lf 9076437672385918910476) (lf 1958055) (lf 1958055)) (lf 3424553)) (node (node (lf 1062946280693858444) (lf 6420178589958019465240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858300559) (lf 7896017206044386557996) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 7231817313704694988822) (lf 62129856946281) (lf 62129856946281)) (lf 3375457))) (node (node (node (lf 1171471) (lf 774702703288090648) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 9372080980121890029592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568621101206) (lf 9371873829932193398836) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139654890217690) (lf 115459861659686) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 101165338640520) (lf 1080962874132160564) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685107357) (lf 9298239962830412316700) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 7748308125674411048968) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 115461874925636) (lf 3326221) (lf 3326221))) (node (node (lf 1368103) (lf 9297915697060171284496) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7527091329569755938856) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 1146892) (lf 136905372803241) (lf 136905372803241)) (lf 3522871)) (node (node (lf 1450033) (lf 7822176175558769311768) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 9371846803936382615596) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 107762206408726) (lf 2007157) (lf 2007157)) (lf 3342697)))) (node (node (node (node (lf 1351821) (lf 3277175) (lf 1351821) (lf 1351821)) (node (lf 1466419) (lf 7600842268271616311320) (lf 1466419) (lf 1466419)) (node (lf 1522266157846519874) (lf 7822239238048180518958) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 66528440148023) (lf 134150754304026) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10035389090457605750796) (lf 918820090991370268) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825655833) (lf 6641602571436743295004) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 9372080996614564446262) (lf 16711885001) (lf 16711885001)) (node (lf 139104127525053) (lf 137452107808836) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 119859250954395) (lf 1144030862041055299) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325087) (lf 6862999530218191224862) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 111059801817096) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 134155988795496) (lf 3473689) (lf 3473689))) (node (node (lf 97318121824421) (lf 9371765723749927010320) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710733) (lf 7896134297435675148328) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845393964) (lf 82472901722126) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539273))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639461) (lf 7896026202248525037592) (lf 3825639461) (lf 3825639461)) (node (lf 121510330785989) (lf 9298113871936450363438) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 97867541135396) (lf 2039929) (lf 2039929))) (node (node (lf 151738242203672) (lf 1116985074618007587) (lf 151738242203672) (lf 151738242203672)) (node (lf 16711622809) (lf 8043591149838238384156) (lf 16711622809) (lf 16711622809)) (node (lf 121510733373595) (lf 8855392031758801862734) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578824415) (lf 127557442535506) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10551960982613777399822) (lf 7379382255796850196496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 104466222612656) (lf 8855392005370522796062) (lf 104466222612656) (lf 104466222612656)) (node (lf 1827033) (lf 127552476479496) (lf 1827033) (lf 1827033)) (lf 3522847)) (node (node (lf 11068316686594672459788) (lf 6346382606463792283672) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130306960629957) (lf 6715398563727063498796) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666798638) (lf 130851414065166) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3227987))) (node (node (node (lf 42334217805837) (lf 756683904920084496) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 9298086838244058185752) (lf 1499191) (lf 1499191)) (node (lf 12617996333166656897046) (lf 7600959377255090946100) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1121530463204868280) (lf 127554489745446) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 963870386419859607) (lf 1144008871808360492) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548349) (lf 7822347314543632957468) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 76974940848136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 137455329034356) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 8855139796094808195088) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 7822203205952626606120) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 8559964867118130970636) (lf 66528037642313) (lf 66528037642313)) (lf 3506477)) (node (node (lf 1433647) (lf 7822131139562495524888) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 9297969755648862617644) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577312604388730732592) (lf 9076536757075279380502) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3490145))) (node (node (node (lf 25840603750411) (lf 900803493190197272) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015642841255) (lf 6715326497336932417564) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401673) (lf 9371900851529957670964) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 9002956955159259398182) (lf 2072701) (lf 2072701))) (node (node (lf 118759605084296) (lf 954863182198259747) (lf 118759605084296) (lf 118759605084296)) (node (lf 16980091061) (lf 6715371534432717832222) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 6125012661583527231496) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 135253084520516) (lf 3457297) (lf 3457297))) (node (node (lf 1324087980348203042) (lf 7527046280379342618640) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829979623499) (lf 9297978760649094119464) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449976939) (lf 129751768203276) (lf 7449976939) (lf 7449976939)) (lf 3375425)) (node (node (lf 7583703087) (lf 9371702677753190219800) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 9371864818334892130348) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 111060741341206) (lf 68727329169461) (lf 68727329169461)) (lf 3244399)))) (node (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 102816619602099) (lf 9371729699350954491928) (lf 102816619602099) (lf 102816619602099)) (node (lf 14363033811) (lf 7600959373956556062766) (lf 14363033811) (lf 14363033811)) (node (lf 1684412239320891446) (lf 127553684439066) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 114908697059469) (lf 1134992876326379548) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825541145) (lf 7379481341585722294300) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 7822347338732888768584) (lf 1794139) (lf 1794139)) (node (lf 1139548160517701820) (lf 1933420) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 4093878285) (lf 1135039055815114787) (lf 4093878285) (lf 4093878285)) (node (lf 17114325175) (lf 8043591150937750011934) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 130851011411976) (lf 14967038159) (lf 14967038159)) (node (lf 3293467) (lf 137454792163436) (lf 3293467) (lf 3293467))) (node (node (lf 101716168335497) (lf 8855337954478412857360) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947084) (lf 7896161319033439420456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554573168844) (lf 6125012664882062114830) (lf 138554573168844) (lf 138554573168844)) (lf 3293515))) (node (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025331) (lf 7379535382582227583000) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206597) (lf 9298239972726016966702) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872496543862660726840) (lf 9224254832549881741348) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 47830836387863) (lf 819749694678155308) (lf 47830836387863) (lf 47830836387863)) (node (lf 11585104751533025091610) (lf 7896026204447548293148) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122610245066907) (lf 9372081009808703979598) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555360443678910) (lf 137453047332946) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 122606218076311) (lf 7895891089861657165840) (lf 122606218076311) (lf 122606218076311)) (node (lf 1613893) (lf 9372026940224896368670) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 135249057988616) (lf 1777873) (lf 1777873)) (lf 3260709)) (node (node (lf 97318390243469) (lf 7379400274593406222360) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 7822203208151649861676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194287) (lf 111060204470286) (lf 16175194287) (lf 16175194287)) (lf 3359063))) (node (node (node (lf 10537279629) (lf 810727102260609040) (lf 10537279629) (lf 10537279629)) (node (lf 30239992635415) (lf 9298113859841822457880) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 9371846808334429126708) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243499579) (lf 7231925408891845099558) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1677910025) (lf 1116988373153112110) (lf 1677910025) (lf 1677910025)) (node (lf 8389107771) (lf 7896161312436369653788) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 78074452492296) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 115460666966066) (lf 3482023) (lf 3482023))) (node (node (lf 1315075283132653602) (lf 6420223621556246741008) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 99135754527527676485861384) (lf 6715425583125804515368) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361844068098088) (lf 6567779557548658819084) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162419)) (node (node (lf 11142328850567662002190) (lf 9371657641756916432920) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1071971074416656526) (lf 7822239236948668891180) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507057856689) (lf 1228822) (lf 132507057856689) (lf 132507057856689)) (lf 3195235))) (node (node (node (lf 113811198713999) (lf 954846689523949592) (lf 113811198713999) (lf 113811198713999)) (node (lf 135801968418983) (lf 8855148809891132719132) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901717) (lf 9371846809433940754486) (lf 8120901717) (lf 8120901717)) (node (lf 14020088513050675347548) (lf 129754318340146) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 50031738724379) (lf 1117002666804314179) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 7895963155152276619294) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 90169080578056) (lf 16980353181) (lf 16980353181)) (node (lf 3195157) (lf 127556905664586) (lf 3195157) (lf 3195157))) (node (node (lf 100067236446375) (lf 7527055287578597376016) (lf 100067236446375) (lf 100067236446375)) (node (lf 99740291179273090748661770) (lf 7600959370658021179432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 137448349712396) (lf 7449960523) (lf 7449960523)) (lf 3506497)) (node (node (lf 7583703057) (lf 6862963498122637312024) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 9150539918246993887276) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 137449020801046) (lf 139104933028053) (lf 139104933028053)) (lf 3441009)))) (node (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 12483739827) (lf 7600869289869380583448) (lf 12483739827) (lf 12483739827)) (node (lf 5973385299) (lf 7822338317239982850094) (lf 5973385299) (lf 5973385299)) (node (lf 16712130775) (lf 91270471270436) (lf 16712130775) (lf 16712130775))) (node (node (lf 936845489248256136) (lf 810734798842003486) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416639145) (lf 8855220867485170778140) (lf 12416639145) (lf 12416639145)) (node (lf 67626072629275) (lf 7896161336625625464904) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243663455) (lf 2048122) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 103364630364300) (lf 1144050653250650179) (lf 103364630364300) (lf 103364630364300)) (node (lf 466993) (lf 8855256897381701435422) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 97865662087176) (lf 14966972575) (lf 14966972575)) (lf 3473693)) (node (node (lf 8560081976655523119240) (lf 9298086833846011674640) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724082829) (lf 9371900844932887904296) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399170220) (lf 90169483231246) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3457357))) (node (node (node (lf 5033287691) (lf 3441023) (lf 5033287691) (lf 5033287691)) (node (lf 134702591025317) (lf 7896107267041817853976) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109380) (lf 7527091336166825705524) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775456473) (lf 129753378816036) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1252047979033067543) (lf 918828887084392492) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 105015911276699) (lf 7379535384781250838556) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003407855819) (lf 8855419056655101018196) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162371) (lf 137454523727976) (lf 3162371) (lf 3162371))) (node (node (lf 122606218043535) (lf 5829873768000938803216) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459208065542299714) (lf 7527046293573482151976) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1958121) (lf 6124958620587021942796) (lf 1958121) (lf 1958121)) (lf 3211559)) (node (node (lf 130304812884133) (lf 8855139800492854706200) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322848423588720623630) (lf 7379508371979579588652) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114718415) (lf 130851414065166) (lf 17114718415) (lf 17114718415)) (lf 3473755))) (node (node (node (lf 11611119757) (lf 1116971880478433296) (lf 11611119757) (lf 11611119757)) (node (lf 65424633159703) (lf 9371909843336049639448) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068439) (lf 8043699249423435006004) (lf 135804653068439) (lf 135804653068439)) (node (lf 13946306040904549089338) (lf 8560172046994641551398) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10330573028832560988168) (lf 900818886352986164) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389107757) (lf 8855401011470265925660) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 6124994647185017716744) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 135251876560946) (lf 3293449) (lf 3293449))) (node (node (lf 11611218085) (lf 7600815242275805528080) (lf 11611218085) (lf 11611218085)) (node (lf 972891882211803272) (lf 7822230227550390878248) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175145129) (lf 91268860657676) (lf 16175145129) (lf 16175145129)) (lf 3326259)) (node (node (lf 855780697969049742) (lf 6715371531134182948888) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465229) (lf 7527172396562072010796) (lf 5436465229) (lf 5436465229)) (node (lf 1085498367919587504) (lf 130851950936086) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3342691))) (node (node (node (lf 113261375783055) (lf 1116976278524944408) (lf 113261375783055) (lf 113261375783055)) (node (lf 9076653869361651925158) (lf 6715371533333206204444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 8855364996966898057270) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245805) (lf 137450899849266) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10404369013426501148682) (lf 1135019264605519907) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228309039) (lf 6641602572536254922782) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 7748371176069194350600) (lf 8523604059) (lf 8523604059)) (node (lf 3162391) (lf 135253487173706) (lf 3162391) (lf 3162391))) (node (node (lf 22542605918217) (lf 6715425569931664982032) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860593524939) (lf 9298059825442386935848) (lf 119860593524939) (lf 119860593524939)) (node (lf 68726792478765) (lf 111060070252556) (lf 68726792478765) (lf 68726792478765)) (lf 3195205)) (node (node (lf 16174686383) (lf 7822194189957278826520) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 9298276000423524368428) (lf 14027432081) (lf 14027432081)) (node (lf 138555110105300) (lf 7748371185964799000602) (lf 138555110105300) (lf 138555110105300)) (lf 3539313))))) (node (node (node (node (node (lf 1155209) (lf 3162487) (lf 1155209) (lf 1155209)) (node (lf 16174686377) (lf 6862972505321892069400) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 9371756733043346669614) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 111061009776666) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 774704902311346204) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 9297915703657241051164) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 9298113876334496874550) (lf 14564368585) (lf 14564368585)) (node (lf 139104664527069) (lf 130855037943876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 102265185861787) (lf 963886874261880867) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341855) (lf 9297942726354516951070) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 8560036922513145774088) (lf 8523604047) (lf 8523604047)) (node (lf 3375385) (lf 137453047332946) (lf 3375385) (lf 3375385))) (node (node (lf 89462576903014139050622984) (lf 7379517363785671557136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1679437) (lf 8043699242826365239336) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 134149814779916) (lf 68726792233005) (lf 68726792233005)) (lf 3424585))) (node (node (node (lf 13490069641) (lf 3342715) (lf 13490069641) (lf 13490069641)) (node (lf 3557187621) (lf 7527091320773662916632) (lf 3557187621) (lf 3557187621)) (node (lf 7852433477) (lf 7896161322331974303790) (lf 7852433477) (lf 7852433477)) (node (lf 140204310192311) (lf 127554355527716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5704687645) (lf 900812289283219496) (lf 5704687645) (lf 5704687645)) (node (lf 16711622837) (lf 7527082315773431414812) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 9298239987019668127816) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889967) (lf 134153975529546) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1302559) (lf 6420151563962208682000) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 7822347315643144585246) (lf 1548473) (lf 1548473)) (node (lf 729169) (lf 8781532959386884407304) (lf 729169) (lf 729169)) (lf 3440927)) (node (node (lf 26941055082509) (lf 9298239956233342550032) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 9372026945722454507560) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856700463) (lf 1163278) (lf 62129856700463) (lf 62129856700463)) (lf 3539279))) (node (node (node (lf 24740957921293) (lf 684626312694005776) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098979476296319140) (lf 7822347312344609701912) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426915254295) (lf 7822257255745224917044) (lf 65426915254295) (lf 65426915254295)) (node (lf 1121531563521933496) (lf 1359910) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 118209782210711) (lf 1080958476085649452) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004373065261234) (lf 8855337961075482624028) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8191345281055680184474) (lf 9372081028500401651824) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3252619) (lf 134156391448686) (lf 3252619) (lf 3252619))) (node (node (lf 999903581552459918) (lf 7600761199080276983824) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14295867589) (lf 6715398561528040243240) (lf 14295867589) (lf 14295867589)) (node (lf 2023591) (lf 82472767504396) (lf 2023591) (lf 2023591)) (lf 3522857)) (node (node (lf 1062952877965025420) (lf 6641539518842936737816) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405666967695) (lf 8043591158634331406380) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510992464) (lf 8559982887014198624278) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408225))) (node (node (node (lf 25840603766799) (lf 783709902542848024) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957927) (lf 6198817663272125448220) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 7896161325630509187124) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139654890217658) (lf 129753513033766) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 118757524684936) (lf 1116991671687995444) (lf 118757524684936) (lf 118757524684936)) (node (lf 16980091067) (lf 9372026939125384740892) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 8559964864919107715080) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 127556503011396) (lf 3375377) (lf 3375377))) (node (node (lf 30239724216359) (lf 6641602564839673528336) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 7822239234749645635624) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789159081) (lf 111060070252556) (lf 132506789159081) (lf 132506789159081)) (lf 3359035)) (node (node (lf 3288719405) (lf 7895963151853741735960) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 7822338316140471222316) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 7748515298953851863062) (lf 68727597867093) (lf 68727597867093)) (lf 3178861)))) (node (node (node (node (lf 1613965) (lf 3309943) (lf 1613965) (lf 1613965)) (node (lf 1378131176279400482) (lf 7822203197156533583896) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 120410953392339) (lf 8855256906177794457646) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 135250265948186) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10035389090457605750792) (lf 954848888547205148) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8120639543) (lf 7822194192156302082076) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 8855337977568157040698) (lf 14564270233) (lf 14564270233)) (node (lf 1139548161054703836) (lf 1654858) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 119859250970779) (lf 1117012562409111619) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325179) (lf 7527082316872943042590) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 115457848393736) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 135255500439656) (lf 3490073) (lf 3490073))) (node (node (lf 101716168335525) (lf 7600959357463881646096) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388872717) (lf 8855364989270316662824) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 7231799294908138962958) (lf 139104396091597) (lf 139104396091597)) (lf 3162443))) (node (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094074917) (lf 8855256894083166552088) (lf 4094074917) (lf 4094074917)) (node (lf 134705007206611) (lf 9371900848231422787630) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393833) (lf 107763145932836) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 151738242203676) (lf 1116985074618228776) (lf 151738242203676) (lf 151738242203676)) (node (lf 1531963) (lf 9371756723147742019612) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 9298122896727891165262) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578824383) (lf 129756465823826) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10551960982613777367054) (lf 7526956208386795044880) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 9298122870339612098590) (lf 565315) (lf 565315)) (node (lf 1827025) (lf 129751499767816) (lf 1827025) (lf 1827025)) (lf 3178789)) (node (node (lf 11068532865974057410596) (lf 6420169582758764707864) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 130306960629901) (lf 7379481350381815316524) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503584176538449985582) (lf 134149948997646) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3277139))) (node (node (node (lf 9887797112474236461066) (lf 756683906732064784) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 65424767508519) (lf 9371873814539030609944) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856315822102) (lf 7822320306140008218676) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2056315) (lf 130853024677926) (lf 2056315) (lf 2056315))) (node (node (lf 117659959230615) (lf 810743594935025710) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094124085) (lf 7896134290838605381660) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 8559919828922833928200) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 137455463252086) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 9297861653864642740240) (lf 417827) (lf 417827)) (node (lf 12101532535098593321028) (lf 7895990182247599030312) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66528037642281) (lf 6125012663782550487052) (lf 66528037642281) (lf 66528037642281)) (lf 3522861)) (node (node (lf 34637770711055) (lf 7895918115857467949080) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 9371756731943835041836) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192107241) (lf 91269531746326) (lf 132507192107241) (lf 132507192107241)) (lf 3514795))) (node (node (node (lf 43433863667727) (lf 918817891968114712) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642841239) (lf 7600770212876601507868) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901719) (lf 9371909858729212428340) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084845) (lf 107764085456946) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 954873077803057219) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 7379454321087469649950) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 7231817306008113594376) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 137452107808836) (lf 3490065) (lf 3490065))) (node (node (lf 100617059377319) (lf 7822194185559232315408) (lf 100617059377319) (lf 100617059377319)) (node (lf 50032947060747) (lf 9371765736944066543656) (lf 50032947060747) (lf 50032947060747)) (node (lf 8255283307) (lf 130851279847436) (lf 8255283307) (lf 8255283307)) (lf 3408193)) (node (node (lf 3288703017) (lf 6420241640352802766872) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 7822347323339725979692) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768820) (lf 115458787917846) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3285391)))) (node (node (node (node (lf 22541666230281) (lf 3449251) (lf 22541666230281) (lf 22541666230281)) (node (lf 102266796671155) (lf 6715425574329711493144) (lf 102266796671155) (lf 102266796671155)) (node (lf 14631469267) (lf 7822320302841473335342) (lf 14631469267) (lf 14631469267)) (node (lf 1684415537855774774) (lf 137449289236506) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 97316511015049) (lf 1144000075715338268) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639529) (lf 7600842270470639566876) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694859) (lf 8855365006862502707272) (lf 67626072694859) (lf 67626072694859)) (node (lf 1139544861982818492) (lf 1949806) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10478164998020038606860) (lf 1135039055815114819) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819226783) (lf 7379517371482252951582) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 134149546344456) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 134156391448686) (lf 3375389) (lf 3375389))) (node (node (lf 128104984289445) (lf 9298059812248247402512) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114897932) (lf 8043735271623384268840) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 138554573168812) (lf 84671925010446) (lf 138554573168812) (lf 138554573168812)) (lf 3342667))) (node (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 103915996995749) (lf 7527172385566955733016) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 9372026949020989390894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496542763149099064) (lf 111061680865316) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 47832447000599) (lf 837764093187670060) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916399648923) (lf 8855256896282189807644) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003676356811) (lf 8855401042256591503444) (lf 138003676356811) (lf 138003676356811)) (node (lf 1148555360443547838) (lf 129757942218856) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 105014032031887) (lf 8855121781696298680336) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 9372080983420424912926) (lf 46734412161093) (lf 46734412161093)) (node (lf 122060556402896) (lf 137448081276936) (lf 122060556402896) (lf 122060556402896)) (lf 3309861)) (node (node (lf 130304007577765) (lf 7600761203478323494936) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 9371729710346070769708) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 115458251046926) (lf 140203907735759) (lf 140203907735759)) (lf 3424599))) (node (node (node (lf 11611021453) (lf 900799095143424016) (lf 11611021453) (lf 11611021453)) (node (lf 65424633258023) (lf 9371900836136794882072) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068499) (lf 7600977391653600460852) (lf 135804653068499) (lf 135804653068499)) (node (lf 13946306041455445885018) (lf 97867675353126) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 3825410071) (lf 1144009971319816227) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 8043735265026314502172) (lf 4094074925) (lf 4094074925)) (node (lf 6241869853) (lf 8559928836122088685576) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 127555295051826) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681179164706) (lf 6641584550441164013584) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 128107132035269) (lf 7379508369780556333096) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551554600) (lf 9002749775282748817420) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195187)) (node (node (lf 91277957943850287122137102) (lf 6346436649659320827928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065200782) (lf 7896026213243641315372) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 132507057660081) (lf 111060741341206) (lf 132507057660081) (lf 132507057660081)) (lf 3228003))) (node (node (node (lf 113811198828687) (lf 963853888912646168) (lf 113811198828687) (lf 113811198828687)) (node (lf 135801968418967) (lf 9297870667660967264284) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973385241) (lf 7822338321638029361206) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050675347516) (lf 130853829984306) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50029859659787) (lf 1080976068271767587) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341807) (lf 8855193846986918133790) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 6567779555349635563528) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 129755928952906) (lf 3277077) (lf 3277077))) (node (node (lf 1384489) (lf 7822203192758487072784) (lf 1384489) (lf 1384489)) (node (lf 99740291233316286277107722) (lf 7822320299542938452008) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266891) (lf 97865930522636) (lf 8255266891) (lf 8255266891)) (lf 3522881)) (node (node (lf 11879702701) (lf 7379472332187444281368) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 9298113870836938735660) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028021) (lf 9002956946363166375958) (lf 139104933028021) (lf 139104933028021)) (lf 3457393)))) (node (node (node (node (lf 1188989886728896521) (lf 3219847) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1482805) (lf 7822230218754297856024) (lf 1482805) (lf 1482805)) (node (lf 6241820755) (lf 9371864819434403758126) (lf 6241820755) (lf 6241820755)) (node (lf 16712130743) (lf 9002758795676143108132) (lf 16712130743) (lf 16712130743))) (node (node (lf 936845489248239752) (lf 927828389891694622) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12416639129) (lf 9297942725255005323292) (lf 12416639129) (lf 12416639129)) (node (lf 104575551798932480008470554) (lf 8855392028460266979400) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 69827243663423) (lf 115462277578826) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 120956816408716) (lf 5756068777307456864272) (lf 120956816408716) (lf 120956816408716)) (node (lf 1441185969646010416) (lf 9297978755151535980574) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 17114587295) (lf 8560090965708674318344) (lf 17114587295) (lf 17114587295)) (lf 3490077)) (node (node (lf 8560118005452542083208) (lf 7896161305839299887120) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793849541) (lf 8855401018067335692328) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 91268994875406) (lf 1957999) (lf 1957999)) (lf 3490125))) (node (node (node (lf 5033385995) (lf 3473791) (lf 5033385995) (lf 5033385995)) (node (lf 134702859460773) (lf 8855337958876459368472) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364932) (lf 7822239241346715402292) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641238745) (lf 134151425392676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1252047979033116695) (lf 927836086473351212) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001528610995) (lf 7822257242551085383708) (lf 138001528610995) (lf 138001528610995)) (node (lf 120410684874907) (lf 9298239993616737894484) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 130857722298476) (lf 3187075) (lf 3187075))) (node (node (lf 122608365592719) (lf 6198808649475800924176) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459212463588810818) (lf 7822194198753371848744) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2023657) (lf 78074720927756) (lf 2023657) (lf 2023657)) (lf 3260711)) (node (node (lf 130303739076749) (lf 9297861658262689251352) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 7527082324569524437036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773255855) (lf 134149948997646) (lf 140203773255855) (lf 140203773255855)) (lf 3490139))) (node (node (node (lf 13758603405) (lf 702645109250031640) (lf 13758603405) (lf 13758603405)) (node (lf 93694038668630720082395158) (lf 9298140881439586730008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568621101266) (lf 9371864822732938641460) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204713140443) (lf 9002893904764476096550) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 119307280507017) (lf 918833285130903604) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 9298122869240100470812) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 82472499068936) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 137450899849266) (lf 3326217) (lf 3326217))) (node (node (lf 12148088997) (lf 7822176171160722800656) (lf 12148088997) (lf 12148088997)) (node (lf 1044949476249731208) (lf 7896017203845363302440) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712016073) (lf 7748380185467472363532) (lf 16712016073) (lf 16712016073)) (lf 3359031)) (node (node (lf 1071961176731410598) (lf 7379454317788934766616) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465225) (lf 7600959372857044434988) (lf 5436465225) (lf 5436465225)) (node (lf 1085498367919390896) (lf 135249997512726) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3178857))) (node (node (node (lf 927837191354318991) (lf 1116976278525206552) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9076653869361651925142) (lf 7379454319987958022172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 9298086854736732602422) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245757) (lf 1605700) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 102815008792731) (lf 1135019264605519939) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 7379472335485979164702) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 9002749773083725561864) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 137452510462026) (lf 3211543) (lf 3211543))) (node (node (lf 57727112241189) (lf 7379508356586416799760) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593524939) (lf 9371846801737359360040) (lf 119860593524939) (lf 119860593524939)) (node (lf 59930564993069) (lf 115458116829196) (lf 59930564993069) (lf 59930564993069)) (lf 3227973)) (node (node (lf 11879686313) (lf 7895981166252251250712) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 7379508373079091216430) (lf 16174948553) (lf 16174948553)) (node (lf 138555110105268) (lf 91269800181786) (lf 138555110105268) (lf 138555110105268)) (lf 3178869))))) (node (node (node (node (node (lf 1351817) (lf 3211639) (lf 1351817) (lf 1351817)) (node (lf 16174686353) (lf 7379481339386699038744) (lf 16174686353) (lf 16174686353)) (node (lf 1522263958689046594) (lf 7379517380278345973806) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69827109511255) (lf 129752707727386) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 44531361898505) (lf 810733699330375708) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655861) (lf 9371702679952213475356) (lf 3825655861) (lf 3825655861)) (node (lf 16711885013) (lf 9371900852629469298742) (lf 16711885013) (lf 16711885013)) (node (lf 139104664527037) (lf 134153572876356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 119857371906203) (lf 1080980466318344227) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325111) (lf 9371729702649489375262) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 107761266884616) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 129757942218856) (lf 3408153) (lf 3408153))) (node (node (lf 89464347826477860678582280) (lf 7822239221555506102288) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710789) (lf 9371864816135868874792) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314408012) (lf 135249326424076) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3457353))) (node (node (node (lf 13490135177) (lf 3375485) (lf 13490135177) (lf 13490135177)) (node (lf 64324987412517) (lf 7600878297068635340824) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 8043735274921919152174) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577650871) (lf 135250937036836) (lf 16577650871) (lf 16577650871))) (node (node (lf 151736094523416) (lf 954855485616750627) (lf 151736094523416) (lf 151736094523416)) (node (lf 12416524441) (lf 7600869292068403839004) (lf 12416524441) (lf 12416524441)) (node (lf 121510733439131) (lf 9371900864724097204300) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578889951) (lf 135253487173706) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 17044242358287) (lf 6641512492847125954576) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 9371873817837565493278) (lf 1548465) (lf 1548465)) (node (lf 1585318752055656528) (lf 111059801817096) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3473695)) (node (node (lf 33538124849165) (lf 5829873772398985314328) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 9372080988917983051816) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 111060204470286) (lf 69826438324271) (lf 69826438324271)) (lf 3162451))) (node (node (node (lf 42333143965709) (lf 702640711203520528) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675319574692) (lf 7896134288639582126104) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65427317907539) (lf 8043618184630142189620) (lf 65427317907539) (lf 65427317907539)) (node (lf 1121531563521802424) (lf 111061815083046) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 100066162573463) (lf 1135001672419213347) (lf 100066162573463) (lf 100066162573463)) (node (lf 9224227824150620029082) (lf 9298059818845317169180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 5534653800828964536328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 135255903092846) (lf 3260675) (lf 3260675))) (node (node (lf 999903581552427150) (lf 7822122127965194256400) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 116561924391109) (lf 7379481348182792060968) (lf 116561924391109) (lf 116561924391109)) (node (lf 135255904026790) (lf 7231799293808627335180) (lf 135255904026790) (lf 135255904026790)) (lf 3391789)) (node (node (lf 1062952877763625100) (lf 7379409281792660979736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 131406606491851) (lf 8855247897879028072492) (lf 131406606491851) (lf 131406606491851)) (node (lf 13577312605488510795824) (lf 90170020102166) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3440993))) (node (node (node (lf 43432789811215) (lf 810731500307120152) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107957911) (lf 6420178592157042720796) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 8043735278220454035508) (lf 1777753) (lf 1777753)) (node (lf 138555311210682) (lf 130853024677926) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 118759605084310) (lf 1135006070465912884) (lf 118759605084310) (lf 118759605084310)) (node (lf 12685058221) (lf 9372080982320913285148) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 9076473698983914684424) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 129755526299716) (lf 3408145) (lf 3408145))) (node (node (lf 1324083581899038754) (lf 6715389541134645952528) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829174317131) (lf 7896026211044618059816) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835670185) (lf 115458116829196) (lf 136904835670185) (lf 136904835670185)) (lf 3522875)) (node (node (lf 3288719401) (lf 8855193843688383250456) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 8043699245025388494892) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 9002893895968383074326) (lf 68727597867061) (lf 68727597867061)) (lf 3244397)))) (node (node (node (node (lf 1613989) (lf 3342711) (lf 1613989) (lf 1613989)) (node (lf 1378133375302656034) (lf 7895990173451506008088) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 119861130461395) (lf 7822257252446690033710) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684415537923154006) (lf 111061009776666) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10035389090457605734408) (lf 981870486714081308) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3825639465) (lf 7895981168451274506268) (lf 3825639465) (lf 3825639465)) (node (lf 16711884953) (lf 7822338331533634011208) (lf 16711884953) (lf 16711884953)) (node (lf 1139548161054703804) (lf 1720402) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1286173) (lf 1117024657037197347) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 7822230222052832739358) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 127552476479496) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 137454523727976) (lf 3522841) (lf 3522841))) (node (node (lf 128104447402149) (lf 7822320286348798918672) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 9298086847040151207976) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 82472901722126) (lf 139104396091565) (lf 139104396091565)) (lf 3244363))) (node (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (node (lf 7852171301) (lf 9297978751853001097240) (lf 7852171301) (lf 7852171301)) (node (lf 134704470319301) (lf 9298122879135705120814) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393817) (lf 8560172045895129923620) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1237015) (lf 783720897659125804) (lf 1237015) (lf 1237015)) (node (lf 67623924949019) (lf 7379517370382741323804) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245066955) (lf 9371909873022863589454) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578693311) (lf 134154512400466) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 87421577519247) (lf 7600743184681767469072) (lf 87421577519247) (lf 87421577519247)) (node (lf 614467) (lf 9371909846634584522782) (lf 614467) (lf 614467)) (node (lf 1810649) (lf 130851011411976) (lf 1810649) (lf 1810649)) (lf 3195173)) (node (node (lf 11068532865974057410572) (lf 6641530511643681980440) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8117504253868195217548) (lf 7527055302971760164908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 135249460641806) (lf 17114734831) (lf 17114734831)) (lf 3293523))) (node (node (node (lf 9887797121270329483274) (lf 774698305241579536) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 34638307680295) (lf 7896161310237346398232) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415315) (lf 7896107282434980642868) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979483) (lf 134151559610406) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117659959279767) (lf 927837185984806947) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094124077) (lf 8855364982673246896156) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 6051171642093026263048) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 107764085456946) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 9371648630159615164432) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039078920) (lf 9297942731852075089960) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129453998121) (lf 84671790792716) (lf 62129453998121) (lf 62129453998121)) (lf 3359023)) (node (node (lf 61026049777679) (lf 8855148807692109463576) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065200842) (lf 7379517379178834346028) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132507192107185) (lf 97866601611286) (lf 132507192107185) (lf 132507192107185)) (lf 3539297))) (node (node (node (lf 96217938927759) (lf 927825091357073432) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802505322675) (lf 7822131141761518780444) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973401625) (lf 7822320307239519846454) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084829) (lf 1458226) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 32437673631771) (lf 1080973869248479299) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 7600815249972386922526) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 84671522357256) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 8560235113882099269700) (lf 3522833) (lf 3522833))) (node (node (lf 12282306727) (lf 6641611572038928285712) (lf 12282306727) (lf 12282306727)) (node (lf 58829040082955) (lf 7822257249148155150376) (lf 58829040082955) (lf 58829040082955)) (node (lf 7315742795) (lf 134149814779916) (lf 7315742795) (lf 7315742795)) (lf 3440961)) (node (node (lf 3288670225) (lf 6641602569237720039448) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 7896161321232462676012) (lf 14027448525) (lf 14027448525)) (node (lf 1675405039931916340) (lf 127553416003606) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3375473)))) (node (node (node (node (lf 40133852274697) (lf 3473785) (lf 40133852274697) (lf 40133852274697)) (node (lf 12215287987) (lf 7379508360984463310872) (lf 12215287987) (lf 12215287987)) (node (lf 14631485651) (lf 8855337970971087274030) (lf 14631485651) (lf 14631485651)) (node (lf 17114800375) (lf 9224470999834437779482) (lf 17114800375) (lf 17114800375))) (node (node (lf 114908697059465) (lf 774706001822973982) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 7822203199355556839452) (lf 8120639513) (lf 8120639513)) (node (lf 50033349713947) (lf 9298086864632337252424) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 1998964) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230797) (lf 1144046255204073507) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 7600878300367170224158) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 135249057988616) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 137454926381166) (lf 3391773) (lf 3391773))) (node (node (lf 6789194545579406164104) (lf 9371846788543219826704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082885) (lf 8855392010868080934952) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957301805228) (lf 84671925010446) (lf 131957301805228) (lf 131957301805228)) (lf 3375437))) (node (node (node (lf 5033271307) (lf 3383707) (lf 5033271307) (lf 5033271307)) (node (lf 134702859460787) (lf 7600959361861928157208) (lf 134702859460787) (lf 134702859460787)) (node (lf 990910679573217476) (lf 9372080992216517935150) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775554793) (lf 115459727441956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 47832447049751) (lf 900814488306475052) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393267) (lf 9297978754052024352796) (lf 138001394393267) (lf 138001394393267)) (node (lf 122610245001371) (lf 9298122900026426048596) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148555359906676926) (lf 130857453863016) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 122606218076303) (lf 9297843639466133225488) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953868503918762827842) (lf 6641602578033813061672) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 876611) (lf 8560235080896750436360) (lf 876611) (lf 876611)) (lf 3326245)) (node (node (lf 130304007577741) (lf 7822122132363240767512) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556239) (lf 6715425585324827770924) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735727) (lf 127552879132686) (lf 140203907735727) (lf 140203907735727)) (lf 3359067))) (node (node (node (lf 13758505101) (lf 927820693310300176) (lf 13758505101) (lf 13758505101)) (node (lf 65424633258007) (lf 8855401009271242670104) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976631447) (lf 7822338320538517733428) (lf 122609976631447) (lf 122609976631447)) (node (lf 13946306041455445884986) (lf 107763280150566) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 5972893705) (lf 819754092724666420) (lf 5972893705) (lf 5972893705)) (node (lf 4094074909) (lf 8855392004271011168284) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 5682272789415183171592) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 130853829984306) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681447600162) (lf 7379454313390888255504) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 128107668906181) (lf 7527082322370501181480) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361843598065704) (lf 91268860657676) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3277107)) (node (node (lf 97318524477583) (lf 6420223625954293252120) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770998050958) (lf 9371765739143089799212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132506789224625) (lf 115458787917846) (lf 132506789224625) (lf 132506789224625)) (lf 3260771))) (node (node (node (lf 95668115996815) (lf 981868287690825752) (lf 95668115996815) (lf 95668115996815)) (node (lf 105015642742935) (lf 9371657643955939688476) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 9371864823832450269238) (lf 8120901705) (lf 8120901705)) (node (lf 14020088513050138345532) (lf 134152364916786) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 50031738740763) (lf 1080976068271767619) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 9297915704756752678942) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 7231862342004387381256) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 130855440597066) (lf 3293461) (lf 3293461))) (node (node (lf 26940786663461) (lf 9297942718657935556624) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 7896107275837910876200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 7453286323483111211020) (lf 1941613) (lf 1941613)) (lf 3547567)) (node (node (lf 11879702697) (lf 7527046284777389129752) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 9371900847131911159852) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 9076843001849941131286) (lf 136905641074869) (lf 136905641074869)) (lf 3482023)))) (node (node (node (node (lf 1188989886728962057) (lf 3244411) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 31339638579237) (lf 7896017195049270280216) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 7822347324439237607470) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775308983) (lf 107763145932836) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3557007385) (lf 1116979577060089886) (lf 3557007385) (lf 3557007385)) (node (lf 16711622839) (lf 9371729701549977747484) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 9298113886230101524552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902398014) (lf 127556905664586) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120958896808090) (lf 5829855753602429288464) (lf 120958896808090) (lf 120958896808090)) (node (lf 1564861) (lf 9371765731446508404766) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 9002812823478508863496) (lf 778333) (lf 778333)) (lf 3522845)) (node (node (lf 8560118009301034123400) (lf 8855391997673941401616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886871749) (lf 9298122875837170237480) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929839) (lf 91268994875406) (lf 62129856929839) (lf 62129856929839)) (lf 3539277))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 846777897163571364) (lf 9298059816646293913624) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1098999269854716100) (lf 7896026217641687826484) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905641238713) (lf 9003083054849314373668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100615985504407) (lf 954857684640227372) (lf 100615985504407) (lf 100615985504407)) (node (lf 138001528610971) (lf 7600959364060951412764) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407855771) (lf 9372026969911710318676) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195139) (lf 134156257230956) (lf 3195139) (lf 3195139))) (node (node (lf 855771350710796430) (lf 6420169578360718196752) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1459212463857246274) (lf 7895981175048344272936) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1908903) (lf 78074720927756) (lf 1908903) (lf 1908903)) (lf 3309863)) (node (node (lf 130304812884109) (lf 9371648634557661675544) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920488879407095822) (lf 7600869300864496861228) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1144046262788145326) (lf 137448483930126) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3539291))) (node (node (node (lf 112711552966797) (lf 711652308504789016) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855654) (lf 9298239960631389061144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917878962176150) (lf 7822347327737772490804) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139105067032763) (lf 9076680881059448520742) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119309428007063) (lf 954862082686738484) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685107381) (lf 9371909845535072895004) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 7231799291609604079624) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 9003074055346641010738) (lf 3244301) (lf 3244301))) (node (node (lf 12148121765) (lf 7895963147455695224848) (lf 12148121765) (lf 12148121765)) (node (lf 1044953874296242312) (lf 9371756729744811786280) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16712016041) (lf 97865930522636) (lf 16712016041) (lf 16712016041)) (lf 3424567)) (node (node (lf 1071961176731410574) (lf 7527028270378879615000) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 7822320301741961707564) (lf 7583965263) (lf 7583965263)) (node (lf 1085498367650955440) (lf 137449020801046) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3211625))) (node (node (node (lf 113261375897743) (lf 1134990677303123992) (lf 113261375897743) (lf 113261375897743)) (node (lf 9076626847213796245654) (lf 7600815248872875294748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 9371873831031705026614) (lf 14564384969) (lf 14564384969)) (node (lf 139105067180253) (lf 111063828348996) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120407194837147) (lf 1080977167783411747) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341879) (lf 7600833264370896437278) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 9076536749378697986056) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 127557442535506) (lf 3277079) (lf 3277079))) (node (node (lf 57727112241161) (lf 7527082309176361648144) (lf 57727112241161) (lf 57727112241161)) (node (lf 13826097355) (lf 7600977385056530694184) (lf 13826097355) (lf 13826097355)) (node (lf 68727060930637) (lf 127552744914956) (lf 68727060930637) (lf 68727060930637)) (lf 3260741)) (node (node (lf 11879686289) (lf 9371720692151699734552) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 7527082325669036064814) (lf 14027399313) (lf 14027399313)) (node (lf 136355885252788) (lf 7231871359099246788634) (lf 136355885252788) (lf 136355885252788)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p25570 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8327e0c4210ffd3e4604086c30dbe013a79fc20d1e7e055a7c5c27104353e061388fa89edf1f4c79ac8070c2520de36a883e905708e440a481d8662000a40dc387067d2056160821890131ebc20347ff880e3d5c19f47fd843a055a3fbc49708151fb62e387e78fe61f123efc2ff1f011f360a68f348f833e447c547bd87c63f021cac4d707291dde1508f6e867f0cb419f4339865a0ce219ec32d06790cee196833a82a705240a94155829205521bac32f06e90dde19783768ecf1ddc3b347518eee1d423a6c7770e991c7e3bb871e8f131f343de47698f9a1e22394c7cd0e51000e3b480028eb71da43ad47038ed21c0a37cc7690df11b8e3b486e28dbb1da436e47138f821c4a380c7c10e011bde3e086f68dc31f0437046db8f821b6a3d1c7f70f451e6e3fb879a8e931fdc3a447b5902a1ed23c2c8150f091d7e40a875e8f7320ac3dc479990561e623dbc8370f6d1f763f687fe8deb1fb437a47d990121f9a36fc8090dbd1f3e40e87de8f93206c3fe47c790361f7229cc7d90a71149e3e785268f8b1f2429347c38f8e149a3b9c7c50a4d1dc63e18526863b1dcc18e46cd8ee20c72001c6cd0005101e198840688170cc42054f39829a3ce2107c14d041d05a60a5816882cf052c0b34f218ae23c827ebc3e91fc93e8628b8fd680b7016c7f34f8f85c23e3a7c6c1491f412db61fb8f8c8f970bb43e54743902a1d0a3bac31d0a4e2db43ba476b8ed60c727fcc31d0eee1dd27fbc12f00f13fd6097810c9e93052c7a44f218ad63b0a3f5c5391e421faa1ebc1cf1c890f4e1eb852d07a53cde01e83871e6d3fae2b88fea8e9f20dc3a74f4d829a3d327f9c00906c1207e2b88699103d1cb60a4872c9f5718b4309480b8fda202a0abc14902ad20863f6882084230534108472d82ae14e47d5872c8feb05243fa4ff18ad63d023bdcf1f0ef53c8e34c865a903f196c791881e9e6705347994fef84e2033a7f6c12f019d1f5e3eb840a8e771cec0b44feb8d3216b27f4c12f00fd1fa640e87e88fb71f6c29c4fe785da048a7f2c1f10a9e172a7f1c52f1fc30ba40914fdf8a1e1ae27eec51508b93f6e136821b0616031a1afc401040e026a1aec35d0a660d7a7ecc3f709c614d27ebc0c1028d3f561ff80989fa707ac2e34fd18bf23f3e2758690838b07fc0e24fcd854603aa33bc2dd0ced3f2e28e83191f9314f435c40c381860a747df4fc78a5214b41d84fc588fe144c7e1c3f10a690e5619a83e307291bae29386eb02593f062388335069d3efe24180e68ddb1f34376472b83e60fb4045471d8f9a1c7219bc32d02920cda36bc6d70e553d8e7b185ca9f7b09e42a2827c858f084c1634709902a1c223b7c76f06393e0e7c1831c9f771c2440a86e88ec71b5c3b1475d906e1d72386c7cd0e193ee60f585ca9f6f030c07446eb8e421f0a369c6d30dd53ed63f78721906e1c823aac755100f207440347f5867e3ebc0aa46ef8dae1bba3e8c7d10a711fce36987f48f0f1fdc3c346d18fe61b443c283509f671e1440a87f28e8b1b5c3a24fb183e60fb42e54829905620a219bc3370f061cdc0ab4faf8e6a1e063e087809f5b16740ef470f8dae1c3a0acc15903311de629c87791f57206c3e84fa98582086a1b9c32f00760dca3d6c40b0d8f000c3d687ed0d8d3e9e16081049f4b04bc0834fa38e721b6640d86d89f4308bc0ab4f9f8a3214d27cec31d0c66204c3b74f998a4e3e6434f4f9b8a4e1a8c7ccc8350f853e5e1718f95860e0caa7c9c41309893e46034806713853e3e0fa81c49f1b0d0427483ae9f1727240328a0a8edb1db418e4f89816e289a7c3c37907613e160cb853f03413df67be831c8e2f11b438b4b6d8dae1f3a409c6d110251c5e293871710561f125a2cb6d06062d127c1c76d0e8f20ac3a347cb89e2017c09046d58daa1f2c293479d8f9a1e727c0c2870c1a3dfe18e86a31efb1dac41ac83710693dee1bc84c48dfb207437e4f79891619227bbc7ab0e2320243884f75857a3dce135821a9ee307f4173815903813dbe17381fd065504fe185813e9edb1c4c3e088229ed714043514765906e1d927b4c5050d453d9e41587169ecb17247b1c31d0fea1fdc3b84f618f563d7e404881e8f6720dc3d94f5d8fde1e8641b87a08fcb206c3f247d38fa614e239ec73d0dff1fb437f47419e7a1ce2367c6cf0e813d6e36380028f1f20243c74f59867e1af63bc86bd0d771aec0014f4382963d0a39bc6cf0e6d102619884089eaf3cb43d34f2980063ca40ab46f190361bc207cc035022203e27aac5a90b4631ea0b5c14b02d51ebe3e087ae8faf1f5c29c4f538a7210243ebc7d71ea31fb43d6473b8a721cec40e87d29e9f0e7c2c94f4d8662102c1088f4b8f5e1f043ac416b839e05aa7a4c17d02d13d1e0a582551e6714e479982109e8b04440564f4384aa08427a0c7d70a713cfe3a98f3d90361cb279dcf391e6614e279cc227041d3cde197856f0d893cd61148539041e3cce3eb87578fda1d5a798cf3106ed1e4e3e087928d8b0dd43c786c50d871b0c0014f319e461e3a797c78d1e5b206c3bc46c18d821cea365c5390fb21b2636586c900053cae0018f298e5a206c35d4f27807a06a41c58f2582220142360c6c10d7f1afc0014f238d8a1f563ea85389e4320243ea4f1f903a1cea78ec14b02d508360a6820c9e370fa40f8854f0b91) (q (ReplayFast.packedGroup 6 0x10cc29a5171873e0e028b7c14b00053cc62b9803b1e6145b60a48f8d045e14e42bdc57b0be145ae173823ea2d30bbc0fa81c0a2cf0e041f78382a2cb19ec33351638d220b9411a8218a2c33e8424180c10642039a8afc7cf0e5d45762d8915b87e6177a798c32f076e3cc28accf5122a1455e28e86b4a2ab17ec1528600a2a7086414c821aa1e30fbc123841721e210528a8c4210811453e2b587d0a29b0af4137821aa2971bd43994f618aea12542048f610cb1430619690c0a293438428683809ea70cc47a951478352054a83ec56b20f93f062248fc0a28b08941075143847218028a0c509060a04aa89fc213047d23561fa88d4a27b1094891c34b0c5a0cf48918556a27707641615139825e3fd489bc105038f139c09141c383860c9c0e3513588fe0ffc29a446583e60fb42e4446188ca14ac230513388fe1172898c065060204b2897c3e709ae1f0a896c29b03ee05b40cf512b865a0cbc7705129a252086c893c13f0616051422b9126a2530c448828145224f144420b5125893210220dcc1bb036a0caa0d9c1b303720caa312c3130a2a189435c4fd185d63f42891c7810fc1245e1e5837e919f120432146d98db2007244ec425067a02ac44cc6f90f05215e0a68e6e90ab0fcc2ec4851863214740a2484b89ca1a4a421c0811086215400d884a9093214444e889910912146467885100da215a467c0651132233a47fc6930c0123560fc80730131234646a891711a216a447f49178b46168446749038a1e198435a48d59206245c2d288d4a10f0c5c843512183f61782885c50b2215447e28b907e913301a40338898a23b1254204511b89e2048a88cc4ed0245432e865901292270d2c19d48fb88fa118a47ac37f0b2a0e642ef48c787fa177a461c2ff0ee922e646188f51172160447d48c39186160c2bf88c69187230c2c28912a22f120432551158dba1e0a843c519210d444e0c98172a22318b4069887aa21f034c00f402f891a00ba886c4bb082d442e23f8fd886ef0edc1bb510982460422883c2e30202047a882c311018a145c0a35103884a0cf2880cf57067d43fe1c2833e9eaf3d5c20450fd8b2a165c17584ef0d2143ee87c83f30bbe0f3c1e982070a3601da87cc3f30b7207ec2ef50f78b32165487ac3f90bbd43ce1fe85d8a1e311f4877c5130a6943b618585110206050a875c32f1e61423e0a58253211d0a0e30f8282a1d3120432450e788b2104a872c0bf01cd438e28a83130c4a1ad2870c39f06fd437e17785910d25437624782ab01d5436e103809ca1b3123c07350d7800a048a86ac0e701d6002421d843f08b2138420b50d3891e192a53cc9d916b6028453c50d189760e02123c4e309d21052122c247064a0912867c781100143362f8840921971ebc40050c99fce1022863c33d1f5f3ebc0aa50c5865a1b2a7ccc509060a3e623ffc41f0ffd430e28483050ee94306860833ea04b1f4c3e7902494d729c405889b8936329ac05989b08e57045439586d30e3543060a48778902f0a5c23d86330b921fcc40b473b82961cea0b3c17f02cd42fe1978f52a17b3d7c32c50bb85a61dd285ccaf31716019c4af50b79e7a055285ac03d06ed3fae40987c28fd71fac7f550b39e8242c63ab820ca15f153c0a947d788921f5a856c4bd07013dbe12b8f6ea1570b6c3ba50a98252429e36b8526a05b40b42c550a582fa059a851c22f02a93d2e7a5820e8e8305f40a9874102cd1b1619786c4a143092c10e82168c1f18b4307509f867642767d781568cb7208432d509b839e059a84cc15f0431425e4148772a12b1254205506d866241b2849c14b0fa9013e019804e9f2300cc7c84f4b9e961022848c72f1e3e05a2847c6c102d120f63f9883ca11b0e941bf508b8f4620f2844c7990dcd421e2de86b8a10b0a7c324412189da0b8c090508389c2131a840c1fb0bb941fe18a8144805f00bc15380eaa0fb170c8168588a0f712fc20a50798c5a154a83bc07f00f241d60fc809ca0e70a6413e50718a320f3a837c13503b201fa836c449201d41ae3718794a0d3120c075506790521db2832c449080d40d61c39034a0c71064830c4930829417e034808ca0bb09540b4505b84b605a282cc4bf082d415e161866884870c9c1948242a0ab095c1085053828601fa828c2e703ea0caa827c66b209517e62fc8666a09b0954106504b8c5a17b2824c3f90bc1411e11a9008a08b12240735043818e120c22e5041849605a2810c449204140fe1818f7d9efa1a8281ec78f06e940ee11c82169e573cac0a950398cce19941898fdea06f19a433182e50d290a0e14f864684ff0a0c190827ea06b0dd4249841508320cfa819c17f02d140c63c387c4a05f12942588534a05b1f943e8502b885e104a35ec6bd067501463708050a0530fcc2ee50278d2e1852812c5c30aa9045e08381170a69408e2118406a033095c80c502184b602f280fc2970ee940760bd8152a037096c78e48098e520c7212cc8091019093612c824d0ee94066113820ca02f20dc350501588461022677c34b19dd404e31685eea023202429c500f81a6403605d86ff1eb5402e3ac820ca0130adc10c500585724012803c2290419401615f832aa00713cc1788122809f02040275001843a17fa6e4c4491b913ffe1c38421067d3ff60c181529ff707ac3b74fe78f5e1cd27f2c4071e96) (ReplayFast.packedGroup 6 0x1c043d780f48b4f169c30a50ffa1fe166237fc6010bfa470c92c40bd806a112412b814d1eb61eb437f8757017a03dc82a4f238ae23c8a301c6870c053f9612b84491fc9493e2b8924ea4ab112412b814d24a91b7636e91509eef3ddc07c52458cf649148b25265884246fa931c67b0c0105ae12a816a8d831b040b5526181a602ea759c5711a313aa674e85751d653a8e75485711d453b0e1578ec284231c443ab8210a4bf12ac1c0525d8ae21a8a92dc781237149662438436a4af1ae4331514ba2960552923c637248e17f42758436a16342c48fe40f581ea408292ad21b21663dbc20c9000a4a7112412b814d1e823ccc37f8f51204203dc20552518e1e2102800c62b2001493e7a0880b23193eae20f8faaa49b15b4764524b8d4604b4924c6d71081491e31b85fea22b034c10e80aaa21f0d2c0bf91b9222a443a922c66324870c3435c524189de0eca91fc6010bf648f615290e8a3e7052c8f9523b8cd608743005239845238f23a9c7530f92404a91bc421237220743c1522b829205f49154589865a0e3c0d48588a3b30cb40a58f588d7b0d2c35e43a98752476244cc22f084a0e2444c5235884a3d12919c5730fb548c606980aaa45f0d2c8875227a44e3a82908c56f242148b60c191fca4571b0484d52298982462a3bec77d067d489e2b98ebca44b052486252238ae614e2910c4c107011fae2b887eaa33713748cd521f865a0e3c0198f58a43b0cb47ac4f37892e3cda108c0fb016e08427d5c44904ae096612c8faaa43711248085219867e46f4204521784a605aa835c2af1d3503d607a840a9e4f0e2c793906b06e9485604792138dde149a795c17d1e5548462b58ea2913322647a2520f8a36050a8f7c0351c011ce68f7817d0e723cf48fe4edf845e3b7a8cac035029208bc8ca520d806a000a905c1a91f19482610085e0a40f061c3a287faa40b03ec3898758a40705ec848d09123f948062b586ca86df1094117836ea3ff13041c151fd844a05528fdc22523f3094c8fbc17b23eb42440aa51f380721b2a8f8c17d02a947be0be825302d147b610e8154a3d703440554e3f82fa428a3ecc4251c7d162629c87d50fa21e043ec8f3d0b120cea3fac421044a1fd28a5d14b015547a611480aa904b1d6c41251e7830647168d891c4a3cb3f9c85151db9ffa476c19d51e38e6e428a8f0c5290a620f3a44cc899067d477e0fc832aa3bb3a4c857c56b1d2916268578588a07b0c540a1477da07a1df28edc5830aa947661d68534a3af0e1486050c78696060c863509d88fa10fa398c17502a9162e0ab858b0fb21cc2623c2751f512c4e84e833e96171d547d54aab9fbe1992550c53308c5045e588811694d32a845558a6901e62c4a555c0f715552a865508c4701e22c2a8eac65f05ca1a42877c38322ce43ba8e9c5290a5610fa588c5310a6610fa584c6a50cc5287e61f8b09016628524e2c9c5162202c450f51d1853a039a4e2c0b7016a2712587ca1d01662c3a8e7c413082e138421f50b1a1621cca8e6c3170d6d06fe0df81b70655472e79e8f2d0f92055419e85510bdd3ffe13982168ef30cb42b787791ffd47261388216a38f0cb40a4803d0d9542fe156821886db14e43ed8781217e0cfc1b6881ca38b1cd40aa4f839f0606ba8e1c4e109d20e023bfc4870c851b7624983808afb1b743f1439b87820e6c1bf457b88a2104a2bcc4bb21a210f68788382887710f4297843a870f15bc1c390c086df0dbc2bc833f0f061dfc39b87dd0af6055a2bcc57d0af2055c363d1c30be10dbe0a4832d1e821f6c86087dd0e6e17c42c2815686d70dac1b786c6a3871f7439951c1892a15d47a94f4d855e12647a64f4b855e12647a551bf86fe0e0c1c28493220146f62498385070142ce0a690b29edf05347b750118662404235ec32d0d791eb60a687ac9e77052479d50d589124352812c56b2049132e27484caa34f0a248d3517787ba45da8ddc14d08653fc60a48ff0a363052436447f5865a1fd20edc1eb03b545261cf9148a31f17d48d8419d87da463a0cdc19d0652066a872c29d21c919de26f8676a3470c348d15179862245e202fc2ed00bd17de24385f6a2af0c648ab50d38556434a141c4810505436e20090daa1b30aac86c4903861a240a86fc4ef21bd016e276805aa3730d2c19e44cb886e14cc1d9423d847a0582264c4cb0a5213228dbc4231ea546d613a8216a36711dc2a58632a3630bac15291af8d2214bc32551ad89ca1a428d5c2050ab645728d4c1eb0b91076e2d285c882db07dc187816d03b544fe1948327227d469e181846f016a18348d2c16501b6098c3ae8704a347198428786b6a34314f4325519f8a821ada33cc4df0cf13d8e0f983ed1ec5467635b85410d69134e26986728fcf0fb43f38fb0a3370f9c02387730f320e4a8ccc5410bbd465e30b86b4a32b3d1437886ba955703bc55551938f9217c28c8c3cb0705463e0f985c68fdb07cc1f687eca03f11ec80f518d8d3218528c5c3a507013e7614b847b1f3946262ee853b0bc1461e057816305013fae14b847b1fd618ca8c2c5630bc1460e14c82808d8f1b1c2045181856a0862777c331065a3bba8bfc2a322fb1224075517b8a761ae28bcc0c50a2e050a8bbc46b09fe149a8bac099000a026a02fc05f223517de15285f70c9545ce0ff809c886700e400144318862))) (q (ReplayFast.packedGroup 6 0x371c2248613101a1c043d780bb080e034c2108cf30012387a0c7c85704e609ac132889d047207140c7818b0c920cac243860105ca08620e2c85704d6227411c800b04e6099400792a7213206e47c782e1038a14fc19586490a86080429785330a56121c35c83b30c021a4c160865f25560e0403b83d11091227642b827304ca216e29f8644908708e42ff41f986164a7a0d9d2c901cd052e0a58e450a7e3a3c9488007222e062c42b81f903ea4a6410081ff06464b340d981b9064e3ffc94485430a8a05cc967815f0432003c1ae88430bfa4b4440a865f082e22e48bc807b109323444248daa9087216c45c90ed00ee210c6d7485b91a201ec4218ec683f3445c0c583270646215c9668fff25124a9c0b08007043a003c2a18545259e216c0fc82072532227446888b907ea22aa45cc417082a11f42898462915714341e7857906f246b487e88b91bb122766898e851d6e376c44e8ec490b7445c0c58543001e002c42b8007254e4b347ff885b03ae01dc03d81730412146c87d92ab10f712f421e485b8a8a4a2443d835d1b5d210e6b7885b0c5a343c6d488431ad1216e48788f11156216c2a78d0e90f74a241ae887b1add36be6d78d17108635c26b7cd6f1b5a210c68a487b9a12216c3168e9090b721ec42d801511551a3e3478695094a13ac20a4eb588c6473a6eccd111d6a3b046ec91111d7d445e88b8857042e0864966830706560b840b0911710ae4b5e0b78216913b0d2c069889ca22f4b3442b8235065609ac10d8309222d4b562a183d4a22f05740b94fffa5a63ffc2fb8239222e104a969c64921d2121c20952d18d1e212c2168692a59f1ae47ef8515082d4b3642b8265042e215c1189290a513215c944826525970a8c10b52c989061224209529182923882944c857251209c482280c308254a2642b8149042e4a448bf9069082521d69448874a58f080c04e52c587e24b0e7f98358a58311f4275853482830c440668140a57f0bac3484f7f8a0a07cc2d08f7ea57b003c21d52bb819a050a839c21320e5497692e869ea5730d9426891df8ee61ee4250483d8b42172441e86a084f3086413c430f861e477a95bc3fb075d4ad60ff81c0a567101424f52b1860e0a027dec2191f79445627981229f6f0ba488c442d885a10523cfc29d22291d3614e8fb6835f0e4c3cf874d035d3e5614c8f94a55f0cc436452ad86124142917c67b22ca199428784e109893e8e819817f1f4648ba7c7c1b91f1d44f60bf913ca22b120c7db4a1fa01e3d6c12586f5222a085a4e2c9c5143d4aae135827102854a262a28460a103470c94445b987e616e484052a989c6131a953c23902c14a9613292a5042d460e29f90f69cd7086c8c18218814f04440534e5d9cd639642118e5c9cd710942108e6aa54b099c951c2a3018d4a86082929f8622086a907c077241e01ea94dc2cd25354a7620085de8ec71d8c420529b851e1daa94cc27102e51d463a88840a52f18042fd848b054a192294ac0eb018d3f3e2cb859305de3f3a21ec43d07014a2623e90eea4ab138423e92378a1614d2919c03707120dd28b6c641091e0334064831104f5423e14c829f0bf93ebe7d7833a8d83052c01986c080d745b4035814f211e4a4a911c421243145b603587391c4140d60ba816080d702f47488211065a01aa7d5c05d223501ae210806a8fbf14043ef4f4d829648da79fc32f24653cde1979222903b052c40e41db87be076a403c56f20691eb6400916c8dff1bb404542118a7a3a620a6c0391b5103d617082c2817b02f407a832d25121bfc10882ad055e3a440a68e991d36112412b8fab0fee3cdc74b87a90cf6201a3aac67b0cc51bfe05e8e8c8423125c01e814d0f5a1b0c1088f5a8b4f40cc3bd91b8817b169c944832d1d32388400580bd1ac5169e94b825708923d342d3832d0a864a54201833324aa3a6c33d875508321bfc79f5297a5123a6294ad2891d2e4a5407a8e90a52b3eac74c52939a124a460038e20a51f0444946c6f501514a2e01c8da4a51315142d3508f8842443a2d3ce450b4e03d41968e211d22423c01a92538016358a847d08f02fe43fe0038d088b4f391407a87391d2103d629f853d065a14ec74c8e4504ae11240a680f50b4e494a79fc20d1e7e1d640d1878121fd48663d88783243120964128658a50f19ec2cc52858a863a52941c5451d4d4a0629f8e90a4f719ac93d527f86460b0a93ec7b10f06107c90c527b8346166237fc21d0dfd0db6196836ca04f399c2b98e60900f199440390268e6308743984f379d1a3cdc74952559d2642bc92a47558c0217ec10e862b041a1d5430945a78e7e203474a85a71e3949e63b282b2a4ef00dc6b14f57892a3d5a93ac53d1d21473628a91cca4e708142ee4f579eae206a938c27d062201fa3d6c03d092e1eb2906c32d241948ee1e592648c6f18dc2fd48218eae2084107923b0cb149be2b68e92a4db0ed4932526b9d3615d474652699d3615c474a52678296391285ac73f2135413633d859281eb03d436446558d3219526bbc03b006635da810c4972169406e01b8d4e901319ec8b2866521ee0c8c7ef47538ae639d230ac67b0dfd088e3a9900680d7094c0a68449080e1ea43d886fd1e3e201c3ad8003204202ec80d81690c2a413482a82f701aa01ac0f391410446202207ac44901e9496618c86b881eb) (q (ReplayFast.packedGroup 6 0x2f3432e86b49ed30bbc17582f1151613545e284cd1ed214d2822c46d025604a40318067015e02cc4b289ef013600a4009802b166e2eec2a883dd06a21e1c3e284db208a2f02980c839107e3d9c39486d5022a04ac1f0803f00c64c027b4c2ef05ca0bac5dc82f705e22a2c077850b0a1e2f0c5e6846d0c0e4c2c7b4883f0e5204a405780b701662edc8e889eea6170bbc17282eb05e22a2c193859d0b422f1c2ee85df0b1a15245de84dd07b61dc47f5872102da27ba984c4f50a3214342898bcd178a2f0c32986070d3d4c1e09487231ece1c8408a8437260e1dc423b847b177627bc1a080eb177a00ac0238964a60f0f741ed8bbb06822ef2323c5f30c8d4c1605782ef05ca0bac5dc82f702521c8c7b386d70e4214cc1ec853105e22a2c16584dd022a011c4b283ff07ea2eec5df91770ee22f0c23b8479179227bc2f98b6708b210e246ac0ef01e62bec5e2851102891c6616587231ece045401f86d70e420bbc17580a508324bfc19283270e3203ac0158bbb08e2149c17782eb07b20f8c1f48bbd178e1c76277858d00120eca38cc533091e1234241809d17922eec5e18029166e45dc14a8bbf0ed623540f38ba882db2ee417b80ef064a0b2c1938129025602bc03180e701c643647df853308ce12345e48bc3177602dc5db816d12ca00a404c8b37007e0a542a881150e321c7438f8813063a45dc31981e7177e18143038ba9210e2f320b6c06317720bdc07782cb00ca0fac5d487731ece04540418775052a05b459b530387c61dcc7b38115007e011c980c09912c94bfe97f89ef01422f0297fc0a5013e27ea97ec21904f507a603281e901194bee058828b01b54be61f080670dd7141c37552018a6614bc02b92010766436c2ca52f78f0a1ef297ac51d02854bce1fd920096cf123c155864695d7183434f49c193822bac4f280b713b52bae05880b316cd270657989c1016a2baa978c4ff077d4ba623d86d48c33186428a92e8a5130fb494452ef9c423a4c0d48d62a5db3a4474985c31d293e1e1f78f86a5d702cc06d52e9a2f643a2973c15125cb1db4971c74703614b8616f830906554b7e1f883609f870fd4963465b8cb61f527dac48b1f85336e7da812c99b3339466c817d19b54b762068600a5b705f468150719726135c5c145b58b6a0fcc83852d98926042a967c32f0d9505060a08144a59b39b474582af1c014af621284231d014abe2108e869dbf089476f43bd87b60d941de529f8b9a164a948c59d0d412ec600c808e95ff13e41ed92b895f32bfc038807315f12bfe57f806f1761499e2338533013e02845e28bb917822eec5e384f701e6121c29387c317921c7c3c2854b022a00fc9338350a51307cc04652678026027404f8bbb002e2592927c2a301c50a7606480cf09120a72913c12f0191347e08382e3058933f62888517082d064e0c881930655047e27982f1023d33d668f8cf5045233f268fc225045e347a90fc47d08b9487616f832aa24705fc891521b8076000a908c2750435483617f876ea40301648b951cf826e41da8e0c32d236f0cfc8a7cf2d0fa1445e0978fed2223032414ec29d01d543f65358ab2a1d7484491350c5892a0dd2858c56d0a7142661968002904320843ea507d8e6e1f6a836c01b067940b604f8a38a04b3cf48515021806a08d2808c0170151403e20c8412a01b05ec0aa500b876e15cc8104953968e254c00b89d69fff2d3c5c7806d15ed3f6e1988fda964701940348b229fb73cdc2054f91951626ac0518a8c9eb703e438886c29eb308d48054f53844a42c27a0c34508293cfe0bd91c49e6f000c3d8480b90161f52798c01b00322492795c2350e693ca61968425121d05260a492ae943f052450f436d82920db2760c14924193afe0a4924e9d6f05248624e278292470235ec1490d7937660a4921a9b8f052479f47d782921f5a6d7c149240136ae0a4921e9b53052479b4d6f82923caa2c4c1490b1110ce0a484329a2f0524794490f82923d623bcc1490ef124260a491b686d705241b54907829240b2365c1490d9524160a48f3091e305247a948eb8292453a468c14921d522ae0a49024914f052480847eb82921faa362c1490d8922760a4906c90eb052483e481f8292207a42dc1492019215e0a4900e8d7f052435f46bb82921aea361c1490d8521260a48f5a8fb705243ed47d582923d023e8c1490fa11f4e0a487d48a73052429c46c982921f4a001c1490005182e0a48f9084b3006c498423582921b220a5d21d0293499c42b8149029640ec94841c5891203920a5d291038a052c42b814907a20964424823508463a5a11ac0071212215c11a814907a2182c29f885b0656062c453817303f6241c2a68e9090e341a4063485b90ae052410d8fdb061603ac2418fee8c17215c0a483d101c621c448488eb0296100c2a2885b0c161184482485b9bba034c68b484990ae052410b43d18462085a12cc54510b507160a584032579063e29883608293215c1388dd32522052442b82730496052c0c78007108610640e284070f521bf405d80d31a1107160e2814a831f215c139814b031e07162248e98831f4a44003853f10ae09cc13882650496052c20180e3038a063c68a41c58296108c20387a90dfa02ec0698d171a1e052c2118258831f034c43a414990ae09cc138824b02960524315818f1c4e) (ReplayFast.packedGroup 6 0xbac0128bbb05e22a2c1728bb905960c9c0208bbd005a14ac29482ef05d60c94238847708d611e45e08bc9178627bc2f9864708b611540748009086900b61f1802d09ea4c0c29380630dae3f6457d85110a3a146c5e28bcd177e194c95c404185d60bbc1728bb905e22a2c016852b09ea14a40128bbb05960c9c0208965010a2bec17b80d5108204a429383dd07d22efc5e38f9f0a1a16345e68bc50bba194c94841298a5613d417782e505d62ee4192847108ee11ac5e08bc91786191c28585150c0a2f145e686530d3d035616583270e3e1b5c08a8fd9007e018c04c4085805a0352020c2eb05de0b945dc82f1151600b40128bbb05960fac02089ef08f2021457d80d58a22147428d8517178a2f345df8bc30ca60be48bb87670565021627a82f7010a019c5df8513178602cc8544085a14e04aa020c2f105de0bac54582e5177200945dd832500820fac27a832702522bec0b680850e4e03543698bc9251202345e381ef0b1a461459b41298a5613d4288851d0a2e43945e28bcd17862edc32982f908d620dc575408587d613d4033816d177e1c842898bc308d61dc2020c52b0057004c00b80eb13dd009617882ef05d62a2c1728bb9064a0b2c015802512ca0d6c29a802d07ca045401f8047177a010400980eb25fe0d048e986870765010616582eb05de0b945dc82f1151600ac012896506b614d401683e5022a01040238bbd010a13d41938129179a14747cf8afb177e0bdc09583e10e4e1b4c94481e9178e2ea42db904482530b2c17582ef05ca2ee41788a8b005600944b2835b0a6a00b41f281150082011c5de808509ea04a4288850d22162bec5df8bc322821c741f087270e422f243b886d308d211bc9448bc113de2f1c2f9856121a504a616582eb05de0b945dc82f1151600ac012896506b614d401683e5022a01040238bbd010a00fc27a8bc50ca604a424f84a108860d8c5e18fc716da145c3438681178204242118e1682530bbc17282eb17720be419387bf0f121bbc41f92890d422f1c2ce9044810b00fc29a84f5116202140948afb0a22147428b8bc5179a2f0c17c865308861efc3c48767107e0ac45758f58825314d427a82f700ce2efc7e28f9f0a1a2f0c5e68bc50ca6110c3df87b70f121b5c3b8883f0252111434f4443893e1284202836316da2f021f2cbb9151614d401684f50e2a20d439087b707ca110c57d82f700ce04a45df8fc51f3e14345e18bcd178a194c34f8449093d110e27a85110a3a146c5e28bcd177e0be47b443e58e2a1edc39088350e3e2ee4545802d09ea29a45e18fd915f6144428e851b178a2f345df82f90ca61a7c1f0849f0886149a1adc2eb05de0bc42918a8a86b303b446a402585e20bbc1758a8b0a460bac177871905e22a2c01292fe805b03bc0798afb0a222f12012c2ef05d60c9c012809d005a2cdc7ea802b0e3227bc1ad8359001210fa1acc2eb052600ac29a84f505de0c9c2f186870be610bc5e483b308f62ef41ac85490c6a206436a83db07ca2efc5e383cd0bb90d6e0158009086d0096012800d06b529a627a8bb90a2e142c57d8a691fb30bdc0954719864a123438c402b85e20bbc1758a8b05ca2ee419282cb0a5e13bc27584e5177a2f1407987230e361b4c97f80eb005e004c0158b3712ca011c1f381ef011d1c8e08a804725fe259438cc02b01d5035604d82ef05d6020c38e8bbf05ca2ee417b82f1151603bc16587230e523d9c41f8115261203545dd85230a6a13bc2758bbd1782011c38c89648a47121424692fe81ab0b2c04d82ef05ca0bac5dc82f1151603bc3918f67022a00fc36b80830e3a2efc19384770a4e0fac1f183e912ca2ef45e3809909de16342ee83cb0761026e17782eb01061c745df82e517720bdc1788a8b01de0b2c19384cd0a46136c26a8bc1178a143492a85351786122424289ef177602cc14b81290e4a1c84384876b25d6004c00b801b12ca2cdc04d8073175207ac8d58bc681070bbc17282eb17720bdc1788a8b01de0c7c29685330106137426a8bbd178a3f641fd83f907de2eec4b28bc7177e152c033812b0e4e1fcc232859d0b422f3432e86b681070f6417782e505d62ee41788a8b01de0c94335930101061c843b8847708da11ec5dd8bc313de0fdc7df93051779020e1ec853117720bdc077812b01063d9c3b9847708da2eec5e18fc507fe2efc033896481072ee417b80ef025604a41ec9301083222c41658115006605b411a89ef1002407c23d80d525d2020c40c896508020ffc5e38bbb0a9617c431a5301978211cc29386d702da4bfa38ec71d26013da632986a1076e128238ec2eb05de1c745e182f11516136c7b4847d17814c0617582ef0e3a2f0c1728bb905ee0bc454580ef064a4c045e092ff08e63efc0b680af0e324be44b2530185d60bbc38e8bc305ca2ee417b82f1151603bc19282cb09d6495423e92c1178a14545e6930108f627bc7df80af08ae4c1a980c2ef05ca0bac5dc865305ee0bc454580ef05960c9c9808aff0d422ef42ce85a1178e41162c685dc8e3b0bbc17282eb17720bdc1788a8b01de0c94165832708da411439187211ece4c2c08a8771007e0f841ef83db12ca2f1c5de871d01394c2e193832505d60bbc1788a8b05ca2ee407782f7208a1c943da846d063e136c26a8bc1178a3da4295848913de02cc22686050c0e)))) (q (q (ReplayFast.packedGroup 6 0x2f1407984d5004a0f64165809b1792020c57d804112ca011c06a81150e2e2f0a020c31f05d60bbc1728bb905e22a2c012852d005a2f140208bcd01e60ffc1fa8bbb177e11dc57f864d2339035602381150e563d9c031877322c211ec4f7409b85de0bac0208bcd005a0094192831f0be618642998531082e10e2020c2ef05ca0bac5dc82f1151600b45e280f309aa00942998531064a0be432984fb00822f242f986470c0a1a7c41c87b9010b127c2018438808313ec17782e505d62ee432982f905e22a2c26a802507b20c940418afb008220fc36a92e908da27bc0958bc280831a7c35086070c1216842d18bc3176e2efc5d48075220900b601285330a620bc417782eb15160b945dc802d1792010432686810cfa19745e682f901362ef426e80851786103421c409b87b20fec1fb83ef12ca2eec5df81f30a96141441e404185de0bac0168bc9004a01041fb8bbb0a960fec4b281f307de2efc29683d905ca2ee419282cb063e46745e682f90a0a16840418f6515f60a3414a8297176e2cdc4f780bf02de09e2020c2ef05d600b4012852d0a620bc4545831f177a1374020809b081a130c8ce8bcd081a0094299852d08ba0bbc175854105ca2ee417c802d1792009429983d905960c9c18f853d0a8a0dfc31392c503ba2edc5dd8ba9051a152c2d181eb1ec9026e34382ef05d62f24012852d063e2f0c042919d17990216236802507b214c417782eb05ca2ee417c86070a0210d47cd854b0b422eec1f88bbe80830bbc2e080250a62165c346402d804a14cc1928040804b0bac17782f115160c9401284db178200b45e48487008317cc8d08646805b0bbc17282eb005a2f341788a8b004a13545e284db1782495426e8bbd0a3e13341658327063e026c57d85110a6a121424489ef008203545e34041852e2eec5e1860717720be42a591b31f3a20440f981eb106a25945d486a300de3eb2016c025063e0bbc17582f1151613545e2850f0cba4672012c2f105de0bac54582e517720c94165831f004a2eec0168041178e07840948bcd010a14d434184eb0d12139435b864b178a16745e4854b06b603a45df408585de0bac0948bcd004a2eec0208bc707d200b41788a8b05ca0b2c193831f010a12042478bc313de499c32e9196810b0bbc17582f71782119c0948bcd004a2eec0208bc707d200b418f8bc90a960f9436a877110321fe43db80851786110c35b86b50b3a18142e4831b0c65110e17882ef05d62a2c1728bb90c9a19745e280f32565021617882ef05d6021454543e585de0bac17b8129179a00b41788a8b08860bbc175831f09ee140c5e28afb0cba467c8ab42f785de0bac0948bcd004a2eec0208bc707d200b418f92c1090e0bdc2448bc3179219744f7854b0d6e1ad42ce8605102e3fac0f584ff175216f45df412985de0bac0208bc7005a00945dd81290a6a11142438bc90a960f92222c02d025214d423382ef05d600945dd8041178e0fa41788a8b05ca12845e4854b088a116c280844288b715dc193831f0daa4c043f387f912ca17147dc859d0b422ea457c81de83c30bbc1758025008200b41788a8b05ca0c941658327063e14ec22d85770d021a2c35b8535179a119c2918bb905f215245dd8bc707d22f2429e853f25fa2edc304828d0c663d8c40c881312ca1b547fd85050a122ea457c81e08943123c97f445b8a760bbc175802d05e22a2c22d8bc909422f3409485350a47123c24392fe82530bbc175802517760bc454582e517720b2c19384ef09d613945de8bc1178a11c409444a1863e1adc35c86830c7614d222dc53b0a920bbc175802d063e11147e48bcc888b0bbc1758025177611dc01682f115160b945dc82cb064e111429a84ef09ca2ef40948bc4888b0bbc17583e505ca2ee417c8025177611dc0208bc707d20bc4545852f086a110e0428bc2886b140430386d5107e206434f86310c9a178c34643e585de0bac0128bbb00822f1c1f4802d09d64b0429a8bc3091214043038feb13dd0d6e2ce82ef05d600945dd8041178e0fa401682f115160b945dc832505960c9c29a84ef09d62ef45e0833508e204a45e685bd175246a43fc876906a64bfc00980ea85ef0bbc1758025177601045e383e9005a0bc454582e505960c9c9608bc30912499c4f740e9978211c41f480f309f21b5429387f90e3e3c6c2328115166e259497f803f00524b1a020c02d05de0bac0208bcd0b5e03a2095c0c11f7d03a6193831f0d6e1a042ee4041864e0bbc1758041177a03562c69188808300b4074853505de0bac1788a8b0082140406a404185de0bac0128bbb07c600b4074853505ca2ee417c8041179211dc1788a8b0ee220d417b859d02550bde17b82f105de0bac545802d004a2eec0208bc908ee0f8c3b8883501d214d41728bb905f20c9c2ef854906b604ae09586a286b70bbc1758025177611dc1f187c30f0a1a647f589ef09122f0419a834c85ef0bc417782eb151600b40128bbb00822f2423b83e30ee220d4074853505ca2ee417c869f0257181c06a412987c603cc3298aff09f64c0c5df852700c61c7c36b8fd9022a2bec023807112c903a617782e505d62ee417c8025177601045e48477064e13bc34584e5177a17745e283e30b3a194c27d901681ab2f0c960808589064bfa020c325064e15642ef85e10d0e1504322402d85de) (q (ReplayFast.packedGroup 6 0x28e24a8c031182a2d2c5068c0b160625d400c80b119c122664d189511262261c18180b1052d08562a085d90b1a177c30d889904292bee0bd817d1a1d2266194867b0c96121c33f91d50916103c5b642438486058210ac5410bb216342ef83290cf6192c243848b0a56434c102820703f6080430e861b0c2e08523ecc573076e234210ac669068e00c433d8329064e0c8c2a2854115fe092410a8b6d20f6439c25d811f02860f3c03e889915f62e143ec8e30970b39340bd89c11bb522665c288991c3a109470c489980c2391c6fe8e431aae22647274b8580c22e140e78d951b5a368c6cd8d3d1132369a5c2c031170a33d44a9817f02f638925c2ca91014228025b6c34715f12bfe0b0821b04852bee69284251a712be695e92af1d5d2bae17f8f6a94d335541128d78921f0c9c19491ae83ab05940ea48d591aa134426b8b9491ab2e142678b809097197c4254241854a17d412048b1860a1a7a41ec2e91f5520de200820723111c6697f871888bf14b4299845e903300dc3624803845e404c0be91e31005205e7a285f10df2200a409c037259d20461cb8534901f0b3c7c147bf82fa47d23dcc4870bee421410b4629843618a42a091a28f5b1434288807e8f170cc43e847898d0e17ea3c2c4af08791dc621784148ecf452421883c321c11d467598d128e570d9c3654727885614d2236c46d20251c8e211822f21991c7e01a8f5a8e3b197c96e471ba27e18ea139c2731f511c662ff90dd1f211c5e8b586008e2b41ec20c84bf102a0b0410e80ad021e042a381c3f107fe01e21b0c53d06c11b5e1e1837e8d6b10bc358cf41068d1a8e22880dd01991a2e7d28ff505c6048a344c703101d1a0e28584c68cfb0e942cc4679860e0c44082465d87f6165a1e8c26507a10dde01d857306ed194e2b885388c8f07b416a831c8c770b7c7ca46358a1a0fbc29a46338d62143c28a84108c633cdc2034619892e102401e83311e6d18260eb8172836706cc24491d12595181e21184090f4e1ebc79e87ac8b93105420984a3089e14d22e2c10d020e0b8c88d45bd853e18742ae8f7886e70edc2b9838906e516de1099038893715d424d86c48acb0e7c48b452380ee3f0c03f452199de384a26ac1a90b1512868af855688f7016c08544778696060c7d74473869634a2236c7c90fa1119677d845b88b237aa225cf2d0f26201a222c4bb0829110e1988035109110e618c92f4886b140457543e585ca0d6e27990d6858f0b7c18382c686b308142b19198827f03f409f43538512059413141e987d607a21a8c3eb07d225ac1038be8863711fc96f42f79fae00642a79206852f142403685a924950756351875103a90a56153819683b7076c036830119b50a361ef85a503b63d741df4279857a19a4189821a84770bf4283812c83c3005c145847901b505be18f832703bd05b621584148257164c8b48596825300f401a8d64822b05ec077c255212103a6342929e81b3150430085fb0476192206acff3068d026e23f8534811300dc487408585ba19e2020c50507ba1b52016c4df212e19da015c2050aca231a014c5611ef1009617782eb05ca0bc419282cb063e2ee4545802507b214cc0158bc109b600b4020896508020ffc1fa83fb178e2eec5df8bbd066a4bfc07380eb010a004c01487c5166e1e1c041c54f06a50106015802505d60bbc17882e5063e0b2c1928bb9151600b45e084db0a660f6497f80e701d6004c0418bc707e60fe45df8bbd010a011c020852681074bfc192853301d6004c07380af063e0b2c5dc802d1782136c1ec8083008e2ef41fb83ef17762efc04287710f8a1c843d9878702da2bec0608bc3069e1084225408589fe141c5e180c115f5020e0f98bc109b614b41ec85310082023c29386e71ece045407680ef01e60d6457d8bc501822f0c7c984ff07862efa016cbc109b614cc290847108e611d42348bbb179227bc5e183f707e20ffc1fe8619177a2efc4b28bc7179a0be42d0802d0e4603bc0958afa805b1c5438d88350fe61a8c23286050a921922015c0250a660bbc1758325005a2f1c1fe8bbb005611dc23c8bc913de17cc86a864680570bc417782eb151600940168bc707f22ef426e840112ca011c1fe8bbb0a660f641728bb9064a0b2c18f802b0082020c3c58333069d020e18f82cb05d60bbc1728bb905e22a2c01283d9005a2f1c200896507f22ef402384dd064a14cc1fe8bbb005601041f98bbf0a6210dc293917709f22f0c2068bc480831c7c37781150112018c1ac402d804a14cc1ec82f105de0bac5458325005a2f1426a804107f60fdc1f7896517762efc27c8083178611ac3e1878500560d3c1a883330a962c442f98bc881070bbc175802d178a009402083ef177e13e41fb8bbb07f625941728bb905e22a2c07984d50a6614b41ec8531063e020c5e484770a961b543b887f90f6e11942ce85a1179a1adc326867d0109020e17782e505d62ee41788a8b005a2f14012804107de2efc27c83fb12ca135429983d90a620c94165831f0be6191c30c84390c0a2f3422c82f90b4206cc7bf8f9b01b227ba020c2ef05ca0bac5dc82f1151600b45e280f309aa00941ec82cb063e2ef402084f709f213f45e18bbf15f60fd41f889651776011c0f981150e561c6c03186d31f42023c00b89ee80830bbc1758bbd05ca2ee41788a8b005a) (ReplayFast.packedGroup 6 0x23545b2850b0fbe41c212fc4f503a22e045ab8b4916fe2cec5b18b8708e20f740f282d50fbe1dd45c1850b11a9085624592c2833308142ef8543033100a6045822d033e27745aa829100522dc42c69049224217640f1832704022d1c2ce85af0b622ce45be8b7305aa0c0c3b5883509de1a4c282864d0d4100a6045819f13ba09045ba8475045a135c01485e10bbe45742c785af0b660852120c5f30efd08b615285f50c89067e24782ab0c910666154819f000e066210acb3916e62df45a38b5513ba14141ed830303d3079414888c280530c8c0f18329040207ec103820521d219240148b4716722ddc2958467091e2d544ab89dd05220b541f381a716fa06b62d786b8834f0c0c28087748117181430b861b0a82151430e85df0bb2078c194820103f6081c10285770b1a08548c7890f02c218e42f986852586035429a84f50482022c0d381d1035a2ce45aa8b7516c22ddc4ab828715fd06b60e881a709ea0f8c0d68b3d17262d945cd8b4b16b611ac14382d50eea1f7c46a85a90a1a2e220e8cb4505fe0bec5a841ad88e2135c1f184f50f8a1e1c07580130f79069e27a8b71170225645ab8b49170e2d8c5c18b3b08e20fac14382d505f61dd43ef88d50b5214345bf408b89ea058419381e304c21a74144808b034e0bfc0d68bdb177a25ac1a88baf08e2059470d81d1099e2f9c288850d00fa2c8c6cf41d18daa1dd43b0822104bd06b617f84f509ae06b44b48be1175a0f9c2348f9b0daa16a43b08bdd06a6146c05b8afc835b135c144847107c61b54459877502261d8401f90d9024602bc1a98a88827f0f8c23884d7027d069e1448bf9176a2f8c5f58bcd08d20bec0b283e309ae386c09fc22d0ee9022e27a813f011630740d68c5c81170a240d381d102a230144c182fb011507461f18e1b02ca22cc0248978834f135c144899718a6328c60c83e705aa11a417d8774827f0a2427a82ff027e074426b81a712e225f44c8816505aa05442348e190eea1db41c692e2834f135c144847107c6230c4b781651c3622cc0d3877483a325fc4b981ad82a2059470d413f85fe0a2427a808b07a60fac00c81ad17fe059470d81e905b2069c1678aa5011e310c372874f0eba07441a9806300ca02bc09f8b0c83d30fac23884f5063a1dd437684cf03d2316c2888b0c835b0bfc14481ac87a70bfc1448c49035b0b540a881ac8117135c1f380491166022c2348c4f05aa4b9a045c04907ce1f1436a86d30f36191c045839317fa018c034836307a6312a459c4d708e222ca34ec69d12f62edc61d8c3f1872135c1f1804908d222ce3e2879b07291a76147869d17aa2f444598bcf17ae259c5d5846909ae0f8c00c8303225e1f147cd87750e861b4c1168185011e1b04046469d851e0b540a888df1042302460384d707c60cd423887751c621a7471948df931631cc63b83eb003201241ca9089011d208618181ad8eda1d1c0d6426184c2321c5e98c751816261c61e82d502a20124181828f25c9098627a8161051209844c28bc118ca237c62b8c6b1806260423583e300920bfc0b28019011e1b9437686d3106a1d7418e87c524ba1a7c12f82cf09a220824c2c261051228545f78bf717ca2ecc4b6846b07c600644c28a2505ae435c5464a2585fe13d43ba87df09a216a45f8850d17d9285616a81511c360594616897505fe0a2400c920d0eda1d0c3a38185036205940248c1a84c30a245ef8ca1191e263c62682d505fe01249734241806209041308259130a2f4c61e89f182a233e24c2ccf925b634140b28bb302a2300a130c261130a27c400a8a1519f24b6c6828d2302ca0cd45d7815117fd285600a8a1501462ff250ac1651a0527c614989f112d225c44be899713220b5417d80b5241a1d7c1a949f1803633e496d8d051a46059419a8972930b27c44b3897b130a054400d8cf893e300544f880a3187127c667c92db1a460cd461d815117a109861308a03142a28944f88a2b144628c4181828f09ae0f8c16a84690ee909861308923124e2494495892d02a2059419a8e1884c30a241308a17140e28ec4fa8a3505f62bfe23482d509ae0f9c3ba4261803233e496d8d051a46059419a8a08848300c4120826113aa27ac4ed89d913ca277c4ee82d505fe0a1c234895189ae0f8c3ba42618c9609840518b528c97028c4aa4261851611d432583eb04c202d45d08b3f20e22d7417f88c385aa1dd2325c28b08ea2ce45aa8b7116fa0b5426b83e7118509861f5801703c233e4382870b0e121d74369808f04c22d040248b8684c30a2c23a82ff241a44bc130822116ad090659e8b9316ca2e6c4f18b7512ba2d6c05a828b03c20b54384920c842b15042ec858d0bbe081410381fb04020ca430e85450c36185c302864d0cf6434c3258467090e122c10a895104822e4c5b28b9b13c62dd45a5895d0a0202d417d81e124a21a7a120c48b0062121c0f1825915fe02bc1208c1b182a2ecc5068c0b12ea0f8c02481e11f76023a120c52b06464aec7d48487064e090c1208cf518ca287461e91a718d52db67f692ba95ff121c2458259006214ac193832302863ea4121824119ea319450e8c3d18d6469c601495180621934065895115fe2bc44e08b9b12ba1424458924922612bfe12c8d0302ca28a46408c6f130e2c6414992eb1f7607a212cc9a304b2263a4d1c019002a))) (q (q (ReplayFast.packedGroup 6 0x135c18185050eea0b5c16689ab07ca27ca0d3c241045a067c0d38a1d1442286450d83e30a0a22cc02582a9135d069e0cf828f05aa05440d581a7104229520d5c15105aa0a3c0cf88211485069e19a8e2c830b0664045822d034a17842c78161042a09042c683470bbe16cc2d7859d0aee4574014819f0cd6069c0098291051e0b2c0d58a0713ea28e45208a37146a0b540a884d70a0a0f6c181819f04561dd43a18467030a42140b28a22859707b40f38bac8357067c1168241052206ac0518c8e8357067c11682410522028c0d542ab8a0a149a0d5c8ed17be06ac0258ac105530bc41ad4291989a285c5fe8c531776312c62484750526079c18183db0a0a135c3b987750f320b2c16c82cf154631042799115220e00fc628826186ca0e4a0d3c577034e313450b8bfd11b6314c5dd8c4b189211d414981e706060f6c28284d70ee6149c3ba87c50daa1e6437782cf0f4620fc350825f12fa436c1af803f00c60e4c1de8367217a1f4a12fc1e7002a417a0d3c577034e097c13080a317bd09860a8826119f10a1e67b8e2f02fe386212fc57721b60d7c01f908d00c644ac12f81ed0355097e5ef8be317ba2f6c23a83db0a0a135c3e287a3077d06ae14782d502a206c43a587490f3a06ac6508c9919220f6c26b839306d21caa0d5c6cd060630546088c1308ea135c1ed85050da9069e1478a0713ea290451b8a3503ce0c0c16a8151034e24ac86d803f25c9069e1ed81e7051e01a402486ff0c8d0696014821501160904116819f0646078c1938329040207ec10390e90c9214ac23381ad034a069c0d5828f04be281c4fa8a39147624ac520830305aa14047fc911500ba28d41f384d70a4d097e12f82618146096212fc0a3051e328460a8bdf19360c0c8d382d502a2191c637822b0e1a1d0c06d9187030906ae0d68c4d142e313c4be8c530a02005488a803f00ba31241f384d72429069e0d38c4d142e028455141a7834e2b0405189b2834f029481641a581160ca4324852b0c8a119c29782150332067c1038031045a08040b090e9005209040d2801904be069c4f88718834f022c19486490a5e0c9c0d38291001a44520d3c25f0052022c0cf822d0482085419490e9033208040b0820700621924297852b08ce069400c83eb064606b419381e304c2069c155808f0dde27c44fe89fb13fe135c2808526834f0aac147801907d6023c05186e70dd21d1c384811f01b602bc0d58bef25d602d458081a717a506ae16a815103550986147801907d607ec10081e3033e098401f808f0dda0aa40518be518360a1c65342a9851e290c4fb8a09050f0c0c32342618652192429783270245097e014808b033e08b41208215065243a40cc820102c2081c01886490a5e14ac23381a500320fac19181ad03f60c9c0f1825f050e09841488c571432316462e82930a020aa4155c03f02450aa604786e90da61c243e2811f25d6133c58680ff18b50a462c6805d07650a1e1a3858d001a176434983b10b62150c8ff838300f6212c0a092fd0192271466e42618032081c1008261199601842c685d90a8633e496d8d0e84c300fc130858d076509865de80451549097e00c8201040e00c41c2834704be01846658049008e2a2a12fc327024600641f5832903c60c8c01f808f0dd21c2408f826118ca287414980db015e2c3c05a80fd1f7a30f20d2c201040e0c9c0d2801b04be27c44c080a11282445402e834712fe098619a8d0684bf25b4051896484570c0c3b741a5840e07ec100832703c60c8c49989271262248c492828f05aa06942ce85af0b9e24e43498501060619347be41a58bb21ae42c68939125a14041818950805308540cc808b048208b40cf8029034a0ca487486490a5e14ac10381fb04020ca419381e306460a1c12f822b07c60a4413085770b9e1ae418e82a916be2cdc280804911650aa615482aa863b192c49042a980920aa2155c0a313a90aa626b83e301460e544f587990a021dca115c32303c60c9c194820103f6081c12f822b052327940518b5c8457081c0fd832704c2163411542618bb21a4c2ce85af0b621934126829116862d645af826112a90a4632680a3049a27844f589d7124209861ee806906064bc484586a084bf0a1c4f18b4b16b62cf45c9829105aa097c5c0858d0bb21a4c2ce85af0b6219345cd824d207d097e4ae801707d62d6c1488b3d0092027c0478a810dd2047c38480db25d602bc05a8af116ca069e07e8fbc834b022c0cf8241033208540148287045a17042f085df22ba15dc2c6858f0b3a16bc2d98543068e058412f852f0a5612040d28b811736278c5a58b5b17122cf45c983e3060614040f2829105aa3fe43ef81a710821e945b288d50d420ee414f864d06c64b4c26141a5833e0904143822d0c560694115cb570146277a0f4c311065506961f184d7045606945d08b3f169a2d745c583030a0a07a20d2c24d066a3b947168eeb1cae154c3f187370d9e0692126c4ff0a022e420d2c4d7066a0f8c45987c502a61e1c0aa82d5034a0d3c12690328457135c19a83e313b227844ea89eb13ae14140f282d506061dd41158e2c84bf15dc0cf8241045a19243219085064a0a14342853504be0f8c27a828704c222cc01f812314f2028c05289a884c313d40e88b9b16962d6c59e82d503ca09843ba428788e211e44f1426189ae) (ReplayFast.packedGroup 6 0x370c38f8d46859b0c7487e828b05f10b2e19887d6836319ec2fd84810916123c233928701161d5427192630cca0b7c06c859507f20a9410e85770bc619340d8883d05ae0ebc16584c106f202bc16690ed0b3a173c2d9863b06560c7417990fd047e057414582d485af003c11f42cb8c72120494384e3055a0cc433d859507f20ebc26082cd0a8645b46e7820f0eae370442480351a890a2e16b835081174a1c33d859507f217ec931808b09c6143c29a863d0c720b2a073cce71b9637dc23b8de881174a1c33d859507f20a948b282df061a0cac2e985cf0116185c922408b8a56022a06cc67b0b2a17ec2ac80d90cce199430b82ca81b3498c16f867b0bf616542ac80e708824a1c1fc82a50aee193417884e3220e0364209821305820af4195820503f6081c181826301960d941458dd7088227041b380b7016a19244e1854505b50a2e22082630cf617ec2bb864d051626c41b3853509ea0da45148929144e28bc1f0846900590da6050813e86cf119c245831c86cb138c2868f7a8607123c86c80cf0a2214d2145c41304c6032c6eb40d9a50e498c33d85fb0b2a0bc416f855901ce1104152823f01b2123c007828b0b9e150c195863b0616032c181435f86be1c1497d89bf135a183414b435f8a0620d43908435025a01b454f431d863a02dc05a89c9138e269c1ad89d0863b26c41af85030166288c513831d145d0d7e58b8b15163a0d6e27f831d87ba00b2181c441000e104c6f68ee31da6398c77f81e91a510a2e27183f900160ebc26082cc81b34a1c271926305be19ec2fd85950ab20fe429a80d909720b32073d2870cf616541fc85fb24c60a942bb82f109c60a2c31a902f0a6a143c288850b0cca441c2ac86490c0a15148cc83590c3a078c0fd864d019e039c17c831d01422b7c54c8acd156629c41818a6b052d0c765078a2b13ca0b6e0b28e4885174a1c33d859507f217ec931863d05160c9c16f85df0b5e1992145d2630cf617ec2ca82f10cf617ec31c84810916123c31e8467250e138c2ca9263054a15dc2f1864d05961994883831d0656457431d92e106160b6c65b8cb917de309464d8a4f15a632a46408b2905ba079426f828a85b70b5c1a88add15be2b0c4dc8a8f15322b345598a7105b60794145c3dd0516430a1a8c0a11476296c52c8a470ce60104418431d83c608140fd820705f20b5c18e8a5901422b7218ec673105e20cc369831d13722a3c5418a9905b60a4c7fc830315bd0c760508a3b13fa24cc4f2804507d62ec217cccb719722fbc5c98c25149e2b4c16d82930606419c33b42f1854a1d548b2830d05be0cac2e985cf0c2e1924295924485b30a247be42d789b6136456e42d5984a32dc5948cb91726293c5f781e705b614241498f7c859b49fc2ef42cb8cf6165448185af10110a1e00d82871a4605f4680427584ea116410b8417082618a429e85f68557142c231852f098d0aa6119823706550a3e25f907b102a0b042fc42638a224aea130c20b045229a2120c32f071621d2116c4991eee4492115c72324f643247c64215a14205520f4c2531f4506c6005823e835719ec2ca41a780f240f403d41a5946202dc4e941998332379c2108df48333108c2128de4830b183417f828b016a06143b18262830b1834575415187d61dca09fc0b3016a2c6207fca55149e183451440fd95622b4c3068ad881171a9c35586490652177a025c301052d00a6045822d0482066410a8029034a17842ef915d0aee16342c785af0b66150c1a38161030a04fc0d3804b01fa2ef45e68bc1177e0a3c01f80a120062a2a07ec22d048206ac23c82930aee03f418180a317ca2fb41f1850501fe1dd43e282d7059a1e6c5468bd909e6400c883803f04c22fc207fc303099a134426e8bf1151a441c08f8bd901da03fc94d8b010e4201b48a040fd81462fda025c577034e08b412081ab00960544710404b803611e41498577048208b40cf804b18ae31ac62f83e3060614140d882ab0eea1c3c16c82cf01b62aa462280af023e0b2c07e8b0f18c906c626684d109ba319c55491072006311401f880e8097006c23c82930aee08b40f487070e121c3c3cc822b18ba0e5402581b0845708ac16c82cf03620e5462a8aa518860f7415584f3220e133c62d41e9803611e41498241045a028406d80af036207a46318c5507c622cc165850118c107a623c80db015e090411682a905e20b2c16a828f18b202d49758c3b161a0a7c0f442d587ba317463684ff11650b2e240846308c2142c20a428f87ba0a3a154c3dd154a2ab4147c505116506c601f9003154e2ab455284d707c6141497b87c2834f08b412081ab034e06c46028c0317fe30041f18505116600fc0259003152106c623c82930482054416a80a3183630b460f809f152e0bc42798123007e06c43a5874700821db426882f9184e441c60741ab83da079c0d3cbb301462ea209fc19f027e07b40f389ec827f0904116819f027e28345008a13141227b45058471051e0f8c26b8505118622cc17f82f90096280c50289ad053e3e5a09fc241045a067c0d38291035605444fb813f13f506ae50e81ab14310a461438cf9069638e20d5c3e3066a0a1c09f81511442286c28288b3007e012404e8926827f27bc4ff89f9051e0c0c282813e834f0904116819f034e27bc4fb89fb13fe27e414783e308e2)) (q (ReplayFast.packedGroup 6 0x276a0a6c0fd02b205340e88a7f127a29ec53289a9002e0d7a0accaaf0c1a2b220a6c54f14e62b3c5718507025b0f741e940ff9dde37146a5814d1eb5039e073828b13722a0c54c894915662b6c561829305e1039e0188b9304b2326c65a854f19c902c62338367016a0a2c05880fe80d3498c33d85fb054a021c2c9804b247a1924297852b0cca1d5494b8101016e067c1c282e700d2039c195863b0616032c6ee40e7843a0c8c0da81fd03fe03d401884130426098c26280cb1e9e039a080c7550cf61994931808705ce17ec15284c10582401416b81b7077102de08087ca80d319ec3328755015e43b42fd9263054a012c32485330a5e48f40cf8593010e0b9c0368323036e07d40ff9073016a01a426082c105ae0eba034c07d00d101b633d866524c6021c17385fb054a0d640af81c080d30f946a181111b31012e33d859324c6021c17385fb054a181431c82db00d20cac35486650eaa0afc31d92e10616138c31a87cb009613141d4853521ce0fec30d90d900c9012e931867b0bf60a9404385450b2618e416d806902b20b9c19586a90cca0afc3e5875509c618d418592e10c760bcc30285770bc6193427a850b03aa0b541c6804b016e0d84234829709b604b40f58b35186e331403683df0dd507ae34f883b0f6a1132096cc7d1966308434f876306a502de23483bd104e20d43d9869f025a07ac05b844c83d729dc59981eb164d04b663f8ab903d63222025c2e7054a0cac17985e321b202bc02583bd104e20d4390869f195e2cbc618806d0259012e6178b2d1986012c65641f383e60bda1c6c2e7054a0cac1798361071a0a241f3869f15b230b46608cbf05ba0d4c3af8ffa87cf20e441d88290ebe0d4c54b867718550e366438b191816012c63c4361815e436216ac36117262d9457880b705a90d86181869f107220fc4148729077a2e7c5b58af71ffe2e3c05b823a86072e845d38b91174a2a1c23481eb87be00b20ead2630cf617ec04382e7054a164c31c82db00d20cac35487550cca0afc28584f50a5a15140ac87cb09c618d418592e10c760bcc30285770bc619340ea81eb05aa0c0c34f8ba113d62e9c5c88ba508de0f9a181c83910520ef414b82d9814227a216acb9b15e22d2c0258b8883d7181432682d90606004c00d801506c24bcc4c8898d132a264c0f582d486070a4c181838d01b61c1441a869f163e4694583438d88de11d4594430385260c0c1c688b110761c2406d846f08ea32a21c6c293195e308c63f846f23490c0e1498303071a01b409687250e121d7c06d835308de11d4640438d953e028461643039162012c41d870901b611bc23a8c2485b30b644d389ad136a012c4df42d985b20c0c5068a550096272a181c4db060610741c6846914b6012c50742d9949629345058a2714920b742d181e705b110761ef8a61009628421c6c3511f32298a181c43513990756931867b0bf6021c17382a50b2618e416d806906561aa43aa8665057e142c27a852d25c21f2c2718635061618ec17986050aee178c32680b50606016404c8f7100c6270409f838d03aa107421ac9d1139e27240f5c3df07a5075652d8a571456283c52381eb0b4a075220ec0b708d2289c5178a2d07cf0f7c1a8438d9452293c05b89ca827f028409f80b1965202c464043038eaa138c31a92630cf617ec152866525c2021c173832b06160afc3e5863b01960d6403242db87320e8c29a84b50d4e1d52034c08703ea07fc0db83230cf617ec31c86050b26498c1c683ab074e14d435386650eaa12e431a80d90a221f2c07a8213019e0c0c032c07d083a362c16682db00ca028403483e6883b01f405a83e50837365c0888d3c86d302d41b48a471f1227221b4c369014232a2032c2cd05b60284536894500ca2a521f3ca6700ce24fa1f2c2cd01420b6a034c2cd05b601b403480a112750e3633d85fb071a185c33243d388d20d421c6c087036a19ec2fd859324c60b9c152861b07190efe238802c871b0e34160823e877b1364339435189b20d421c6c087036e19ec2fd8413071a185c3aa43b98a5e14cc1d743958cce199428784c50a5e14c427186490b261a941c9c2010bbd0e3627184c50a5a0eba1acc2e7037a06fc15e823e86a31dcc414867282a311ac0a8431d8a52138c9224317816e076a17cc31720a10bde14482f182ca0bda0d8c4d90ce613fc1ee9096834b19ec332875509c6144408184c481b3138c91b408b8eaa4594357921c810f19ec2ca85fb0ab24a1c045875509c6498c33d866501b216541fc85fb054a15dc2f1864d0362192431a85350c0a46641ac861d0c3613d428881e303f6081c03e91070606033c0d28d8b059a0b6c20d841d01420a5c3398827105a20c441a87090daa021c49d88b1129d021e04383e101b60a4c53f42db85aa0b6c5928065183d0b6e033806916050b564cc889912e90b363e0892f123e01b449241a5859a106c20e80b50142069452c8a4705aa24ca0d2c1a505b602dc7cc892907c2289a16dc91f13a2272416ac3e1005902d687e89b1016e02d44d342cd85f204fc4e580b714510a5e5688ae714ea2a7455b82ff052d06c633d85fb0902122c24784670a564a1c045875509c6124c33282ad01b2100c198859524c615dc2f1864d0362084c16082bd2576441c1b284c50552032c1d2839f03c608140fd82cd24ca) (ReplayFast.packedGroup 6 0x15dc3268fcb05f214547ee853508c641ec1ec83fb015e1f2c034c0690a3e020c3f888290ce62e3c2838af68107020c283895b1f622e32041caf51f722ba2034c06914fe2dcc4ad8b8d17122e3c26f84710fcd01a6041806917462d3c0ed8af681072bc45a581db172d01a61de8351104e11c43908aed168e44c44ab4051809619ec2fd855d00d219ec93185fb054a012c31b853f0a7601b42a480870aee178c326808300a20f6404582f901622e2c5798b7717262e7c28380b2816302c427f850315dd02c605883d3171e2e8c5a78fff051902c65b28af116962e2418b8b96811701441ec808b009614ec041867b24c617ec15286370a7e01b42c980870aee178c3268665255a02dc0e880e7049a0b5405880ff0c1a29ec5b083bf16c903fe1818b9a81cf2e2c5d08b7717262e7c28280b388e20d42028c04b0a76020c028808b0cf6164c31b831d24c617ec152863d010e14d4287866506b20eba058cba70c1a2daa028c67b24c617ec152804b0c6e14fc29d806d0b26021c00492f300a1022e025853b010619ec2c98637063a498c2fd82a50a7e01b4043875522ca4914186852d011606fc0ff83af0012014686e89c100a1020e025867b0b263f2c20981a480db16dc81c830704f50146025853f0cf6164c04385fb24c60a942bb864d019601b43328755016e4ab4028807d1b1501466e685e300a101b6931867b0bf60a9404382f900fa032c025853f0b2615dc2f1864d1b9a017c0288d8a80d3012c33d85fb0c7a164c1cc83a30a6a12d41c14051859a42e423781b101ce02840e78b4a809719ec2c99263010e0b9c2fd82a50aee178c326804b0c92067c91e92970a6614ac233806905f201b402882d701620e9488691ff0f9602cc0418f710362039c2ce92590d720c4c06589c11a8a04446e040db99ae044466340838f9605d4018808301fe036c080815103ea0f740f541f581422b3a0f5c4ff06a20284571415181422b6a080c99f15ae32f465a8cab07d6040206dc01b0526153c7eb8d3719e2347469187f9017a1c3406d40ff81ea0fac07f89b714a6293c522810189fe00b207fc3eb01fe297c52b8101149103fe00c83eb0a9e1b447eb40838f96020c07a8a39147e28ec51e8151146d02ce0ff809906560c6403f40838f9602cc0ce80830a864962059c7cb033a020c18c843910a209ec5b640838142263c64d8c93193e305459084df060202cc97c405180da498c33d85fb054a021c03482f900961924233852b252e48f40cf859305ce15dc2f1864d0826450c02f8051061a198410982c106b21ddc35c92bb256a16742a1803101ce020c07f819d92862b1455f8ac3158e2b040a8c3ed020313fc1e940838196020c00d8101016a3362080c01b014205442a78101196a33fc6e48cfa82a333340888cf08203153c0be8cbb165603c4675408380fa03d4166801919a233540be8cce80a319ec2c9808724c6017c8a185fb009648f4209820b00da0a9403482f90c92119c29585330a5e4a5c0cf838505ce068c10e85770bc619343338101074a3d3c26081c11ee24ad419181e300623f7c2ce85430106039c0a8829100a20444665801b003203d2028c05101ea26d44dc89b707d613fc1e989bc80a3006c0ab8ccb0e6a00d4028415181fe26cc4a18ac5157e2b0c5638ac115262aec14983ed09fe136417a90ba81ff04b404280ff03aa24aa096ca3f0142327a07fc82f0fe6067451e80a11939039e0d880e712ae2dec5bb8b7916e6137c07f40e781ce05441f58085005a20bc3f9819d173a13fc5c640e792be256c1ad8962810700c4073808303d604b2041c1f5014203d404185210842427c6fd41f584b233b46748521066d039e01881b101ce07d433a83bd05a62af20fac9bd03ea2b1a073c827105e1d943f980e7033a3f5c4a140e79376039c0fac521050d040602f841304160be417385770c9a13140768fa9062616dc3bb81bf065616742a183af256a078c1408333015e040409681eb036329fc53e8a81150606c454241eb82a20b740428827105e1d943f981eb033a02844f341eb96de2d2c17a82b082a32e645cf8b8f1746136c07f412d927a2484050895c820304040a881d5128a250c4a68947129213fc09641d5814226744cc89a106b6263a0acc94b0142267a0a8c293002a036c382870b0eca1e1c3f9819d01ce0fac1a7414d8cee028465e40e7991a305c0738ac4820303d4041c0831346006451f8a3b147a28dc26c80ff89fe1fb207ac933123a24bc495835b126d020e0418a5714be26ec5288a49147a136433b84ff10520542041c3ed0b8e1fbc3fc87650ed2020c5198a071366039e17a82d1056101b6034867b0096498c2fd923d054a19242c9808700da199c1bc80b108260e542dd90391f5102c6931808705ce19ec2fd82a505ae0ee40de823e80db01a433d85fb24c60a9402586490a560c342dd86b880d319ec2fd9263054a012c32485330a5e48f42c980870cca1d54080835900d20de41b2902b075d01a6931867b0bf60a940438593009648f4324852f0a5619943aa929702020d6405b8493055a119c0cf83850aee178c326806900da0c8c0f181f503fa07fc07a80310826084c13184c5019601f47a780b101ce03fc0a6815903aa02841668d9124ca36320eac25919c6440466f415982b22d943068b9a82b3093405083030c1a))))) (q (q (q (ReplayFast.packedGroup 6 0xfd403843058aea1f6a07ec41f089203f2181c441201d07be19781ee86030aa415842ff8d1e0bac80442fd8582205491084c1107a042a17dc1910c110be620a82191f6e042a17bd00302150bd6795901c85e71e0c40342f188921ffa16ec21d209e16da16dc48301b10b66151905085af0a6c150821685ab087411785ff1e050b4e1d2891685a318b44058610859b1a042ca42b1a012085c132832a852f099c10b4293a2ce0e041d1853485230f2429a428d8852113c207428b8742245a144c3c70a690a1e01c91b084c7098c1438bf30bd62fea143c5e90bce2fd2131cbcb179217945e04261a1463f9c811425fa436371a12ec3311d1d08ee0be823b23f9096683e91fc849b479480a423ba3621cd2109c03d259d07f619782351b5107d612a91f683e70cbc2b787da83e3212437a923083df00ec11a401592a63cc44b88015140d079e251853483c7106400c8af883b7089c0d241d58bfa1804243908483a3353c6af82af1ae506c601b83890d7906960c18154833b48bc00c41898662181a0c3c03d0935061629691ce82cb15c432a415985764a820a8c3091f1d05362718f86828b0b94425413f89c618d2096c4e523a9044e28e925882030cbc1b540ff84f2495a07ec3310c6103d622f925481cf120429a40db83524072065c33509ae40c41a640b787d2153c7eb8fb3069902d61fd8057076102ce88583fd0b2d02668018598811f100432e402d80f20f34016408da52a118a045c0511db208bc7154087840e4a72042c3cb23fd01c603891748107094c7a9406984c229a41178d5280cb34bc6c180811b75017e6978d2d0b8634aa02cd2790ed501461129238809740bc20b4041884239f2016c3c50a69006693180870032080433d85fb054a0b9c19581f30cf6199435486ad0ab2177c2998648803319ec93185fb054a012c31b853f0a7601b400c821b010e0b9c1528150803319ec93185fb054a012c31b853f0a7601b42ae85930c7a020c03480870abe01442a482e70aee178c32692ad00b2017c047802d1f960c34330917b065613d40f180cf21b200c40328041059a02143f98019027a24d2042c82f0f76039c52e81d1137a274452c84cf080a03c424f40198da61fcc046813d003228f2020c0650082022c04280b701ce20bc3f9813d03ea32aa042cd03013204f407f8165010902663fc87f10dda20a4046825f01ce019c582408b82b204f43f8882901ce02cc05b40658a4a019407a81d50116251a032c3eb07da0f8464a402d811e498c33d85fb054a021c1ac859300be0b9c025863d0c6e020c03492ad00b214fc29d806d0aba157c02885490aee178c3268755022600c401683d90a4a14d404c84b900fa032c03280b5059a03d46c583e106d102d60658041011603f409f80da811702840ce83e907ba07d2020c259003602840ce402d80be0a9495682e70aee193401681f1027a01043fd87f100c61d144148101059a0a4c045823f029e062412c801b002a0ef44ca408b9f520af43268577054a4ab402f802d03e201040318101059a0d640dc916b0416022c09f80b4805b00b40f781e702b22492089d0d900f6033c080c5110616040c0a2402d81fe00b4042c101153500b61448165005a2b6c5678ae5137616a40c2402d810a20b43a1818704b2028452b8a5f149213fc01640ff945a320c0508ab4811f498c33d85fb054a021c1ac859300be0b9c025863d0c6e020c03492ad00b214fc29d806d0aba157c02885490aee178c32681eb0eaa036428583d908ba118c83d80af03fa06e4195916b03c6082c04580c1224e018c020808f010a209c3ae810101fe28b40508c8281ff0a2407f816504b9040661480a1142103fe17d82ff1869023e5678ae315ca2b144a58ad7153626ec26c850508e2484c12f4085829a021452f4041834a04f43fc87f11052021405b81d1025a076c05084db0082298a045c07d020203fc05084db047602dc20d81b1059a022c86e87ef0ff21fec009875d0dda0934109828904ba05947fc89770226023a126cc71191611c4020423b85ba19dc413882f106620d43f9813d04763fe41448c8918f630342828f550d4108ee1098c89060a2c6a109c2fb05fa0bfc58341fd85ce07ce15e815182be08fa07fc1d10cee209c41787210fe604f407f410182020544563894d15c62a740f98ab683d7145492141e18eaa145492241db88ea11c451f41d1993e32f464289a103e630aa0d8cb31194a2694619830100ce11c437540ff99562cac64180ff133d06962e587ef0ff21fc441a86ed105206c41de81a5016d06c64a38259011906965738ab705fe14142d086a082a319cc1de851f15ae2b2c54b81db14dd0406413882f0e421fcc080813d83e2172a080cacf156a29cc4a580ff80ce08ea073c4d3077a021456a402d805a0f4c2358c9c813314ec7e585110ea901661fd81ff00b2026429a832b027a01fa05bcc9718fa30844cd81f3196102ce4c4897702ca169473340b18cce143c332408b87be172a041c53b063901a61f786351f3e1d52028c67b0bf6012c31e86370a92164c931808705ce0a942bb85e30c9a014429d853f0aba01b418e80830cca1d5495680b701b2142c1ec83fb08c602bc03480c106160cac0f1808b01622e6416c8a8481630ef40428a80811720b441787090fe6172c5bc89e712c207845b440838a92) (q (ReplayFast.packedGroup 6 0x44cc230852f06620cb4771800f1c6e0cbc7788001001a0d1c6be8009070a06a4694920b0e6a1b84792804f1c2236d4260868a8183188419785791df602ec77c832d1dc2145434b8441018241ec25f842b024e03cc779853b03d61ae4089831f221103ce83d8419065e18b4307880d100a1bdc3e487150bde08a476840c18af20cbc1968ee10c423bec05d8ef91c1e030423e840d0856049c6bd811d01ee044407981210225049e197832d001a3b8207bc32f1c1e188477d80bb1df235ec08e8111111e03dc44481eb024314ec7798643075103062bc832f1c1e0cb4770801f1dea1054252800f001a38d46bd811d03520302079c32f065a3b84215800d065e383c6bd811d0222220a078c0f701e222d4090888481d3009434a40bb817603961978e8c81af0474060c1c30222221205dc25d09761dc41de40b9865a0cc4771801f1e0214dc23f848108fa0d1c2fd85ff001e0e14335821d09aa38da05bc1a7013a41d4191905281330e74408405b82fa03ba024c05b013101160248045008e22ea024c88b0092221200fc25d003e0ef405b839f0172079c1bd851302da14d205cc39f005e02ce2069080805f0d1c1f8837e803f02dc197832d1dc2007c05983d9074e0024693874d01720d1c00780e507e20d541ff802f001a38d40608ef300f235ec0c18db30102213205cc32f1a4e03441968ee10832103421781c522fe45f477c90dd015e030410b8285054e1194768800f23d208a471a86f50dee238446b88a31136239446e8733100209440c084fd0c5e13447c690ab0be102ce00f832d065e3b8405b8441016610ac217853508aa3bec22b81b301723b42059c01f01860cbc1968ee1016e02cc06a800f001238d40728d271f9a02bc22b82170a7e11940748ed11cc201440fa40b3803e0b6c20a401f8176007c196832f1dc2035c1c6842f1dfa03a400487711a4e034c2328deb08b602cc8719157018d02ce197832d1dc20e9c1a383551de6003c71a800d07fa14c47e280f30d323bdc2df80b30a86072c0d187411cc103ce48580a3014223a47f0889481d30cbc1968ee1071a3bf421780b70a6a00341d586851af603543b8863701d2139c2538efb1dee18cc70786990222225206bc0bb003e0cb41978ee1016e3be406b80f30a6a00341b583ab1dfa035400780091c6a349c11780d308ca37ac22d81270496438c8fb853b1cc23bdc1388699048a23a2093c32f065a3b840048d2701a637ac77c8e35045e3bf406391570a763bdc34c890b11d202841228895082a0d6c0e340f3865a0cbc77083a700120d1c0078d2706920d5471a80d31de6060c11781a508ca18b425040d7865e3be405d801f065a3b8405b84190856103429a83d9074e002469380d301ae119422d80f30ba2003c71a853f0b2e164c1178e61034619ac363901c81e70cbc77c80b70aee0cb4779862d0c86243447c84d107221e743cc87f90ee613ec27e84f91236227c48090870b6a044c46989110b3a3f4a05dc01f065e115c6f580d31a4e0cb419780091dc102e61978ef91bd60cb4770820b04ae08a405c8ef30a7e003c13f824511ad02e65859006803f0cb41978ee1016e110405c862b003e0eac1d3853501b2115477d84571bd602ec12d82571cc23b4420a853f0f7102ee05d86890c25007e05c862b065a0cbc770857710da03cc4398347001e135c1a480091c6a349c093886f07b60e443ce87f9027a3bcc0c185570afa007a09ec5490ace1584430813d10f1049e7e2831b0a764782079c86d065e0cb477080b7085603cc437851307a6003429a812710b903ce1ed8577065e0cb4198842b081a21dc26884f907221e5c3d087b70776127403180ed01e62174006811c81e703b407880f310be449c43440b9865e0cb47708577066221f416b8ef9077e1064215840d10ee0f1443684d1079a0f4c43784f907b602e41c886fb0f2e1bc43d087b723d20eec24e8ed100c603b4078912910bd0f4e196832f1dc202dc289800d0a6a35ec1fa804710890f36436840d10ee10ac20c80b70aee02a442e86f30dfa02e44378513001a14d4093c05b20060fcc2cd40b989a20cbc1968331088213e41ed83910f2e1e643d087b70ee60eec24e862f08ca049c05c43c590fa0b5c1df832f065a0d1477043bf865e3be41968ee110e617942f4887f10ce0bac00782450492105414c812d04350b5e196832f1dc210bc2fd868505ae0d1c20a886d0a16003489a8d7b20062114023885c85af0cb41978ee1016e0e9c06c8770816f15dc197832d066214cc233847f090211f424183bd001a003c1a38009073e35ec6938ef108a2113c6f58efb01a621cc43582d70bf616342c8900310f2218c42e80b7008a2184963884485af21f41978ef90c5a17942f48ef310fe219c2c682eb048a15a416b8248877b0cb473e43a98c5a2242052c419043a029405185ff0c02437480189a8872b112411784232196408a18cc3190c850e36217801886d710ac252841486d314d48178457082d0bce3ca82f286cf17042cb436189560e0a1afc4e9086d0d6e10d82df042d0d663368eae86a71dec48941e7895e079a1a8c3a3073214d21a7c42102950d36196914f06750cde21291c0866b05fc2aa431d83160634195431996ce1204066418983120c5e21084251e0506267718ee903123b9a189c0391a750c2e289807880e3) (ReplayFast.packedGroup 6 0x86410d84170532030c14180b30a2607147e283f307ea003c05d856900620924695816f002903a61bd83c10511007e1968e7d0002007c16d902b0826105c1288fcf01b30fcc87040a1885e40ac04fcfc5068d019600080a100ca16042c288f680cb000447e8583122900ae157820e804b00041de802b04ba039416d800900ca0094022cf4f22e201142cb40259d26097407282db077a00240328577004a10ac346800d027a00ac0e192ef014100961de800900ca009412e80e505b604f4015831b039605b4074808b0432085c209841521c61e7c88380f3013e0362032c0e504ba0ef418d859d039600042178065068d009610e83bd001a15dc09e825d0056072497780a1004a1a3a0e4c2e704920ca40e440e98aee0004074419786aa0d1a074c8dd11c615fc2c180e911cd04f600783bc81af0f0c14840a18002232409e88ba808b0bbc8d6402b865e3a3400083bd06361674050802b001e0814059804506620dfc1c0800907e614341a38295032e10c4128829b05423c0c6948e37019a08bc6f680d310cd028612e8045077a002400690db01420ff406b82a5068605b47e2841281af0c6c2ce81cb065e39840e78db300f6035c03b40a1877a002400690db008a0c6c2ce81cb065e028473081cf1b6601ec03b83f301af146c1e740a1877a002400690db008a0c6c2ce800106620d1c06b82a507e6028481442a58636072c03d82a481af0ef40008359068e003c004800d008a08042eb85d301ae094421e4359877a0c6c2ce800107220d1c10083bd001e0024006804506360cc41ac842f1cc6035c0e787671b690e468ad90e10bb50d661de800d06620c9c100911906b21754050c0a122e10d661de8009001a436c0078045063616740e580010bb2215406b853100f60df416d8695097a0f5c07842a587ae369206bc3311cc63c046be8d291c6e06a40bd88a0808b011400f83bd06361674000853f0a8a43cc2ec8855068e14b41bf80d7243d01161de831b0b3a000419882a5001a002486d853f07020dfc1f9915b0a1a21541c983270b32071c2728535008a0d1c050c2511d1d0116007800d00020cc41a184131afa38dc02280a0854b0d641de832f06623bc48158ef90722003c1528e3503960ef4197800902e6349c29f85451de6421477d81830c5a22b21c8c3bd06b20cbc1988ef120560ff419781cb1df20ef418d859d02e614fc2a285bd1de6177c77d83270652003c31682491c6a08bc4724359877a0cbc19883591de240ac1978ef9077a0c6c2ce800f1c6a05d4851872f0f9e08141c8839d0a7e176a1cec1750b820cbc2e88ef320f24a0a1c8c31b0b3a081429f85de86b300048d5837e86370c6c1de42d5890a11fc20940a190b20cc4297848b091a0b54422885301423f84423431b81ca3a5418d825d06830d0400f8412868300040b6800d215a047416b800f25de070c45f88850142218c241841286370cc47478001084e0b5a032c16d001e40ac3b8800d08fe142c7e2913503ce01ec1fe806482db128c0b642db8002434216bc37f07020f040f342a5865e0cc47788427050b00041a3427fa222033a131c32721ed080e0938649064a0a9447f41278bfe049c2fd4001865e0004746402384060fec02b80230139050e0fc8142800300041de4251884e079a079c88d110e028c42e4001800209740798416809f013c737412785d61a4a079c00104ba0e5c0f38427082503c66df8db91a7e365c6de81110cda224a06cc8791102168c43240b99b12044470a4001877a0e5c000910b04ba0d0420a40b787421712027d06b1c0500061a28000802f070c97788c1112e232446580f10c9e3852000c001001a0cbc1988ef1003e091c1d84001809e1ac40f384810a16172416d84bd07420e7400b800f070a02cc000801f023a02e486f923f016d02e697788bf10c602844424017802e079c87740178012003c0598001003e120424185690a7620dc2ee832706524b442fd8249002d013e1d0800f070a000400f83310a6e3c147808e371afa06a4027848105aa02e41ac858a809f0cc471b801f1e020e846be81a9073a026406c85170b8a013a05bc5370346482405d8f0f1e0e3c2c71c866d01e502ce07283bd04ba02dc28980b3038a049c1ce83791f8a1ac200bc1c325de098c45b884f10c6005c6984127877a097405b851301660714072812708fe3f140f3816c838b11f43934127868e0ef2059c0b7077a0fc41f7834701ca02cc12e40b784ba03941de81270a6614ac23f847d0d6212f40078451003e003400492c7016e07140cd854324e601920e2c3bd024e11f4072825d0a6614ac23f86b108a212f40068009016e4b1c007853b0ab60192093c0e5077a049c1cb80d9070506ce78b8f110cda3c520c0cf131e2e170c787412786fe0392032c01f03864bbc45e884f118a049c032413d8afe2312093c0010b42169446591cd115d048604c837e81ef48fc272877081e708bc2c540d7885e0cbc7798efb003e3bd41968ee100023bf44678ef90cda18b448c868d09d613bc1a340c1901a1c0493040bb81762444479854f115902ee05d88a50a9622a205dc5510a9a23ba000c00104ba02ec25280c10cc613bc86840c181760974252832f065a05b477040bb800202ec00f903704ba12ec072404f81ae3842000c0bb003e0cc428a862101823c0490f8f0308ba))) (q (q (ReplayFast.packedGroup 6 0xeaa042c085039e13048ff922121e23a3a1a4c225081d073e0e78e02810b0214710433180ba3e92042c0850662139a19dc33b067e0d2420c849086630bf491083a1070a001473e8d091cde05ec3fa40859c420cc41a784e724420e7c0428d631d2a3a4c2b580db09a9072640a81c91f510d3e73e84e724420cc426085c5025e0bf46e9806b1cdd0cc626f834f1c06358c910839f070a4bbc0048da5066234221a7c34f1cf913a6210822516250d3e2739221070a36946b18033069d139e70184df839e388226cc22507db095420743eb8a823a22144d0992431073e1f68289039e4bbc2698e950a760faa1f6c4d705120fb426c8e7d21c20f2c74a44d99d2a0f2c26f91be87db135c0e7828907e23a542a084d30292136c737428989b2073c14483ec87d70fac74843ed89a60fb217ac76700310a2673e839f0012134c68482f50512068c11792871d2d116e22d840889c71cdc90c44dda26600c226cc1cf09a6135c00183ed24fa486420c84dc89ab002468443f38ad61622126c035007234fa0e7c4d7049a135426b81cf049a0fc40a4d28b1d2205f40a484330e7e0874074424d89ae003473e81cf000a0034684817b01e215ac749918b0926100c0f1824d24323a5c39b91ed0c290a1e6f783f31b1d073e14381cf09ab003473e923b1d29073e00681cf1cde13641d2908d09aa39f40028e911a123a5c113841f218d136673e80051a1205ec7498e9107b30d2c1ec41cf8a7a39bc0e7918b0926003473e80051a1205ec26c87af0812137e20c841f09bb006474b44d98e7e13620e7c53d1cde0014684859d1d263a6485781ce87db0fb47494287850e0fc47378e950a824a2c26dc1490e7e3a440be84d9a0ba3a621f8c53b1d290a1e1438e9107e63692143c59d25160a1c8c583a5211a12d41ea85d10b2e00140d182f51a110a1e2ce80051a120fc41438db887e342bc1f88da487e700e41f944d78af23a3a26ac67b250e164c0db915c89a700d46b144cf887205a2143c28702f642d2266c17b0872426a262d2251cf90b3e0e591c90e624a6202cc2cf00b1129617582488173034405c44a1843a092c3df449f8aea123a24dc49b0815127611380e689373d441b8448f80760052242c2ad0ffa086223cc3bf0eb111d679a834088df095c207446d9036433c2f844698f9e0d020edc1db0e6e0dea233c7371b8d0a36297852b098e0a320e4c24b0391117e29884c688b73d441ce4455844a0832226cf2d06d90bce00182f2887308d439f43058ae63822000c001060910d6000846c85eb000417a428780020a1a11dc001047510ce00091c485a30004168425980020962218c00123cd07c600081f084bf000412f442b80021c7a20ec0010ca5022600080888837000432d440f80023d62202c00121611006000902087ff000450f43fd80021b021fac0011d7d0fce000922a87e300048f943ed800236ba1f5c0011add0fa6000843287cf000468b43e5800246521f0c00123750f7e000890687bb000447543db80023fc21ecc00111550f5e0008f6e87a700043f543cd8002424a1e2c001103d0f06000885a877f00048d843bd800245ba1ddc00110ad0ec600086be8757000435d43a980021b0a1cec00110910dee00087da86e300043ea436d80021f421acc0010fa50d0e00085388683000436440038002000a198c0010c150cbe000872c865b00043e6431b80023cca186c0011e8d0c061c491d885b7106447842a586463e1214dc42f0d6a40ac1a3850b25510a562ba80f0852310bc815877101ee1a0a144c0011e7d04062108100846b000411a428580023cea141c35b05920c84124425d8712206483190c084a3087485f410186da04040a58371220104760be811c84470e240a541cf82f6095408e41c9843a47da0e2c4230452088a0d9c0c7223e03320b7c449018303048c641679eea0c020a0c2a9043104f6224825b24c21cf482d40db800241f406d411d80021cea079c001071e46da078c00102f61b243e88f1f1e7a05a4850900c81d3410410b40e7800242ca072d1b90ef6059a064d1d32105011e21480468187129421640bb8702459c92040b9844a452a059c50b01cd026e285809a813f49bc74d40739a3e0432033c2df0589019689b810c804b0504064401f9ce63b0c70340178eaa146492240158d960006072825d000242b400a800106fd005600a801f05b600041de816d001e00940328017001a04740e192ef01722212032c3bd002a0d02012c09f081d005e16d8001002a0ef400b80470c66007c0b680a10d1a003c012832f095e079c1ea8467001a04740e192ef115e22ec44288c9119616e403981b30d3601948cd884e808f17242578414802f00541968e7d07e20a1200ac01f05b600041de842b085e1a3400a84bd04a2005c00783f307ea003408e81c325de019445d8885109e011c6c0401780020ef400a82510dae0ef40078015077a094425e84af085e10ac00f82db001a1a34012811d03864bbc45788bd20fe225c0788067109e10040328e92802b00041bd887b05b600041de8427085603a406b80b3002a105c28980bb001e007c217868d2252003400b40bb861a1ada059c0b3077a10ac21380d7000203a416d842f001e0094122808b11b22334184816f058902ce1de842b084e035c00080e905b60ab400a90ad009d0056217842b004a) (ReplayFast.packedGroup 6 0x152613480df018d14e629683c920ed147628e84c30a56445a294cfe300ce041213fc5290a5e117413f424f882e093c20a448d854206843bb8249040a06aa1e9d26d07a5009e246802701d514de2108dd8889715cc22544f581f23db479143c189ea3fa2181c0d307820c0c0f8452186421482293c4b3079d147e050851e8a4b120409345218652099c284451b8a56144c28d827e8a3f43848a4804501b20f5228ec50b098614bc22e4465885a1192275c4290af50cc625e833101d9078620b841503c207ac275909c8a330b8c0084309882a23ec20b40ed81da1052171c12f1fea3e941718053058a0c2403b451584e221ec8948fef254a031c22880ea866312f419890ac8a1f47fc03a85048a130aa410b4507825e0c2e06380cf01ba0084185845c8a0b488426085c48a0704bc8218fec82871eb40a1807e88b3116420b40f581ea118c28b81068a0309c40978fed254a21c227fc0371aa113f61cf90d089f745c402284ab01b20e441c983270d22087a202c4bd0ee10a0e141821a880338a46fc8401080902861cf816d0141012e213804a89f300d41ce44f786a20b5a023c39b087a011c0f340a18142438227ad0751fed13ce06b835106fd13be12b816e89bf15d468c44db84ae2272268c0371991119e233922c8847108c26844d98842389a268c22908690ffe11283fe899b08d439a8ffc89433a9c01b8d7088e300dc6ab41198232042a1a9c353206511b601a8e0488d70fec1d943d784ae039c80083d688970f74225834288cb416425f907b213a19fc0f541878712061a229c0331a9d10b682c84bf03c1103601980148813342c2d38e9e880f089401543ff841e1d5c1b843e987d20dea141c283042d032620b80c908250fc6226833c87d715d474543a18ae615d47644397a4b60d0a1a4c26504d608ec19582eb0b6d0c0601b803b1a790b7610c82dd04350ac625f905905823ea43128668804b123401242618aea3942127c41908820ffa065c3e3019503de21780f6808b0e7c02241018a520402017c397005d02de25e80b684773dd4158422b88fe4b12110c03d2035087e1cf859881eb103407a4059829e0162106c423045501b614c806c819711c40654089871202220f2c66d08d905e612b8348829308bc21280ac8203139496084148173129c21640638b22199202cc26103ca0834042810100c601640be805b2122092c2328413019a106405c4059841a0164042817880c702140318e9d02030404106817d23fa1cd437b822503ca052411d803d1c0612fc83d8419015a043c7d28dd283cb1ce410641d3897e03b483d41019d1e018e080800d09be0984106814900c649dc0be8433046a087c11087350e7e36a40a990a502d2079412781d30e9e1daa080c101060205f426f820d04b203bc2b983ea8603016474181018202137a159c2250842431a106ce6f09be09841d0803d0419098602c8e90841b380c40a84a11f5107be2b98e84839b0034076414b806e052a0e4c037060103b67d284ed0d1501660f7805905fe03b400481c881db137c07681ef00b20bfc0e4c1c91cdd03b60028059039a39f202cc05901da00240e441f5806e35120e4cd09044a07d410840ed80b207bc0048d09039239ba02cce8f056607bc0a4805901da341c0bd90910496094c12a8dd11d1204bc7f680c70882114c07582610546491c74340ed856601640f78d07039239b202cc101056607bc04280ed0c9a342c02c8421102a083410e873520190ba625c8137020d016673f8e7100b23a72159c4df056600146b142b39d1e39f401b8389084247620fec2c1102a04bc89c82e91f4d07be70184df0a7607f474a41eb8cc607ac33341cd8a7607320a5c0030f2a0e2491990630295073674a8d630ae609720bcce9f0e7237520bbc0331af505266d284df07e2052401d81ef0e7e1d640bb8e9904be150474a41778c9a09541f6905d1e863c741108177039a0acc3b2929a80b30894210820d0e6a1d648fe815702f205dc02c420d8f021ebc19f833d080e11ac2044059841a083c127805888d713dc268846b07c6477a262ce9700323a4a1f8ce6f07e205247018fa90496205410e87bf1d2112962db867b0d02092221ccf2f067d0fc626f83f10a76368401d875300290fc626f8da5010a10e429d83f0887314ec0a48e030a7a20547d482c108720a642529038887319ec29e903887e343ac24742ff897e0a3c40a8fa90582199c14c82490d020bfa1d8d0eb06f507f601e81fc850f10e482d4149829236920b5c29d082505260b58149050e00e41d8817b046a1cd48fe43b1807208ec687428789b605ae29d814900723a542668d08829313140a4816b007213641f884ef050e08ec2a08f08850f00e41d88f1f242e0a1a277c03909dd0fc601c839d0dea03b41f884ef08b2439c20b8419096208948f5802489df08ec75c43f1807213620b5c53d07e200e41d88f1f02d63a62273d2c90049137e0428e8c898b131426dc0391cde0e8474844c580120214746803907e215cc26243eb87d63a121d0c235074105260a48e8e87431cfc26f41498292369216dc2db0031052604283a11d1a00e4001879520163a540a48e6f0a82136a1d0c0850741137e0be84de874300e4001879507423a3226fc169081f428421943a1a0160fc21a7c52d072502160428e20866b1f8419a41cf8db2)) (q (ReplayFast.packedGroup 6 0xdec3ad8225041e21ec76582af1c1503fe07f8e8d0af2008207fc5431c420464746853f004200a421e84a301fe106421480d723ae0dfa014cf210051046601081190a7e39fc2178413085e03dc29282028233008443d853f02324b347458e851d120f1408dc49308790466217816d01ff049c101864125a501be2268912809312b4802811880433a3c2a180490a8a388401080ff023614fc74a8e991d2e3a4408f8e8d0ae636a46e383710f5e1cdc3ee806f05ba374c16084490fee380a08fc53f1d22151474c811f072a374a08fc53f1d22151474c862d239201bc10e87330e6e1f7493e85ed202639f43358419005e038a07fc0490a8a38840108e951d323a4c1ed83dd1ea23cf407f8e8d00de374c224853f0fee3a44701811f102a001410e813a80df01bc94040ff9d2a151474c8e9307ba1f9479e856b0a7e3a44976806f1ba60b2c249838107060e141e485870cd603fa037cf751f16472415b821d00de04ee0d28d08825707bc73f406f84e2151417d8193065605cc15192a5019a04ec03784dc824339fc0068d64823714fc2a28f7502ce006433d83270f7217f42db82fb091a182205dc1d50cbe02ea024ce8f009239ba051c0371abd01262a180210092380c051849702423a542b9811b12123a5a08dce950ae6125c16d40a381463a32024c5430a8a008409080a31d1a388474a8e990ae6012474b8227050a039c156824b04ae374c08d8ff4809314fc024812b026b006420c867b11e243042498385248a4a1c1a785928257006420c8eeb1bb223c44538de309261104097801722ca3fb47fb807f057209a418741218a86028c7468e951d2614fc748811f001a1de473e411f9d264bbc1208d62809319ec00c800d068a0124943904d05d208040e09245063e0ae4555411b8972140a051c0a31d1d041e08f8061810e0182071c21f07263d3a051ce6f0a7e151471080a3004239f40718e911d32078c11282b324323f9468486f90eb6374c00280ad08aa358c088824b0a0e380a071c5431d263a4485785891ac600141598d0881c3089421084e302ad028e71080210a7e39bc0048543014645c41cf82f50926083474b40a3a3ba0dec39b809d9a1248b474840998a8a3a62038ce99078a3a52034cd0900bf244c748405d9d9e346c6ba8ed503623b42020c3a11d4500c6286818480431514747802124d63a6c74680410062380c26485431d36125474c8e950d3213644848e7d1d2e00346b1811109ea0ab410c821b046e09ac08d86b315c100c674c80311ba6112484a87af1b524a12020ce9b00423a3424a8e211cde08940208e03009e101c7a5875908421c4c73e80f9001a358a020ce6f1d3200847468e9b09b239f400680091ac63424020803709b6374a020c12f004209fc28e868b001a1462010c54500423a3c2a18e950a8649a474d8e031d321a6424c841b05960ab40278f8b1ba50086010805d00be374c74785451d32150c93480411bb1017e2a18e2124d200842a2805d08c200340048dd31d1e3a6402f917109260b2a02fc44903864bbc1b68dd91e7a055c10e80a313fa085c13280e280bb1514018c271025e0c2c2804029a49a3af2010c5431d2a1514010800d000a00a429f805d0926017c018405d800a0e0c1c0805d0216041c09a8075058a0c9c192827d034205ca02fce8f0b3a49a48ac837080633b3c7718eed1a42378c2778eea80530084710859d025e0b8c25b850304d209dc29f8029074a06fc0b88597010e01da014c2e309260014097827f001a3c8404e80290882489c14e90dd024d00a6747818911e100862a28e8f00d2008429f805f00121674934807104c6124c47884190132002413184ab01ae0de41e180e1005208fc14c83210242444a014c6010bfe00a40cf848b0b2e4ad40e081910061038619386870bbe164a038c59d24d20db4796846107060dfc2ab8493070a23c420c8071013310840cc82cb1dd501c6837859d00e202640708641067639f204cc09901bb0bec195409982e249c2038c327064a1a1c38b88f480d314fc710805f001200842ce926925de3a3c1bd873702a6055c0ba821d011602641e483c300d214d41d98381092623c420c81270c02067c24590030d260514018832700e2041204cc36106fe1554265809707ee00c40cf812680bf004404c852b0a5e14fc2ce805f073e438427d8767068e3ed42ff8789047e0c8414c82a10a9601d40b9405f8b3a49a471092ef06f61cdc0a98e9103063422010c12f0a9a124c255805f0042035c06e9227088202762ce926909363a3a010c12f00be151418582770a9609a429f8e210012153425584b709263fdc2358557004214a49138441243e43a4301855108163a3a02fc12f0a9a12dc29f859d24d2388400885450132140c29982770782152c1da8379064e0e4404e8077039604ac977834106f61fa439b85ab0b5a054c02f81810d32060c7864263878615341c0813505da042c16282e505c2098a034c4ab238615341c080bb026a01d4278810b058a0b7c300832504fa05cc0ba815500d2451c76f455786c20e0c25b84f28aab0d841d9837e824301d42a5409982420f2406b809924bd04860c281208aa31e9c7a883710ae22be473d82251d163aec8e58eca88d73fdc235837e85db446c80184f105da0c9c87b83b28a9f06e42cb454d8b8a0e022a5c2c500c9) (ReplayFast.packedGroup 6 0xe4c2d7875481cb043c020406b9d363a4c748926f071e01ba00ecd091cde07441998d6303e63a3400e8e9904aa15e4747806b0842169c748853b1d2a0ff46d292190eb63b047a18e03055a13047fa401d83e63a3419985410a7a3a54748817f03d20d2c1ec8dd31d26080474781e31e9a0fc4072801d0b3e0cd2100c4bb08b107ce01b838900063ca40f984c50832088a0f7c3b906bd07466b181d124d6204c74641db84a60eea0e8c1d11cde076c11a873f0eb207bc74c83ed20ba3d0c10e8175055a013c0b084bd08f610520f7c01503d7150493441db806a21ec70141d183a2075600192231d1d074601981d11d1e369491d926883a30d0c3c081d10f5e0e1436e8e8e803b05fc00e41d1867e108474741cf858a44e20e6c3c107f63fda0e5c6f51e89071625e919083870fac73f41b18292005201dc03b006e35020d4c12f018d01ae7478e7d00d6374a0d2ce930ade3a320d0c03d1c45036e2b680da833f42dc3c6419981b2231c193869082ef085c958821882a704a41108e0482930c040bb8da6824f150c8c14049864a012207fc0ff02a504062388e4681ff00e422940d18a620402029c0530085007e00f80428043008402140b7903a1ec480a402f814210bc3b8802f02da049c059902a815f173402240ab892a2422021ce211b4a150c02140a7876e3a52021c0ff0156010c0cc80af1d1a21ec8948dd31d2a3a6c70182710a2a00148e480c7083a358c10e80d10dee029a057c099033202dc0218e8d24d218140578149097a105445c841923ae0df20ccc185008502de05b8e8d008602ac73e8dd30012145205bc099008606147468605015e052425e830911720df467e80b71cf905269348148830b15e474640439b4a150c0c280431d1d03f61c280688087150c2a28da51d3203f4055804303323a546e992691d360dec1e98737059d066674c92690a6d03f6055804301fa0bf47018039008602ac7ba82fd1d2a374c13891c906b614fc10e8e910862342400281931ac64a641f981b303be07ec74982a305b206ac12440fd85fa03f40c8c0391c0503f674c839d1ea203f48328419002a42bc26241899d0a15c4745414789be342a021c0431b49038e28881468087150c0718e7d24d2003402140e38a86038c0c2c0ff1d19038e2a1853f01c602ac17e814987d2380a071ce910292477433d8e7d01b33d3c06c80e2829305240048e7c829302ac17e91dd1cfa00341cf85451a123a5c0a48e9903060efc266862d0fc2068c1b38552830335942b98d6c82f31d4c7384153849a36520a4c24d08a5047e2a1811e826b14ec7414017898247fc2a18545002d043e2a08ea68157388473780ab1b490386935801481570384055926b091e3a32055c0e1015621ec112804f1c06083c01c8478815704d4002813501c20034087918b092639f474782250842454490c87a70df21cdc79680ab23fa41b4684410f844a3a3c74d8e7d08423d2c9378e03021e49bc1bd410f844a1be43ad80ad228a043c15692d911e104ee4128f38826b03846b1854324d21032021c40d1ac500761a586db0f0200740218912810300cc040412183060d2c1a1837b06da1e0439b87c723b5047e2a2842c810302040e74117873e4882070c0e11cdd03fe12f8e9481c3388429f80e11b4a3a3407f81170a8a39f401d85431d2a2414225849303c23a4a08bc5451d1e03fc73e803b044a3a6423787791ba63a4c09085431d2a15cc09a40ff89aa00ec1128431250103866d280ff0a7e15e42a28e7d1d22045c68480051d1e047c6b18033044a3a640bc8dd30a86048493280e1002e068c2608365250d048674c8e7d1d1e108474882451d2e10ec31681c518d2092c18c411f9ac63a4c977838f09d1045e112847705660e148688e8e81ff3694940800d1ac600cc112843109a903d61c4843906e5014e2a2801f9cde150c010801f00a600147108e951ac615cc004812080a7008408b801f1c42014c7018e951a1215cc07a8e7d04ba358c29f811f1d2103d62b98021001a03d429f838d1d22076c74b40f59ac600f49778e9303e60e2c3718f2480a738841b1802120b241ec25f80ff00a643ac7fa82ad07fd014e23e846301ea145c289807900a6061208bce6f0a86007c1d08e21004214fc74a8e91023e358c08b812184ba39f208bc009022d047e002811788ce342207fd05920f612fc21681eb08fa045c33f80f5087e0034801401f803e03fc746411b825e041207fc0210af203fc73741198222052207fc02101fe388408d887b0a86047c7668119044e0dec3ad802b1c19047e08f81210eae49a41b84121844e40640158dc0823f49a41bd875b2032377a08dce2101fe00842a1843d094612bc27992c908a203341259269093903fe7378e21004203fc74c41198ae23b1a07fc87b0a8603fc08c8ecb0ae23b1208cc37b0eb63b2c2038e0a81ff150c29f843d0926128c25784f30852104c220923f08a219ac934835907ae3d7c6ef81651bb5007e2a180ff003e38d41d887371d42482c1b78120822f416483d84bf025e074c22b8451039a045a00fc0210af2007c73980210a86007c01483591ebe39ec73c8e750cda046c0b2401f804238842a180290232150c014887b003e0a1208cc22706f61cdc0ab81a910f60cb41b781d1001a4b3207fc0ff1d4a38f473b8543004215e401480210af2)))) (q (q (ReplayFast.packedGroup 6 0x105c8e992c0811340bc20a401d811202ec00e40e180b2388200ed26b24d214ec0f5808902c6151c04480e1003a022400d887b1c4203bc6e98e911d321e1427b84510826106421488031d2d03be00d8e21015f3a4474c8e0302fa0a1c0af803905a6369200ec0af0666007493440e1a4de072a057c0af000249a2057c0af0ea200240c440af815e051c00481c2815f022400d80e10ada03bc6798d111a0e0e7c05080af122e42b468a800d15f608bc07f843281df002443d80050036387c7008d6103d213e43ab84071cda065c29d817d1d05038668c80091d1502260448e4521fe00842bc8e4501b7150c93440cb831606e418e868121ed02960558f8b23920b7c18e40899c8a3a34040c5732509016e13b81b88097012c209403b8aea072a000c01d0012150c29d81c90036066c747801d00b6036c02c8afb001a00ec6938d35092a15d448480011c4e34c439b80a502a900ee29d801d1d1e072402d80db0a823a64006803b15f604f407780590102038402c80371b120a546ba408180b23b446f58d7b032e04ac236403b95f6016410080ef007602047688db303de35ea040c0ef00b202046c48edd006e065a040c575033a00546bb8db080773c3c7798db7007635fc24a808100063f6c22d8795088e032c044420180b2349c69a849f19a5036e05b81c880b7072400d8e2101b600740e4800d0a8214ec7498e991d222bec6b190e100b60f2c7378da503df00cc0cb40db8392006c042801d001a3a6c68480db1ac500f601e856f1e4d05a62a18e46803b39f4747801d039214ec05b8e9102d2016c73741699d2201640ce926b02d2092c10b821d23e2108427141699d22067402c926b02fa05a436792228397006c71080591d3507262a18e44806b00d46c980331a9900d601a8312833b1e2c79e8194832f103c267419582fa085408e4181874e065a0aec35b0436033c7f68139059104ae097827f0d1600c426140ed89e6128c14940978172025a016c005017204bc0b5845708a214d4049802c812f03b409784b309d614d404b802c8177016405bc01b1c4102a600d8010811315d4862404da00a0652014c2a702c100762a08e988037002c00e801b005202ec02682390112003c30a4089847219ec2fe8019001620ac0ce82bd001e07bc94381b90c7e043a026c00b000e00a404482fd02be003c04481cb00362be4144800f017600a404482fd003604ac57c8d071d0e38040f48d61016e110c088804d09261bd4054821d01a6374413c821702de092c0dc9035099d04ae007801b1d010226003800b02ba003c00d8af91d1e02240a98e8d0c320c1475b8e00811300a4044853d0036003c0ae8e8f15f2058c7d48815058203cc2db814920060424249845a8113003c0ae801b15f202240a980030f0600540c0812b04460cf4685834b1d3d02260e5800f02ba006c57c80291f522054160824b039216dc8018109092623c40c0812b011210220e4c029001e006c57c8c47044d0576005853b00521504007801b15f2058c1108d63039203cc0a98e8d044605720e4c1491d1a088c73e416f84620a5a079c2c1208e44e40b740bb8176003c0e5800b1cfa477407940bb840200a40e485410a76003c11c903b0432002c05d42018036003c57c81c90402072c8ee821e844f34247488e7d221e374a110ceb11d563abc68691231d01072600d800f1d1e3a3473e87791d2505be8238fa9102a0b04032823106220a020aec6191c0102ae15e826d043501ae83480ce8053001c0558239003600a400581d11d1e40ec10c824b055a0c1c03581c90a763a546b18d091d363a64210822d1c0605bc0ae41c9849634240e48e9080d746d493a8d091f46374a014c00b00d600a40e881cb01e7358c0798e9280d7002c29d800f1ac634240358e7c815702ac00d82010396003c57c9269043f083473e4201800e07442a0853b040108368e091bd11e1072621085a6832b04c403240ab9d1a02ac0e881950016003c21081c9011235ca0e4c421207608e410c8307055a092c003800b003615d424a8f61223a3d5c33587a90f56450c2fe908f1e3e1e3c0f79233199235ac81981b90b3635a42b192a6832b002c00d8ea9015608e40e88d670712072420c9143108619ac003903b04323434125829f060e0b941a9832b1d56065495381a3036a0f7c75641c983920742055c1cb24d63a6c0558e9683973a3c00dc00b0036072c101c2c1097e0be20e5c01b10f6072a0aecdd30a4206e40ae92a68397003c9358e7d1d1a002c0a58d6282bb05740ca91810655006e007801a81d335fc21a8d86815b19b42b6919306d901360e584f88037001c70180e90016358c73e8d09006a044400d83bd07520e7474b87830dbe1bd411c80ad0af2086438e8e8d082a0e2420c804d20220ce2056c1110826105c20c8493015a094421540e99c06002c6b18e7d1a1200d411a873f00363a5c81d82390405006e0058d63006a0e7437a82350e7e0ef43c18111084a440c91a80a9043a006c0744203849608640b48307059205d4170823c84033a5c6848e91227a3a62064c1f5055603220fac41523a60c220f9c2bb043503ce21080f283d347bc6b0401d800e00720e8c00f1cf905fe0fa8dd4803b003c00e415f89a6380a084c6690226042200ec01d1cf9043e33d801903de4a1c826815f0bfa121c21b853109c2) (q (ReplayFast.packedGroup 6 0x17e2ae805e807b00e4326802e807310bc01c803d016a02dc004877108260034007850b0086151400f82ab08c614cc16a8481068e17fc2a1821d107a0f3c0ac82a903ae01ec011860904963bf46f98d351b1200dc18140b7807200ba05ac03d007210bc8738009001e00ec29f802f052100f60e58e510073072c01c803d016e369201cc03d1b4a02d4217907b1c0a00e400a40b5885e111201ec00d0af20e34217907b001e1dc420980c31c06124c25880b51f8a44d40d3807b21ce06547238e651ab600f470d40b5801e15e4217834701860e3405a8771029a01ec83d84b1034e439c0ca83850926391c0a980fe832b007c0eb816681a7034c946839c826f04f47214031834600c2086c4b3026e0432001c0030329066e00188128333000c211419780060832074c00301d101be001806e8297000c0a5419180060cda09dc00302750486001812082f3000c1cb411d800604720b7c003238d05b6001847482d3000c12e40f1800603c20aac00304b105460018818827b000c8e0413980061df2099c003121104c600190c081cf000c073411780062342089c003079903fe00186c481fb000c1b840e580060d62071c00306e90386001865881b7000c32b40d980060c6a022c0030619010628f80a1073e05b436b9149008a14d402080fe8197000c1bd40338066005205fc26f03e502f608580e3020902de001848e80cb06ec0dc81230cf205cc18a815100c902be00181b08153000c2349078814b000c1a6409f9e7a0216001836c8103000c1a1407581420a6a02fc42f20561dc41aa85fb01a2026a01ac271207500c6001832e804b000c156821904360874125904b0ca20b4200ec0030425005600a8003806a020400185430069000e93480031d1a00d42bc8020802719340314003804a003c6e9801d00063a3403a82fd0026027c005803107a2411c7ba831d0372058410e81e302be07c2018c01d01a600c404f80191bfa355c94784f88027061403a40039d1a017c01a807500a6003c0058025003a004c0af8dd31cde380c73e80bd00063a3c3c1853f01fa434203ac0db0069017e01a8e8d01b6027c08b85792442005c1c28545004a374c73e8e991d1e0bc474b40359c8a00c605b805924d2000402c926b10f60164012809f006249a46e9853b015d00c602c81ea8033106400c8e5c804b00d402f8025006205a202fc57500be018e0e58e4480bf150c01a404d86d211440254035806a15cc74a4035804a3a32018c01b01c249ac012c09f003a004c01a804d004a245c2a182d3073e02a4721402580be027c0188035004a013473e4025873e452416b8451004a03fa02fc0010069013601a804d00be00c448b81d50322369202fc035009a245c16b845106fe0f1c01884e6809b00d404f83a50a760e14018804d0f06057c001404d80be007201ac03524d101061ab81988053031c0679069054600a201ac09f008200d402684fd00b7003c0104035808200d4018809f0a7e151494381ab0a86202487a8323064e08140fd9299058501360208543009a135c2018e7d15f246fa026c04d013e0e641bc804109ae100c0108545001600d400e80130876018c28d8351003a004c28d83d500ea04e429f835d00b609a406280bf0c8a124202dc53f013e016c0c680ca80eb027c00e80130a920214241853f018e01ac13b8074810b152404f801d0026033c13b853f00d601d6121915b059a0caa035d12d0a45016e29f809f00620074009824302e643dc02d90870d02076482b40638062007400982711f160f4405291c925324b840eb83d5036614ac7e6404d808200d404f8579004214fc2cb90f922b646ac94c8242806b021404f8579006a06d409940358af200d40428579001604ca01ac09f006a01340dd8031003a004c02085450092150c0ad817300b644ec0ec81b900d601d4089806306fd01ae04f801d0026152429c827f09e5016e0ef81b306420c54035404d815605bc0dc404984d2016a01ac1c105c20bbc18f809f003a004c2bc80210cce12d4254803509e614cc8b9800103ba01dc0248fcb0cc9012604f801d0026013201ac579010a00c401080350091013606c80108093388401081a3010a007411a87351ffa0004725853d155501060428e4480770124029403180623884098804d041600c401d80bb0082014c8134041807602ec0e4403b8262013400e80410a8604f401d811501c904c60188131010a15e4099c0211c8904c60999268809b00c4026813124d20134099c87b000104c6042857905fa0084720404d8062027c026804102f220547d48c4704ce1292026c0311c4249ac02c81c88093140402140318062027c0aa804d0312051c7c081330062027c00e8013009204c40c5800b0a8a003c12184650a7e043a098c32b04ee04c403580c6809304cc04f832700921a042ca859907f2003c00583ae8313150c0a3413382aa051c00584c123fe14148b3812f02664b520aac0db028d013600581b5037601340dc4031806206340a3c01b1c8900c619283290642006c00580311c8a09a41e881730a86077c28781ce827b09847234031803600c4722412b85324a8a018c00b06520c8400e801304d215140b985430082077c0e9812f1fda152413f845d00621a2a04fd1dd034a027c04281c881ff0e7c2138346810b006c04240ef81de2c4420a40ef882a) (ReplayFast.packedGroup 6 0x8d43ac802f1ba6082c02790550131026e017820b0075025e25780ec805f391400d8e21005e374a047ce470af2394201ac153002900b603a802d006a051a041ccfd08ae05aa016c0231cfa150c74680831c410046011802d012e004203ac1891c4206242a18075011e3a34041ce45010602160788084811f008c70f8e431ba21504744825b023a04d203ace8d0a86062471080751cde39146e9822523f202160028d0880eb008c73e80750296357a041c14b1ac501d603a814b1aad01d60a5802f1a8901b604580ac80570954015400381961cdc00140658d460042030d2c904ce1144066405f8a5a14cc75a405d813e3e3202dc53f1c8900ee0a78052803b00747234039a04a0212017c25300570894073402784aa039a00bc15f0029000605d80170002009c05d802e802f004c000805b0af2008400b80390a8a48a42608163005600ec17b8666805715e49108385005600040178ed31bc23b6c7e08ece80b7000402980070016058c015802f00b900f67f0806502c100ee0059005057e0ae4134818d0a8600ec0b981df000e3fb40d4812f01be09fc22e812305d100e60da818b048500be722802f00724884746403980b600e40038385007600f202dc03b005e00ac77080170a8a14fc02d40398002014a017c363005e00e400080530a7e047c0de802b021d00e629f802f0076000402981bd0056151401c805b9dd23b9477181991dd500e618b813d0712361411480e8805f00bc01c838900760084003803d8a7e04f4052842108e63bfa01dc02b0a8615142324039805639f2017c02b1cfa00ac000802f00720eb401d803d0016008400f907b20b2113c21f403d823e3a3a01dc4030016008201cc02f070a00e46be803b0a7e35fa01dc4030042001c0378cca805f4a1c0178d85007200846be8007083e332c29f81791afd00e6000907b0a7e014c20c8d7f000e05e4665402fa50e00ac000800b0042007c83d84bf20b214fc22780ef087e166c58484ed00c100ae000800f00a6004a00cd27700290006000802b0a860ac402d4001805e00040108e2100b23912000c00b208e20ac00d802f102a3ea414c82fd0582000405f921104e60cac72380391c9e006408084930972071c01d85cf007900ee00d854f070a00ea01ec1fb040e17541e7807b017900ee071813900da3962000c02f105610ec82388151f520a64160803d0002150c29f8f75069240e4322800703720c74230867f2006493c1ae8109092212e429a81710baa023c10440019056006c01782fd0072391c727801901e6124c0008d9d00be01b41bb803a80db1e447a8901480bf39646ae80f51cd100f6017882b00360bf47c081fd0072391c72781011b3a124c00087d9007704cc7344039902a3ea414c82c122ca199c33f8681049200e4005812280730b04085402f85820a3c25f80ef0ccd00ae01582ff0016080a015c8151f520a641608001005619ec340800f049100ae03686230cc9009e29f8e40804700ac01e80231ce200ac0138385007a008c00687710076124c07f402b8012003c0068027070a00f48158441085e00ac0178039020205fc129805f1c46480c685405f89fe47ec2684039a0c203fc7238dd503b6342a017c027007a40ac01c864d08ae11443b88247027e131c0e680ae8057008c02940278046003c029902b085e0d1c23f87710a16124c006800f007a008c01c802f08c6017c1aa809b09ca02e48aa86011c06054c013821d047e0c7c13d80c7024a39bc01582af2409017e81587710a1610bc1a3847f005e118c01e80230072193407b822b052244d47fb8e6f0012003c710800d007a052402f402fa05610bc1a3877100120034007803d0046439c01780b901360d547378e451c42017c57d808302fd017e1d58f3d013900ee0518e70805f40ac217834708fe1dc4285803d00721934263802f09ca18da017c0390c9a10bc3b8845f01a9008e011842f082a00340598237038e124c209850b0882003c00480390c9a00bc2a28043247e03dc34980a10a8601d401d815908c60aa429982d503ae0f3c1a3807f070a040c10d824b00be02d40538ef70182349a05acd3309420eea053c3f502a2360a02fcdeb02a23522017c0b3043a003c006802f0142101471092ef02be0f9a017c42f016608dc20980390c9a3a3403a805f005e4b4430d85fa80eb008c21784150826142c00480390c9a0a4414d84c7051a063a017ce8d004610bc20a800d0166087424984130a16003c05c805f089e15047108535074e0d1c03a824b0436040c01740759d221efc722405f885e105400680b3046e071c0ac841300be086c73580c50209017e011842f082648fc33580b304661054249850b001e00340048039055a1c6c081808d05aa0d1c1c280e110461e4c93b80e2805f1c0c6d28149014e045a011c42f082a00340598237038e087424984130a16003c01c864d00be14bc29982d509020d1c2fd83850d2600bc29d80750b1a38841e781590ad20aa40ba802303ee01ec0a48e8d033e038a02fc53d016608cc21784150926104c285800d001200e4326846301d600bc02f821b018e0ab409281031c0604a407d87110751017e059842f082614f420a850b08c600e4326802f001a08dc0e3800f0e360314082805f053502ce2178415082618042ff8219042e034424080b3028a0a7c30f81810c91))) (q (q (ReplayFast.packedGroup 6 0x38f478c81151a6100b6003801500ea39da00fc02b000e00b40028025005e007c710402b800e46441cd81e7122e0e1425e84af05160f2c02b81a708a2104c20c802a805f003c722402b827a39f200ec541000d003e2a18007800e14fc0008e931d2a018c722864d003638840078e9907ba005c79e8e6f01e2342400e824b07ea110420b800509264bbc242803e803b003c722801b1c42018c3268e99002e39bc74a81131ebe000474983dd1e7a1a6410d8217055a087401f80db092619b420a8e970832008c73e81570b0a04f2007c53d000f000400e802325da3a4c74a8e911d2e001c722801b07ba388479e8e3e800f008c74b80011d26151474c83dd01523cf4007800d1c42060c0034029897a013a00ece911cfa0004749801d1ac60014684800b0242388200ec0011d2639f41c78e951d220fcc0379292802f006c74c802b1c41001e004920b19910006000801b1c42001c73e80230012007a003c0010036388400380139ac605a400b4007800e000400d80851c41000600e8013003a391401a8007004a0014000803b04ca09ac0df8e8d0a860e9433e853f020e165a000c005005200340038545000200cc14181f504ca09ac25181bf0cfa001c00092bf025a0862014c043000e00041388039050500960058034803b00d400583631c8a00d42a180070a8a010c01b803d003a009401482b5006201040eb802f04ca1422020c07700fe024c29388b88053001c012801d0a86151410c9153021a05040df80910a7e075c03d83cf21f600a201ec0371c8a00d40218005000e00e401d826b007a050404881d7241d00f60038e45006a001401b803b04d6092c2a280010a860ab416382c905ca17f4315803d0882105c249803f80e23a6a01ec16d1d3100ee02180070002085c1ad821b046600bc16482a502e500e6003854500024724138808302ba13ac2908237043602340fc82c8806f391401a800d06c6001c2a28001006e00cc1388282806f391401a8043001a0d8c2a180070a8a00940fa805f09660f3c01c9153006201e429f8055006d00e60038e450a8a00d4021800d004a017c0fa84b306c6150c1e7801d037e00e40eb802f23020bac29f8e45006a003400285430bbe02042cd8781070a01a473e403980f614fc01bc057010e165a01ac019002d00ce00080c8806333f487683088053000402583ef08263f442cd4025803a47241388501025e04ac1ad80dc803b0aec7b94017802e004e43d8e8c800f001c0a380071cde3914710801300560842009ce9102fa0552003c0530026000474d8e7d1cde00540148e030a7e3a44065800b000e358c684818707c205e47468da50832007401240299cde002c6b18007005200cc6d24029802a002c000812f0a7e00c4014804904d209dc0b0807300ce129c01e811a805304bc0b9802903b206ec2a5403182b601ac014402580020054198804f004a0e041c183a301ae11442088489007e033200ec4eb012e1052009c009003a004c7228023003f342474b817b0071007601d8013801e3882000c0311c4200c400980530af2000400e8e028027007c2a28012803f007c0118031006a010401b804d065208ec009401d80b20072026c013003e008c0188035008200dc10e915306520004701853f001a0704093866b025a105420c8e97102e03a2020d009056e1a041ad82e7016219942ca8623035900de00f8023006200d42bc80011c0609241958219042e01043139179006e150c29f8043239205c4710800d02a6012c026852b0962144c044807d0832025401180511be2093c6984051845e03a40888d0901a6374a026c04b06120f3c0a1404b8a5a2a82020c01f0046105c025812d074e17542c94037803e008c0188249043200d4195836b02ee01341d385d50b2604b420a8419003e0e9c2ea8597036e00040188e030046388405d8e4f07ca355a01ac31f06423dd4055914d049205da00fc01f006300042bc800b0069007e01b8059003e00c472140379c3e00c6710801f00b200c42bc8e46806300040b78e02803f151400f8f75008614fc2a18031064e010401b92d703261232020c579010e07fc0488597048e4ada01bc001003e3dd4021803103ae4a6490740318a86007c29f816704760d2410e821b1c420784096803121ed009604b8451004a00dc16989170a86159429d8065070a38841258413083204dc065813d0d9e3d247414037804a124c04b803708a215e4198857700a239bc0ae804104e238840318e0301ca3d7c04087810dee104c20c83631cfa3a5474b8e99067a04c40b2805d007204641f1866f0ce207b40d740518926025c01b82751cdd00962498097006e006c01282750a8a3952012c493095e025c01b845100a239bc24983310946025c01b801b0016003c003802508a215e48b1806102ba14fc13681b90b3216541bc92010ba6077403d40518662006c005800f004a15e42a380511fde4aac0ae40519dba3b6c02783c51dad00961b189170a8614ec2a083851c9e023c04080fd03221c4c3ee8e531bfe396c72f8d59004a03e201bc0370662082c2bc804f01961d6c028820e807f092c06c40378af20cc4005815f0416013c228808101b21c4c12580cf024a03ec7014015802a494c04d8e20805f075c0ec832a802b00bc00a8037030900be017803f00323a32017c03f005e21ec0af402f90f6) (ReplayFast.packedGroup 3 0x4c8738419000e39f4011806d1d2d001e00a801321ce10640038011000a36ac6b18225002e3a5c02383871d19005e00a801321ce106422c84930416003c0318011005e02ec002866d03ca04ec0148e8c8027005c017400b8a76001a002c0251c410006002802f003600440008d51002615e40058400802700bc00d8005000235440cd8e2280030004002802f00364bbc0098e7d0046017474b4013800a004a008c0011d25002e0e28006800b002c0078e45003e007400285e31cde022c0138e98800b003473e80050056007c016801d000e000473780310022380c0198e3503420bcc71d403380b241ac0228e988063)) (q (ReplayFast.packedGroup 2 0x1c00280211d1e018c26c8e7c800f0004002802100063912002c1d100023a3c21080051d2205e487f40058036016a001c01b1c42000c684817b000a05547374005803603c4710400380123a3473e80011d1e10840cb40018002369400280071cde00bc001800b1d21001e0078063002200140a7820b002a) (ReplayFast.packedGroup 0 0x1000a008472280070032000a003c00d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25570 : (runProg 6 (evenMask 217) (s25570,get4 s25570 0) p25570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h57 h66 h74 h85 h99 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u16 := (R (R (R (R Z6457 u21 21) u35 35) u85 85) u99 99)
  have u80 := (R (R (R (R Z6458 u21 21) u35 35) u85 85) u99 99)
  have u64 := (R (R (R (R Z6459 u21 21) u35 35) u85 85) u99 99)
  have u128 := (R (R (R (R Z6460 u21 21) u35 35) u85 85) u99 99)
  have u10 := (R (R (R (R (R Z7229 u21 21) u35 35) u74 74) u85 85) u99 99)
  have good : Claims4 f s25570 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3848,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1242 96),Z4966,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z5513,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7424 u21 21) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z354,Z4119,Z354,Z354⟩,⟨Z1411,Z5081,Z1411,Z1411⟩,⟨(R u112 Z2274 112),Z5687,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3193,(R (R Z7645 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z654,Z4639,Z654,Z654⟩,⟨(R u32 Z1580 32),Z5215,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),Z6808,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3428,(R (R Z7777 u35 35) u99 99),Z3428,Z3428⟩⟩,⟨⟨Z1001,Z4831,Z1001,Z1001⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5383,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2749,(R (R Z7004 u35 35) u99 99),Z2749,Z2749⟩,Z3639⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3870,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1312,Z4990,Z1312,Z1312⟩,⟨(R u10 Z2145 10),Z5564,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u115 Z3042 115),(R (R (R (R Z7503 u21 21) u35 35) u85 85) u99 99),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R u10 Z472 10),Z4255,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1450 96),Z5116,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2319,Z5773,Z2319,Z2319⟩,⟨(R Z3235 u64 64),(R (R Z7662 u21 21) u85 85),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4735,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u96 Z1644 96),Z5270,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),(R (R Z6839 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3460⟩,⟨⟨Z1041,Z4887,Z1041,Z1041⟩,⟨Z1957,Z5407,Z1957,Z1957⟩,⟨Z2795,(R (R Z7107 u21 21) u85 85),Z2795,Z2795⟩,Z3680⟩⟩,⟨⟨⟨Z249,Z3886,Z249,Z249⟩,⟨Z1355,Z5020,Z1355,Z1355⟩,⟨Z2189,Z5598,Z2189,Z2189⟩,⟨Z3094,(R (R Z7567 u21 21) u85 85),Z3094,Z3094⟩⟩,⟨⟨Z545,Z4351,Z545,Z545⟩,⟨Z1511,Z5150,Z1511,Z1511⟩,⟨Z2341,Z5852,Z2341,Z2341⟩,⟨Z3320,(R (R Z7680 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R Z772 u80 80),Z4755,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1749,Z5326,Z1749,Z1749⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6895,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3506⟩,⟨⟨(R Z1142 u85 85),Z4921,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2006,Z5436,Z2006,Z2006⟩,⟨Z2840,(R (R Z7295 u21 21) u85 85),Z2840,Z2840⟩,Z3756⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4059,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1383,Z5053,Z1383,Z1383⟩,⟨(R Z2239 u99 99),Z5626,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3147,(R (R Z7597 u35 35) u99 99),Z3147,Z3147⟩⟩,⟨⟨Z611,Z4451,Z611,Z611⟩,⟨(R u96 Z1547 96),Z5186,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),(R (R Z6770 u35 35) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3378,(R (R Z7733 u35 35) u99 99),Z3378,Z3378⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4795,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1869 u99 99),Z5353,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2671,(R (R Z6972 u21 21) u85 85),Z2671,Z2671⟩,Z3578⟩,⟨⟨Z1199,Z4944,Z1199,Z1199⟩,⟨(R u48 Z2039 48),Z5467,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2892 u128 128),(R (R Z7344 u35 35) u99 99),(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3854,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1250,Z4970,Z1250,Z1250⟩,⟨(R (R Z2108 u9 9) u57 57),Z5523,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3006,(R (R Z7430 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R Z375 u16 16),Z4147,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u32 Z1418 32),Z5088,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2281 112),Z5704,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3203,(R (R Z7650 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R Z668 u69 69),Z4661,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1600 96),Z5235,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),(R (R (R (R Z6820 u21 21) u35 35) u85 85) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,(R (R Z7783 u35 35) u99 99),Z3434,Z3434⟩⟩,⟨⟨Z1015,Z4847,Z1015,Z1015⟩,⟨Z1931,Z5390,Z1931,Z1931⟩,⟨(R Z2757 u50 50),(R (R Z7008 u35 35) u99 99),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3658⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,⟨(R u10 Z1317 10),Z4995,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2165,Z5568,Z2165,Z2165⟩,⟨(R Z3048 u121 121),(R (R Z7511 u21 21) u85 85),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4299,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1457 96),Z5120,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2329,Z5817,Z2329,Z2329⟩,⟨Z3250,(R (R Z7666 u21 21) u85 85),Z3250,Z3250⟩⟩,⟨⟨(R Z747 u16 16),Z4739,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 Z1652 96),Z5292,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),(R (R Z6849 u35 35) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3465⟩,⟨⟨Z1114,Z4905,Z1114,Z1114⟩,⟨Z1966,Z5418,Z1966,Z1966⟩,⟨Z2807,(R (R Z7112 u21 21) u85 85),Z2807,Z2807⟩,Z3699⟩⟩,⟨⟨⟨Z263,Z3981,Z263,Z263⟩,⟨(R Z1359 u74 74),Z5032,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2205,Z5608,Z2205,Z2205⟩,⟨(R Z3103 u128 128),(R (R Z7571 u21 21) u85 85),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4363,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1516 u85 85),Z5156,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2346,(R (R Z6719 u21 21) u85 85),Z2346,Z2346⟩,⟨Z3325,(R (R Z7684 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4762,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,Z5331,Z1818,Z1818⟩,⟨Z2628,(R (R Z6923 u35 35) u99 99),Z2628,Z2628⟩,Z3531⟩,⟨⟨Z1147,Z4929,Z1147,Z1147⟩,⟨Z2018,Z5440,Z2018,Z2018⟩,⟨(R Z2865 u64 64),(R (R Z7311 u35 35) u99 99),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3761⟩⟩,⟨⟨⟨Z310,Z4079,Z310,Z310⟩,⟨Z1394,Z5060,Z1394,Z1394⟩,⟨(R u48 Z2243 48),Z5635,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7614,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z616 u80 80),Z4467,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 Z1557 96),Z5194,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),Z6779,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3394,(R (R Z7738 u35 35) u99 99),Z3394,Z3394⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4803,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1875,Z5359,Z1875,Z1875⟩,⟨(R Z2680 u114 114),(R (R Z6976 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3613⟩,⟨⟨(R u32 Z1209 32),Z4950,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z5477,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,Z7360,Z2962,Z2962⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u74 74),Z3858,(R (R u66 Z87 66) u74 74),(R (R u66 Z87 66) u74 74)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4975,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5542,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7454 u35 35) u99 99),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z382,Z4179,Z382,Z382⟩,⟨(R u32 Z1425 32),Z5102,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2292,Z5760,Z2292,Z2292⟩,⟨(R Z3207 u128 128),(R (R (R (R Z7654 u21 21) u35 35) u85 85) u99 99),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u10 Z676 10),Z4711,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1604 96),Z5241,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),(R (R Z6824 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3445,(R (R Z7787 u35 35) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z1021,Z4862,Z1021,Z1021⟩,⟨Z1945,Z5396,Z1945,Z1945⟩,⟨Z2780,Z7061,Z2780,Z2780⟩,Z3666⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3878,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1335,Z5001,Z1335,Z1335⟩,⟨Z2176,Z5576,Z2176,Z2176⟩,⟨(R Z3073 u64 64),Z7527,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z518,Z4319,Z518,Z518⟩,⟨Z1489,Z5131,Z1489,Z1489⟩,⟨Z2333,Z5833,Z2333,Z2333⟩,⟨(R Z3258 u128 128),(R (R Z7671 u21 21) u85 85),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z762,Z4744,Z762,Z762⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5308,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2478 112),(R (R Z6853 u35 35) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3491⟩,⟨⟨Z1121,Z4909,Z1121,Z1121⟩,⟨Z1974,Z5423,Z1974,Z1974⟩,⟨(R u115 Z2819 115),(R (R Z7119 u35 35) u99 99),(R u115 Z2819 115),(R u115 Z2819 115)⟩,Z3706⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3993,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1373,Z5038,Z1373,Z1373⟩,⟨Z2219,Z5612,Z2219,Z2219⟩,⟨Z3109,(R (R Z7577 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z565,Z4405,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5170,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2350 48),Z6735,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,(R (R Z7697 u35 35) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z894,Z4777,Z894,Z894⟩,⟨(R Z1843 u35 35),Z5339,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2648,(R (R Z6947 u21 21) u85 85),Z2648,Z2648⟩,Z3543⟩,⟨⟨(R Z1169 u21 21),Z4935,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2025 u99 99),Z5445,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2878,(R (R Z7333 u21 21) u85 85),Z2878,Z2878⟩,Z3765⟩⟩,⟨⟨⟨Z335,Z4093,Z335,Z335⟩,⟨Z1400,Z5067,Z1400,Z1400⟩,⟨(R u48 Z2253 48),Z5670,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3165,(R (R Z7635 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z622,Z4577,Z622,Z622⟩,⟨(R u96 Z1561 96),Z5201,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2389 112),Z6787,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3412,(R (R Z7769 u35 35) u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u115 Z980 115),Z4816,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1891,Z5373,Z1891,Z1891⟩,⟨(R u49 Z2692 49),(R (R Z6980 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3617⟩,⟨⟨(R u32 Z1219 32),Z4954,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),Z5489,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7367 u35 35) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨Z160,Z3863,Z160,Z160⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z4982,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2136,Z5550,Z2136,Z2136⟩,⟨Z3031,Z7491,Z3031,Z3031⟩⟩,⟨⟨(R Z403 u80 80),Z4197,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1440 96),Z5109,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,Z5767,Z2314,Z2314⟩,⟨Z3222,(R (R (R (R Z7658 u21 21) u35 35) u85 85) u99 99),Z3222,Z3222⟩⟩,⟨⟨Z707,Z4723,Z707,Z707⟩,⟨(R u96 Z1608 96),Z5251,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3454,(R (R Z7794 u35 35) u99 99),Z3454,Z3454⟩⟩,⟨⟨Z1037,Z4876,Z1037,Z1037⟩,⟨Z1953,Z5401,Z1953,Z1953⟩,⟨(R (R Z2785 u114 114) u117 117),Z7080,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3882,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1342,Z5014,Z1342,Z1342⟩,⟨(R Z2185 u74 74),Z5588,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3081,(R (R Z7533 u35 35) u99 99),Z3081,Z3081⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4333,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1502,Z5137,Z1502,Z1502⟩,⟨Z2337,Z5842,Z2337,Z2337⟩,⟨(R Z3262 u128 128),(R (R Z7676 u21 21) u85 85),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z767,Z4750,Z767,Z767⟩,⟨(R Z1734 u2 2),Z5317,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6878,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3498⟩,⟨⟨Z1138,Z4915,Z1138,Z1138⟩,⟨(R Z1998 u35 35),Z5432,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2823,(R (R Z7140 u35 35) u99 99),Z2823,Z2823⟩,Z3735⟩⟩,⟨⟨⟨Z289,Z4023,Z289,Z289⟩,⟨Z1378,Z5045,Z1378,Z1378⟩,⟨Z2231,Z5619,Z2231,Z2231⟩,⟨(R Z3130 u57 57),Z7590,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u10 Z581 10),Z4427,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R u32 Z1533 32),Z5177,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),Z6765,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,(R (R Z7702 u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z920,Z4790,Z920,Z920⟩,⟨(R Z1865 u99 99),Z5344,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u115 Z2659 115),Z6961,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3560⟩,⟨⟨Z1191,Z4939,Z1191,Z1191⟩,⟨Z2030,Z5457,Z2030,Z2030⟩,⟨(R Z2887 u128 128),(R (R Z7338 u21 21) u85 85),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4107,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1407,Z5075,Z1407,Z1407⟩,⟨(R u48 Z2260 48),Z5680,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3184 u64 64),(R (R Z7641 u21 21) u85 85),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z643 u9 9),Z4611,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1576 32),Z5208,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),(R (R Z6797 u35 35) u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3420,(R (R Z7773 u35 35) u99 99),Z3420,Z3420⟩⟩,⟨⟨Z991,Z4825,Z991,Z991⟩,⟨Z1899,Z5378,Z1899,Z1899⟩,⟨Z2742,Z6989,Z2742,Z2742⟩,Z3632⟩,⟨⟨(R u96 Z1235 96),Z4958,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),Z5498,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,(R (R Z7399 u21 21) u85 85),Z2991,Z2991⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3849,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u96 Z1244 96),Z4967,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z5514,Z2083,Z2083⟩,⟨(R Z2998 u114 114),(R (R (R (R Z7425 u21 21) u35 35) u85 85) u99 99),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z356,Z4123,Z356,Z356⟩,⟨Z1412,Z5082,Z1412,Z1412⟩,⟨(R u112 Z2275 112),Z5689,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3194,(R (R Z7646 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z660,Z4645,Z660,Z660⟩,⟨(R u32 Z1581 32),Z5228,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),(R (R Z6809 u35 35) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3430,(R (R Z7779 u35 35) u99 99),Z3430,Z3430⟩⟩,⟨⟨Z1005,Z4837,Z1005,Z1005⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5384,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2750,(R (R Z7005 u35 35) u99 99),Z2750,Z2750⟩,Z3641⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3871,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u10 Z1313 10),Z4992,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u10 Z2146 10),Z5565,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R u115 Z3043 115),(R (R Z7504 u21 21) u85 85),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R u10 Z475 10),Z4263,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1451 96),Z5117,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2326,Z5778,Z2326,Z2326⟩,⟨(R Z3236 u64 64),(R (R Z7663 u21 21) u85 85),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4736,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u96 Z1645 96),Z5277,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),Z6842,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3462⟩,⟨⟨Z1095,Z4888,Z1095,Z1095⟩,⟨Z1958,Z5413,Z1958,Z1958⟩,⟨Z2796,(R (R Z7108 u21 21) u85 85),Z2796,Z2796⟩,Z3684⟩⟩,⟨⟨⟨Z251,Z3973,Z251,Z251⟩,⟨(R Z1356 u74 74),Z5028,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2192,Z5599,Z2192,Z2192⟩,⟨(R Z3099 u128 128),(R (R Z7568 u21 21) u85 85),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z548,Z4353,Z548,Z548⟩,⟨(R Z1513 u85 85),Z5151,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2342,Z5862,Z2342,Z2342⟩,⟨Z3321,(R (R Z7681 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨(R Z773 u80 80),Z4758,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u66 Z1753 66),Z5327,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z6899,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3510⟩,⟨⟨(R Z1144 u85 85),Z4923,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2007,Z5437,Z2007,Z2007⟩,⟨Z2841,Z7297,Z2841,Z2841⟩,Z3758⟩⟩,⟨⟨⟨Z300,Z4063,Z300,Z300⟩,⟨Z1385,Z5056,Z1385,Z1385⟩,⟨(R Z2240 u99 99),Z5631,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7598 u35 35) u99 99),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4455,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u96 Z1548 96),Z5188,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),Z6772,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3380,(R (R Z7734 u35 35) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z936,Z4797,Z936,Z936⟩,⟨Z1871,Z5354,Z1871,Z1871⟩,⟨Z2672,(R (R (R (R Z6973 u21 21) u35 35) u85 85) u99 99),Z2672,Z2672⟩,Z3579⟩,⟨⟨Z1201,Z4945,Z1201,Z1201⟩,⟨(R u48 Z2041 48),Z5472,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,(R (R Z7353 u35 35) u99 99),Z2946,Z2946⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3855,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1254,Z4971,Z1254,Z1254⟩,⟨(R (R Z2109 u9 9) u57 57),Z5525,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3009,(R (R Z7431 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R Z377 u16 16),Z4155,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u32 Z1419 32),Z5089,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),Z5707,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3204,(R (R Z7651 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4671,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z5236,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,(R (R Z7784 u35 35) u99 99),Z3436,Z3436⟩⟩,⟨⟨Z1016,Z4848,Z1016,Z1016⟩,⟨Z1934,Z5391,Z1934,Z1934⟩,⟨(R Z2759 u50 50),(R (R Z7056 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3660⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,⟨(R u10 Z1321 10),Z4996,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2167,Z5570,Z2167,Z2167⟩,⟨Z3052,(R (R Z7513 u35 35) u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4301,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1458 96),Z5122,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2330,Z5819,Z2330,Z2330⟩,⟨Z3251,(R (R Z7667 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R Z748 u16 16),Z4741,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5294,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u112 Z2473 112),(R (R Z6850 u35 35) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3467⟩,⟨⟨(R Z1116 u21 21),Z4906,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1967,Z5419,Z1967,Z1967⟩,⟨(R Z2810 u51 51),(R (R Z7114 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3701⟩⟩,⟨⟨⟨Z267,Z3985,Z267,Z267⟩,⟨Z1360,Z5034,Z1360,Z1360⟩,⟨(R Z2211 u35 35),Z5609,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z3104 u128 128),(R (R Z7572 u21 21) u85 85),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z561 u73 73),Z4367,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1519,Z5165,Z1519,Z1519⟩,⟨Z2347,(R (R Z6722 u35 35) u99 99),Z2347,Z2347⟩,⟨Z3326,(R (R Z7686 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4764,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,Z5333,Z1834,Z1834⟩,⟨Z2645,Z6926,Z2645,Z2645⟩,Z3533⟩,⟨⟨Z1148,Z4930,Z1148,Z1148⟩,⟨Z2019,Z5441,Z2019,Z2019⟩,⟨(R Z2866 u64 64),Z7318,(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3762⟩⟩,⟨⟨⟨Z314,Z4083,Z314,Z314⟩,⟨Z1397,Z5061,Z1397,Z1397⟩,⟨(R u48 Z2247 48),Z5637,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,Z7615,Z3158,Z3158⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4485,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u96 Z1558 96),Z5196,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),Z6780,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3395,(R (R Z7739 u35 35) u99 99),Z3395,Z3395⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4804,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1879,Z5361,Z1879,Z1879⟩,⟨(R u49 Z2682 49),(R (R Z6977 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3614⟩,⟨⟨(R u32 Z1210 32),Z4951,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z5480,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R (R Z7362 u35 35) u99 99),Z2965,Z2965⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z1281,Z4978,Z1281,Z1281⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5543,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7455 u35 35) u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z383,Z4183,Z383,Z383⟩,⟨(R u32 Z1430 32),Z5105,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,Z5761,Z2295,Z2295⟩,⟨(R Z3208 u128 128),(R (R (R (R Z7655 u21 21) u35 35) u85 85) u99 99),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u10 Z688 10),Z4713,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u96 Z1605 96),Z5242,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),(R (R Z6825 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3447,(R (R Z7790 u35 35) u99 99),Z3447,Z3447⟩⟩,⟨⟨Z1023,Z4864,Z1023,Z1023⟩,⟨Z1948,Z5397,Z1948,Z1948⟩,⟨(R (R Z2781 u114 114) u117 117),Z7069,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3879,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1337,Z5002,Z1337,Z1337⟩,⟨Z2179,Z5582,Z2179,Z2179⟩,⟨(R Z3077 u64 64),Z7530,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z519,Z4323,Z519,Z519⟩,⟨(R Z1490 u21 21),Z5132,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2334,Z5837,Z2334,Z2334⟩,⟨(R Z3259 u128 128),(R (R Z7672 u21 21) u85 85),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z763,Z4745,Z763,Z763⟩,⟨Z1712,Z5309,Z1712,Z1712⟩,⟨(R u112 Z2481 112),(R (R Z6854 u35 35) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3493⟩,⟨⟨Z1133,Z4911,Z1133,Z1133⟩,⟨Z1976,Z5424,Z1976,Z1976⟩,⟨(R u115 Z2820 115),(R (R Z7137 u35 35) u99 99),(R u115 Z2820 115),(R u115 Z2820 115)⟩,Z3716⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3999,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1374,Z5040,Z1374,Z1374⟩,⟨Z2225,Z5616,Z2225,Z2225⟩,⟨Z3121,Z7578,Z3121,Z3121⟩⟩,⟨⟨(R u10 Z567 10),Z4411,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1523 32),Z5172,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2351 48),(R (R Z6739 u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,(R (R Z7698 u35 35) u99 99),Z3335,Z3335⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4785,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1844,Z5340,Z1844,Z1844⟩,⟨(R (R Z2650 u50 50) u51 51),Z6948,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3553⟩,⟨⟨(R Z1172 u21 21),Z4936,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z2026 u99 99),Z5447,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2879,(R (R (R (R Z7334 u21 21) u35 35) u85 85) u99 99),Z2879,Z2879⟩,Z3767⟩⟩,⟨⟨⟨Z336,Z4095,Z336,Z336⟩,⟨Z1401,Z5069,Z1401,Z1401⟩,⟨(R u48 Z2254 48),Z5671,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3179 u64 64),(R (R Z7638 u21 21) u85 85),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z628,Z4579,Z628,Z628⟩,⟨Z1572,Z5202,Z1572,Z1572⟩,⟨(R u112 Z2390 112),(R (R Z6794 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3413,(R (R Z7770 u35 35) u99 99),Z3413,Z3413⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4817,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1894,Z5374,Z1894,Z1894⟩,⟨(R u49 Z2693 49),(R (R Z6981 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3618⟩,⟨⟨(R u32 Z1221 32),Z4955,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z5491,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2984,(R (R Z7369 u35 35) u99 99),Z2984,Z2984⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z4983,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u10 Z2140 10),Z5552,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R u115 Z3033 115),(R (R Z7492 u35 35) u99 99),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨(R Z404 u80 80),Z4203,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1444 96),Z5111,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2315,Z5768,Z2315,Z2315⟩,⟨Z3225,(R (R (R (R Z7659 u21 21) u35 35) u85 85) u99 99),Z3225,Z3225⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4727,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u32 Z1636 32),Z5254,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),(R (R Z6830 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3455⟩,⟨⟨Z1038,Z4881,Z1038,Z1038⟩,⟨Z1954,Z5402,Z1954,Z1954⟩,⟨(R Z2786 u114 114),(R (R Z7083 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3883,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1348,Z5015,Z1348,Z1348⟩,⟨(R Z2186 u74 74),Z5589,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3086,(R (R Z7534 u35 35) u99 99),Z3086,Z3086⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4335,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1504,Z5138,Z1504,Z1504⟩,⟨Z2338,Z5843,Z2338,Z2338⟩,⟨Z3317,(R (R Z7677 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z768,Z4751,Z768,Z768⟩,⟨(R (R Z1735 u2 2) u50 50),Z5318,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z6888,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3500⟩,⟨⟨Z1139,Z4917,Z1139,Z1139⟩,⟨(R Z1999 u35 35),Z5433,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u115 Z2830 115),(R (R Z7141 u35 35) u99 99),(R u115 Z2830 115),(R u115 Z2830 115)⟩,Z3738⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4037,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1380,Z5046,Z1380,Z1380⟩,⟨Z2234,Z5620,Z2234,Z2234⟩,⟨(R Z3131 u57 57),Z7591,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z590 u16 16),Z4431,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u32 Z1534 32),Z5179,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),Z6766,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3357,(R (R Z7703 u35 35) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u66 Z921 66),Z4791,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R Z1866 u99 99),Z5345,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u115 Z2661 115),(R (R Z6962 u35 35) u99 99),(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3561⟩,⟨⟨(R Z1195 u85 85),Z4940,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2032 48),Z5464,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2888 u128 128),(R (R Z7339 u21 21) u85 85),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4109,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1408,Z5076,Z1408,Z1408⟩,⟨(R u48 Z2261 48),Z5683,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3189,(R (R Z7642 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R Z644 u9 9),Z4613,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1577 32),Z5209,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2404 48),Z6799,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3422,(R (R Z7774 u35 35) u99 99),Z3422,Z3422⟩⟩,⟨⟨Z992,Z4826,Z992,Z992⟩,⟨(R (R Z1918 u97 97) u117 117),Z5380,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2743,(R (R Z7001 u35 35) u99 99),Z2743,Z2743⟩,Z3633⟩,⟨⟨(R u96 Z1236 96),Z4959,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),Z5506,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7404,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3850,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u96 Z1245 96),Z4968,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,Z5520,Z2084,Z2084⟩,⟨Z2999,(R (R Z7426 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z357,Z4131,Z357,Z357⟩,⟨Z1413,Z5086,Z1413,Z1413⟩,⟨(R u112 Z2279 112),Z5691,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3201,(R (R Z7648 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4649,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z5233,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),Z6812,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3432,(R (R Z7781 u35 35) u99 99),Z3432,Z3432⟩⟩,⟨⟨Z1010,Z4839,Z1010,Z1010⟩,⟨Z1924,Z5385,Z1924,Z1924⟩,⟨Z2754,(R (R Z7006 u35 35) u99 99),Z2754,Z2754⟩,Z3654⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3872,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u10 Z1315 10),Z4993,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u10 Z2156 10),Z5566,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3044,(R (R Z7506 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R u10 Z478 10),Z4275,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1452 96),Z5118,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2327,Z5784,Z2327,Z2327⟩,⟨Z3248,(R (R Z7664 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z724,Z4737,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5285,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2465 48),Z6844,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3463⟩,⟨⟨Z1107,Z4899,Z1107,Z1107⟩,⟨Z1960,Z5414,Z1960,Z1960⟩,⟨Z2797,(R (R (R (R Z7109 u21 21) u35 35) u85 85) u99 99),Z2797,Z2797⟩,Z3688⟩⟩,⟨⟨⟨Z261,Z3975,Z261,Z261⟩,⟨(R Z1357 u74 74),Z5029,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2199,Z5601,Z2199,Z2199⟩,⟨(R Z3100 u128 128),(R (R (R (R Z7569 u21 21) u35 35) u85 85) u99 99),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z557,Z4355,Z557,Z557⟩,⟨(R Z1514 u85 85),Z5153,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2343,Z5871,Z2343,Z2343⟩,⟨Z3322,(R (R Z7682 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R Z774 u80 80),Z4760,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u66 Z1756 66),Z5328,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z6920 u21 21) u85 85),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3515⟩,⟨⟨(R Z1145 u85 85),Z4924,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2013,Z5438,Z2013,Z2013⟩,⟨(R Z2861 u64 64),Z7301,(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3759⟩⟩,⟨⟨⟨Z308,Z4067,Z308,Z308⟩,⟨Z1388,Z5057,Z1388,Z1388⟩,⟨(R Z2241 u99 99),Z5632,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7600 u35 35) u99 99),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4459,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u96 Z1549 96),Z5189,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),Z6773,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3392,(R (R Z7735 u35 35) u99 99),Z3392,Z3392⟩⟩,⟨⟨Z941,Z4800,Z941,Z941⟩,⟨Z1873,Z5356,Z1873,Z1873⟩,⟨Z2673,(R (R Z6974 u21 21) u85 85),Z2673,Z2673⟩,Z3589⟩,⟨⟨(R u32 Z1203 32),Z4946,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z5474,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,Z7355,Z2958,Z2958⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3856,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4972,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2110,Z5528,Z2110,Z2110⟩,⟨Z3018,(R (R Z7432 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R Z378 u16 16),Z4163,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u32 Z1420 32),Z5095,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),Z5713,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3205 u128 128),(R (R (R (R Z7652 u21 21) u35 35) u85 85) u99 99),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4699,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z5238,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,(R (R Z7785 u35 35) u99 99),Z3437,Z3437⟩⟩,⟨⟨Z1017,Z4860,Z1017,Z1017⟩,⟨Z1937,Z5393,Z1937,Z1937⟩,⟨Z2774,Z7058,Z2774,Z2774⟩,Z3661⟩⟩,⟨⟨⟨Z186,Z3876,Z186,Z186⟩,⟨(R u10 Z1324 10),Z4998,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2168,Z5571,Z2168,Z2168⟩,⟨Z3054,(R (R Z7522 u35 35) u99 99),Z3054,Z3054⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4303,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1466,Z5126,Z1466,Z1466⟩,⟨Z2331,Z5826,Z2331,Z2331⟩,⟨Z3252,(R (R Z7668 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R Z749 u16 16),Z4742,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5301,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2474 112),(R (R Z6851 u35 35) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3488⟩,⟨⟨(R Z1117 u21 21),Z4907,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1970,Z5421,Z1970,Z1970⟩,⟨(R Z2813 u51 51),(R (R Z7115 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3703⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3987,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1369,Z5035,Z1369,Z1369⟩,⟨(R Z2214 u35 35),Z5610,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3105,(R (R Z7574 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4371,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1520 32),Z5166,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2348,Z6725,Z2348,Z2348⟩,⟨Z3327,(R (R Z7687 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4766,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1839 u35 35),Z5334,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2646,Z6933,Z2646,Z2646⟩,Z3534⟩,⟨⟨Z1165,Z4931,Z1165,Z1165⟩,⟨Z2023,Z5442,Z2023,Z2023⟩,⟨Z2867,(R (R Z7323 u35 35) u99 99),Z2867,Z2867⟩,Z3763⟩⟩,⟨⟨⟨Z320,Z4087,Z320,Z320⟩,⟨Z1398,Z5065,Z1398,Z1398⟩,⟨(R u48 Z2248 48),Z5642,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3163,(R (R Z7633 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z618,Z4563,Z618,Z618⟩,⟨(R u96 Z1559 96),Z5198,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),Z6783,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,(R (R Z7740 u35 35) u99 99),Z3397,Z3397⟩⟩,⟨⟨Z967,Z4806,Z967,Z967⟩,⟨Z1880,Z5362,Z1880,Z1880⟩,⟨(R u49 Z2686 49),(R (R Z6978 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3615⟩,⟨⟨(R u32 Z1212 32),Z4952,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z5481,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7363 u35 35) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨Z158,Z3861,Z158,Z158⟩,⟨(R (R Z1302 u81 81) u121 121),Z4979,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5544,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7460 u35 35) u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z385,Z4187,Z385,Z385⟩,⟨(R u32 Z1431 32),Z5107,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2312,Z5764,Z2312,Z2312⟩,⟨(R Z3210 u128 128),(R (R (R (R Z7656 u21 21) u35 35) u85 85) u99 99),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4715,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 Z1606 96),Z5248,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3451,(R (R Z7791 u35 35) u99 99),Z3451,Z3451⟩⟩,⟨⟨Z1028,Z4866,Z1028,Z1028⟩,⟨Z1950,Z5398,Z1950,Z1950⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7070 u21 21) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3880,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1338,Z5012,Z1338,Z1338⟩,⟨Z2183,Z5583,Z2183,Z2183⟩,⟨(R Z3078 u64 64),(R (R Z7531 u35 35) u99 99),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z522,Z4327,Z522,Z522⟩,⟨Z1498,Z5134,Z1498,Z1498⟩,⟨Z2335,Z5839,Z2335,Z2335⟩,⟨(R Z3260 u128 128),(R (R Z7673 u21 21) u85 85),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z764,Z4747,Z764,Z764⟩,⟨Z1723,Z5312,Z1723,Z1723⟩,⟨(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z6855 u35 35) u99 99),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,Z3495⟩,⟨⟨Z1134,Z4913,Z1134,Z1134⟩,⟨Z1977,Z5430,Z1977,Z1977⟩,⟨Z2821,(R (R Z7138 u35 35) u99 99),Z2821,Z2821⟩,Z3719⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4009,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1375,Z5041,Z1375,Z1375⟩,⟨Z2227,Z5617,Z2227,Z2227⟩,⟨(R Z3126 u57 57),(R (R Z7579 u35 35) u99 99),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u10 Z568 10),Z4417,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u32 Z1530 32),Z5173,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2352 48),Z6742,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3337,(R (R Z7699 u35 35) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4786,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1856,Z5342,Z1856,Z1856⟩,⟨(R (R Z2651 u50 50) u51 51),Z6956,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3555⟩,⟨⟨Z1173,Z4937,Z1173,Z1173⟩,⟨(R Z2028 u99 99),Z5448,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2882,(R (R Z7335 u21 21) u85 85),Z2882,Z2882⟩,Z3769⟩⟩,⟨⟨⟨Z346,Z4097,Z346,Z346⟩,⟨Z1402,Z5071,Z1402,Z1402⟩,⟨(R u48 Z2255 48),Z5673,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3180 u64 64),(R (R Z7639 u21 21) u85 85),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z633,Z4605,Z633,Z633⟩,⟨(R u32 Z1574 32),Z5204,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2401,Z6795,Z2401,Z2401⟩,⟨Z3417,(R (R Z7771 u35 35) u99 99),Z3417,Z3417⟩⟩,⟨⟨Z989,Z4819,Z989,Z989⟩,⟨Z1896,Z5375,Z1896,Z1896⟩,⟨(R u49 Z2698 49),(R (R Z6983 u35 35) u99 99),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3619⟩,⟨⟨(R u96 Z1229 96),Z4956,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z5492,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2985,Z7380,Z2985,Z2985⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3868,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1307,Z4984,Z1307,Z1307⟩,⟨(R u10 Z2143 10),Z5558,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R u115 Z3034 115),Z7498,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨(R Z405 u80 80),Z4221,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1445 96),Z5113,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2317,Z5770,Z2317,Z2317⟩,⟨Z3226,(R (R Z7660 u21 21) u85 85),Z3226,Z3226⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4733,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z5256,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨(R u112 Z2437 112),Z6833,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3456⟩,⟨⟨Z1039,Z4883,Z1039,Z1039⟩,⟨Z1955,Z5404,Z1955,Z1955⟩,⟨Z2787,(R (R Z7095 u21 21) u85 85),Z2787,Z2787⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3884,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1351,Z5017,Z1351,Z1351⟩,⟨(R Z2187 u74 74),Z5591,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3092,(R (R Z7536 u35 35) u99 99),Z3092,Z3092⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4339,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1505,Z5141,Z1505,Z1505⟩,⟨Z2339,Z5848,Z2339,Z2339⟩,⟨Z3318,(R (R Z7678 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z770,Z4752,Z770,Z770⟩,⟨(R (R Z1736 u2 2) u50 50),Z5320,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z6889 u21 21) u85 85),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3503⟩,⟨⟨Z1140,Z4919,Z1140,Z1140⟩,⟨Z2001,Z5434,Z2001,Z2001⟩,⟨Z2833,(R (R Z7142 u35 35) u99 99),Z2833,Z2833⟩,Z3739⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4051,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1381,Z5049,Z1381,Z1381⟩,⟨(R Z2236 u99 99),Z5624,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3134,Z7594,Z3134,Z3134⟩⟩,⟨⟨Z600,Z4435,Z600,Z600⟩,⟨(R u32 Z1535 32),Z5181,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3359,(R (R Z7704 u35 35) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u66 Z923 66),Z4792,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R Z1867 u99 99),Z5346,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u115 Z2662 115),Z6964,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3572⟩,⟨⟨(R Z1196 u85 85),Z4942,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2035 48),Z5465,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2890 u128 128),(R (R Z7341 u21 21) u85 85),(R Z2890 u128 128),(R Z2890 u128 128)⟩,Z3793⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4111,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1409,Z5078,Z1409,Z1409⟩,⟨(R u112 Z2269 112),Z5685,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3191,(R (R (R (R Z7643 u21 21) u35 35) u85 85) u99 99),Z3191,Z3191⟩⟩,⟨⟨Z647,Z4615,Z647,Z647⟩,⟨(R u32 Z1578 32),Z5212,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),Z6803,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3424,(R (R Z7775 u35 35) u99 99),Z3424,Z3424⟩⟩,⟨⟨Z993,Z4828,Z993,Z993⟩,⟨(R (R Z1919 u69 69) u97 97),Z5381,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2744,(R (R Z7002 u35 35) u99 99),Z2744,Z2744⟩,Z3635⟩,⟨⟨(R u96 Z1238 96),Z4960,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z5511,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7411 u21 21) u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3852,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u96 Z1247 96),Z4969,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5522,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3005,(R (R Z7429 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z360,Z4139,Z360,Z360⟩,⟨(R u32 Z1414 32),Z5087,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2280 112),Z5692,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3202,(R (R Z7649 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4657,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),Z5234,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),(R (R Z6819 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,(R (R Z7782 u35 35) u99 99),Z3433,Z3433⟩⟩,⟨⟨Z1014,Z4842,Z1014,Z1014⟩,⟨Z1930,Z5389,Z1930,Z1930⟩,⟨(R Z2755 u50 50),(R (R Z7007 u35 35) u99 99),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3656⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3873,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1316,Z4994,Z1316,Z1316⟩,⟨Z2164,Z5567,Z2164,Z2164⟩,⟨(R u115 Z3045 115),(R (R Z7510 u21 21) u85 85),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4285,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1456 96),Z5119,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2328,Z5801,Z2328,Z2328⟩,⟨Z3249,(R (R Z7665 u21 21) u85 85),Z3249,Z3249⟩⟩,⟨⟨Z735,Z4738,Z735,Z735⟩,⟨(R u96 Z1649 96),Z5291,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z6848 u35 35) u99 99),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R u48 (R Z2471 u16 16) 48) u64 64)⟩,Z3464⟩,⟨⟨Z1112,Z4904,Z1112,Z1112⟩,⟨Z1962,Z5417,Z1962,Z1962⟩,⟨Z2802,(R (R Z7110 u21 21) u85 85),Z2802,Z2802⟩,Z3697⟩⟩,⟨⟨⟨Z262,Z3979,Z262,Z262⟩,⟨(R Z1358 u74 74),Z5030,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2201,Z5603,Z2201,Z2201⟩,⟨(R Z3101 u128 128),(R (R Z7570 u21 21) u85 85),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4361,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1515,Z5155,Z1515,Z1515⟩,⟨Z2345,Z6715,Z2345,Z2345⟩,⟨Z3323,(R (R Z7683 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R Z775 u80 80),Z4761,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5330,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u115 (R Z2626 u99 99) 115),Z6922,(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩,Z3528⟩,⟨⟨(R Z1146 u85 85),Z4927,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2017,Z5439,Z2017,Z2017⟩,⟨(R Z2864 u64 64),(R (R Z7308 u21 21) u85 85),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3760⟩⟩,⟨⟨⟨Z309,Z4071,Z309,Z309⟩,⟨Z1389,Z5059,Z1389,Z1389⟩,⟨Z2242,Z5633,Z2242,Z2242⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7601 u35 35) u99 99),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4463,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u96 Z1556 96),Z5192,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),Z6777,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,(R (R Z7736 u35 35) u99 99),Z3393,Z3393⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4801,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1874,Z5357,Z1874,Z1874⟩,⟨Z2674,(R (R Z6975 u21 21) u85 85),Z2674,Z2674⟩,Z3596⟩,⟨⟨(R u32 Z1206 32),Z4948,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z5476,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,Z7359,Z2959,Z2959⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3857,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4973,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5535,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7453 u35 35) u99 99),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z379 u16 16),Z4171,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u32 Z1424 32),Z5096,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2287 112),Z5754,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3206 u128 128),(R (R (R (R Z7653 u21 21) u35 35) u85 85) u99 99),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z671,Z4709,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5240,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),(R (R Z6823 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,(R (R Z7786 u35 35) u99 99),Z3439,Z3439⟩⟩,⟨⟨Z1019,Z4861,Z1019,Z1019⟩,⟨Z1943,Z5395,Z1943,Z1943⟩,⟨Z2775,(R (R Z7059 u35 35) u99 99),Z2775,Z2775⟩,Z3665⟩⟩,⟨⟨⟨Z187,Z3877,Z187,Z187⟩,⟨(R u10 Z1327 10),Z5000,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2170,Z5575,Z2170,Z2170⟩,⟨Z3055,Z7525,Z3055,Z3055⟩⟩,⟨⟨Z512,Z4315,Z512,Z512⟩,⟨Z1485,Z5128,Z1485,Z1485⟩,⟨Z2332,Z5827,Z2332,Z2332⟩,⟨Z3253,(R (R Z7670 u21 21) u85 85),Z3253,Z3253⟩⟩,⟨⟨Z761,Z4743,Z761,Z761⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5302,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2477 112),(R (R Z6852 u35 35) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3489⟩,⟨⟨(R Z1119 u21 21),Z4908,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1972,Z5422,Z1972,Z1972⟩,⟨(R u115 Z2818 115),(R (R Z7116 u21 21) u85 85),(R u115 Z2818 115),(R u115 Z2818 115)⟩,Z3704⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3991,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1371,Z5036,Z1371,Z1371⟩,⟨Z2218,Z5611,Z2218,Z2218⟩,⟨Z3108,(R (R Z7575 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4389,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),Z5168,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2349 48),Z6734,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,(R (R Z7688 u35 35) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z883,Z4767,Z883,Z883⟩,⟨(R Z1840 u35 35),Z5338,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2647,(R (R Z6934 u21 21) u85 85),Z2647,Z2647⟩,Z3536⟩,⟨⟨Z1167,Z4933,Z1167,Z1167⟩,⟨(R Z2024 u99 99),Z5444,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2870,(R (R Z7332 u21 21) u85 85),Z2870,Z2870⟩,Z3764⟩⟩,⟨⟨⟨Z334,Z4091,Z334,Z334⟩,⟨Z1399,Z5066,Z1399,Z1399⟩,⟨(R u48 Z2249 48),Z5665,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3164,(R (R (R (R Z7634 u21 21) u35 35) u85 85) u99 99),Z3164,Z3164⟩⟩,⟨⟨Z621,Z4575,Z621,Z621⟩,⟨(R u96 Z1560 96),Z5200,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),(R (R Z6784 u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3399,Z7748,Z3399,Z3399⟩⟩,⟨⟨(R u115 Z971 115),Z4813,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1881,Z5366,Z1881,Z1881⟩,⟨(R u49 Z2687 49),(R (R Z6979 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3616⟩,⟨⟨(R u32 Z1218 32),Z4953,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z5488,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7364 u35 35) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨Z159,Z3862,Z159,Z159⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z4981,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5547,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u115 Z3030 115),Z7487,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z386,Z4195,Z386,Z386⟩,⟨(R u32 Z1432 32),Z5108,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2313,Z5766,Z2313,Z2313⟩,⟨Z3211,(R (R (R (R Z7657 u21 21) u35 35) u85 85) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z706,Z4717,Z706,Z706⟩,⟨(R u96 Z1607 96),Z5250,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,(R (R Z7793 u35 35) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z1036,Z4867,Z1036,Z1036⟩,⟨Z1951,Z5399,Z1951,Z1951⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7073 u35 35) u99 99),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3881,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1340,Z5013,Z1340,Z1340⟩,⟨(R Z2184 u74 74),Z5586,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3080,(R (R Z7532 u35 35) u99 99),Z3080,Z3080⟩⟩,⟨⟨Z531,Z4331,Z531,Z531⟩,⟨Z1499,Z5136,Z1499,Z1499⟩,⟨Z2336,Z5841,Z2336,Z2336⟩,⟨(R Z3261 u128 128),(R (R Z7674 u21 21) u85 85),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z765,Z4749,Z765,Z765⟩,⟨(R Z1733 u50 50),Z5314,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u49 Z2500 49),Z6863,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3496⟩,⟨⟨Z1137,Z4914,Z1137,Z1137⟩,⟨Z1993,Z5431,Z1993,Z1993⟩,⟨Z2822,(R (R Z7139 u35 35) u99 99),Z2822,Z2822⟩,Z3733⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4017,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1376,Z5043,Z1376,Z1376⟩,⟨Z2228,Z5618,Z2228,Z2228⟩,⟨(R Z3127 u57 57),(R (R Z7588 u35 35) u99 99),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u10 Z580 10),Z4423,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u32 Z1531 32),Z5174,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2359 48),Z6764,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,(R (R Z7701 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4789,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1858,Z5343,Z1858,Z1858⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6959 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3559⟩,⟨⟨Z1180,Z4938,Z1180,Z1180⟩,⟨(R Z2029 u99 99),Z5453,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2885,(R (R Z7336 u21 21) u85 85),Z2885,Z2885⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4103,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1403,Z5072,Z1403,Z1403⟩,⟨(R u48 Z2259 48),Z5679,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3182 u64 64),(R (R Z7640 u21 21) u85 85),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z634,Z4607,Z634,Z634⟩,⟨(R u32 Z1575 32),Z5206,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),Z6796,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3418,(R (R Z7772 u35 35) u99 99),Z3418,Z3418⟩⟩,⟨⟨Z990,Z4824,Z990,Z990⟩,⟨Z1897,Z5376,Z1897,Z1897⟩,⟨Z2734,Z6984,Z2734,Z2734⟩,Z3620⟩,⟨⟨(R u96 Z1232 96),Z4957,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z5493,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,Z7386,Z2988,Z2988⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3869,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1309,Z4985,Z1309,Z1309⟩,⟨Z2144,Z5559,Z2144,Z2144⟩,⟨Z3035,(R (R Z7502 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨(R u10 Z471 10),Z4243,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1446 96),Z5114,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2318,Z5772,Z2318,Z2318⟩,⟨(R Z3234 u64 64),(R (R Z7661 u21 21) u85 85),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4734,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u96 Z1643 96),Z5257,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),Z6836,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3458⟩,⟨⟨Z1040,Z4885,Z1040,Z1040⟩,⟨Z1956,Z5406,Z1956,Z1956⟩,⟨Z2791,(R (R Z7098 u35 35) u99 99),Z2791,Z2791⟩,Z3679⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R Z1354 u74 74),Z5019,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2188 u74 74),Z5592,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3093,Z7561,Z3093,Z3093⟩⟩,⟨⟨Z544,Z4343,Z544,Z544⟩,⟨Z1508,Z5149,Z1508,Z1508⟩,⟨Z2340,Z5849,Z2340,Z2340⟩,⟨Z3319,(R (R Z7679 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R Z771 u80 80),Z4754,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5321,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R Z6892 u35 35) u99 99),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3505⟩,⟨⟨Z1141,Z4920,Z1141,Z1141⟩,⟨(R Z2002 u35 35),Z5435,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R Z2837 u117 117),(R (R Z7144 u35 35) u99 99),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3741⟩⟩,⟨⟨⟨Z293,Z4055,Z293,Z293⟩,⟨Z1382,Z5052,Z1382,Z1382⟩,⟨(R Z2237 u99 99),Z5625,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3141,Z7595,Z3141,Z3141⟩⟩,⟨⟨Z601,Z4443,Z601,Z601⟩,⟨(R u96 Z1546 96),Z5182,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),Z6769,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,Z7724,Z3375,Z3375⟩⟩,⟨⟨(R u66 Z926 66),Z4793,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R Z1868 u99 99),Z5351,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u115 Z2663 115),(R (R Z6971 u21 21) u85 85),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3575⟩,⟨⟨(R Z1198 u85 85),Z4943,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2038 48),Z5466,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2891 u128 128),(R (R Z7342 u21 21) u85 85),(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4115,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1410,Z5080,Z1410,Z1410⟩,⟨(R u112 Z2273 112),Z5686,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3192,(R (R Z7644 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z648,Z4633,Z648,Z648⟩,⟨(R u32 Z1579 32),Z5214,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2406 48),Z6804,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3427,(R (R Z7776 u35 35) u99 99),Z3427,Z3427⟩⟩,⟨⟨Z999,Z4829,Z999,Z999⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5382,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2748,(R (R Z7003 u35 35) u99 99),Z2748,Z2748⟩,Z3637⟩,⟨⟨(R u96 Z1241 96),Z4965,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),Z5512,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7413,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25570 ok25570)
