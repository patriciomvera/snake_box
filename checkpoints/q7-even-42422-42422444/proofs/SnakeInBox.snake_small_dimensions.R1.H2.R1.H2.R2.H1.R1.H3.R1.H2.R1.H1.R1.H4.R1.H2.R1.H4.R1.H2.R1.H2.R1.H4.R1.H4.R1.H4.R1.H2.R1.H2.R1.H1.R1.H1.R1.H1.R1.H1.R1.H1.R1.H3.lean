import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s11375 : Store4 := (node (node (node (node (node (lf 1589382) (lf 64327135043605) (lf 9529868302) (lf 1589382)) (node (lf 8117414157133615939724) (lf 1777873) (lf 1044946171204288534) (lf 8117414157133615939724)) (node (lf 65424633159703) (lf 113039213253971786519593014) (lf 909835981346619442) (lf 65424633159703)) (node (lf 40136939708425) (lf 3260771) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1171471) (lf 135804250415315) (lf 945837291111596052) (lf 1171471)) (node (lf 1324114369164197927) (lf 66527500509225) (lf 1107970178647638042) (lf 1324114369164197927)) (node (lf 12685107357) (lf 114248065300118170422165562) (lf 1126015363751493682) (lf 12685107357)) (node (lf 8634058124478226456770) (lf 1107962482805096460) (lf 8634058124478226456770) (lf 8634058124478226456770))) (node (node (lf 679957) (lf 1794139) (lf 9224480003735157653524) (lf 679957)) (node (lf 15906349229) (lf 68726792233005) (lf 9224480007033692536858) (lf 15906349229)) (node (lf 17114325151) (lf 3211535) (lf 9224281871739832057924) (lf 17114325151)) (node (lf 121509793849485) (lf 1044909887320260616) (lf 121509793849485) (lf 121509793849485))) (node (node (lf 5838921751) (lf 14832803997) (lf 107756703236118) (lf 5838921751)) (node (lf 7717969971) (lf 7852679251) (lf 1062957271447273510) (lf 7717969971)) (node (lf 116561655931074) (lf 3342661) (lf 135253487173706) (lf 116561655931074)) (node (lf 14027448465) (lf 1098955282677153804) (lf 14027448465) (lf 14027448465)))) (node (node (node (lf 108861181722759) (lf 121510330785989) (lf 127552879132686) (lf 108861181722759)) (node (lf 999903581619609754) (lf 1925351) (lf 1107996566926999574) (lf 999903581619609754)) (node (lf 12416639129) (lf 1144050661371723958) (lf 13288128562) (lf 12416639129)) (node (lf 110514274869385) (lf 3285391) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 96217938911367) (lf 135804116164807) (lf 1098959680723894292) (lf 96217938911367)) (node (lf 57727112241161) (lf 1925227) (lf 1044919782925025306) (lf 57727112241161)) (node (lf 16980091061) (lf 139104664527037) (lf 1126027458379579442) (lf 16980091061)) (node (lf 1053962173398212802) (lf 2105394) (lf 1053962173398212802) (lf 1053962173398212802))) (node (node (lf 417819) (lf 122610245066955) (lf 891797393312530454) (lf 417819)) (node (lf 11879702671) (lf 139104127393965) (lf 409636) (lf 11879702671)) (node (lf 1548465) (lf 3309861) (lf 9224471022924181962820) (lf 1548465)) (node (lf 8707854109071898132676) (lf 1044909887320375304) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 828750302635262088) (lf 14967070935) (lf 108856349179926) (lf 828750302635262088)) (node (lf 64324987412517) (lf 7986896947) (lf 1107994367903711270) (lf 64324987412517)) (node (lf 1468229559387750471) (lf 3293511) (lf 9224416987425234813010) (lf 1468229559387750471)) (node (lf 16174948553) (lf 9395650572) (lf 16174948553) (lf 16174948553)))) (node (node (node (lf 110511187370119) (lf 117112149942421) (lf 1098959680723664916) (lf 110511187370119)) (node (lf 1319069) (lf 7047274535) (lf 1108013059601661974) (lf 1319069)) (node (lf 16711622809) (lf 2039929) (lf 13556596786) (lf 16711622809)) (node (lf 128107668906181) (lf 3211639) (lf 128107668906181) (lf 128107668906181))) (node (node (lf 79724190736521) (lf 14564384969) (lf 8560199058696801173524) (lf 79724190736521)) (node (lf 128655344124076) (lf 15906726091) (lf 1125984577425653786) (lf 128655344124076)) (node (lf 12819325103) (lf 1153061709118423230) (lf 16375513138) (lf 12819325103)) (node (lf 59928551661581) (lf 891787497707847688) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 5704491029) (lf 138003407855771) (lf 1098962979258581014) (lf 5704491029)) (node (lf 11879702673) (lf 1135037413930401964) (lf 15570108452) (lf 11879702673)) (node (lf 1663171) (lf 3309863) (lf 135253218738246) (lf 1663171)) (node (lf 114912858300559) (lf 1107960283043086344) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 102265185861787) (lf 14967038159) (lf 409622) (lf 102265185861787)) (node (lf 103366442524820) (lf 2007157) (lf 16375513126) (lf 103366442524820)) (node (lf 8486466157489772093634) (lf 3244363) (lf 137454523727976) (lf 8486466157489772093634)) (node (lf 981902380739748034) (lf 127552744914956) (lf 981902380739748034) (lf 981902380739748034)))) (node (node (node (lf 94568470151309) (lf 8117540287063797563540) (lf 9002704743684521541652) (lf 94568470151309)) (node (lf 160532187643941) (lf 16577798375) (lf 16778215446) (lf 160532187643941)) (node (lf 16845856923) (lf 136905641238745) (lf 1044950569250865202) (lf 16845856923)) (node (lf 12175328519692063703115) (lf 3219847) (lf 12175328519692063703115) (lf 12175328519692063703115))) (node (node (lf 7674638256168252850312) (lf 16711885013) (lf 134150351650836) (lf 7674638256168252850312)) (node (lf 1417261) (lf 1925323) (lf 9224416956638909235226) (lf 1417261)) (node (lf 12819292319) (lf 2105585) (lf 1126034055449444402) (lf 12819292319)) (node (lf 121509793849541) (lf 1107960283042856968) (lf 121509793849541) (lf 121509793849541))) (node (node (lf 116560313385109) (lf 14832853197) (lf 111055640756246) (lf 116560313385109)) (node (lf 16174686353) (lf 1153054011597390000) (lf 107756703334438) (lf 16174686353)) (node (lf 178126521466949) (lf 3350935) (lf 9003056054142271029322) (lf 178126521466949)) (node (lf 999913480378695822) (lf 127552476479496) (lf 999913480378695822) (lf 999913480378695822))) (node (node (lf 86322065875085) (lf 17114587295) (lf 1098986069003108374) (lf 86322065875085)) (node (lf 1499191) (lf 13724936101522781667380) (lf 13153894450) (lf 1499191)) (node (lf 1646665) (lf 3440993) (lf 137455329034356) (lf 1646665)) (node (lf 1744981) (lf 9529638926) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 9597689991) (lf 119311307530437) (lf 1098956382189010958) (lf 9597689991)) (node (lf 8117414157133615890572) (lf 9445732885817342951584) (lf 1062960569982205974) (lf 8117414157133615890572)) (node (lf 12752191671) (lf 113038991888536552793096246) (lf 945864778902454322) (lf 12752191671)) (node (lf 57729259986953) (lf 3309923) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 1216014783430656015) (lf 135804250415303) (lf 1044916484390141972) (lf 1216014783430656015)) (node (lf 1384489) (lf 1080992019110232232) (lf 882790193923768346) (lf 1384489)) (node (lf 16980091067) (lf 139105067163867) (lf 1062977062656868402) (lf 16980091067)) (node (lf 981897982156300482) (lf 1318934) (lf 981897982156300482) (lf 981897982156300482))) (node (node (lf 221207) (lf 121510733439179) (lf 84664945688598) (lf 221207)) (node (lf 15906218125) (lf 13429788191944845393964) (lf 311332) (lf 15906218125)) (node (lf 1564861) (lf 3178789) (lf 9224317900536851087428) (lf 1564861)) (node (lf 130305886871693) (lf 9127116808) (lf 130305886871693) (lf 130305886871693))) (node (node (lf 13745439023113) (lf 16980353229) (lf 129749620146198) (lf 13745439023113)) (node (lf 11289920815357227335731) (lf 7852679219) (lf 1126007667169984550) (lf 11289920815357227335731)) (node (lf 116561924366530) (lf 3162439) (lf 137452510462026) (lf 116561924366530)) (node (lf 14027432137) (lf 891789696731332620) (lf 14027432137) (lf 14027432137)))) (node (node (node (lf 1188989886728962057) (lf 134705007206611) (lf 9224470993237368012814) (lf 1188989886728962057)) (node (lf 999903581619609742) (lf 15705358530) (lf 1126010965704917014) (lf 999903581619609742)) (node (lf 12416622761) (lf 1144050661371592886) (lf 1098987168514752562) (lf 12416622761)) (node (lf 128107132035271) (lf 3178869) (lf 128107132035271) (lf 128107132035271))) (node (node (lf 113810124955783) (lf 999917878962176198) (lf 7748515297854340235284) (lf 113810124955783)) (node (lf 57727112224777) (lf 8255283307) (lf 10335174682) (lf 57727112224777)) (node (lf 12684992669) (lf 9445872513900345131196) (lf 15838576690) (lf 12684992669)) (node (lf 1679437) (lf 666607513118081032) (lf 1679437) (lf 1679437))) (node (node (lf 679963) (lf 122610245066907) (lf 945840589646282774) (lf 679963)) (node (lf 12819226767) (lf 1135039063399416012) (lf 134148203626532) (lf 12819226767)) (node (lf 9445588753034933305504) (lf 3326245) (lf 9224480030123436720196) (lf 9445588753034933305504)) (node (lf 1695823) (lf 1062924286098292744) (lf 1695823) (lf 1695823))) (node (node (lf 972878685320454280) (lf 14967070927) (lf 115454224252950) (lf 972878685320454280)) (node (lf 64324987297813) (lf 8255332435) (lf 1126008766681628710) (lf 64324987297813)) (node (lf 1468229559387799623) (lf 3342663) (lf 9224471030620763357266) (lf 1468229559387799623)) (node (lf 16174948497) (lf 1098955282677383180) (lf 16174948497) (lf 16174948497)))) (node (node (node (lf 900812294652559497) (lf 134704470319253) (lf 693635709831168020) (lf 900812294652559497)) (node (lf 1319065) (lf 7986798663) (lf 15838576662) (lf 1319065)) (node (lf 1531963) (lf 136905775554793) (lf 1098989367538040882) (lf 1531963)) (node (lf 128106595131529) (lf 3252619) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 114908697059469) (lf 16711885015) (lf 111060607123476) (lf 114908697059469)) (node (lf 15704899756) (lf 1941739) (lf 107762474844186) (lf 15704899756)) (node (lf 12819325087) (lf 2105599) (lf 16509747250) (lf 12819325087)) (node (lf 114912724082885) (lf 909801896485765128) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 117110136316053) (lf 138003407790235) (lf 1107970178647539734) (lf 117110136316053)) (node (lf 16174686383) (lf 132507057856721) (lf 16778215460) (lf 16174686383)) (node (lf 1728707) (lf 3326247) (lf 137452242026566) (lf 1728707)) (node (lf 122609439695047) (lf 1125974681821003784) (lf 122609439695047) (lf 122609439695047))) (node (node (lf 119857371906203) (lf 17114587351) (lf 134148203626518) (lf 119857371906203)) (node (lf 134153036562613) (lf 13724936103172250681428) (lf 891820483057057842) (lf 134153036562613)) (node (lf 8486430125394151096454) (lf 3293515) (lf 9224480049914646020200) (lf 8486430125394151096454)) (node (lf 117661972979906) (lf 129751768203276) (lf 117661972979906) (lf 117661972979906)))) (node (node (node (lf 112160656195725) (lf 1761367) (lf 9932406804) (lf 112160656195725)) (node (lf 160532187676709) (lf 15638257863) (lf 1108019656671526934) (lf 160532187676709)) (node (lf 1126004373065261210) (lf 9445854497302812229816) (lf 14093533234) (lf 1126004373065261210)) (node (lf 1486246156383649867) (lf 3244411) (lf 1486246156383649867) (lf 1486246156383649867))) (node (node (lf 188437) (lf 14564368537) (lf 137448886583316) (lf 188437)) (node (lf 59926403915789) (lf 68726792478797) (lf 134150754304026) (lf 59926403915789)) (node (lf 17114325175) (lf 3318163) (lf 1126035154961088562) (lf 17114325175)) (node (lf 130305886871749) (lf 84671522357256) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 116560313417877) (lf 16980353243) (lf 115454224138262) (lf 116560313417877)) (node (lf 3691421747) (lf 1153054011328954544) (lf 108856349179942) (lf 3691421747)) (node (lf 117111747322053) (lf 3178821) (lf 9224416983027188301898) (lf 117111747322053)) (node (lf 14027448525) (lf 9003056017858387312648) (lf 14027448525) (lf 14027448525))) (node (node (lf 103914386137229) (lf 106390194915959185433296928) (lf 909835981346619414) (lf 103914386137229)) (node (lf 30239992635415) (lf 138555110105300) (lf 1098986069003108402) (lf 30239992635415)) (node (lf 44535120453701) (lf 3162467) (lf 137455463252086) (lf 44535120453701)) (node (lf 64327135158341) (lf 1107963581577740302) (lf 64327135158341) (lf 64327135158341))))) (node (node (node (node (lf 13355786375) (lf 134704738771155) (lf 1125977980355887118) (lf 13355786375)) (node (lf 105014032031887) (lf 942183) (lf 13556596758) (lf 105014032031887)) (node (lf 12416639157) (lf 136905775440087) (lf 1044943972181000242) (lf 12416639157)) (node (lf 57729259970569) (lf 3342691) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 87420906365063) (lf 122609976631495) (lf 1062930883168059412) (lf 87420906365063)) (node (lf 22542605918217) (lf 1117020816129196200) (lf 891797393312727066) (lf 22542605918217)) (node (lf 12685058221) (lf 139105067032763) (lf 15570108466) (lf 12685058221)) (node (lf 1053955576194228418) (lf 2105366) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 417815) (lf 121510733439131) (lf 84665750994966) (lf 417815)) (node (lf 1062952877965025420) (lf 139104396091565) (lf 108856349179940) (lf 1062952877965025420)) (node (lf 1564849) (lf 3195173) (lf 135253084520516) (lf 1564849)) (node (lf 130306155323533) (lf 882780298319118344) (lf 130306155323533) (lf 130306155323533))) (node (node (lf 101715094446217) (lf 14832738461) (lf 311318) (lf 101715094446217)) (node (lf 1482805) (lf 8255365235) (lf 1044943972181000230) (lf 1482805)) (node (lf 1630279) (lf 3211591) (lf 9224471026222716846154) (lf 1630279)) (node (lf 16174948557) (lf 1044912086343630860) (lf 16174948557) (lf 16174948557)))) (node (node (node (lf 84122371432583) (lf 121510330785941) (lf 1044916484389912596) (lf 84122371432583)) (node (lf 270353) (lf 1892455) (lf 14093533206) (lf 270353)) (node (lf 12416622745) (lf 1117028512710705334) (lf 1107994367903711282) (lf 12416622745)) (node (lf 128107668906183) (lf 3277173) (lf 128107668906183) (lf 128107668906183))) (node (node (lf 927828394321764486) (lf 1108007568621101254) (lf 107762072190996) (lf 927828394321764486)) (node (lf 12550791341) (lf 7315742795) (lf 1098962979258777626) (lf 12550791341)) (node (lf 16980091053) (lf 9445872513900345000124) (lf 1099008059235991602) (lf 16980091053)) (node (lf 59928551710789) (lf 81372987424776) (lf 59928551710789) (lf 59928551710789))) (node (node (lf 679987) (lf 138003407855819) (lf 1044919782924828694) (lf 679987)) (node (lf 104465417232526) (lf 1135039063399415980) (lf 137447141163044) (lf 104465417232526)) (node (lf 1614019) (lf 3162407) (lf 111063962566726) (lf 1614019)) (node (lf 43435743043599) (lf 9127215112) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 1269787) (lf 17114587355) (lf 127550328553494) (lf 1269787)) (node (lf 134702591025301) (lf 8255332403) (lf 13556596774) (lf 134702591025301)) (node (lf 118210990497927) (lf 3162443) (lf 9224480037820018114642) (lf 118210990497927)) (node (lf 1728595) (lf 1125976880844259340) (lf 1728595) (lf 1728595)))) (node (node (node (lf 112711552868493) (lf 134704738771141) (lf 7305604288900155785236) (lf 112711552868493)) (node (lf 1319057) (lf 7986798631) (lf 16375513110) (lf 1319057)) (node (lf 12685107355) (lf 136905775456473) (lf 1107996566926999602) (lf 12685107355)) (node (lf 7969930299079227113608) (lf 3449251) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 114908697043081) (lf 14564384921) (lf 115458653700116) (lf 114908697043081)) (node (lf 15704998060) (lf 16846250187) (lf 9076680874462378754074) (lf 15704998060)) (node (lf 17114325179) (lf 2105597) (lf 16778215474) (lf 17114325179)) (node (lf 130306155323595) (lf 1044909887320145928) (lf 130306155323595) (lf 130306155323595))) (node (node (lf 98966516727957) (lf 6241869901) (lf 1125984577425457174) (lf 98966516727957)) (node (lf 11879686289) (lf 132507057856689) (lf 1126034055449444388) (lf 11879686289)) (node (lf 178125984563269) (lf 3195187) (lf 8707908148962381332554) (lf 178125984563269)) (node (lf 113813078204559) (lf 107761266884616) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 119859250954395) (lf 14967038111) (lf 909834881834975254) (lf 119859250954395)) (node (lf 134152768102548) (lf 13724936103172250681396) (lf 945863679390810162) (lf 134152768102548)) (node (lf 8486466154191170060422) (lf 3424599) (lf 135255768875116) (lf 8486466154191170060422)) (node (lf 119860996235458) (lf 81373390077966) (lf 119860996235458) (lf 119860996235458)))) (node (node (node (lf 112161729937549) (lf 103367511432038939215151126) (lf 882786895388885012) (lf 112161729937549)) (node (lf 1324114368627277863) (lf 16577781959) (lf 1126034055449444374) (lf 1324114368627277863)) (node (lf 12685107381) (lf 9445854496202495295672) (lf 1098993765584617522) (lf 12685107381)) (node (lf 1486246157188956235) (lf 7895918115857467949080) (lf 1486246157188956235) (lf 1486246157188956235))) (node (node (lf 221205) (lf 14564270233) (lf 9076897043945958047764) (lf 221205)) (node (lf 11879686285) (lf 68726792478765) (lf 137449289236506) (lf 11879686285)) (node (lf 12819226783) (lf 3350935) (lf 108864805060676) (lf 12819226783)) (node (lf 112713566560397) (lf 9002704737087451774984) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 3691192343) (lf 14832853149) (lf 294934) (lf 3691192343)) (node (lf 63225610018867) (lf 7986913395) (lf 129749620244518) (lf 63225610018867)) (node (lf 954875284611965122) (lf 3260741) (lf 129755928952906) (lf 954875284611965122)) (node (lf 14027448521) (lf 9224470989938833129480) (lf 14027448521) (lf 14027448521))) (node (node (lf 8117288054694580748428) (lf 1827025) (lf 945864778902454294) (lf 8117288054694580748428)) (node (lf 65424633258023) (lf 136355885252788) (lf 1107993268392067122) (lf 65424633258023)) (node (lf 48933166964805) (lf 3195235) (lf 9224480056511715786868) (lf 48933166964805)) (node (lf 64327135158293) (lf 9529769998) (lf 64327135158293) (lf 64327135158293))))) (node (node (node (node (lf 13355835527) (lf 119311307530389) (lf 107761669537806) (lf 13355835527)) (node (lf 122606218076303) (lf 194621209395302) (lf 1098989367538040854) (lf 122606218076303)) (node (lf 12416639145) (lf 1144050661371723990) (lf 1062958370958917682) (lf 12416639145)) (node (lf 114912455614661) (lf 3244397) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 113811198713999) (lf 135804653068499) (lf 9932521492) (lf 113811198713999)) (node (lf 57727112241189) (lf 1117024664621220008) (lf 945840589646479386) (lf 57727112241189)) (node (lf 12685058205) (lf 68727732084845) (lf 1099005860212703282) (lf 12685058205)) (node (lf 1053962173263995074) (lf 1318962) (lf 1053962173263995074) (lf 1053962173263995074))) (node (node (lf 679959) (lf 121510733373595) (lf 882790193923571734) (lf 679959)) (node (lf 1433647) (lf 132507057627309) (lf 111055640870948) (lf 1433647)) (node (lf 1548473) (lf 3227941) (lf 9076897070334237114436) (lf 1548473)) (node (lf 130306960629901) (lf 891787497708077064) (lf 130306960629901) (lf 130306960629901))) (node (node (lf 119307280490633) (lf 6376087639) (lf 107756703334422) (lf 119307280490633)) (node (lf 29140480991253) (lf 7986896979) (lf 13288128550) (lf 29140480991253)) (node (lf 1468229558850879559) (lf 3227975) (lf 9224480033421971603530) (lf 1468229558850879559)) (node (lf 14027432081) (lf 1062926485121548300) (lf 14027432081) (lf 14027432081)))) (node (node (node (lf 92919001325703) (lf 134704470319301) (lf 9932292116) (lf 92919001325703)) (node (lf 1319071) (lf 7047274567) (lf 15570108438) (lf 1319071)) (node (lf 12416524441) (lf 1144050110474928310) (lf 1126008766681628722) (lf 12416524441)) (node (lf 119310502125705) (lf 3342709) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 927837191354318991) (lf 14564384981) (lf 108861583835156) (lf 927837191354318991)) (node (lf 15772115117) (lf 8255266891) (lf 1107970178647736346) (lf 15772115117)) (node (lf 12819325111) (lf 9445872513899808129212) (lf 1126029657402867762) (lf 12819325111)) (node (lf 42336231399437) (lf 882780298318888968) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 1220629) (lf 120410684874907) (lf 10334978070) (lf 1220629)) (node (lf 11879702701) (lf 1080994218401956012) (lf 1044946171204288548) (lf 11879702701)) (node (lf 1630403) (lf 3211559) (lf 127556637229126) (lf 1630403)) (node (lf 114912858300615) (lf 1098953083654127624) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 120409073901723) (lf 14967070879) (lf 129749620244502) (lf 120409073901723)) (node (lf 134702859460757) (lf 7718199347) (lf 15570108454) (lf 134702859460757)) (node (lf 118211393151111) (lf 3195211) (lf 135255500439656) (lf 118211393151111)) (node (lf 120410953392339) (lf 8560199054298754662412) (lf 120410953392339) (lf 120410953392339)))) (node (node (node (lf 112711552966797) (lf 134705007206597) (lf 84672327663636) (lf 112711552966797)) (node (lf 160531650773029) (lf 6912794663) (lf 16509747222) (lf 160531650773029)) (node (lf 12819325083) (lf 136905775456441) (lf 1126010965704917042) (lf 12819325083)) (node (lf 1663051) (lf 3187075) (lf 1663051) (lf 1663051))) (node (node (lf 7674638256168252850316) (lf 14564368585) (lf 127553281785876) (lf 7674638256168252850316)) (node (lf 15704998062) (lf 2056427) (lf 9224254827052323602458) (lf 15704998062)) (node (lf 12819292335) (lf 2105593) (lf 1108019656671526962) (lf 12819292335)) (node (lf 114912724082829) (lf 9126985736) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 116558702772373) (lf 14832853205) (lf 108856349065238) (lf 116558702772373)) (node (lf 16174686381) (lf 1153054011597586640) (lf 1126035154961088548) (lf 16174686381)) (node (lf 178126521434181) (lf 3326259) (lf 127556905664586) (lf 178126521434181)) (node (lf 122609439694991) (lf 9002893888271801679880) (lf 122609439694991) (lf 122609439694991))) (node (node (lf 119859250970779) (lf 17114587343) (lf 13153894422) (lf 119859250970779)) (node (lf 134153036538004) (lf 13724918087124272185396) (lf 1044942872669356082) (lf 134153036538004)) (node (lf 8486466157489704943750) (lf 3318163) (lf 137454792163436) (lf 8486466157489704943750)) (node (lf 119861130453186) (lf 882783596853772302) (lf 119861130453186) (lf 119861130453186)))) (node (node (node (lf 112161730035853) (lf 119311441748167) (lf 891794094777843732) (lf 112161730035853)) (node (lf 1324114369164148775) (lf 135255501365446) (lf 1126035154961088534) (lf 1324114369164148775)) (node (lf 12685107373) (lf 69827377979451) (lf 1108000964973576242) (lf 12685107373)) (node (lf 1486246157188972619) (lf 9297969746852769595420) (lf 1486246157188972619) (lf 1486246157188972619))) (node (node (lf 417813) (lf 16711884953) (lf 9224470996535902896148) (lf 417813)) (node (lf 15906250925) (lf 59930564993069) (lf 9076897047244492931098) (lf 15906250925)) (node (lf 17114325167) (lf 3326217) (lf 111063828348996) (lf 17114325167)) (node (lf 130306960629963) (lf 9076491713382424199176) (lf 130306960629963) (lf 130306960629963))) (node (node (lf 3691241495) (lf 14832804045) (lf 135247849357334) (lf 3691241495)) (node (lf 7717953587) (lf 8255348851) (lf 409638) (lf 7717953587)) (node (lf 112163609419970) (lf 3293509) (lf 134153975529546) (lf 112163609419970)) (node (lf 16174948559) (lf 909804095509020684) (lf 16174948559) (lf 16174948559))) (node (node (lf 8117414157133615939732) (lf 1810649) (lf 13288128534) (lf 8117414157133615939732)) (node (lf 65424633258007) (lf 138554908508340) (lf 1126007667169984562) (lf 65424633258007)) (node (lf 57729259987013) (lf 3228003) (lf 57729259987013) (lf 57729259987013)) (node (lf 64327403610181) (lf 1044913185855258638) (lf 64327403610181) (lf 64327403610181))))))
set_option maxRecDepth 524288 in
private def p11375 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x69a17cc0b90c010afe09581a8857b08a40f9419d855a067215dc2c1057605641b0835d06960cdc15e809a85770afc15d838e85830e041c285b1066e0d2c17c82c10135005e00b8629816a189e16b811a8383070407b46258bf606a22d1c0550b46016a190c2b906410e36147838c811f06ec04746078512181a2f4c2910bd118661588618812b064404a45b3852e05a2049c1530b65003e049800e8c230ae40d3431d82821842164c1110639098e13182c88c470ae405b45a982a216a2310c18502ad187e12d832c84db09b4198461d86f60ccc17c4339845207da13dc2b10386069a093c0a7024d087613d83390439186e14b809e84bb033c062407f84ba01fa2a7c2970522153a1c6c17f0719085e15c81a4842b085410b80f68c3306ec0d3461782ea07740bb42bd857a0be22f1c1a703b606a20c4c1890bc5185612781f6850706f40d1412b83b60a0c0fb812b03e902561018160811f01f413581a6805b0254047800703aa00b2309c3130549184613c808a846f08dc11781748c1f07540d2460d834e078413581d88c17100428881cd0a11182612d832e8c0f0a6405f460584c6181209fc2b9027e04d405b4137857204dc09780b68c0b0b241978603824602d22fdc2690bf5180606380b284cb0994041427784ee0cc2031c33f06c1002e031800a8bff09ac13881f68bfb02dc08f80b28bf708c40a545f9818600722e6c275011504ce099808a8b5f0ae405a43a58402055a095c22f011309c407b406f826609bc037808880ff04ac03f407d837601f2164c12d05920cba03dc07b00a90c7611f831c85b7064415242d7816604c405a428384b2097c0fa41e3874a17320a5c3a503c5051e1d285ae81ef0e9414140f5874a052a069c0f7028e03d205fc2db05ae034c05f80b28bef06ac0e581a485eb17ac17a45a985720a2a1c7c2f90b520e3a2fac1bd032517ce12880728be30adc08c80b48bbb0adc2ee4581835e160200fc079003d17be1478166864302d40d3811304820c82001c0030b9d17b612781a68bd70ccc1bd45e9814e02722f3c0eb01311796159828a8bc700140ba45e1800a00022efc2b3018602ca1adc35b02ad177608c80b68bb70d3404b412782fe0dda040c2b10386069203ec2b10349016603e8081024e01622ecc03d0086103a232c04508c90eee02483ba8967012425945d7843617560fc81f28ba7086c0fc81f08ba309440fb419d835a06722e7c1530001173609280cf0295172e21a803f0a351726020841c81af035c16c45c7808a1232215c03f0855171601e8434833707340cd406b83ce01aa1c9c1010725170e21785c1807e1422281c19f048207d2105c20b03e911f6281804508f916f6143835f0b7916fe1bf828706e20d7c0cec19d048216f60fa81f902b116ee12881f4872b0a541ca45b9841207d22dbc20f03e5164e0f282d88b0b077c16c456d809a123e0238470872f029404b43958526139a1c9c29501410e362c181688717013402084268713010420b4387839a164c0cd4383808e123a181c37d07220c0a1bcc07900e90dd60e6816a86b301e402d400f821e003a1abc35906ad0cfe1ac833e86730e541ba433787120e3219ac393070d0cce1cb838a850f0e0c143427b86f209ea0afc297014101ae04a806a82b708dc0ad40918216169201cc095007101fe048807e829b05340af4037812a00da03ec09100f902060488080834b05440d2408b811e022a044c08f01110b6e19c82da85b30ce416c42d786720b5a0f9c15303e507c60a981f082bb05340ae4175829e05d20b9c14f02e507d60a981f4834305440d041a982a206a20d1c1510345069e0a881a6863b0cdc18e431b866e0c6a198c33306610cbe19a832e865b0cd4196432b866a0caa0c9c14d0325005e09580168a3f029c04f42e785ce147c29d82ef0ad9147e17582ed0a3d0b9e17382e905ca14821bdc37b050d0cee19d819f048216140fbc15303ed16d615980c30169161610d858486df0dbc0cf436386c6059a179c32705e516ce12781a88b4f026c1a1c2870b4e0d0a2d8c35b02b10e061c082868753167c04f43a5874a01141d44385870a0a1a1bec37d050d03560bf815480d7035401b400f801e01aa0f1c1e304b20a0a041c091010516be118827103ba0a0a2d6c153042607d21ccc2990515058e0a6816287230e641c841938326057a2c1c583050d1606143858103350dde0aa8377012d0d8e0ab858b06c516ae0ac83610b530d2c04d434d869a027a1bbc34906bf0ddc1af435b850e0d6c2d3c39706f516360d7858c832b03ac04d4177829e05da0adc1e302b606520b0c14d02c1005e0488265002e02022d2c12501e501a604980688b4708ec2d0423d812608f403545a1812601aa1a7c287069e0272268c151057206a21cdc29b09a105c60a7817086d30e4c1cd435386ee0da21a6c59b06990cf619e835286830e641a045978b2e0a1a1b8c39306e10d2e19e834a8b3f0a1c1a7c34f07320df22cec0a701310d562bf83548b370e5c1a14599867606722c0c58106e1165e1c18373033d16560d6858d833a16340aa437386ee0dca19dc373050e0cec1c1459382d60dbe1b2836e8b2306b42c7c19d02b216361b6858b872e0d6a2c4c101013d161e00180008b0b0a1c0b5858386fa0d961cc836486ff0dfc143458187260dfa2bfc399069d) (ReplayFast.packedGroup 6 0xbfa0f1c25909420aac2b140cb8192032c0f184ef01690cc62cf815e83ff092412184c303e505f610d824106dd055e0ff817d02ad08d61578570821f0d241a8809c80d708d43294069821e168c0344015802a01aa0d3c5e3034e06fc07b41d783ae03da170c2e105d614e2196c34b0aed04fe09f833080b70cb402d426d848603da09dc313069a0c3409d826c87830a54325435585d20d520f5c2f103d503fe07f844280ef094403b4353855a1652195c2910c9d060e0c183c0864b0ba41a94259832e18d20edc25903b5096e12d832482eb00140ba406386260bec0948062842b08542fd42d781760e5a068c0d105ae03320fec22f0655077e0ef82a283d707ac0fe820109e9112e3288434888b03f424b4443888603f42294389896613e2025c04b008a010c1c484a68097012c22584448ca7096413480f68ca3011c2074447807a111a31dc29d045205c2316c24b01ed0cb619681f28b9b0ad412681a081af079406b4589852a1622034c10f00d110a603c8018839f093c0d181d3039e07d40fb85f7045e098407b43c387860f6e02483d9808a113a1e1c471027b010c255407782a604642ee800100ee00a409e85cc861311b402184a885eb0bd41ed83c285eb029405383d88457123c28d41fb85c603a417a41eb884210a40fd841c81b307ac06c421584fa0a0411541b3836603da0b9c08f042a074403e4135861a0c2409a817280ab01e402a4617844a082407b407f803601fc00e45c583a20692135c24f0111095e13a813282430484041402783c2009a09cc2df0c7504be097813900e108de01d84368097012c2e24177853a08a40fb81f302ee185c1358257046e03da0edc26b03b603da1a6c2990c59059e0e6816684cb07d40f98243044203da070c2750c2900e603b807302420992013c0270071037e07080df0699193e053864d86fa0dec2bf859b0c9a027a225c04d0895193606d80988c97029c07e834d869a0262324c1b101760b0a323c04508b919160fb81f3048207e40e345f780e604cc03a457d808a11fa0b4c169050d159617682e30ac90cee0e6833a86a70bb4171857c82d30d4c1af81690bab086c2ea81568b1f07cc120858e82ab0d4c1af81670bee0552321c04d0919190602685c68c070bb417185488bd7011423b42f78bd60bda15ec2110579168617682e90a950166022847480af016402b432b846a015a044c1f7011207d2083c10701e908fe195812d0c0508f610981f28223044411f85a08023004411e431b847e044418d4227844e07da277c11d026203d2196c32d00ad130e10180f683bb077407b441989e203a426f43db89de02ac26143c1878a05fc1e341838306061427942d9808a14ca15bc0410a39039e20c80e7095909e6074842681b3036416c4161842205820a0c27902820adc198435581fa02841aa80e287470f6c1e080e90791083e107816081130e8c04441618746058215fc3a3057d17ee1d185fa838b0e8c0e2430787460c1a0e0c3a3038108561d1821482570e8c09541e38746078a0a5c3a30295051e1d1814681ef0e8c07b40f5874603d231fc18703660532317c3a3053a095c10c82290c2e18bc0bb463d849607da31dc2ab050d18e60dd82b1059518de15782ed0b31024604880128b1f07e42c74635855a12822f3c59b0bcd18ce05280988c1306ec0a643a782a2161a1d1c3a3008a0e9a105c32b0c12082c197423b846a08ec0f9403783d600da044c25f01110b1e15c80b281af0b1c06b403781b200da0b0c16103e50afe14482be811308bc04445fb84ae08bc13480f682c317ec0b04631851e05a22fdc1630bf607d2317c26b01ed0be60de814c819f033c317409d814a0e5c17c809c8bb70a442ed4591880a16422a8c2970aa1139e14784e682eb0a740ba4569851e15a22b5c2ef0ad5023e158808e8c5f01dc09e80cc8c4b01e403840f3821a03ca2f0c1510001176e05385da81ab053c2f0402d83aa001c016409782fe025c1a9835f01a9088e15a822283530ad40d4462183f20bfa307c2b1073113a618982fa872b0e542748551852a154204bc34906a2025a2bbc33d012d15761578534822b0acc060811501690c1e1588306894315741578576860f073c0e980f7037e091c0d34277837e091c308427389320abc242417384e60cc207fc0ff094100b60b9802d02ed02a613b830680c70c4c17e402d805a0754312860e80170614054862100c6002a316c313060d18ae0e58216880b0ba4176857a8807101416f84028943114c07d84a0895f12bc30dc2e50961164629982e50a69071e1568590838b07140e34601830a002a26bc29109ad088e12981a6812f029c04b418f8a4a0a4426f41758446063c0ba44e78522139a13bc30d027609da1b7c1cd06de0dd2150c201054117a605d81948577080407582ba8583080407582df058115ae17182ed0ad506a612981a88ad30a5c277451f8a320bb42b440d582ce17dc06a4097812e0be42f444d781f6147a1c7c0a70c350d1e17482ed09ad071e0e380f6866b01e402b432d821a08d42d04125824a04742d742c381360b0c19a8346838306dc0e04325864a048c19640898352178c04442c185560b021c0c13d011500e6068803886bb024c12785ed03b607dc13881d88543166c2c583330132055c15082f684bf095c12f81a6866f092411642bf857e)) (q (ReplayFast.packedGroup 6 0x17c17182ed09a9065e1598196834b0acc1078619011e06ec0d2824302de080c0c8815c81a30ae406181c30bbe03442fc4145822a031612e80c50c46051408d4149825a075c0ec40cd8572050c0a480cd0bf9074e0c08168835b0854116827500e5065e0cb85b4834b04b40eb80be833f081c1364197838609ec061818f84b60b420c5c20703d1061e0bf838d0bae0d6a0b7c2b1039e06fc0d2414f81d20f5a0a6c2ed05de150a054c0a9087904c61728548800f03ac1a84005800a001c2e7411585720b1c2d78131043e189a02ec2e505d2145a002c05d000a18fc0a681ff03ed033e17f85a8810703a4193864880bb033c002805d09f2137c2388535008612ac12785e1067216440d6818705520aac049852b02de074c183811504ee09ec0f885f7040e020a02ec005019e053c0c782ed0bd611941ed824f05fe0ce4022805d0316061a0c7c0450931061e1278187035616f20bbc049097905d6263804508b100160ba8005090905d600280450a2105b601e84508277151c16f854a81bf0b7421f400580ee001206ac03b08b902a616f84408017126c16e846e800b12a400280a901aa04ec114823d01be08a42db823d083a07cc0ba81f9079a11c4005842681bf108c23640d581520014254813b045208f432380df045502a605484a90aba11c42c88176815312a406a829101be067c1a380a881bf0a4405380df008a065c139832a81ab12a40b6829b073608d425a80d482db10140a7818b095201140b6418b85520a2a002c0050316157414d829d064a0a3429284c909520e1419e80a70569062e002829d064a12a414e828d0316063c054819f855e134a054c045015203f422f418f86560abc2bd82f90af1062e14d829d046a0e6c06ac04501a9001600282b3029e0a2a06ac18f065611ac05280d5076905de0d68385067a14cc2c484c9014a03541e64005800a05dc238819703c6062c01f82bd081d063e14a82910921063617682e30939062e24982cb08ed05de0028471032e0c940f18005095205b602e84450153117419780d5076d017614a8496800b065c0b682290152078c022800501f20c3418782c900b90016254818f000a04e629882df0a69018629482df0a4d00161d48177000a062a02fc4cb05be133202ec31d00be0174030839c815305b4022819703c608a419c81f30786090412581f904c218ec0e580a9033e0c441b9818d050a118429881390a6906360cb81e3033e0db419985310a6a0bcc295417185da0b8c205416d81aa0c94254819702da078c0ee81710752062e02282f5099105b6254816d02e303ec080853282db173c0cb81e3064a0b6425482950752028c1e1816d06220c0c10d81f703e60914125823901ee09840ef817082db0a940c5818d02da1032192c32508c5126e24f82df093511be172849c887f0b9421f446781561802212c425007611ba209c5d908251076233841c896f13f417284fe896b0ba4176857288c7118c16f82dd0a75118e29b82e50a71118629782df0a5904ee14c813a825b06ec09642a181d60a821aac29506a9069e15881a6868700f41a143c185320f0210ac1ef042909860c5818d04c1071e25a804508c2071c23144b589b2071c26e44b188ba011426444af80861262254c46509bd103631e826181ee09140f882610bed08ae022803f081901de03b864104550f162c383c4884700ec211422b845601de03b83c2894f161c1e4448f8082146a1d8c0450761119e01d846688d7037c326444f8c4a00942144421852e153220fc38b0b950ece1c58421007611aa1c3c57f0b3602721bbc0a705220ea212bc07904a217442f9825706f10ab60228480819f0ab402680450786033c246407780ee1742156c3c3091e146c067c2510232177406785f0835b0a542994189855a06b20bac17504520a740c441ad835a0e1c10d8644856b11c42c4853282eb001419c822902ea18bc0f94253807a107a111c045076506c6156844e83530a6430940bb817606c41bb412b8ada0f0c15a81a90446094c09585c6856b088c12981a90256146a016c29d0059093614d802c845f06040aa810e812f0a5c04b406d80da0f0a0fac0d10165077614a82910add068612681f703ea08bc15a81bb03420772250c04308d1122625b82ed09450d36257834d05da1302239c2630c510d9e11982fa86c717bc1b1836703f20dc4281445589720bb42544453897a0b7c25d413b845204ec19c432382a60e6410985ad064613a218fc31f01c5113e0d6819a889301142244443808a1142058c113017202c21f7c4b1008a11521e0c1530bc90d36174861a868700ec22741af835e16fa197c0a507510b5e1a182d685f303a41e042cf82a2183a165c1ad0699099607e80fb0911089601d847281ff012407f421f829203320f4c265049207d20ebc1e90c1104b615886390c3204b416741cf83a2075a0d1c2cf059604b6096861e830f093c0e781a282530bf417d8129065d0536112821f03660be40c3814c85f3089410f81b30c2e058a0a3c14705f1075607b825f04c9073e0ea81ce86df121c2418327091509c62ad8555064e1562104c555099e02ec1f741dd836608242e681dd029906ce0dc81b2834309a413881a086a3080430e434d8452163c19c42ff849e0afa170c2ef05c109b6124826c837f06fc0da80f684b300f425a41238246) (ReplayFast.packedGroup 6 0xe00181d880df00140448337047900760d08149042e078400e4069840a0bf411981f280cb03a41424063836a0b4c0d185e280bf03fc071405580aa184202dc2b9016a0afc02a825b0599015615c818f0169014e12485ff09a100d617081e2806300141ae402f800a00c2014c5a1096d00962bf81b2803f0ae4117401b8bce0c0a00cc11d0245004623483c70a1a040405282e505fd003e1e08062801b0acc194847280130d2c182400183fe01e42e78001049e0384039802b09a1000600f837900f2173c000820d040e0024012801b001a021c0e281ab003202e4109821103f204640078009001a021403c85cf0002083410380250032007c1bc811f017a03d410882130036021c057811901ee0794002800302b606ac05c808303f200a400882d100be16ac0ac80e506c20d7c02a8069065a043c08882a7074500a6002828d0aa2153c18b8134803f01e42e78001041a081c00480250036003404381c5005206ac00c80b90106000c109821103f2001412881ef00de02dc1448141061e0c94007855100230c141a58153062612c41cb809b029e0f12007c4f109621064079400d80f2173c000820d040e0024012801b0032189403981db015a00ba004c0010426081c10682110b9e001403c8257001212c400780b9003e006c006803500aa03dc072824b044e0c940618010803f003c000820d042207e403c80c3039209f42fb8241003e071c276401f8002084412b8213035607e4002801f04161084189853e803f00240008257001e0054029831d0422083400f81ab0106084c00280790186072413e85f7026609040f780b705120c3c1928551060d014e109820700f21894039811f0496052c05e806500a6024200fc01f015a189200fc38104fa030c0e4400f8002081c106800500f2003c07b824b044e06b40fb401181360d242cd8373060615441fe8395040608540d8821e801f10a40f3801e8003173c000807100f20cd411e805b0b5a003400d81ab0476003c1ac810d002209a4002822d035201d42dd80e50172090410d84b101a20b24081860b01360d141a4836506e605ac0cc8500820716b41208161020604140be8407024e1022082c557024e14fa081c00504a60ba418340d18b5a090400284ed07fa03440be84db0c6e13aa079c5ab09c2138c19382c280030d6419a810d02a6000409d80f30b4a047422740758852003403a407181e601e41ac8143023a01c2041c079025e040c084810500a9011e0238082800f011c003429d808e0a720bec04702f90a3e023828e8673011c19d4169808e05a2199c04706ed0cc6023858c835f011c0d742f7808e0bda197c04708d50cae023832e85af011c16b419b808e066a0fdc04703f50c8e02385808643011c19542c3808e0b0a189c0470b610c360238320860f011c2cc4305808e0e12181c04706f50a56023837e850b011c2d34199808e06620e9c04703a5022e142858680eb0a14000407180ea022c038404d809a0a5208bc047052e045a17fc04707510a1e0238297069d0a160a981fe84db011c14b8330846b011c14341b3808e0df20c3c047030d03c619681de812b02540d9819280db0494078404780da011c11a83d9008a033c3214047846a12ac2388047019e146a11ac077050a01dc11a403384d600ca0e1c1530731069625783ee8317084c1918062829307a40c5820d029203da0d0c1b7031607040a4c26d044d0346273856909c9020611e8213060a0bf2018c07d011e068410781a50291009e2ef81c3010217e40688031004d07560f4820503a90be61d782a90755069e1c1851e81c301e412780e0827701e4001805a8067176420b4025804a00cc3168072827301dc09c413182de090c0d340a9827602a409842f585be10ea179c3d105ca0f4a0e7c2170c22090c0e742ef807a0d32174c2ed0aa50b86135845285b3001424740bb817600fc16c4107826e041a16ec297085d02a617880a885570b7c19382ab0c390b3616681b5017d02a616e813a801702a401d800a85b3012420a404d809a10aa168c60309fe0b7c27d40678b0a164c10b405780ce09fc02b4009800a054c004800085970b8c17683dc859300142a742bd800a0a5c2be42b5894e0ffa114c00504510ac602284f8855f0a5c284420b8aca082a154c16103fd09ee152831b0025045e2c185b280cb045c02a806501e9037e02285008153037c054414d829a09ea10ac2150a7905c60b88402853b07342cb4057840e015a145c2ff05150a6e262804508b6001422b426f800a11fa045c26f01150a3e147817f06c5077e1b0836b03bd0a562e484f485270d0c20942858aba1442141c049088509ee27f82eb09e9082e28982df0a2d078e17081e282fb08f40be85ac80c70c4c17d8063041509de158826a84eb00fc2084273819e03ba079c33501e60d62129c04508f5016e109805a81c301cc07085f6828f093c30a85b9028e0a0a0c2c0410a4103be25084a48177094c252407b81de01ea055c185015602ea130c50f05ca143212ec0050a1109160a9828a846b0114139422b808a121a114c0490891087e14985748407080c2a6405d80ba145402e82ed0acd0856149854484070a4c2b041ff8ada1234022851a83e30e2c23e41e38ad6148416f851c83b300140ec41df82fe17543184145819a05120ecc2b906b9075e0db85c480bf))) (q (q (ReplayFast.packedGroup 6 0x1041058511007a004401f826505fe09b419580a3018e088c02382890546036413d4047895209941828357045603a403280b101c500fe25481750a22010401c8077007a013407d84870916120c01f804700e200ac1ef404d895205d403b80410416009417f80a30a220a6401e82a506220114243836f03f501060208511007a01dc002803f006608f4109818b0b5a09a4116804b84fe0c640944041802205d42888039055a12a4012818703be0d2c19e859d01ba0e3a01cc0390a2100f628884a902ea01dc012804b007a0bb42ad80a7065d00f601e8041002212a408b821b047a00fc019404b80820acc03b8011004a054c1cc805d02d200f4107853e808300fc0bc803d0082014c11e82130b5a09a425480770566054c01e839900ba0044012800504ca08b417f826d0632028c06382fb054e0b140594041807a083c254817500ee0044012804105da06cc2bf82ad02fe135c23a40418a8205fc2ad403d856612a40ba80770022009410581b30afe1444018855f00ca011405c80b3018e057c13283c1090100e602c82a900e900c619084a880230044002847b000a037c008c005002209ca016c0510951004600882770451004600281ed05360ae4008802d006208a2016c4a9004a00140a98587005a0ec2017c4a9005b0294197401180120aa400281530a0e13cc0178587078e00441f180ab005900460a98587095204ac002850f057200940eb8149002100be00282b9006203ba016c2b9095204ac012800502a6141c1e3850507c6020c16b402b80020f0a012c025057a12a2012c4a9052e097200dc0f10951002602980d5083e12a40168053008201fc03a82af00360ae40958009048a022413b829f049204c418c820500d20bec0f9812500da042c1188629058a0a9a004c02d0082009c15c8009012617b4127803900561782004c02d005e01d4254805300fe0abc095801b064a002405c82c700aa031c0d580250951002600480850a150096012803d088e040412c403d862606cc100857f007a0e4c0b6403d807a12fa012c025014100260048194803700b402082b90256006c017861900fa023c0dd81d1027e021c09680550c0e02fc16a80c1009a05bc123804a809b06ec30c8191062a057416d85fb020e0c2a00dc053005a010403f82b900360b3c0268089049204c414081d4809b01cc0f8401b80ea014c0168041057204ac02d81c30532078c03c82b7046a0d7c07581eb05ee006c18880a3054a05e41d2804c80b701fc095805b03c601fc02d830300e6142c28282a109e5016e25482b9025605441358089049204fc0988281044207a42f2823900b60c2c05c80c101f204dc08d86230bb6031c030826d0a09021e0dd817302c501fe01f82d88083014c03a80410a360764149402d802a00b403f81f103b202ea041c39904c101fe002841e80f304ac0c24075807e014a016c01500a6035415c84a902561704002824d005a0b9c0ee803f060606cc2cd857f013a0e9c1e6405186060e1c0d9401b85be006a00ac01500ea014402984b1057204ac0a8807900fe0e64177407f807a115203cc4a9057204ac04b803d0911019e15c812b018a18a200cc12b0289005603c8075095212c414b816502560c0c2cd8019019a045405c809b002a0394025812b018a01a415c80890492070403f4019895212c414b83030b36014c2c5803f00f201d402880190136039401e84a30096008615c812b00d2073c0d586050c42056200cc021095212c415c82970606166c0d9857f013a014c182832d0b1600fc11a807900ea0144095815101720b1c2d78629056a0f1406380c902aa0a1c033817901460a9c18c801903f2097c10c81590356073a03cc07500a212a4258829705720544029807901060c0c0d9803f0b3615fc04e808701220f1415d808b0795024604583ce810b0a5c181859b0109021e02984b10256045405c80858136065401e80e681070ae409583250386078a03cc4a9052e0ae4095807905a2025c01f806080f30ae4254812b060a00fc19685270a5213dc160852280eb0ae40a8828b083d01ce2548297057201cc182803f00820cb428c407389520ae4095814d012e069a00ac2b903ea0054306821680a3014c01f8051041e0eca028c4b100a60144039803f044901ce2548297057204ac01f803d006a0c0c2cd85e90849014625480d302560ae411f805309620a5c03a80eb007e00f401a8303052a06cc182859b06d215fc196809b013a02e403984250b5e0c9c155830d00a206f40dc8121073d01d61c58053007e00f428e83eb028e12b2039c3ed0a5217d41e94053889600ce03b843b0066014c254800505ba01cc0028075085d01c60028071085d01d61d68075086501c603884a900a6001416e83ad00ea10cc019c2b9006501d619c808b07e901c603b82f480a7014c2548077087610b4038807385da109a038c005085e0b740e940538952001416e841b00ee083c21d843905be0c0c2cd8053075a029413c809880a712a403b843b041e10e416f800505ba0a541b8842f00e210dc0a981930b0e06ac1fa819b0866014c04a40718952106c053829100ee01c4039809f067a01d2039c0710952106c053807700e602641a5807588760bac16f843508720014107842f03be10b2039c07101ba109a038c4a90836029c14883030666166c04c80db084d) (ReplayFast.packedGroup 5 0x8dc003c011008a002c0048003000a054c2d685870482001c28283c903020cc401583e4800f002c2d682410012054c2c38011008a001c001800503060cc4009835300560f9a009c003001616b41208011000e001400481530b0e01140c18331096201dc1598245003609841f180810bbe03b40654011808a001c27c400b808a04e2004c00700ee000c012800500160bc417182df05a20c940b8850f03120734004852e80170114005840104ba000c012817d001b00ec029400b800e01dc0018025000a0b441928171008a142c0c481cd08c2002614783c100c1001e01d82a900a5000e258800700120aa400580030572004401284f908e2008409e400b800e04ac00580cf001a0b7c2578452801b001c095800b019e114c00580430929002e00382b90016054c1cc820f019e000c00882b909520c2404b84f88017000c00384a902560044012800b003e0034179801500110036003812b0649002e003812b001a02a4154800a801b001c095820f0051000e001800d000e04ac00b801305a1005e00382b90112093c107800d096500562d4821305720224127812b000a0a7c0378057004e012a001c0070006004e15480088007003400382b9004a000c01683d48007001c00680030711003600382b9095204ac008802502a6007c00680130b0e0b2c01083ba8027004425480070572025c0128017008a0084024844d095200940088007002a003400b82b900420cbc0518049003e007411a815502f20c141ab81b3072204ac0e18013057e00d4004801903e6018c0cf4013854a0a8c188831b006e004c1de83bf01d207ec07e831f060100d60038249004a004400a80170572008411a815502f206cc1b2821b02d618ac254812b065e028c08a801901ae06fc11982a6804306cc1b280930bda093c0e581ab02d6174c189401d8256069200bc00d000e0ae4095801c801b001c09582b9001a0bb4044824f02ed003600382b90112093c1248243002a004401281b3046a0d941af8009047a084c10d816b0396085c00b800d00ce0494010400d825605bc0068366802f04ac08a801904c60d9c0df4015800e002400382b9002a0224127824902560044012823d043600d40d9836502d6072c10b81b7038201ac0fe807b002d00d600382b90112093c09582ed02ed005600382b90256005400ec2e305da00d4021849c802b001c0cb8011002a00941828357000e000401c80e900ca02e42d7801d0226017a01cc0010505001e012817500ee00f428880390082082c01f803104e215640238007005610c2023c5590412019201fc0770082082c01c8011004a00fc0bc8168807f00940ba84a900ee)) (q (ReplayFast.packedGroup 3 0x161c1fb4009896212a4052804f000a0be2000c07505c6002c1598003004a06bc11a83c3001200041f9400b85c612c40128065017212a4181859b01d218cc0038031000608d41af815700ea02cc05a80c702260f0c1aa80010016070c0d783f08017001c01280c700020014001815303da002c1fd85870771002e11a837303660d041b281cd053a0dd40b3819b00460c8c133817b04aa02341d0821c80130dcc1af819d0005001e1378005800a0114001802500760f0c01982a9056206bc019800107d1001603b800b000a0034109800f0b21001600880450012001400380130b8612c40ef833f00a6119c04583cc8027) (q (ReplayFast.packedGroup 2 0x60048001000a09d4004800d0006001c00581cd0002001403b8025031a11e4191802b07c1003615480090002001413a400b801600141fc400b82a6161c2588009000a009401783b680030004004c00508e1000625880070006009417180e90606166c03a80010672002c25880090131002e154800502a6) (ReplayFast.packedGroup 0 0x3fe001c001802500160024000817d00e9)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11375 : (runProg 5 (evenMask 217) (s11375,get4 s11375 0) p11375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h55 h66 h69 h75 h82 h83 h85 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s11375 := ⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z2156,(R (R (R Z7124 u55 55) u89 89) u119 119),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨Z721,(R u112 Z2481 112),(R Z7371 u75 75),Z721⟩,⟨Z1380,Z3021,(R Z7697 u89 89),Z1380⟩,⟨Z1822,Z3771,Z1822,Z1822⟩⟩,⟨⟨Z300,Z2218,(R Z7241 u89 89),Z300⟩,⟨(R (R Z962 u3 3) u17 17),Z2648,(R Z7421 u83 83),(R (R Z962 u3 3) u17 17)⟩,⟨(R u96 Z1548 96),Z3130,(R Z7717 u89 89),(R u96 Z1548 96)⟩,⟨Z1918,Z6095,Z1918,Z1918⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z2295,Z7292,(R u9 (R u1 Z415 1) 9)⟩,⟨(R u85 Z1130 85),Z2754,Z7488,(R u85 Z1130 85)⟩,⟨(R u96 Z1608 96),Z3384,Z7747,(R u96 Z1608 96)⟩,⟨Z1959,(R Z6800 u82 82),Z1959,Z1959⟩⟩,⟨⟨(R u9 Z528 9),(R u112 Z2387 112),(R (R Z7322 u75 75) u83 83),(R u9 Z528 9)⟩,⟨(R u9 Z1270 9),(R u49 Z2901 49),(R Z7592 u83 83),(R u9 Z1270 9)⟩,⟨(R (R Z1762 u66 66) u114 114),Z3641,(R (R Z7813 u55 55) u119 119),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2065 112),(R Z6929 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),Z2167,(R (R Z7159 u55 55) u119 119),(R (R Z139 u75 75) u83 83)⟩,⟨(R Z773 u75 75),(R u113 Z2511 113),(R Z7375 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1445 96),(R Z3047 u121 121),(R (R (R Z7701 u55 55) u89 89) u119 119),(R u96 Z1445 96)⟩,⟨Z1848,Z3823,Z1848,Z1848⟩⟩,⟨⟨Z343,Z2229,(R Z7245 u89 89),Z343⟩,⟨Z999,Z2681,(R Z7438 u89 89),Z999⟩,⟨(R u96 Z1558 96),Z3202,(R Z7722 u89 89),(R u96 Z1558 96)⟩,⟨(R Z1923 u69 69),(R (R (R Z6520 u55 55) u89 89) u119 119),(R Z1923 u69 69),(R Z1923 u69 69)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z2332,(R Z7298 u75 75),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u85 Z1177 85),Z2780,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),(R u85 Z1177 85)⟩,⟨(R u96 Z1649 96),Z3495,Z7767,(R u96 Z1649 96)⟩,⟨Z1971,(R Z6833 u89 89),Z1971,Z1971⟩⟩,⟨⟨(R Z612 u75 75),(R u112 Z2428 112),(R (R Z7344 u75 75) u89 89),(R Z612 u75 75)⟩,⟨Z1316,(R u49 Z2908 49),(R Z7603 u83 83),Z1316⟩,⟨(R (R Z1789 u3 3) u33 33),Z3649,Z7822,(R (R Z1789 u3 3) u33 33)⟩,⟨(R u112 Z2073 112),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩⟩⟩,⟨⟨⟨Z176,Z2171,(R Z7185 u75 75),Z176⟩,⟨(R u112 (R u96 Z819 96) 112),(R u49 Z2579 49),(R Z7386 u75 75),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1458 96),Z3052,(R (R (R Z7708 u55 55) u89 89) u119 119),(R u96 Z1458 96)⟩,⟨Z1858,Z3852,Z1858,Z1858⟩⟩,⟨⟨Z380,(R u112 Z2273 112),Z7266,Z380⟩,⟨(R u85 (R Z1090 u81 81) 85),(R u113 Z2713 113),(R Z7443 u89 89),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R u96 Z1600 96),(R Z3261 u119 119),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u96 Z1600 96)⟩,⟨Z1943,(R Z6770 u75 75),Z1943,Z1943⟩⟩,⟨⟨(R u9 Z466 9),Z2340,(R Z7304 u75 75),(R u9 Z466 9)⟩,⟨(R u96 Z1235 96),(R Z2785 u114 114),(R (R (R Z7553 u55 55) u82 82) u119 119),(R u96 Z1235 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3505,(R (R Z7792 u55 55) u119 119),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2007,(R Z6837 u89 89),Z2007,Z2007⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u112 Z2432 112),(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1354 u82 82) u89 89),Z2946,(R (R (R Z7627 u55 55) u83 83) u119 119),(R (R Z1354 u82 82) u89 89)⟩,⟨Z1812,Z3665,(R (R Z7839 u55 55) u119 119),Z1812⟩,⟨(R Z2130 u121 121),(R (R Z7023 u55 55) u119 119),(R Z2130 u121 121),(R Z2130 u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z2184,Z7199,(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u113 Z2603 113),(R (R (R Z7394 u55 55) u75 75) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u85 Z1512 85),Z3092,(R Z7712 u89 89),(R u85 Z1512 85)⟩,⟨(R Z1892 u33 33),Z3868,(R Z1892 u33 33),(R Z1892 u33 33)⟩⟩,⟨⟨Z404,(R u112 Z2280 112),(R (R Z7287 u55 55) u119 119),Z404⟩,⟨Z1095,(R u113 (R u85 Z2726 85) 113),Z7478,Z1095⟩,⟨(R u96 Z1604 96),(R u112 (R u96 Z3310 96) 112),(R Z7731 u89 89),(R u96 Z1604 96)⟩,⟨Z1955,(R Z6777 u75 75),Z1955,Z1955⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u112 Z2376 112),(R (R Z7312 u75 75) u82 82),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1247 96),(R Z2890 u119 119),(R (R Z7578 u83 83) u89 89),(R u96 Z1247 96)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3613,Z7805,(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R Z2028 u119 119),(R (R Z6870 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩⟩,⟨⟨Z702,(R u112 Z2437 112),(R Z7359 u75 75),Z702⟩,⟨Z1360,(R Z2971 u50 50),(R (R (R Z7693 u55 55) u89 89) u119 119),Z1360⟩,⟨Z1818,Z3760,(R (R Z7850 u55 55) u119 119),Z1818⟩,⟨Z2136,(R (R (R Z7064 u55 55) u75 75) u119 119),Z2136,Z2136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z2164,(R Z7125 u89 89),(R u65 Z115 65)⟩,⟨Z723,(R u112 Z2487 112),(R Z7372 u75 75),Z723⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z3023,(R Z7698 u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z1828,Z3773,Z1828,Z1828⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z2223,(R Z7242 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨Z989,(R Z2677 u114 114),(R Z7434 u89 89),Z989⟩,⟨(R u96 Z1549 96),Z3139,(R Z7718 u89 89),(R u96 Z1549 96)⟩,⟨(R Z1919 u69 69),(R (R (R Z6278 u55 55) u75 75) u119 119),(R Z1919 u69 69),(R Z1919 u69 69)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z2326,(R (R Z7294 u75 75) u83 83),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u85 Z1131 85),(R Z2759 u50 50),(R (R (R (R Z7497 u55 55) u82 82) u83 83) u119 119),(R u85 Z1131 85)⟩,⟨(R u96 Z1643 96),Z3488,Z7753,(R u96 Z1643 96)⟩,⟨Z1960,(R (R (R Z6814 u55 55) u83 83) u119 119),Z1960,Z1960⟩⟩,⟨⟨Z567,(R u112 Z2388 112),(R (R Z7327 u75 75) u83 83),Z567⟩,⟨(R Z1276 u17 17),(R u49 Z2902 49),(R Z7596 u83 83),(R Z1276 u17 17)⟩,⟨(R (R Z1763 u66 66) u114 114),Z3642,(R (R Z7814 u55 55) u119 119),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2067 112),(R Z6983 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z2168,Z7171,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z775 u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R Z7376 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1450 96),(R Z3048 u121 121),(R Z7702 u89 89),(R u96 Z1450 96)⟩,⟨Z1850,Z3842,Z1850,Z1850⟩⟩,⟨⟨Z344,(R Z2237 u75 75),Z7250,Z344⟩,⟨Z1005,(R u49 Z2686 49),(R (R (R Z7440 u55 55) u89 89) u119 119),Z1005⟩,⟨(R u96 Z1559 96),Z3206,(R (R (R Z7723 u55 55) u89 89) u119 119),(R u96 Z1559 96)⟩,⟨Z1924,(R Z6748 u75 75),Z1924,Z1924⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z2334,(R Z7300 u75 75),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u85 Z1188 85),(R Z2781 u114 114),(R (R Z7519 u82 82) u89 89),(R u85 Z1188 85)⟩,⟨(R u96 Z1658 96),Z3496,Z7768,(R u96 Z1658 96)⟩,⟨Z1977,(R Z6834 u89 89),Z1977,Z1977⟩⟩,⟨⟨(R Z616 u75 75),(R u112 Z2429 112),(R (R Z7346 u75 75) u89 89),(R Z616 u75 75)⟩,⟨Z1327,(R u49 Z2910 49),(R Z7604 u83 83),Z1327⟩,⟨(R (R Z1791 u3 3) u33 33),Z3651,Z7831,(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2076 112),(R Z6989 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z2172,(R Z7191 u89 89),(R Z193 u66 66)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u49 Z2589 49),(R (R (R Z7388 u55 55) u75 75) u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1466,Z3080,(R Z7709 u89 89),Z1466⟩,⟨Z1860,Z3854,Z1860,Z1860⟩⟩,⟨⟨Z383,(R u112 Z2274 112),(R (R Z7268 u55 55) u119 119),Z383⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u113 (R u85 Z2714 85) 113),(R (R Z7449 u55 55) u119 119),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u96 Z1601 96),(R u112 (R u96 Z3300 96) 112),(R (R (R Z7728 u55 55) u89 89) u119 119),(R u96 Z1601 96)⟩,⟨Z1951,(R Z6771 u75 75),Z1951,Z1951⟩⟩,⟨⟨Z501,Z2341,(R Z7305 u75 75),Z501⟩,⟨(R u96 Z1236 96),Z2878,(R (R (R Z7563 u55 55) u82 82) u119 119),(R u96 Z1236 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3506,(R (R Z7793 u55 55) u119 119),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2014,(R Z6838 u89 89),Z2014,Z2014⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u112 Z2433 112),(R (R Z7350 u75 75) u89 89),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z2967 u50 50),(R Z7688 u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z1814,Z3668,Z7842,Z1814⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z7027 u55 55) u119 119),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z2189,(R (R (R Z7211 u55 55) u82 82) u119 119),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u113 Z2604 113),(R Z7395 u75 75),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1515 u89 89),Z3101,(R (R (R Z7714 u55 55) u89 89) u119 119),(R Z1515 u89 89)⟩,⟨(R (R Z1894 u5 5) u33 33),Z3869,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R u112 Z2281 112),(R (R Z7289 u55 55) u119 119),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1114,Z2742,(R (R Z7483 u55 55) u119 119),Z1114⟩,⟨(R u96 Z1605 96),Z3326,(R Z7732 u89 89),(R u96 Z1605 96)⟩,⟨Z1956,(R (R Z6789 u55 55) u119 119),Z1956,Z1956⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u112 Z2377 112),(R (R Z7313 u75 75) u82 82),(R (R Z510 u66 66) u73 73)⟩,⟨(R u9 Z1257 9),(R Z2891 u119 119),(R (R Z7579 u83 83) u89 89),(R u9 Z1257 9)⟩,⟨Z1749,Z3632,Z7807,Z1749⟩,⟨(R u112 Z2058 112),Z6871,(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩,⟨⟨Z714,(R u48 Z2471 48),(R Z7362 u75 75),Z714⟩,⟨Z1374,(R (R Z2993 u114 114) u121 121),(R Z7694 u89 89),Z1374⟩,⟨Z1819,Z3765,(R (R Z7851 u55 55) u119 119),Z1819⟩,⟨Z2144,(R Z7066 u75 75),Z2144,Z2144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z2165,(R Z7127 u89 89),(R u65 Z118 65)⟩,⟨Z764,(R u49 Z2496 49),(R (R (R Z7373 u55 55) u75 75) u119 119),Z764⟩,⟨(R u96 Z1440 96),Z3033,(R Z7699 u89 89),(R u96 Z1440 96)⟩,⟨Z1834,Z3774,Z1834,Z1834⟩⟩,⟨⟨Z331,Z2226,(R Z7243 u89 89),Z331⟩,⟨Z992,(R Z2678 u114 114),(R Z7435 u89 89),Z992⟩,⟨(R u96 Z1556 96),Z3141,(R (R (R Z7719 u55 55) u89 89) u119 119),(R u96 Z1556 96)⟩,⟨(R Z1920 u69 69),(R (R (R Z6280 u55 55) u75 75) u119 119),(R Z1920 u69 69),(R Z1920 u69 69)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z2328,(R (R Z7296 u75 75) u89 89),(R u9 (R u1 Z420 1) 9)⟩,⟨(R Z1147 u82 82),Z2775,(R (R Z7513 u82 82) u89 89),(R Z1147 u82 82)⟩,⟨(R u96 Z1645 96),Z3489,(R (R Z7764 u55 55) u119 119),(R u96 Z1645 96)⟩,⟨Z1966,(R Z6829 u89 89),Z1966,Z1966⟩⟩,⟨⟨Z605,(R u112 Z2389 112),(R (R (R (R Z7328 u55 55) u75 75) u83 83) u119 119),Z605⟩,⟨Z1307,(R u49 Z2904 49),(R Z7599 u83 83),Z1307⟩,⟨Z1765,Z3644,Z7816,Z1765⟩,⟨(R u112 Z2070 112),(R Z6986 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩⟩⟩,⟨⟨⟨Z172,Z2169,(R Z7182 u75 75),Z172⟩,⟨(R u48 (R u32 Z797 32) 48),Z2575,(R (R (R Z7379 u55 55) u75 75) u119 119),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1451 96),(R Z3049 u121 121),(R Z7703 u89 89),(R u96 Z1451 96)⟩,⟨Z1852,Z3847,Z1852,Z1852⟩⟩,⟨⟨(R Z348 u69 69),(R Z2240 u75 75),(R (R Z7253 u55 55) u119 119),(R Z348 u69 69)⟩,⟨(R u85 Z1070 85),(R u49 Z2687 49),(R Z7441 u89 89),(R u85 Z1070 85)⟩,⟨(R u96 Z1560 96),Z3207,(R Z7724 u89 89),(R u96 Z1560 96)⟩,⟨Z1930,(R (R Z6760 u55 55) u119 119),Z1930,Z1930⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z2338,(R Z7301 u75 75),(R u9 (R u1 Z426 1) 9)⟩,⟨(R (R Z1199 u83 83) u119 119),(R Z2782 u114 114),(R (R Z7521 u82 82) u89 89),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3498,(R (R Z7772 u55 55) u119 119),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z1990,(R (R (R Z6835 u55 55) u89 89) u119 119),Z1990,Z1990⟩⟩,⟨⟨Z618,(R u112 Z2430 112),(R (R Z7347 u75 75) u89 89),Z618⟩,⟨Z1349,(R u49 Z2911 49),(R (R (R Z7608 u55 55) u83 83) u119 119),Z1349⟩,⟨Z1800,Z3661,Z7832,Z1800⟩,⟨Z2083,(R Z6991 u89 89),Z2083,Z2083⟩⟩⟩,⟨⟨⟨Z289,Z2176,Z7193,Z289⟩,⟨(R u112 (R u96 Z823 96) 112),(R u49 Z2590 49),(R (R (R Z7392 u55 55) u75 75) u119 119),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u85 Z1500 85),Z3086,(R Z7710 u89 89),(R u85 Z1500 85)⟩,⟨Z1866,Z3861,Z1866,Z1866⟩⟩,⟨⟨Z392,(R u112 Z2275 112),(R (R Z7274 u55 55) u119 119),Z392⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u113 Z2724 113),Z7451,(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u96 Z1602 96),(R u112 (R u96 Z3306 96) 112),(R (R (R Z7729 u55 55) u89 89) u119 119),(R u96 Z1602 96)⟩,⟨Z1953,(R Z6773 u75 75),Z1953,Z1953⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u48 Z2350 48),(R Z7306 u75 75),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1241 96),Z2879,(R Z7565 u82 82),(R u96 Z1241 96)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3555,Z7803,(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2016,(R (R Z6844 u55 55) u119 119),Z2016,Z2016⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u112 Z2434 112),(R Z7354 u75 75),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1357 u82 82) u89 89),(R Z2968 u50 50),(R Z7690 u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z1815,Z3719,(R (R Z7844 u55 55) u119 119),Z1815⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z7049 u55 55) u119 119),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z2212,(R Z7238 u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z959 u3 3) u17 17),(R u113 Z2615 113),(R Z7396 u75 75),(R (R Z959 u3 3) u17 17)⟩,⟨(R u96 Z1546 96),Z3104,(R Z7715 u89 89),(R u96 Z1546 96)⟩,⟨(R (R Z1896 u5 5) u33 33),Z4931,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R u112 Z2286 112),Z7290,(R u9 (R u1 Z411 1) 9)⟩,⟨(R u85 Z1124 85),Z2743,(R (R Z7485 u55 55) u119 119),(R u85 Z1124 85)⟩,⟨(R u96 Z1606 96),Z3328,(R (R Z7737 u55 55) u119 119),(R u96 Z1606 96)⟩,⟨Z1957,Z6790,Z1957,Z1957⟩⟩,⟨⟨(R u9 Z515 9),(R u112 Z2378 112),(R (R (R (R Z7316 u55 55) u75 75) u82 82) u119 119),(R u9 Z515 9)⟩,⟨Z1258,(R u49 Z2895 49),(R (R Z7583 u83 83) u89 89),Z1258⟩,⟨(R Z1759 u114 114),Z3637,(R (R Z7808 u55 55) u119 119),(R Z1759 u114 114)⟩,⟨(R u112 Z2061 112),Z6882,(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩,⟨⟨Z719,(R u112 Z2474 112),(R Z7363 u75 75),Z719⟩,⟨Z1375,(R (R Z2996 u114 114) u121 121),(R Z7695 u89 89),Z1375⟩,⟨Z1820,Z3767,Z7852,Z1820⟩,⟨Z2146,(R (R (R Z7103 u55 55) u83 83) u119 119),Z2146,Z2146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z2166,(R (R Z7133 u55 55) u119 119),(R u65 Z127 65)⟩,⟨Z765,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z7374 u75 75),Z765⟩,⟨(R u96 Z1444 96),(R Z3046 u121 121),(R Z7700 u89 89),(R u96 Z1444 96)⟩,⟨Z1845,Z3813,Z1845,Z1845⟩⟩,⟨⟨Z336,Z2227,(R (R (R Z7244 u55 55) u89 89) u119 119),Z336⟩,⟨Z993,(R Z2680 u114 114),(R Z7437 u89 89),Z993⟩,⟨(R u96 Z1557 96),Z3163,(R Z7720 u89 89),(R u96 Z1557 96)⟩,⟨(R Z1922 u69 69),(R (R (R Z6518 u55 55) u89 89) u119 119),(R Z1922 u69 69),(R Z1922 u69 69)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z2330,(R Z7297 u75 75),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1148,Z2776,(R (R Z7514 u82 82) u89 89),Z1148⟩,⟨(R u96 Z1648 96),Z3491,Z7766,(R u96 Z1648 96)⟩,⟨Z1970,(R Z6830 u89 89),Z1970,Z1970⟩⟩,⟨⟨Z606,(R u48 Z2402 48),(R (R Z7343 u75 75) u89 89),Z606⟩,⟨Z1315,(R u49 Z2907 49),(R (R (R Z7601 u55 55) u83 83) u119 119),Z1315⟩,⟨(R (R Z1788 u3 3) u33 33),Z3645,Z7817,(R (R Z1788 u3 3) u33 33)⟩,⟨(R u112 Z2071 112),(R Z6987 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩⟩,⟨⟨⟨Z175,Z2170,(R (R (R Z7184 u55 55) u75 75) u119 119),Z175⟩,⟨(R u112 (R u96 Z813 96) 112),(R u49 Z2578 49),(R (R (R Z7384 u55 55) u75 75) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1456 96),(R Z3051 u121 121),(R Z7704 u89 89),(R u96 Z1456 96)⟩,⟨Z1853,Z3849,Z1853,Z1853⟩⟩,⟨⟨(R Z350 u69 69),(R u112 Z2269 112),(R (R Z7261 u55 55) u119 119),(R Z350 u69 69)⟩,⟨(R u85 Z1077 85),(R u49 Z2698 49),(R Z7442 u89 89),(R u85 Z1077 85)⟩,⟨(R u96 Z1599 96),Z3208,(R Z7726 u89 89),(R u96 Z1599 96)⟩,⟨Z1931,(R Z6769 u75 75),Z1931,Z1931⟩⟩,⟨⟨Z459,Z2339,(R (R (R Z7303 u55 55) u75 75) u119 119),Z459⟩,⟨(R u96 Z1229 96),(R Z2783 u114 114),(R Z7540 u82 82),(R u96 Z1229 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3500,(R (R Z7783 u55 55) u119 119),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2004,(R Z6836 u89 89),Z2004,Z2004⟩⟩,⟨⟨Z660,(R u112 Z2431 112),(R (R Z7348 u75 75) u89 89),Z660⟩,⟨Z1352,(R u49 Z2913 49),(R (R (R Z7619 u55 55) u83 83) u119 119),Z1352⟩,⟨Z1809,Z3663,(R (R Z7838 u55 55) u119 119),Z1809⟩,⟨Z2110,Z7010,Z2110,Z2110⟩⟩⟩,⟨⟨⟨Z293,Z2179,(R (R Z7198 u55 55) u119 119),Z293⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u49 Z2591 49),(R (R (R Z7393 u55 55) u75 75) u119 119),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u85 Z1506 85),Z3087,(R Z7711 u89 89),(R u85 Z1506 85)⟩,⟨Z1871,Z3866,Z1871,Z1871⟩⟩,⟨⟨Z403,(R u112 Z2279 112),(R (R Z7279 u55 55) u119 119),Z403⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u113 (R u85 Z2725 85) 113),Z7452,(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u96 Z1603 96),(R u112 (R u96 Z3309 96) 112),(R Z7730 u89 89),(R u96 Z1603 96)⟩,⟨Z1954,(R (R (R Z6775 u55 55) u75 75) u119 119),Z1954,Z1954⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u112 Z2375 112),(R (R Z7311 u75 75) u82 82),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1242 96),(R Z2887 u119 119),(R Z7566 u82 82),(R u96 Z1242 96)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3561,(R (R Z7804 u55 55) u119 119),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2018,Z6845,Z2018,Z2018⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u112 Z2435 112),(R (R (R Z7358 u55 55) u75 75) u119 119),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1358 u82 82) u89 89),(R Z2970 u50 50),(R Z7691 u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z1817,Z3756,(R (R Z7845 u55 55) u119 119),Z1817⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7058 u75 75),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z2217,(R Z7239 u89 89),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z960 u3 3) u17 17),(R (R Z2626 u83 83) u119 119),(R Z7397 u75 75),(R (R Z960 u3 3) u17 17)⟩,⟨(R u96 Z1547 96),Z3109,(R Z7716 u89 89),(R u96 Z1547 96)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5125,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R u112 Z2287 112),Z7291,(R u9 (R u1 Z414 1) 9)⟩,⟨(R u85 Z1125 85),Z2744,Z7486,(R u85 Z1125 85)⟩,⟨(R u96 Z1607 96),Z3359,(R (R Z7744 u55 55) u119 119),(R u96 Z1607 96)⟩,⟨Z1958,Z6791,Z1958,Z1958⟩⟩,⟨⟨(R u9 Z524 9),(R u112 Z2385 112),(R (R Z7318 u75 75) u82 82),(R u9 Z524 9)⟩,⟨(R u9 Z1264 9),(R u49 Z2898 49),(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),(R u9 Z1264 9)⟩,⟨(R (R Z1761 u66 66) u114 114),Z3639,(R (R Z7812 u55 55) u119 119),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2064 112),(R Z6924 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩⟩,⟨⟨Z720,(R u112 Z2477 112),(R (R (R Z7366 u55 55) u75 75) u119 119),Z720⟩,⟨Z1376,(R (R Z2997 u114 114) u121 121),(R Z7696 u89 89),Z1376⟩,⟨Z1821,Z3769,Z1821,Z1821⟩,⟨Z2150,(R Z7122 u89 89),Z2150,Z2150⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11375 ok11375)
