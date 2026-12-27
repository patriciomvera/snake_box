import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s37615 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3359067) (lf 738675008532152346) (lf 2113540)) (node (lf 128655344107691) (lf 7895963155152276619294) (lf 128655344107691) (lf 128655344107691)) (node (lf 4899512329) (lf 88520619032596) (lf 4899512329) (lf 4899512329)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 810727101253779472) (lf 909817292870205476) (lf 43433863667727)) (node (lf 1466419) (lf 7379508371979579588652) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 1360033) (lf 5436448785) (lf 5436448785)) (node (lf 136905775308983) (lf 9396125708) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671562903) (lf 6198817661073102192664) (lf 909820590465564714) (lf 10671562903)) (node (lf 1515577) (lf 8043735281518988918842) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 5534653800828964536328) (lf 135804250415315) (lf 135804250415315)) (node (lf 3318163) (lf 1098956382592204814) (lf 3318163) (lf 3318163))) (node (node (lf 87421577519247) (lf 9371864807339775852568) (lf 9002956974950468698186) (lf 87421577519247)) (node (lf 4228341807) (lf 1157509776025010188) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 6567779555349635563528) (lf 6241869901) (lf 6241869901)) (node (lf 3391789) (lf 9002956945263654748180) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1368215) (lf 3285391) (lf 1107978977156612122) (lf 1368215)) (node (lf 103915460059301) (lf 9371765731446508404766) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314784459) (lf 1157559254720086038) (lf 129207314784459) (lf 129207314784459)) (node (lf 16174932143) (lf 9002686724887965515788) (lf 16174932143) (lf 16174932143))) (node (node (lf 1187857) (lf 7895918111459421437968) (lf 882798996593606698) (lf 1187857)) (node (lf 31339638579237) (lf 7822320301741961707564) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823237144659) (lf 11409825834) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775325369) (lf 6272568603073497448462) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054252200188107210772) (lf 6420223625954293252120) (lf 135251339722794) (lf 84628054252200188107210772)) (node (lf 16711622837) (lf 9372081008709192351820) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 6272532570977943535624) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 693635713723482132) (lf 3244303) (lf 3244303))) (node (node (lf 1319065) (lf 1134993975837704220) (lf 115456909082706) (lf 1319065)) (node (lf 12819226783) (lf 10805673996) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 6567806576947399835656) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 6567779563046216957974) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11342585993) (lf 3449251) (lf 84670583504922) (lf 11342585993)) (node (lf 11879702699) (lf 8043708244528061857822) (lf 11879702699) (lf 11879702699)) (node (lf 100344827939109294114897932) (lf 88521021685786) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662515) (lf 90169349013516) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844559503) (lf 9150359758868735950864) (lf 107763280478276) (lf 114910844559503)) (node (lf 134702322573477) (lf 9298059828740921819182) (lf 134702322573477) (lf 134702322573477)) (node (lf 51132995510293) (lf 909834887673495620) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 11141234702) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 32437673631771) (lf 7527046284777389129752) (lf 9002956961756329164850) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 725156514947497992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150562459341049888920) (lf 7231790284410349322248) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3490073) (lf 909818394126663700) (lf 3490073) (lf 3490073))) (node (node (lf 125356406571173) (lf 900819985864507420) (lf 125356406571173) (lf 125356406571173)) (node (lf 1548473) (lf 1157522970298957838) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 801715508650328072) (lf 17114587351) (lf 17114587351)) (node (lf 3342661) (lf 93468555034646) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740957888517) (lf 3383707) (lf 765702103854563364) (lf 24740957888517)) (node (lf 3288703017) (lf 9371765736944066543656) (lf 3288703017) (lf 3288703017)) (node (lf 5302214671) (lf 1157536165915082788) (lf 5302214671) (lf 5302214671)) (node (lf 139104933028021) (lf 9002776796880513089548) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182981059645553156100) (lf 9371864802941729341456) (lf 7453286339975785627690) (lf 10182981059645553156100)) (node (lf 34638307680279) (lf 8043744286519220420662) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307415701) (lf 115459526328402) (lf 119311307415701) (lf 119311307415701)) (node (lf 1056895) (lf 1107993270002679822) (lf 1056895) (lf 1056895))) (node (node (lf 85837127537679366701088780) (lf 7527091320773662916632) (lf 945863681135755332) (lf 85837127537679366701088780)) (node (lf 4094124077) (lf 909815644542287880) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 9002686722688942260232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473695) (lf 801722104780570644) (lf 3473695) (lf 3473695))) (node (node (lf 6789194545579406164104) (lf 927853678659469340) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1459212463857246212) (lf 1157509776561881108) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1826977) (lf 945830696726446088) (lf 1826977) (lf 1826977)) (node (lf 3490125) (lf 111060741341206) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 4630585349) (lf 3342687) (lf 801732003472228378) (lf 4630585349)) (node (lf 26941055131661) (lf 6641602572536254922782) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761216090308) (lf 738672804677034006) (lf 118761216090308) (lf 118761216090308)) (node (lf 1925291) (lf 7231790286609372577804) (lf 1925291) (lf 1925291))) (node (node (lf 1216014783430770703) (lf 918813493921284112) (lf 945846089889234980) (lf 1216014783430770703)) (node (lf 168229171789875) (lf 7896017206044386557996) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448525) (lf 11141390444) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371822262) (lf 1098955282677858316) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14429659287) (lf 6715326495137909162008) (lf 115460130095146) (lf 14429659287)) (node (lf 3825639465) (lf 9150566947541339553850) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 6567671468958578475016) (lf 135804116164759) (lf 135804116164759)) (node (lf 3449251) (lf 7231799298206673846292) (lf 3449251) (lf 3449251))) (node (node (lf 122606218076303) (lf 9371873814539030609944) (lf 134153975529546) (lf 122606218076303)) (node (lf 4228309023) (lf 1157515273583230988) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 90169080578056) (lf 8389369941) (lf 8389369941)) (node (lf 3359023) (lf 16509992980) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541129293829) (lf 3482023) (lf 801725403315453978) (lf 22541129293829)) (node (lf 103915460010125) (lf 8043618172535514284062) (lf 103915460010125) (lf 103915460010125)) (node (lf 128656686547147) (lf 91270270894106) (lf 128656686547147) (lf 128656686547147)) (node (lf 139654084772046) (lf 6567734521552385032204) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 26939175854089) (lf 7527028265980833103888) (lf 93469629317162) (lf 26939175854089)) (node (lf 64324987412517) (lf 9298077842039919706156) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605361361107) (lf 135251340042282) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827377979483) (lf 1107967981234864142) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101715094462613) (lf 7379454317788934766616) (lf 882803390747803698) (lf 101715094462613)) (node (lf 9150418326558640242840) (lf 9372062998708729348180) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973286937) (lf 7748272096877392019464) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 747687708029386772) (lf 3457297) (lf 3457297))) (node (node (lf 10773132750418941878276) (lf 810742494416699420) (lf 2015340) (lf 10773132750418941878276)) (node (lf 516153) (lf 1098966829160628236) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 93467615510536) (lf 6376054863) (lf 6376054863)) (node (lf 3375425) (lf 738672809508896790) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13490266249) (lf 3187075) (lf 801732004143317028) (lf 13490266249)) (node (lf 96218744414351) (lf 9298140884738121613342) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 135250736005146) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019665060905138) (lf 738667312890281996) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7674566190327676371080) (lf 8043564121643404345360) (lf 13557350474) (lf 7674566190327676371080)) (node (lf 134702591025301) (lf 7822257255745224917044) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 107762944933956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754468896956) (lf 93468018163726) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1270046982769180699) (lf 6715398552731947221016) (lf 134152364916786) (lf 1270046982769180699)) (node (lf 105015911276715) (lf 666607520298729480) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626206978075) (lf 666607518889443336) (lf 67626206978075) (lf 67626206978075)) (node (lf 3277083) (lf 135251071500308) (lf 3277083) (lf 3277083))) (node (node (lf 12282355879) (lf 900822184887795740) (lf 12282355879) (lf 12282355879)) (node (lf 1515697) (lf 10805690382) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 882780301003620360) (lf 17114587295) (lf 17114587295)) (node (lf 3424585) (lf 7231925400095752077334) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9887797121270329483268) (lf 3539327) (lf 7231925407792333471780) (lf 9887797121270329483268)) (node (lf 7583703081) (lf 9150485872852442087464) (lf 7583703081) (lf 7583703081)) (node (lf 14027448463) (lf 90170758889508) (lf 14027448463) (lf 14027448463)) (node (lf 139104664330421) (lf 97865930522636) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 116560313385109) (lf 9372062961325334003728) (lf 9002812842170206535722) (lf 116560313385109)) (node (lf 135802102669491) (lf 7527172404258653405242) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 115459526443090) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105599) (lf 1107996568537612302) (lf 2105599) (lf 2105599))) (node (node (lf 1302559) (lf 7527109335172172431384) (lf 13154222148) (lf 1302559)) (node (lf 8389107765) (lf 17248092168) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066955) (lf 6272586614173472079880) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 7453367392674450538516) (lf 3227941) (lf 3227941))) (node (node (lf 828759099802157192) (lf 1117012562409111580) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1026937276964864197) (lf 141298385453076) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810593) (lf 9127804936) (lf 1810593) (lf 1810593)) (node (lf 3162451) (lf 134150485868566) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 2483200005) (lf 3473761) (lf 11141333018) (lf 2483200005)) (node (lf 59926403964965) (lf 7600833264370896437278) (lf 59926403964965) (lf 59926403964965)) (node (lf 118761216090248) (lf 801729254424723478) (lf 118761216090248) (lf 118761216090248)) (node (lf 62129722466349) (lf 666609717912698892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938927759) (lf 1116971880478375952) (lf 11006853156) (lf 96217938927759)) (node (lf 133603213615283) (lf 9297969755648862617644) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027432137) (lf 16510140577) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 6567707501054132387854) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 7600770210677578252312) (lf 134151828045866) (lf 118209782210711)) (node (lf 8120639529) (lf 9371909869724328706120) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068054) (lf 76974940848136) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3383707) (lf 1107967981637517332) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104910) (lf 9372080980121890029592) (lf 135253487091786) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 801729253753634828) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 738665113867026440) (lf 8389369885) (lf 8389369885)) (node (lf 3162419) (lf 1108019658684792852) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852274697) (lf 3228021) (lf 882790197547794458) (lf 40133852274697)) (node (lf 846773498580123788) (lf 9371783745845017919518) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388921925) (lf 1157522971104264218) (lf 44535388921925) (lf 44535388921925)) (node (lf 139653681889454) (lf 1107970180123934732) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 44533509398537) (lf 6641602564839673528336) (lf 909824992404389938) (lf 44533509398537)) (node (lf 93091568025196665124454420) (lf 9298140892434703007788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 133055538446547) (lf 882803394304573490) (lf 133055538446547) (lf 133055538446547)) (node (lf 1702429936701104218) (lf 6272631653468280750094) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 119307280490633) (lf 8043537104443686584344) (lf 7748542335944778924082) (lf 119307280490633)) (node (lf 34638576115755) (lf 9372081014206750490710) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885015) (lf 1107963582785634312) (lf 16711885015) (lf 16711885015)) (node (lf 3277077) (lf 7453223277486374420500) (lf 3277077) (lf 3277077))) (node (node (lf 1315079681447600132) (lf 981879282806915100) (lf 2015354) (lf 1315079681447600132)) (node (lf 466993) (lf 141296640409612) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 765686711631298568) (lf 6375989279) (lf 6375989279)) (node (lf 3506497) (lf 765703206184763414) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261243017) (lf 3309947) (lf 11141414948) (lf 110512261243017)) (node (lf 12819226791) (lf 6641602578033813061672) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769924) (lf 765702107411333156) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 66528305913909) (lf 945847190608822284) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 9371765723749927010320) (lf 115459861987410) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8043744285419708792884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771155) (lf 107760797564996) (lf 134704738771155) (lf 134704738771155)) (node (lf 2089087) (lf 765690010166181902) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 7600842268271616311320) (lf 135251876479026) (lf 120409073901723)) (node (lf 7010609527555859234970) (lf 738678858701897736) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626341195803) (lf 5682272789415183171592) (lf 67626341195803) (lf 67626341195803)) (node (lf 3391773) (lf 93468420816916) (lf 3391773) (lf 3391773))) (node (node (lf 1333096279248805924) (lf 981886979388424220) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 2105521) (lf 1157559254183215118) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 111059801817096) (lf 761945) (lf 761945)) (node (lf 3162443) (lf 801723204292198422) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13691388045) (lf 6420151563962208682000) (lf 882795694166409252) (lf 13691388045)) (node (lf 11879702673) (lf 9298140890235679752232) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728590) (lf 141298251022372) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9298276040563618382004) (lf 107761535320076) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 30238650343447) (lf 774702701744455704) (lf 7748515309948968140842) (lf 30238650343447)) (node (lf 135802505322675) (lf 8855337977568157040698) (lf 135802505322675) (lf 135802505322675)) (node (lf 1761367) (lf 2105590) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 1108000966584188942) (lf 3162371) (lf 3162371))) (node (node (lf 34636696870927) (lf 8043618169236979400728) (lf 1098986069003436100) (lf 34636696870927)) (node (lf 12685107381) (lf 1157503178955145228) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867210) (lf 7748326140072920563720) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457321) (lf 1107993270405333012) (lf 3457321) (lf 3457321))) (node (node (lf 1342104577880981547) (lf 1144052852273938460) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 125358554316997) (lf 1157522970701611028) (lf 125358554316997) (lf 125358554316997)) (node (lf 2105553) (lf 1108019657879486472) (lf 2105553) (lf 2105553)) (node (lf 3293523) (lf 135249997430806) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1237129) (lf 3178861) (lf 7231889373497756303386) (lf 1237129)) (node (lf 90671650296583557193433100) (lf 9297969747952281223198) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 181424653697099) (lf 17248206870) (lf 181424653697099) (lf 181424653697099)) (node (lf 1639378441399271468) (lf 6051207673089068548108) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 13892837519) (lf 6862900443329807499280) (lf 1108019659758534692) (lf 13892837519)) (node (lf 133053122248883) (lf 8043618180232095678508) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027399313) (lf 882798996258062378) (lf 14027399313) (lf 14027399313)) (node (lf 1693423836756377656) (lf 9002677718788222386190) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 31337759301653) (lf 8855148807692109463576) (lf 135251339608106) (lf 31337759301653)) (node (lf 12416639129) (lf 9371900864724097204300) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 630578722809937928) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 7231817312605183361044) (lf 3244301) (lf 3244301))) (node (node (lf 270365) (lf 900806791724777500) (lf 134154512400466) (lf 270365)) (node (lf 17114325179) (lf 1157532865769537548) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 945847190340386824) (lf 14832804045) (lf 14832804045)) (node (lf 3309875) (lf 9002704744784033169430) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740205143287027277828) (lf 3252619) (lf 134150754304026) (lf 9740205143287027277828)) (node (lf 26941189349391) (lf 9150485867354883948574) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710733) (lf 945844442769276954) (lf 59928551710733) (lf 59928551710733)) (node (lf 16174948529) (lf 6567779557548658819084) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907429036952849055752) (lf 7527046280379342618640) (lf 97867675942962) (lf 82209907429036952849055752)) (node (lf 134702591025331) (lf 9297969756748374245422) (lf 134702591025331) (lf 134702591025331)) (node (lf 46734814781461) (lf 11946696754) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 90169483231246) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576596) (lf 6420241640352802766872) (lf 1107996570953531442) (lf 7969822190145161576596)) (node (lf 67623924949035) (lf 9372081028500401651824) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368537) (lf 6051198663690790535176) (lf 14564368537) (lf 14564368537)) (node (lf 3375385) (lf 738671710936793108) (lf 3375385) (lf 3375385))) (node (node (lf 125906229502117) (lf 918829986595848220) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564857) (lf 738678859104550926) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 97865662087176) (lf 14967070927) (lf 14967070927)) (node (lf 3195205) (lf 91269532319766) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42332338626565) (lf 3416479) (lf 7231889378995314442276) (lf 42332338626565)) (node (lf 3288719405) (lf 7600869298665473605672) (lf 3288719405) (lf 3288719405)) (node (lf 990904631520952460) (lf 1157532867380150308) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1675407238955171892) (lf 6567806579146423091212) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 46730922074117) (lf 7600959357463881646096) (lf 1359994) (lf 46730922074117)) (node (lf 9002857884217955877012) (lf 7896107283534492270646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330785941) (lf 1098989370558283850) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114783967) (lf 9002812826777043746830) (lf 17114783967) (lf 17114783967))) (node (node (lf 14631256219) (lf 7379508360984463310872) (lf 135251876593714) (lf 14631256219)) (node (lf 846779546229620890) (lf 765700456466169864) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 67626072629275) (lf 6567716504954852261896) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522845) (lf 7231925398996240449556) (lf 3522845) (lf 3522845))) (node (node (lf 101716168335525) (lf 1144016568389681180) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 141303754113038) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 115457848393736) (lf 1827037) (lf 1827037)) (node (lf 3293515) (lf 107762206408726) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1171471) (lf 711647907975233552) (lf 111061680865316) (lf 1171471)) (node (lf 16174686381) (lf 6641611587432091074604) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 107763280912452) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672243) (lf 111060070252556) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1252030385236410391) (lf 918817891967795224) (lf 1107993271881728042) (lf 1252030385236410391)) (node (lf 135801968320663) (lf 9371864826031473524794) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470487) (lf 141303619682412) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227907) (lf 9530458126) (lf 3227907) (lf 3227907))) (node (node (lf 52231030431767) (lf 9150485864056349065240) (lf 1098986069406154820) (lf 52231030431767)) (node (lf 16980091061) (lf 725162012774154252) (lf 16980091061) (lf 16980091061)) (node (lf 990912328639266970) (lf 1107970179855499272) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244331) (lf 9002920916466635718676) (lf 3244331) (lf 3244331))) (node (node (lf 102816082665643) (lf 6715371534432717832222) (lf 102816082665643) (lf 102816082665643)) (node (lf 712783) (lf 1157536164841340948) (lf 712783) (lf 712783)) (node (lf 1990885) (lf 6272532573176966791180) (lf 1990885) (lf 1990885)) (node (lf 3473749) (lf 7231862351899992031258) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 872488965) (lf 3391835) (lf 1107975678621679642) (lf 872488965)) (node (lf 128655344124075) (lf 8043537107742221467678) (lf 128655344124075) (lf 128655344124075)) (node (lf 12101460473106039078920) (lf 1098966829697499156) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15369543845) (lf 747678911399362572) (lf 15369543845) (lf 15369543845))) (node (node (lf 1215997190170869775) (lf 819734300642738192) (lf 115459727441956) (lf 1215997190170869775)) (node (lf 32439284441139) (lf 7527082324569524437036) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 1360001) (lf 7583965257) (lf 7583965257)) (node (lf 140204310421719) (lf 134149814779916) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985504407) (lf 6346391613663047041048) (lf 9002920928561263624234) (lf 100615985504407)) (node (lf 3825655861) (lf 8043744288718243676218) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 6051162634893771505672) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326211) (lf 6051207677487115059220) (lf 3326211) (lf 3326211))) (node (node (lf 105014032031895) (lf 7896134288639582126104) (lf 1108000970610720842) (lf 105014032031895)) (node (lf 4228341791) (lf 738667307118895116) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 7231862342004387381256) (lf 8389369947) (lf 8389369947)) (node (lf 3440941) (lf 945837293796212756) (lf 3440941) (lf 3440941)))) (node (node (node (lf 91269532598408) (lf 3408241) (lf 7231925402294775332890) (lf 91269532598408)) (node (lf 95119232770189) (lf 7379535385880762466334) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314800843) (lf 141303754178582) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114685647) (lf 6051225687487578062860) (lf 17114685647) (lf 17114685647))) (node (node (lf 9346855575561) (lf 8043492064049366286352) (lf 909820594357878826) (lf 9346855575561)) (node (lf 33538661834789) (lf 7896107278036934131756) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823505580115) (lf 17248370730) (lf 185823505580115) (lf 185823505580115)) (node (lf 9445854497302812229816) (lf 7453160223793056235534) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84628054252200188107210760) (lf 6641584554839210524696) (lf 7453367409167124955186) (lf 84628054252200188107210760)) (node (lf 12416524441) (lf 9372026966613175435342) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 6567680476157833232392) (lf 8120901717) (lf 8120901717)) (node (lf 3375377) (lf 9002704743684521541652) (lf 3375377) (lf 3375377))) (node (node (lf 1319057) (lf 1144001175226662940) (lf 1098993765987549266) (lf 1319057)) (node (lf 17114325167) (lf 17248124940) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 7231889363602151653384) (lf 6376087631) (lf 6376087631)) (node (lf 3522871) (lf 7231862349700968775702) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13490069641) (lf 3473785) (lf 1098962979661971482) (lf 13490069641)) (node (lf 11879702695) (lf 8043744273325080887326) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 141297579819034) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880275) (lf 738667311950757900) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316510998665) (lf 9371720687753653223440) (lf 135253084913732) (lf 97316510998665)) (node (lf 134702322573461) (lf 7896125293534955274286) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327672045589) (lf 945863684692525124) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658288700) (lf 7231889366900686536718) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50029859676187) (lf 7600833261072361553944) (lf 1108000969000108082) (lf 50029859676187)) (node (lf 103916399648939) (lf 1157502079175065608) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 7453151213295266594824) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 11141283860) (lf 3522841) (lf 3522841))) (node (node (lf 100617059377319) (lf 963870381587218460) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548465) (lf 882794047180668942) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 7453367386077380771848) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 765694407273168918) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42333143932933) (lf 3408255) (lf 9002776810074652622884) (lf 42333143932933)) (node (lf 3288702993) (lf 7379535391378320605224) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720623630) (lf 945846092506480676) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 136905641205941) (lf 765688910654554124) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117110136316053) (lf 8043708236831480463376) (lf 7748434245155675324458) (lf 117110136316053)) (node (lf 1396149973103861782) (lf 9372026953419035902006) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 134704738771093) (lf 1098993768604794962) (lf 134704738771093) (lf 134704738771093)) (node (lf 1056893) (lf 111060204470286) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280084) (lf 7600878297068635340824) (lf 9002956971651933814852) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 945844441561317384) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 675614719083724808) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490079) (lf 9002812830075578630164) (lf 3490079) (lf 3490079))) (node (node (lf 828759099802173604) (lf 1144026463994478620) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 117111747322053) (lf 738678859507204116) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 9127690248) (lf 1810649) (lf 1810649)) (node (lf 3539277) (lf 9002920917566147346454) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1409392645) (lf 3375457) (lf 882796796765044762) (lf 1409392645)) (node (lf 59926672416811) (lf 6862963501421172195358) (lf 59926672416811) (lf 59926672416811)) (node (lf 972891882211803272) (lf 1157515274254319638) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15772246187) (lf 7453151215494289850380) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671497359) (lf 927820693310242832) (lf 11006738468) (lf 10671497359)) (node (lf 168229171806259) (lf 8043591158634331406380) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448521) (lf 11141128300) (lf 14027448521) (lf 14027448521)) (node (lf 1117028513516011702) (lf 135249326342156) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 118209782161559) (lf 6862900447727854010392) (lf 9002956957358282653738) (lf 118209782161559)) (node (lf 3825639449) (lf 9298140900131284402234) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101266) (lf 7231754255613330292744) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3482023) (lf 82473304375316) (lf 3482023) (lf 3482023))) (node (node (lf 7010483411371519295630) (lf 8043744270026546003992) (lf 16510435402) (lf 7010483411371519295630)) (node (lf 8523341879) (lf 91270270779404) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 738665112927502344) (lf 6241820701) (lf 6241820701)) (node (lf 3408175) (lf 9933111316) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133315338245) (lf 3506545) (lf 9002812833374113513498) (lf 40133315338245)) (node (lf 6936768500368374268044) (lf 8855274911780210950174) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128657491853515) (lf 765700457674129434) (lf 128657491853515) (lf 128657491853515)) (node (lf 139654084772014) (lf 7231817308207136849932) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 44531361898505) (lf 7600815242275805528080) (lf 135251340083242) (lf 44531361898505)) (node (lf 64324987412501) (lf 9371864818334892130348) (lf 64324987412501) (lf 64324987412501)) (node (lf 119861130461395) (lf 141303754342442) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827377979451) (lf 6567734522651896659982) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119307280507029) (lf 7600815246673852039192) (lf 9002893911361545863218) (lf 119307280507029)) (node (lf 1531963) (lf 9372081013107238862932) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 78074452492296) (lf 8120901657) (lf 8120901657)) (node (lf 3490065) (lf 6272631656766815633428) (lf 3490065) (lf 3490065))) (node (node (lf 1315079681447624741) (lf 837764092583575580) (lf 999532) (lf 1315079681447624741)) (node (lf 516145) (lf 1157559254048997388) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 765686710691774472) (lf 8523604055) (lf 8523604055)) (node (lf 3408193) (lf 9002749780780306956310) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 882796797436133412) (lf 92919001391241)) (node (lf 11745452199) (lf 9371927861033094037534) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849485) (lf 88521021800474) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 765703205513674764) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850316) (lf 9297969740255699828752) (lf 111061815476298) (lf 7674638256168252850316)) (node (lf 103915996881045) (lf 8043618184630142189620) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726246480931749908) (lf 141300398391364) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153060609204125884) (lf 765690009226657806) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1270064574955225115) (lf 6862972505321892069400) (lf 16510238770) (lf 1270064574955225115)) (node (lf 105015911276699) (lf 1157506477221642248) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905995) (lf 9002677715489687502856) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 6567806583544469602324) (lf 3293467) (lf 3293467))) (node (node (lf 100067236446375) (lf 927843783054671900) (lf 100067236446375) (lf 100067236446375)) (node (lf 1515681) (lf 17248141326) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 9002893888271801679880) (lf 778333) (lf 778333)) (node (lf 3457353) (lf 7453286328980669349910) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9887797121271134789636) (lf 684626310076760080) (lf 97867541135396) (lf 9887797121271134789636)) (node (lf 7583703057) (lf 9298059825442386935848) (lf 7583703057) (lf 7583703057)) (node (lf 14966972619) (lf 90168611405860) (lf 14966972619) (lf 14966972619)) (node (lf 134705544077493) (lf 801717706734059532) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14228553877) (lf 9372080975723843518480) (lf 1107983376276930602) (lf 14228553877)) (node (lf 135802102669479) (lf 7822320309438543102010) (lf 135802102669479) (lf 135802102669479)) (node (lf 8117540287063797563540) (lf 2105452) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105597) (lf 115458251046926) (lf 2105597) (lf 2105597))) (node (node (lf 17044242358287) (lf 7600896311467144855576) (lf 134153572876356) (lf 17044242358287)) (node (lf 4094009373) (lf 141303754063880) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 6567734519353361776648) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 107762072190996) (lf 3309861) (lf 3309861))) (node (node (lf 1400875) (lf 1135026961187029020) (lf 1400875) (lf 1400875)) (node (lf 116561924391109) (lf 765700457271476244) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 1098953083654602760) (lf 1777873) (lf 1777873)) (node (lf 3195219) (lf 16510009366) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 4630683653) (lf 3490145) (lf 91269800755226) (lf 4630683653)) (node (lf 59927477723179) (lf 6862972508620426952734) (lf 59927477723179) (lf 59927477723179)) (node (lf 972891882211803272) (lf 882794047717539862) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 68726792233005) (lf 9002677717688710758412) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124972175) (lf 1143993478645252112) (lf 1098968476817391652) (lf 113810124972175)) (node (lf 133603213631667) (lf 9371756731943835041836) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948557) (lf 11141390458) (lf 16174948557) (lf 16174948557)) (node (lf 1693423836756607064) (lf 7453151216593801478158) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 963870386419859607) (lf 7822131139562495524888) (lf 16510173226) (lf 963870386419859607)) (node (lf 8120639513) (lf 9372026963314640552008) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568621101206) (lf 630578721870413832) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3178761) (lf 675621316153491476) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843072142) (lf 756691601501437980) (lf 111058862571594) (lf 8191210140627843072142)) (node (lf 12819325111) (lf 1157522970164740108) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 765703205245239304) (lf 14832853205) (lf 14832853205)) (node (lf 3195187) (lf 135249863327764) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40134926016521) (lf 3277173) (lf 111061009776666) (lf 40134926016521)) (node (lf 846771849111306380) (lf 7600959365160463040542) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51132458688581) (lf 882794047985975322) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132188794928) (lf 693631316616495116) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907356971112272592904) (lf 6715389541134645952528) (lf 11946737714) (lf 82209907356971112272592904)) (node (lf 93091568025198314593222676) (lf 9372026947921477763116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 909824992068845618) (lf 1744981) (lf 1744981)) (node (lf 1702429936701104186) (lf 7231862345302922264590) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 119309428007061) (lf 9150341748868272947224) (lf 111062620389426) (lf 119309428007061)) (node (lf 67624193450027) (lf 9372026973210245202010) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564384921) (lf 639585922064695304) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 90169885884436) (lf 3162391) (lf 3162391))) (node (node (lf 99517413531813) (lf 1144008871808172060) (lf 135256305729644) (lf 99517413531813)) (node (lf 1056817) (lf 725160913396727822) (lf 1056817) (lf 1056817)) (node (lf 8523603999) (lf 7231925392399170682888) (lf 8523603999) (lf 8523603999)) (node (lf 3522881) (lf 801732003203792918) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900812294652559497) (lf 3342715) (lf 91270471843876) (lf 900812294652559497)) (node (lf 12819226767) (lf 7379481348182792060968) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 1157518573728776228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329169461) (lf 11141218316) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15944596496389) (lf 7896044212248988041232) (lf 1359980) (lf 15944596496389)) (node (lf 9002857885867424759972) (lf 9372026952319524274228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 945866983227408458) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093889002893577273406) (lf 7231925395697705566222) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12483543195) (lf 8043564126041450856472) (lf 97864723038258) (lf 12483543195)) (node (lf 855787295844221098) (lf 91268592181256) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 67626072694859) (lf 6051207670890045292552) (lf 67626072694859) (lf 67626072694859)) (node (lf 3440925) (lf 765693307761541140) (lf 3440925) (lf 3440925))) (node (node (lf 1333096279248805896) (lf 1080966172666970140) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 2105505) (lf 135249459945486) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 909801898767892488) (lf 761937) (lf 761937)) (node (lf 3195211) (lf 9002812831175090257942) (lf 3195211) (lf 3195211)))) (node (node (node (lf 112161729937549) (lf 7526956208386795044880) (lf 1107993271479074852) (lf 112161729937549)) (node (lf 16174686383) (lf 9372026945722454507560) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 93469629751338) (lf 1712209) (lf 1712209)) (node (lf 9150688575524852891828) (lf 9002893890470824935436) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47830836387863) (lf 783709901133414424) (lf 107763548586026) (lf 47830836387863)) (node (lf 135801968418983) (lf 9150485882748046737466) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401683) (lf 1319034) (lf 5973401683) (lf 5973401683)) (node (lf 3187075) (lf 9530343438) (lf 3187075) (lf 3187075))) (node (node (lf 52228882915343) (lf 7600959361861928157208) (lf 135253084438596) (lf 52228882915343)) (node (lf 12685107373) (lf 725160913262510092) (lf 12685107373) (lf 12685107373)) (node (lf 8191345281055680184474) (lf 84671522357256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522857) (lf 882786899012911124) (lf 3522857) (lf 3522857))) (node (node (lf 163830319906859) (lf 6346436652957855711262) (lf 163830319906859) (lf 163830319906859)) (node (lf 5839118409) (lf 882794047583322132) (lf 5839118409) (lf 5839118409)) (node (lf 1712289) (lf 1098953084057321480) (lf 1712289) (lf 1712289)) (node (lf 3342675) (lf 747687708432039962) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1368201) (lf 3244397) (lf 93468823470106) (lf 1368201)) (node (lf 90673421238059478307602444) (lf 6863008537417445982238) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 181425459003467) (lf 88520753250326) (lf 181425459003467) (lf 181425459003467)) (node (lf 17114734827) (lf 747680010911006732) (lf 17114734827) (lf 17114734827))) (node (node (lf 13892968591) (lf 7379409277394614468624) (lf 1098968477220110372) (lf 13892968591)) (node (lf 133053390684339) (lf 8855274919476792344620) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948497) (lf 909820594022334506) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710125068344) (lf 1107966881723219982) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 48929945346069) (lf 9150296712871999160344) (lf 93466676527146) (lf 48929945346069)) (node (lf 16711622839) (lf 9298239989218691383372) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 5460875831733246869512) (lf 5973401673) (lf 5973401673)) (node (lf 3293453) (lf 7453178241490100633620) (lf 3293453) (lf 3293453))) (node (node (lf 270361) (lf 918821190502694940) (lf 16510500946) (lf 270361)) (node (lf 12819292335) (lf 909815644810723340) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 11141185544) (lf 16980353237) (lf 16980353237)) (node (lf 3326259) (lf 693636814174634006) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205152083120300036) (lf 3375481) (lf 16510042138) (lf 9740205152083120300036)) (node (lf 34637770743823) (lf 7600977379558972555294) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928820162573) (lf 1157540563290570778) (lf 59928820162573) (lf 59928820162573)) (node (lf 140753663295664) (lf 7231862344203410636812) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 79724190736521) (lf 7600833256674315042832) (lf 909834888009039940) (lf 79724190736521)) (node (lf 103915996995749) (lf 7600959373956556062766) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135158293) (lf 17248436274) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732084845) (lf 738668411462385678) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7969822190145161576584) (lf 6641602569237720039448) (lf 909824989451599922) (lf 7969822190145161576584)) (node (lf 67623924949019) (lf 9372081032898448162936) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 747678911130927112) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 765703206050545684) (lf 3408153) (lf 3408153))) (node (node (lf 98967590600869) (lf 927837185984806940) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564849) (lf 91270270795790) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 801715507710803976) (lf 17114587355) (lf 17114587355)) (node (lf 3227973) (lf 135251071516694) (lf 3227973) (lf 3227973)))) (node (node (node (lf 24740957921293) (lf 3473789) (lf 7453250307880231714852) (lf 24740957921293)) (node (lf 3288719401) (lf 9371756729744811786280) (lf 3288719401) (lf 3288719401)) (node (lf 990906280989720716) (lf 909817289648668705) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139104664576213) (lf 7231889365801174908940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801155093) (lf 7600977371862391160848) (lf 16510140524) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 9371846809433940754486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 111061479931978) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783935) (lf 107761669537806) (lf 17114783935) (lf 17114783935))) (node (node (lf 119859250970779) (lf 7600869289869380583448) (lf 111063828348996) (lf 119859250970779)) (node (lf 855786745484361882) (lf 765686712101060616) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357961290) (lf 7231799291609604079624) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3359007) (lf 7453286327881157722132) (lf 3359007) (lf 3359007))) (node (node (lf 92919941079177) (lf 918844280247222300) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412128261) (lf 88520216494094) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827033) (lf 945830695786921992) (lf 1827033) (lf 1827033)) (node (lf 3342667) (lf 882787997585014806) (lf 3342667) (lf 3342667)))) (node (node (node (lf 25840603766799) (lf 756683904920027152) (lf 909817291930681380) (lf 25840603766799)) (node (lf 11879653521) (lf 7527055302971760164908) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 111061815795786) (lf 5436465169) (lf 5436465169)) (node (lf 136905775538391) (lf 115458116829196) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1252047977422454807) (lf 927825091356753944) (lf 882798993640816682) (lf 1252047977422454807)) (node (lf 7010591510958326464662) (lf 7896134307331279798330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839151127) (lf 16510099578) (lf 5839151127) (lf 5839151127)) (node (lf 3260675) (lf 1098956382189486094) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550798358) (lf 9298059816646293913624) (lf 135253084553284) (lf 86441664369572614550798358)) (node (lf 16980091053) (lf 1157507577001721868) (lf 16980091053) (lf 16980091053)) (node (lf 999919527894007962) (lf 693629117593239560) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260715) (lf 909808496777183252) (lf 3260715) (lf 3260715))) (node (node (lf 129205167038635) (lf 6862945487022662680606) (lf 129205167038635) (lf 129205167038635)) (node (lf 179226167328840) (lf 945844442366623764) (lf 179226167328840) (lf 179226167328840)) (node (lf 1990891) (lf 78074720927756) (lf 1990891) (lf 1990891)) (node (lf 3359063) (lf 7453223280784909303834) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1409359877) (lf 3490139) (lf 738675009471676442) (lf 1409359877)) (node (lf 1417261) (lf 9150341752166807830558) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 135250735955988) (lf 114912455598217) (lf 114912455598217)) (node (lf 134155788124324) (lf 6272559594774731063308) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1216014782356914191) (lf 837748699420655632) (lf 945846088949710884) (lf 1216014782356914191)) (node (lf 1378133375436881971) (lf 7600869300864496861228) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436416017) (lf 2105510) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 16509927436) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171548823) (lf 6420178589958019465240) (lf 1107996570416660522) (lf 118208171548823)) (node (lf 3825655833) (lf 9298122885732774887482) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 747674513084350472) (lf 135804653068499) (lf 135804653068499)) (node (lf 3350935) (lf 747680011447877652) (lf 3350935) (lf 3350935))) (node (node (lf 122606218076311) (lf 8043708241229526974488) (lf 945866980610162762) (lf 122606218076311)) (node (lf 8523341883) (lf 738678858970333196) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 7453223270889304653832) (lf 6241869853) (lf 6241869853)) (node (lf 3457325) (lf 9932996628) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3441009) (lf 7748434236359582302234) (lf 1122313)) (node (lf 103915460059277) (lf 7600896314765679738910) (lf 103915460059277) (lf 103915460059277)) (node (lf 1053962173398221003) (lf 738678859909857306) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 17114685615) (lf 747682209934295052) (lf 17114685615) (lf 17114685615))) (node (node (lf 26939175854093) (lf 9297870661063897497616) (lf 945849391376908330) (lf 26939175854093)) (node (lf 64325524299827) (lf 9150485875051465343020) (lf 64325524299827) (lf 64325524299827)) (node (lf 185823505596499) (lf 93469293772842) (lf 185823505596499) (lf 185823505596499)) (node (lf 1153058410315055288) (lf 82472901722126) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054252200188107194376) (lf 6715371531134182948888) (lf 7748515314347014651954) (lf 84628054252200188107194376)) (node (lf 16711622825) (lf 9372081009808703979598) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 7231763262812585050120) (lf 5973385241) (lf 5973385241)) (node (lf 3408145) (lf 1107970180660805652) (lf 3408145) (lf 3408145))) (node (node (lf 1351717) (lf 900812289282998300) (lf 135254024077394) (lf 1351717)) (node (lf 17114325151) (lf 88520082161676) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 7453250292487068925960) (lf 8523604059) (lf 8523604059)) (node (lf 3359035) (lf 7453223278585886048278) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11342651529) (lf 3506553) (lf 135250265980954) (lf 11342651529)) (node (lf 11879702671) (lf 8855419026968287068190) (lf 11879702671) (lf 11879702671)) (node (lf 114912724082829) (lf 1098966830100152346) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880243) (lf 9002749775282748817420) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697043081) (lf 7379481334988652527632) (lf 107763280592964) (lf 114908697043081)) (node (lf 101716973625493) (lf 8043708253324154880046) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 13154656324) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792886373586534460) (lf 7453250295785603809294) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738724379) (lf 7822194189957278826520) (lf 945853786470629426) (lf 50031738724379)) (node (lf 103916399648923) (lf 725157614459142152) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626206978131) (lf 7748299118475156291592) (lf 67626206978131) (lf 67626206978131)) (node (lf 3195163) (lf 91269398102036) (lf 3195163) (lf 3195163))) (node (node (lf 11745435815) (lf 981884780365135900) (lf 11745435815) (lf 11745435815)) (node (lf 1548449) (lf 909815644944941070) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 7748515291257270468616) (lf 17114587343) (lf 17114587343)) (node (lf 3293511) (lf 9002776802378071228438) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42334217805837) (lf 3473791) (lf 1107978977827700772) (lf 42334217805837)) (node (lf 7583703085) (lf 7600959370658021179432) (lf 7583703085) (lf 7583703085)) (node (lf 14027448523) (lf 11007172644) (lf 14027448523) (lf 14027448523)) (node (lf 136905641074869) (lf 7453286323483111211020) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12080840853) (lf 9298122862643030704144) (lf 97867943788586) (lf 12080840853)) (node (lf 101717107957927) (lf 9372062982216054931510) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 1157559258746617938) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056889) (lf 909805197302775822) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280076) (lf 9371765728147973521432) (lf 1108000970208067652) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 1157540562082611208) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439131) (lf 6051225685288554807304) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522847) (lf 1107983374800535572) (lf 3522847) (lf 3522847))) (node (node (lf 828755251310133384) (lf 981902372551442460) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 125907840344261) (lf 1157515274120101908) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810641) (lf 134149546344456) (lf 1810641) (lf 1810641)) (node (lf 3359055) (lf 1107996569074483222) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 2483134469) (lf 3408225) (lf 909818394529316890) (lf 2483134469)) (node (lf 33538124898341) (lf 7379472335485979164702) (lf 33538124898341) (lf 33538124898341)) (node (lf 114362699776136) (lf 765700457405693974) (lf 114362699776136) (lf 114362699776136)) (node (lf 68727060930637) (lf 7748299120674179547148) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745239183) (lf 963849490866077712) (lf 134151425392676) (lf 11745239183)) (node (lf 102816619602099) (lf 8855247897879028072492) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948559) (lf 17248338028) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371592886) (lf 6051198666989325418510) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12282224791) (lf 7379409281792660979736) (lf 945849388424118314) (lf 12282224791)) (node (lf 8120639541) (lf 9371927876426256826426) (lf 8120639541) (lf 8120639541)) (node (lf 999917878962176150) (lf 7453115184498247565320) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3514795) (lf 675621315213967380) (lf 3514795) (lf 3514795))) (node (node (lf 8191075032088930599054) (lf 9372026936926361485336) (lf 13556990026) (lf 8191075032088930599054)) (node (lf 4228243487) (lf 765700456734605324) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 9002749773083725561864) (lf 8389369933) (lf 8389369933)) (node (lf 3457327) (lf 1098959680724369428) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852209157) (lf 3539313) (lf 801725404254978074) (lf 40133852209157)) (node (lf 846773498580123812) (lf 9150422816960100646942) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128657491869899) (lf 1157518573057687578) (lf 128657491869899) (lf 128657491869899)) (node (lf 131957100495022) (lf 84671790792716) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 26939175837705) (lf 7895963147455695224848) (lf 93469629431850) (lf 26939175837705)) (node (lf 64324987297813) (lf 9150539918246993887276) (lf 64324987297813) (lf 64324987297813)) (node (lf 133055269994707) (lf 93469293887530) (lf 133055269994707) (lf 133055269994707)) (node (lf 68727731871803) (lf 84671925010446) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 101715094462601) (lf 7822176175558769311768) (lf 1107993272418598962) (lf 101715094462601)) (node (lf 33539064487963) (lf 9150666042126304673878) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384981) (lf 639585921125171208) (lf 14564384981) (lf 14564384981)) (node (lf 3522833) (lf 6567779561946705330196) (lf 3522833) (lf 3522833))) (node (node (lf 1315075283132653572) (lf 900814488306286620) (lf 16510779508) (lf 1315075283132653572)) (node (lf 1056831) (lf 135250735890444) (lf 1056831) (lf 1056831)) (node (lf 6376054815) (lf 9002776794681489833992) (lf 6376054815) (lf 6376054815)) (node (lf 3440961) (lf 1107975678353244182) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187435657) (lf 3244411) (lf 909818395200405540) (lf 110511187435657)) (node (lf 12819226795) (lf 9372026940224896368670) (lf 12819226795) (lf 12819226795)) (node (lf 114912724033677) (lf 141297579933722) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867093) (lf 801732002532704268) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850312) (lf 7527091316375616405520) (lf 14094221394) (lf 7674638256168252850312)) (node (lf 134702859460773) (lf 9371864822732938641460) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400518164) (lf 1098986072023400516) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754468700348) (lf 9002776797980024717326) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1270064576834273307) (lf 7379481339386699038744) (lf 11946377266) (lf 1270064576834273307)) (node (lf 105015911211163) (lf 725162012505718792) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626341195859) (lf 1107966881320566792) (lf 67626341195859) (lf 67626341195859)) (node (lf 3326235) (lf 7231889370199221420052) (lf 3326235) (lf 3326235))) (node (node (lf 1384489) (lf 954865381221548060) (lf 1384489) (lf 1384489)) (node (lf 2105529) (lf 88520216379406) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 1107993269600026632) (lf 778329) (lf 778329)) (node (lf 3490121) (lf 7748434234160559046678) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552868493) (lf 5829855753602429288464) (lf 7453367401470543560740) (lf 112711552868493)) (node (lf 11879702701) (lf 7896134297435675148328) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 1157559255659610148) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298276040563618513108) (lf 9002812825677532119052) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 116560313385109) (lf 711652306021744664) (lf 801734200348000298) (lf 116560313385109)) (node (lf 105015642841255) (lf 7896107285733515526202) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 17248977012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105593) (lf 945833994321805326) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870935) (lf 7822257240352062128152) (lf 16510386244) (lf 34636696870935)) (node (lf 8389107757) (lf 88519813840904) (lf 8389107757) (lf 8389107757)) (node (lf 122610245001371) (lf 7231817306008113594376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326245) (lf 882786898073387028) (lf 3326245) (lf 3326245))) (node (node (lf 32438747504683) (lf 1144034160575987740) (lf 32438747504683) (lf 32438747504683)) (node (lf 125358017413317) (lf 1157518572655034388) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105561) (lf 135249057906696) (lf 2105561) (lf 2105561)) (node (lf 3227987) (lf 10067329046) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 4630814725) (lf 3514795) (lf 135251071549466) (lf 4630814725)) (node (lf 59926403964941) (lf 7379481342685233922078) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 10066599958) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868396) (lf 1107966881589002252) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 113811198713999) (lf 6198817656675055681552) (lf 135250936954916) (lf 113811198713999)) (node (lf 102266796671155) (lf 9371765739143089799212) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432081) (lf 801734202965245994) (lf 14027432081) (lf 14027432081)) (node (lf 1693423836756607032) (lf 81373390077966) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1253401) (lf 7895918115857467949080) (lf 11409506346) (lf 1253401)) (node (lf 12416639157) (lf 9372062992111659581512) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 9002641686692668473352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211529) (lf 6051225691885624573972) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 774706000279355420) (lf 135253487206474) (lf 1318945)) (node (lf 12819325103) (lf 882794047046451212) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 801732002264268808) (lf 14832853197) (lf 14832853197)) (node (lf 3227955) (lf 84672461881366) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40134926082057) (lf 3309941) (lf 115459056353306) (lf 40134926082057)) (node (lf 846773498580074636) (lf 7822320294045380313118) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710789) (lf 1157532866709061658) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200477232) (lf 747687707492515852) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 82209907429036952849072140) (lf 6862963493724590800912) (lf 97867675828274) (lf 82209907429036952849072140)) (node (lf 101716973740197) (lf 9298276000423524368428) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 1157536166854606898) (lf 48933972369477) (lf 48933972369477)) (node (lf 1702428837122097210) (lf 7453223274187839537166) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 6789122479188201341064) (lf 9297915701458217795608) (lf 909824988512075826) (lf 6789122479188201341064)) (node (lf 67624193450011) (lf 9372081016405773746266) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 5534689829625983565832) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 738671709997269012) (lf 3211543) (lf 3211543))) (node (node (lf 125905692598437) (lf 837765192095219740) (lf 134148606820460) (lf 125905692598437)) (node (lf 96718788214909369626001440) (lf 1157506477624295438) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 105785658223678075989245982) (lf 7453286321284087955464) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 882796796496609302) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3375485) (lf 1098969579550310436) (lf 1155085)) (node (lf 7010555477762724118670) (lf 6715425583125804515368) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936861435992506508) (lf 801730904430362660) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1675407239156768852) (lf 91268861231116) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 29139004497941) (lf 8043618164838932889616) (lf 16375922804) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 9372080995515052818484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785989) (lf 17248632906) (lf 121510330785989) (lf 121510330785989)) (node (lf 14093889002893577273406) (lf 97866064740366) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 14631026843) (lf 9150368770466037219352) (lf 1108019660698058802) (lf 14631026843)) (node (lf 855787295844221082) (lf 91270270746632) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 50033349713947) (lf 747680010642571272) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473693) (lf 9002776801278559600660) (lf 3473693) (lf 3473693))) (node (node (lf 10920724719606218129416) (lf 1116994970222805020) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 9445588753034933305504) (lf 135250735906830) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056861) (lf 9002920909869565952008) (lf 1056861) (lf 1056861)) (node (lf 3244363) (lf 1107983374934753302) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13691617421) (lf 7600743184681767469072) (lf 882795695105933348) (lf 13691617421)) (node (lf 11879686313) (lf 9372062974519473537064) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 141298654036010) (lf 5436465229) (lf 5436465229)) (node (lf 9298262528114529304756) (lf 1107993269868462092) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447000599) (lf 837753097467166744) (lf 882798992701292586) (lf 47832447000599)) (node (lf 135801968418967) (lf 9298059835337991585850) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587159) (lf 2105466) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 134149948997646) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 7896107267041817853976) (lf 107760327688260) (lf 34636696838159)) (node (lf 16980091067) (lf 666609719321985036) (lf 16980091067) (lf 16980091067)) (node (lf 999920078253867162) (lf 693629116653715464) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162411) (lf 111060607123476) (lf 3162411) (lf 3162411))) (node (node (lf 163831125213227) (lf 6420223629252828135454) (lf 163831125213227) (lf 163831125213227)) (node (lf 647241) (lf 1157532866306408468) (lf 647241) (lf 647241)) (node (lf 9445732885817342951584) (lf 135249058021384) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391829) (lf 6272631660065350516762) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1237135) (lf 3309933) (lf 765696606296424474) (lf 1237135)) (node (lf 97318390292645) (lf 7379517371482252951582) (lf 97318390292645) (lf 97318390292645)) (node (lf 181425459019851) (lf 141297311383574) (lf 181425459019851) (lf 181425459019851)) (node (lf 17114734799) (lf 6567716507153875517452) (lf 17114734799) (lf 17114734799))) (node (node (lf 113811198828687) (lf 7526983229984559317008) (lf 135250937069604) (lf 113811198828687)) (node (lf 133053390700723) (lf 9371783753541599313964) (lf 133053390700723) (lf 133053390700723)) (node (lf 1728595) (lf 1157536166317735978) (lf 1728595) (lf 1728595)) (node (lf 136905775554777) (lf 5682272792713718054926) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48932092846101) (lf 9297870665461944008728) (lf 1108019660161187882) (lf 48932092846101)) (node (lf 12416622761) (lf 9372026965513663807564) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 5682236760618164142088) (lf 8120901719) (lf 8120901719)) (node (lf 3326221) (lf 7748326146669990330388) (lf 3326221) (lf 3326221))) (node (node (lf 270353) (lf 927828389891653660) (lf 14093860946) (lf 270353)) (node (lf 12819292319) (lf 945844441829752844) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 91268592795656) (lf 16980353229) (lf 16980353229)) (node (lf 3391797) (lf 747687708163604502) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205152083657170948) (lf 3408249) (lf 10335764506) (lf 9740205152083657170948)) (node (lf 1360121175547961358) (lf 8043699237328807100446) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 59928551661581) (lf 10805788698) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 7453223273088327909388) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316511015053) (lf 7895981161854204739600) (lf 945863685028069444) (lf 97316511015053)) (node (lf 103915996995733) (lf 7822320302841473335342) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327403610181) (lf 97867340398642) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727732084797) (lf 9002749776382260445198) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7969822190145161560200) (lf 6862963498122637312024) (lf 115460666966066) (lf 7969822190145161560200)) (node (lf 67623924883483) (lf 88520082333708) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564270233) (lf 6272559592575707807752) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 801732003069575188) (lf 3424537) (lf 3424537))) (node (node (lf 125355869667493) (lf 837768490630152220) (lf 125355869667493) (lf 125355869667493)) (node (lf 1564833) (lf 765700456868823054) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 9002812823478508863496) (lf 14967070879) (lf 14967070879)) (node (lf 3260741) (lf 7453250300183650320406) (lf 3260741) (lf 3260741)))) (node (node (node (lf 42333143965709) (lf 3506557) (lf 7748398213060121411620) (lf 42333143965709)) (node (lf 3288719377) (lf 7379517376979811090472) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 909817295487451172) (lf 1695823) (lf 1695823)) (node (lf 134706483601589) (lf 7748398199865981878284) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801187861) (lf 7896125277042280857616) (lf 135256306139252) (lf 46732801187861)) (node (lf 1499191) (lf 9371864823832450269238) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 14094180434) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153061708849987774) (lf 882783599538503694) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 15944730714125) (lf 9297969744653746339864) (lf 909834884116725828) (lf 15944730714125)) (node (lf 1548349) (lf 801729253485199368) (lf 1548349) (lf 1548349)) (node (lf 104575551798932480008470554) (lf 82472499068936) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3408159) (lf 7748434233061047418900) (lf 3408159) (lf 3408159))) (node (node (lf 97318121808009) (lf 1117002666804314140) (lf 97318121808009) (lf 97318121808009)) (node (lf 1459208065542299652) (lf 725164212334313492) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827025) (lf 9002956938666584981512) (lf 1827025) (lf 1827025)) (node (lf 3391821) (lf 9002893895968383074326) (lf 3391821) (lf 3391821)))) (node (node (node (lf 43432789811215) (lf 774698303697944592) (lf 9002920925262728740900) (lf 43432789811215)) (node (lf 16174686377) (lf 6715425585324827770924) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 115459862306898) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672215) (lf 945832894810177548) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252047979033067543) (lf 963853888912588824) (lf 7748542331546732412970) (lf 1252047979033067543)) (node (lf 9076653869361651925142) (lf 9150512904345811009594) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054807) (lf 5239505895649074839560) (lf 6376054807) (lf 6376054807)) (node (lf 3285391) (lf 135249460559886) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614550798350) (lf 9371846792941266337816) (lf 115462277578826) (lf 86441664369572614550798350)) (node (lf 1564735) (lf 725164211797442572) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 747687707224080392) (lf 1810525) (lf 1810525)) (node (lf 3309867) (lf 115458653700116) (lf 3309867) (lf 3309867))) (node (node (lf 102266259734699) (lf 7379454321087469649950) (lf 102266259734699) (lf 102266259734699)) (node (lf 1646665) (lf 10805739540) (lf 1646665) (lf 1646665)) (node (lf 16242262244) (lf 639588120148426764) (lf 16242262244) (lf 16242262244)) (node (lf 3424599) (lf 7748371185964799000602) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 2483101701) (lf 3318163) (lf 765703206453198874) (lf 2483101701)) (node (lf 26941055131685) (lf 9297915704756752678942) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 88520619147284) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925323) (lf 6567707499954620760076) (lf 1925323) (lf 1925323))) (node (node (lf 1216014783430656015) (lf 900799095143366672) (lf 1108000968060583972) (lf 1216014783430656015)) (node (lf 168228903354419) (lf 7822230229749414133804) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965201) (lf 11140956193) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371822294) (lf 9396240396) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 12282175639) (lf 6641539518842936737816) (lf 909820591405088810) (lf 12282175639)) (node (lf 8120639543) (lf 8855419042361449857082) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631447) (lf 6272523563778688778248) (lf 122609976631447) (lf 122609976631447)) (node (lf 3416479) (lf 6567716511551922028564) (lf 3416479) (lf 3416479))) (node (node (lf 105014032031887) (lf 9150512885654113337368) (lf 13556875338) (lf 105014032031887)) (node (lf 4228309039) (lf 738667313360044044) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 7748371176069194350600) (lf 6241820749) (lf 6241820749)) (node (lf 3506477) (lf 134150351650836) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13745036271621) (lf 3457393) (lf 97866870046746) (lf 13745036271621)) (node (lf 97318390243469) (lf 7896044219945569435678) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860593524939) (lf 1157515274522755098) (lf 119860593524939) (lf 119860593524939)) (node (lf 17114456239) (lf 6272586616372495335436) (lf 17114456239) (lf 17114456239))) (node (node (lf 44531361898509) (lf 6420223621556246741008) (lf 11409866794) (lf 44531361898509)) (node (lf 29140480991253) (lf 7600977387255553949740) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953392339) (lf 1098971778372239402) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058410180837560) (lf 9002686725987477143566) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 84122774184073) (lf 6862945483724127797272) (lf 107764085456946) (lf 84122774184073)) (node (lf 16711622809) (lf 9372026969911710318676) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 7453124191697502322696) (lf 8120901705) (lf 8120901705)) (node (lf 3440913) (lf 693635714663006228) (lf 3440913) (lf 3440913))) (node (node (lf 29140078370853) (lf 927833887449874460) (lf 16375513196) (lf 29140078370853)) (node (lf 9371806279240076607646) (lf 141296640294924) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 7748398197666958622728) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 90170020102166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490135177) (lf 3539321) (lf 765703207124287524) (lf 13490135177)) (node (lf 105015105904807) (lf 9150566932148176764958) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793849541) (lf 1157559254988521498) (lf 121509793849541) (lf 121509793849541)) (node (lf 16309182643) (lf 1107975677682155532) (lf 16309182643) (lf 16309182643))) (node (node (lf 114910844559501) (lf 7527055287578597376016) (lf 945866983562952778) (lf 114910844559501)) (node (lf 134702591025317) (lf 9371765743541136310324) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 17248583748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140754468896988) (lf 7748398200965493506062) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 50031738740763) (lf 6641611576436974796824) (lf 11946262578) (lf 50031738740763)) (node (lf 103916399583387) (lf 725160912994074632) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278171) (lf 81372987424776) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244315) (lf 1098969578476568596) (lf 3244315) (lf 3244315))) (node (node (lf 12282306727) (lf 1144014369366392860) (lf 12282306727) (lf 12282306727)) (node (lf 2105533) (lf 945844441963970574) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 107761266884616) (lf 14966972575) (lf 14966972575)) (node (lf 3342663) (lf 1107978976888176662) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9887797112474236461060) (lf 3506559) (lf 765702104794087460) (lf 9887797112474236461060)) (node (lf 3288670225) (lf 7822320299542938452008) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 17248321572) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461525) (lf 7748434228663000907788) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14228324501) (lf 9372026932528314974224) (lf 801734199408476202) (lf 14228324501)) (node (lf 101717107957911) (lf 9372080996614564446262) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 135254024396882) (lf 134704470204565) (lf 134704470204565)) (node (lf 1056881) (lf 9002920913168100835342) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736230924) (lf 7379535382582227583000) (lf 945863682075279428) (lf 85837127663781805736230924)) (node (lf 4094074909) (lf 10805641224) (lf 4094074909) (lf 4094074909)) (node (lf 121510733373595) (lf 747682209665859592) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178789) (lf 801722105720094740) (lf 3178789) (lf 3178789))) (node (node (lf 828759099802173576) (lf 1080983764853276700) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 125908377247941) (lf 91270270844948) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105565) (lf 16509894664) (lf 2105565) (lf 2105565)) (node (lf 3457359) (lf 10067214358) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 4630618117) (lf 3440993) (lf 945847191548346394) (lf 4630618117)) (node (lf 24741897609229) (lf 7527046288075924013086) (lf 24741897609229) (lf 24741897609229)) (node (lf 118760746287240) (lf 1157518572789252118) (lf 118760746287240) (lf 118760746287240)) (node (lf 68727060930605) (lf 81373255860236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892722831) (lf 981863889643995152) (lf 16510124068) (lf 13892722831)) (node (lf 133602945179827) (lf 9150395803058917769260) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448465) (lf 134151559979124) (lf 14027448465) (lf 14027448465)) (node (lf 1144050111280234678) (lf 6272559595874242691086) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14429708439) (lf 7526983234382605828120) (lf 11409391658) (lf 14429708439)) (node (lf 3825541145) (lf 9372026955618059157562) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 7748263089678137262088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 9002686729286012026900) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104918) (lf 9372062965723380514840) (lf 1098989367538319434) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 1157518572118163468) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 1107975677413720072) (lf 6241755165) (lf 6241755165)) (node (lf 3522863) (lf 81372048621588) (lf 3522863) (lf 3522863)))) (node (node (node (lf 22541666230281) (lf 3178869) (lf 107762474844186) (lf 22541666230281)) (node (lf 792728653582860428) (lf 9297996769550045495326) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 801729254693158938) (lf 1679437) (lf 1679437)) (node (lf 139654084542638) (lf 693631315676971020) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 44531361882121) (lf 6420241635954756255760) (lf 882803394640117810) (lf 44531361882121)) (node (lf 93089501971846011145191444) (lf 9298113870836938735660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 133055538430163) (lf 141298653675562) (lf 133055538430163) (lf 133055538430163)) (node (lf 69827243499579) (lf 693632415188598798) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 101715094446217) (lf 7895963151853741735960) (lf 882803391687327794) (lf 101715094446217)) (node (lf 67624059232283) (lf 9372026971011221946454) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 9002650693891923230728) (lf 14564384969) (lf 14564384969)) (node (lf 3178773) (lf 7231862348601457147924) (lf 3178773) (lf 3178773))) (node (node (lf 1315079681179164676) (lf 927836086473162780) (lf 16375562356) (lf 1315079681179164676)) (node (lf 499769) (lf 88520082276364) (lf 499769) (lf 499769)) (node (lf 8523604047) (lf 1107978975948652552) (lf 8523604047) (lf 8523604047)) (node (lf 3473729) (lf 738672810448420886) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261177481) (lf 3277179) (lf 945847192219435044) (lf 110512261177481)) (node (lf 11745452175) (lf 9372080983420424912926) (lf 11745452175) (lf 11745452175)) (node (lf 121509793800333) (lf 91270472278052) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867061) (lf 882796795825520652) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252833928) (lf 7896026197850478526480) (lf 115459861872722) (lf 7674638256168252833928)) (node (lf 134702322458773) (lf 9298086853637220974644) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530437) (lf 107762945048644) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153060609204125884) (lf 1107978976351305742) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1270064576834289691) (lf 7527055291976643887128) (lf 1098976173398786098) (lf 1270064576834289691)) (node (lf 102816351084699) (lf 725164211529007112) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626341195851) (lf 666607519828967432) (lf 67626341195851) (lf 67626341195851)) (node (lf 3375389) (lf 7453250299084138692628) (lf 3375389) (lf 3375389))) (node (node (lf 31338833158153) (lf 963872580610506780) (lf 31338833158153) (lf 31338833158153)) (node (lf 1450145) (lf 1098966829294845966) (lf 1450145) (lf 1450145)) (node (lf 1056863) (lf 882780301943144456) (lf 1056863) (lf 1056863)) (node (lf 3539273) (lf 97866601611286) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11543904397) (lf 6346364587667236257808) (lf 107763145932836) (lf 11543904397)) (node (lf 11879702697) (lf 9150512894450206359592) (lf 11879702697) (lf 11879702697)) (node (lf 13893197967) (lf 90170759004196) (lf 13893197967) (lf 13893197967)) (node (lf 9298276040563618513076) (lf 801717707673583628) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 756688302966538264) (lf 7453367404769078444074) (lf 1237015)) (node (lf 105015642841239) (lf 8043681238323460374586) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834291348) (lf 2015393) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105585) (lf 9002956941965119864846) (lf 2105585) (lf 2105585))) (node (node (lf 52228882915351) (lf 7896044216647034552344) (lf 13154336836) (lf 52228882915351)) (node (lf 8389107741) (lf 725157614727577612) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 7453178234893030866952) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 9002893894868871446548) (lf 3424553) (lf 3424553))) (node (node (lf 1342104577880981547) (lf 1144046255204073500) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 125358554284229) (lf 801729254290505748) (lf 125358554284229) (lf 125358554284229)) (node (lf 1777825) (lf 74774978854920) (lf 1777825) (lf 1777825)) (node (lf 3277139) (lf 1098960780235997206) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1171593) (lf 3539297) (lf 91269800869914) (lf 1171593)) (node (lf 59926403915789) (lf 8043564129339985739806) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033081294923) (lf 10805755926) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639371844329504812) (lf 666609718852222988) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 11745353871) (lf 6346391609265000529936) (lf 90168141643812) (lf 11745353871)) (node (lf 1089973376620331187) (lf 7527109346167288709164) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948553) (lf 1157522972178006058) (lf 16174948553) (lf 16174948553)) (node (lf 13872528070710125068344) (lf 666610817424326670) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 13745439023113) (lf 8043492068447412797464) (lf 1098971775352274986) (lf 13745439023113)) (node (lf 12416639145) (lf 9372081006510169096264) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1107962483273990152) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 747682210471165972) (lf 3178765) (lf 3178765))) (node (node (lf 270367) (lf 837756396002066460) (lf 14093746258) (lf 270367)) (node (lf 12819325087) (lf 882782501436162060) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 882796795557085192) (lf 16980353243) (lf 16980353243)) (node (lf 3277107) (lf 693636813235109910) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061028098951421956) (lf 3342709) (lf 10335649818) (lf 9740061028098951421956)) (node (lf 1433647) (lf 7896107270340352737310) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 909815645750247450) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132188794928) (lf 6272631652368769122316) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849072136) (lf 7379472327789397770256) (lf 135251876954162) (lf 82209907429036952849072136)) (node (lf 101716973740181) (lf 9372080991117006307372) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158341) (lf 945853789087875122) (lf 64327135158341) (lf 64327135158341)) (node (lf 1702429936633724986) (lf 7748371179367729233934) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7969714099905612644488) (lf 9371702677753190219800) (lf 9002920932959310135346) (lf 7969714099905612644488)) (node (lf 32439015923739) (lf 9372063014101892137072) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 5682263782215928414216) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 1107975678219026452) (lf 3277079) (lf 3277079))) (node (node (lf 125906229469349) (lf 900815587817930780) (lf 16509780076) (lf 125906229469349)) (node (lf 1564861) (lf 725164211931660302) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 7748434226463977652232) (lf 14967070935) (lf 14967070935)) (node (lf 3178821) (lf 11141300246) (lf 3178821) (lf 3178821)))) (node (node (node (lf 15944059559941) (lf 3391869) (lf 135251071631396) (lf 15944059559941)) (node (lf 1450033) (lf 7379508369780556333096) (lf 1450033) (lf 1450033)) (node (lf 990906280989769868) (lf 882795697723179044) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1675405039931916340) (lf 135251071434764) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 46731190542357) (lf 7527172381168909221904) (lf 2015398) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 8043618185729653817398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206611) (lf 111061479817290) (lf 134705007206611) (lf 134705007206611)) (node (lf 1720445434923302974) (lf 801718806245687310) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 119859250970779) (lf 9371729699350954491928) (lf 1098976173801504818) (lf 119859250970779)) (node (lf 855787295844155546) (lf 91268592967688) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 67626072694811) (lf 6272568599774962565128) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490077) (lf 1107978976753958932) (lf 3490077) (lf 3490077))) (node (node (lf 97318121824421) (lf 1135009369000722460) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 135249460731918) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 909801899707416584) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260747) (lf 801723205231722518) (lf 3260747) (lf 3260747)))) (node (node (node (lf 112161729937549) (lf 7895891089861657165840) (lf 7748542328248197529636) (lf 112161729937549)) (node (lf 11879686289) (lf 9372080988917983051816) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 97867676262450) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040562678857908) (lf 882782500966400012) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47832447049751) (lf 900803493189877784) (lf 9002893906963499352106) (lf 47832447049751)) (node (lf 135802505322663) (lf 9371846811632964010042) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401623) (lf 134151224066156) (lf 5973401623) (lf 5973401623)) (node (lf 3219847) (lf 16509943822) (lf 3219847) (lf 3219847))) (node (node (lf 52228882882575) (lf 8043681219631762702360) (lf 1108019661906018372) (lf 52228882882575)) (node (lf 12685058221) (lf 1157506477490077708) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253801626) (lf 9002704737087451774984) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 909808495837659156) (lf 3195179) (lf 3195179))) (node (node (lf 163831125229611) (lf 6641584558137745408030) (lf 163831125229611) (lf 163831125229611)) (node (lf 712777) (lf 909815645347594260) (lf 712777) (lf 712777)) (node (lf 1925349) (lf 6051171644292049518604) (lf 1925349) (lf 1925349)) (node (lf 3424597) (lf 6567779565245240213530) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1368207) (lf 3342701) (lf 9002776804577094483994) (lf 1368207)) (node (lf 97318390292621) (lf 8043600158137004769310) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416455883) (lf 1098966829831716886) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114734767) (lf 82472767504396) (lf 17114734767) (lf 17114734767))) (node (node (lf 927837191354318991) (lf 7600770206279531741200) (lf 801734203300790314) (lf 927837191354318991)) (node (lf 1482805) (lf 7527172396562072010796) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 945849391041364010) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554745) (lf 6051207674188580175886) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054144109948558278664) (lf 9371657641756916432920) (lf 1098971775754993706) (lf 84628054144109948558278664)) (node (lf 12416622745) (lf 9372062994310682837068) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 6051171642093026263048) (lf 5973401625) (lf 5973401625)) (node (lf 3211535) (lf 84672327663636) (lf 3211535) (lf 3211535))) (node (node (lf 1319071) (lf 963857187447488540) (lf 1098993765584830546) (lf 1319071)) (node (lf 17114325175) (lf 1157540562351046668) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 135251071401992) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 6272631657866327261206) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10268844169) (lf 3424633) (lf 1098962979259252762) (lf 10268844169)) (node (lf 97318524510375) (lf 9298077834343338311710) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344237589254090412032012) (lf 17248239642) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662547) (lf 7748371178268217606156) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059469) (lf 8043555114444149587984) (lf 13154697284) (lf 114908697059469)) (node (lf 99517816152213) (lf 9150485876150976970798) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045637) (lf 141299190546482) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732019261) (lf 1107975677816373262) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269787) (lf 7379472332187444281368) (lf 945853785531105330) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 2105377) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711884953) (lf 6567707497755597504520) (lf 16711884953) (lf 16711884953)) (node (lf 3473689) (lf 882796796362391572) (lf 3473689) (lf 3473689))) (node (node (lf 125356406538405) (lf 837769590141796380) (lf 125356406538405) (lf 125356406538405)) (node (lf 2105535) (lf 801729253887852558) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 1107983373995229192) (lf 14967038159) (lf 14967038159)) (node (lf 3293509) (lf 7748398205363540017174) (lf 3293509) (lf 3293509)))) (node (node (node (lf 42334217707533) (lf 3359103) (lf 93469494558756) (lf 42334217707533)) (node (lf 7583703087) (lf 8043600163634562908200) (lf 7583703087) (lf 7583703087)) (node (lf 6375989323) (lf 909817293339967524) (lf 6375989323) (lf 6375989323)) (node (lf 139104933028053) (lf 93467883945996) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981059645284720644) (lf 9150503874056812068880) (lf 7231925411090868355114) (lf 10182981059645284720644)) (node (lf 31339772796951) (lf 9371900852629469298742) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470319253) (lf 17248698450) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105473) (lf 9002893891570336563214) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 7379517368183718068248) (lf 115461874925636) (lf 85835946946058649289785356)) (node (lf 4094124085) (lf 882794046778015752) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 675614718144200712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440927) (lf 97866467393556) (lf 3440927) (lf 3440927))) (node (node (lf 101716168319113) (lf 1144024264971190300) (lf 101716168319113) (lf 101716168319113)) (node (lf 1459212463588810756) (lf 693635715132768276) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105567) (lf 1108000966181535752) (lf 2105567) (lf 2105567)) (node (lf 3457357) (lf 882787998524538902) (lf 3457357) (lf 3457357)))) (node (node (node (lf 43433863553039) (lf 783705503086903312) (lf 1107996570014007332) (lf 43433863553039)) (node (lf 16174686353) (lf 6862999537914772619308) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 1359905) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672183) (lf 9002956940865608237068) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252047979033116695) (lf 981868287690506264) (lf 111062083518506) (lf 1252047979033116695)) (node (lf 9076653869361651826838) (lf 9298086856935755857978) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617996333166656897046) (lf 5460866824533992112136) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3293443) (lf 78073513738254) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550765582) (lf 8043699234030272217112) (lf 945866979670638666) (lf 86441664369572614550765582)) (node (lf 4228341815) (lf 693631317086257164) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 6272631650169745866760) (lf 6241869909) (lf 6241869909)) (node (lf 3326251) (lf 945837292856688660) (lf 3326251) (lf 3326251))) (node (node (lf 128654538801323) (lf 7600815249972386922526) (lf 128654538801323) (lf 128654538801323)) (node (lf 5973286981) (lf 17248190484) (lf 5973286981) (lf 5973286981)) (node (lf 16443547845) (lf 5682263784414951669772) (lf 16443547845) (lf 16443547845)) (node (lf 3539287) (lf 90170288537626) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p37615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191484e47d3885e0014004800718be0b7407c87350dee1f4c7bd8c610836150c2aa8f3920ea48a48444c61a09a318462e926898bf0a7414c83491e7231bc638905898a7498c7b94a039e9e11247a641ef81de0014003802503de17e43228f93213a0afc07280eb037e27fe19192368ab71d24147c8210ef507be147816b004e01e42ad8a031e8204fc07780270052028400381ef05ba03e439a86f70e8a1ddc3e9814f06560a6c62f8315040a0ddc0f9904718a2314c176818b13fe0f520f7c0a1053a0cac0a787490dfa1dec3eb8c5f0656001c10281ef20cd416615b83d49407156c147816b004e01e45018f4180fe491a501c0ef004e02840028a0305ba03e439a86f70e8a1ddc3e9814f06560a6c18a82bb057e317c102822703e63cec1768bec940704fc01480a1000a0a7414c832b24b20afc15a814f0e921bf43bd87d71406317e917807694070dc41958205044e06cc0f789f5072a2fb24ffc26d04ea27d22adc55b051e05ac09f80ef004e00a405080790012001c0378071040a3d0482c906d18ae412c62f81f300fe499c17681c70316280c20f89fe9e83001c224908098bf001400387770ef61bdc37e87350e9203e40a782dd0656484a2adc28f02d601e409f80ef0056009c01480a1000a0024012806f00e208a41138c5f1e820b7407c87350dee1d140a7832b05360c5415f8bf51e7e2fcc932428f81de00140038025051e15542ad85f90c8e42247c190d1057e06fc07280eb03b248de29c92548ab70a3c2aa855b00fe05142a1816b027e01e491b5239857e03925f6cbeb17da0f5291bc0a1000a0024003806f00e20814217923724ae48e487d52578832472e8e581f4a46f0284038842f00de03bc0138029000a009492b82dd01f248dc39a5257853a0a6492c925a851f156c11b80ef014200140048007004a4974038828f21023dee2249074851f48f42fc8f7b051e495a91ed0cb089243127bdcf7b089243147b98ccf24793dee8658f7b19b648f60e582bf03b2039491e80eaa4d30b94932525d8ab605140b5802701420024003806f00e2081492e926705ba03e439a86f70eee49a40fa9058a4d311240fa905aa4cf08dc14e837324d2499c8255269846e11248269267845a09d40e5525d814201bc1028071028a05ac09f80ef0056009c0148079000a00240128229044e317c16e80f90e6a1bdc3bb8f4103ea43ea7a0c44924ba0c5415f8f4117f22fdc932c2ed07a949763018449037e498c0e3831701ca03ac63d923c98bf0a7414c8c5f24b20afc0d982b5089227f44808bf324b9498e2248f7aa4c3075c1ea525f8342497629e813aa4b70ad492e81b3095e12c4480852d24ab068409d455b8b0a05140b580270156067405080050012001c0378071040a49540f787770dee1c7c39a808901f603e416e85a308ba150c92d84610ab5497615f8f82a4b7112421685fb05323dcc15f90748ab7156c62f86452329317e92d82988ab7317c2ad525b857e3dea92ac42f001243ec2249254a4b3067c1cb818aa4ab0014003925524b2118404484190e3e212c3e952598bf617dc851905b1e9e0afc14c9257838e06fa92ac543220e155492a8647221949562fe86032471494e20d92518faa1fb2927c14f0d6a1d2c926c80710a1492e07c87350dee1e4c14552498c1617f2923c41d244a1f4c19586f7053a1cd416e80f8a48b17e43228bad1c2a391c15f80eb01ca06fc29c83230275490e1b7922aa483180c91fc6090bf948f629c813aa47720e439044f98c1610b227ac4f909ea175a91cd05d24523caa91bc6f70fa6106291ac4dd095948ce303842ca1eb190c914443f882e10fa838d0f5044641c4224907aa46320a43aa522f885e106a36bc6e10b5e1b5a916c6e10dad48ae3718591076a059c3d5922190b21d42880c6e70c6a0ed441388290f5d43d6880844921e9185691086e30dce1852906d20d0fa148a626e84aea44f190c2585225829e1d2437e92238fae1072910d2210b22059c3a887550e0e1c2c41187df0c6a10fc30b52218c3218542c7843f0c6a1f7442c8822a43f1fb4426c8391099487621780708ab713ec27b855b0bae2004430880aa437088c03752198c8a17f290bc6450531485616780ea8ff721843fd47f189461fc432c87011069484e14a829d0c8a427415f8f92a423212440c520f8eea483637988190c31482e16781c08bab1e743cf87070e121eac3a983b50baa059a39bc8210e6d1f1640387c4a413475420e5207a40207da37cc6f9000148168e987468e0b1c143bf52038e0a1f02900c77d0dff000438086fea3ff10748e581f6a3fb05ac0a780890e8a47ee425871e8f871f0c42587ea8fab20e43ea51f9802a06c28fbc7050ed947d622483f0a3e71d9c3ba51f1a38a1fa28f7c15d001601aa8e0c001238206c2397c8490e5d47b60ae814ca3cb0a248f284a2a3d7201c3f851e990421fba8f3c4a5051647963f888070f31478e0ae800b01c147863c8876790921d9a8efc2a905111c5e4248716a3bb137407551db8dda1bac26f866ca3b320843cb51d78836475600087d523a720e437c51d1808603328e7c0150359473637686eb058219ba8e5c77d2393201c3ec51c78fa2471642487b6a38706bc00091c18ece212437851bf802206c28dec84b0f851de641c8778a3771bbc374824b0c5546e624182690c69) (ReplayFast.packedGroup 6 0x48de5c8833717192e4e72583371c992e3e5c98337171d48d6917923516ee38045b98e030576498291ac90301ce0afc15e8b89170a38ec1ea83e304fa243c48c86111c8548be0728e091c0248ae30181c0a16309d4858921301ca2ddc7008b7304420f52909c27506ee06cc5c48b8507a942c682c827506ee06cc115505981ca385a65ac3730535156e07792550ab6145c29c853d0a7e14cc5068a37146a28e41b5858b0dca32760b387510ea61c1c384880d0fee13d42634c7186ce4162265c36714e2244c2c581670ea61c243fb84cb0c96194c40c891c92a70f8c274494b98de31c41ea4777834249542f683d483df05ac09f80ef0056009c01480a100f20014003802503de01bc03882230eee0ee45f4894b12020c740728f3892970f2c18f832313fa14f42488137140603aa3bbc0a100de088c10f833f0eee07a4480477780de088c10f92550a7a07a44fe455b8342327409a433f827e01e40cf894b031507be0f7816b027e03bc01380290152067403c80050006001c19f830107720f045f483510e660d8c8368901063a0c5c483905912110cfe19f81ef02d604fc077802b004e00a40508079000a002400380250ab60ef43bb894b121a04fc4a9890b028a245c03885f909221654206841107c647d42ed857692a70edc1ac494b827e252c0a289528eef17e409a92550bb614e429e818d01d627f41f7806f036641d22adc13f01de2fa465a8901121a42c4037813f0ab609d43bb82291e5a0cdc79550b181ce039432e8535214629ac03b50a3836641c61bb82d2996b068409a8c9d00dd0cfe0f7816b027e03bc01380290152067403c80050006001c19f8cb507720f045f483510e6641b4480831d062e0394483890905063cb2836c36306020c7c191831913ee27e482cc28306fe41362ea82ae996b0cfc0f7816b027e03bc0158027014200140038025196a3cb4795833700de01e47bd855a996b0cfc0b580ef0056009c01480a1004a01bc09f8079196a3dee1db8f41877608b265acbe9193a240413a81e8993b068492a85ed0a7214f407589fd18eb0ddc13a83d48ab72fa438f83730ab50cfe050833f00dd314e0b387530eae1c2438687f710ba13343618523123a198448d4bf18c0611424c2c1a10269254e1de8079031a0e842ed85bd0b8e49544a9807f13092fa60cf818a94e314d4535c49114070f8c209494b877a01e40c683970742176c2e39255123f25ac03f894a8e3f0d4438f818b0ab7242c92f8a22867f07bc0b5813f01de00ac013802900f200140128229067e156c1dc83cb06a2062c399891f03b224044fe853d026d1cce4fd83231215156e19f8227045205ac09f80ef004e00a403c80250ab606cc5388c53026a24040c683970b7a249c0a289308ab700142ad833f03de05ac07787331ea20cdc7af491f9e7a0cdc79d477797da0cdc5f78bf107a91cce114813f004e02a40ce8079000a000c012873306fa0ef409a87771406242c487890707260e642c783671212247c0b383030dc2297e3ab83b50e1a1ec2501c3bd031a0e5c2de85c712d225c420b896a8eef009403c8027027e08a439983bd026a00140048f73027e00ac0138079004a11343bb835912151dde1de818d072e176c20889668e670d4438f818b026a242a38fc19f0342242a380cbe717d20f5219fc55b082a089c114816b027e03bc01580270052028403c802500e21c0462f833f03661ddc629470187720f2c162818b01ca03ac1918599037e27f4301849108a10cfe0508071085e009403c8029004e00ac077813f02d607bc1148f41028a0d8c2ad8227040a02a40ce80050006317c16781b31406314c1be83bf10321ccc19f841b0fb21c043be871f03e520662ce86ce8e6729c40778a5f103248ac16f873313f1206649a925f14d50cfe1b180050006439c19f87a508361c443e8874f0de6059c40c85910c31314e538818b07aa24042f6925494e3067c0d08900940707bc856833721711cce2de818c8c2b31cc63a83d48ab708140f7816b014200140048c530c2a1ccc0388a030892156c7ac47339e9e3d6c2adc337029e156c0fa4615804a01e40148027005603bc09f816b03de08a47a082270e6618548268c5f193a06cc3bbc39d1ef51cce0508071089200240f7802500f200a4013802b01de04fc0b582291e8243ec37bc337225d185601280790052009c01580ef027e05ac1148f410012416430a83b907960b1463081d90316180c4fb89f90506448a30ac02500f200a4013802b01de04fc0b582291e8202840388c5f036641641b1816b004e02a4055819d00121bdc30a90ee8def08140b586f70e3f08dc0e546f7804e07cc3bb86f70e3e1cd404483f901f5185610280050012000c003907114e203ec39986f310321852538c4f109f648d487e4a5f94e2297c16f922a993b327419b8cb519660f5264ecc9b193a0f5282cd0a3066e42c27a0d0591e820ee41e582c50316039419189faa0b30d4492c83b918be06cc7bdc9fd24be2402629c0a100e23dec629504d858a3e4e18c80e498a700140048c529ef702840388145045207bc0b5813f01de00ac013802900f200240128359247a3d040ec83b90796062c4fd4f4198be06cc493925f14c5318616281d9037d317e072923701d51f4e50a925f120907be0b58027014207bc0378071043e089411180070fa6)) (q (ReplayFast.packedGroup 6 0xdf41b08a6314d229744d283630dca0c1c1d7ca5f02bd0d8607583bb06fa0ebc4db89c113be27744e486e1060e07a40d989ad06c207b41da82190f5621643c043af87760edc1d7815f0ea21d4c3aa87070e121c2c40687f70f0a07a40d982cf0ab6162c26384cd154219a410c81ed0d9e2afc3268ac08cd32a8c3348aa495432bb457986698dca13d22adcaa115d62af40f68218875f0edc1d7836306de2bac5798af50b16156c32586ca83df168471c418b8052009c0b581ef031601e4077813f07722fa433488ec8bab0dfc2ea523183f2071412a46698646264a0c5c1ef02d604fc0158027004a19a40c588eca16312442388449081941b60e281e69c73146424f85d7098e31664068c5390b21fd2409c70d1026175a5c4c559244927ee245841093eb06cc0f447e18c0207023c3c58d0c26086c2208787102a1f824f9c30313330ed491689898f52255e430885e8e8b1d1439ac84b0e69062e0128027005604fc0b581ef0cd203bc03c819f031606341d085db0bba171c40c8913929a01fc4b94903a11215548404819804a10422eac35f06060a0c1da85d5055d1f7e4ab807f13111e0e4a4807f12c51cce4a3807f12b51c7e479807f11f519a60778079034249542ed853d031a26622eac79d10b21eaa2adc6e5099a1fd4265c707067f20f434b41ef82d604fc0778027005202a40ce8079000a000c00381ef06020ee41e08be9067e240418e8317120e24241b38c710e660d541ab828103d60abc3cf85d50e120e1c3c18905043207e4481433f87820ee4180831f06460c6483689fb13f227dc1aa835706ce0a040f582af0f3e175438483870f0627d410c81f913e507be0f7816b027e03bc0158027005202a4055819d014201e400280090006001c012833f0ab6240448684cb0e3e2ddc7048e0116ea2dcc701860303ae1f7c1ea8b89120e06cc481836b0cd2244c1f8858b02ce1d5438587850432086c0f5833d1032242c16083588cd30dac1f1890f0b1e059c3aa870b0f0a086c309891d0cd21b225c4c37d06ce2e24489858b02ce1d4438387ab076a0c0c186890912360bdc29d86a497130d9c1be853507c6243c2c781670ea21c1c3d583b506060c34484891b05ee1a923efc7df03820aec1b88e070676242a3efc3730442242c19e8e048e3f243400280090006009438f80e70a6a1f7c207471f800a00240018007004a039438f82bd06e20b2c485833b1c711c7e9098903121a1c7c16182bf01ce2e245c98e3a946b128c48cc14f0fda1d1e41c87468997009401380ef067e05ac015800300120014050819d015600a40f7855b120224641dd84cb03d202840ce816b01de0cfc2ad8c52899700940018009000a02840ce80ab004e00a4480802b121a28d41dd81e9004e241c1b383bf076e0df409f80a9033a028400280090006001c90d806f09963d3419e890b07260d64484828106064132265c027005224040da802b121a04fc0ce80050012000c0128c5907e247d4265844f093a155c2bc891698b30284013802b121a00945388070946b039c29a87df00e2124420547df877e0eec1db84e509ce1f7c365836f123924660128027067e00ac4868029120202840028009000e28d46298c591e5e42c448c4c5998b242c61bb806e98b3316413a806e98b3316464e80e698b3316462b83d4993b0f8c0384c53940e24025c7c33b21bd28d60138029120202840028009000e28d40728f2f123201bc1128373141a3caa48ccbe317ca0f5413a827d00ee240c48c844f1e6a1b345c74a35a43601bc13a822901ca04fc5f68357141b0cf4485455b81de068409a92550a7214f42ad80eb13fa0eec50681e9140f06cc03741ef82d604fc077802b004e00a4054819d00f200140048003000e00940f78a3507722fa45038901063a039470081d91c05281e1e683cb07920f04077831f06460c64193906d13f627f450289f70a7a04dc0758c53037638ec27284e71c8a193c3678a0698a732741158c531c6932760df86030462393c629c1f90395206624888190c7624645c7c60f12391f7e27283e309ce243c2c781670eaa1c2c3ef84410d9e247430689191473125c31d4a35804a001c0018009000a067405580a90052009c01581ef01de0cfc5c783bf076e05ac506890d146a240c917836b147232745ba82d50c9642c4489858b18a542c64818a710cd2243c48e86131c21327691780e7193a38ec82cc4e705a5327629a8903059e103c5c9c36b09ca0f8c487858f02ce1d5438587850436184c367891c9473392415f8e16946b009c01280ef067e05ac014800700060024002819d015600ac0f780a9171e28344808a350366392251ac025004e03bc19f816b000e000c0048005033a02ac014802b03de02a45c79059141b0ef4077813524aa145c29c853d0a7e14cc07589fd146e28d451c858b0dca2e4c506836b19392e4e1dd83b7036608d25c7c16b00f22e3a38fc36b121a1c7c0f582190f0a1c2c3aa81670b16163c2c88913121e24741f186eb1c762e549308e4e971f03bc2ad8901121a42c4481836b245e48d45c78b771c02381c5b98e0303ae0f541b883791216247419b85910432059c9188784971f0dac48680e70a6a2e3c0f582190f0a1c2c3aa81670b1e29ac4874b8f8e3e0dc4165923d12151c7e09f871f171e2e4c91b83d503ae48f671b83371c71) (q (ReplayFast.packedGroup 6 0x113c4bb84108f07000c0028135031603940508dff0012327478c4361877e0eec1be819d0e3e1ccc1b3815f0ea21c1c3d583b506060c343c189870d4a0bdc0f34341826a07bc0c5802b004e067400280090006001c1a0890d11ee01ec0ba817700fa25344b9826f12f6262449f81b3184e0d824c4c36b02be1d3c388885f0c4e48b44be497b81ca2f7478a8be11e3237fc30183d5103308a40e04341826a062c05080050012000c0038025068220644bd4983891611c240cc0a101ce20645be8b811c460b2c1ea81d71c492526484807b129120664c18819184d260e1b08a7100ed25ee5ee8be11bfe31d403749779e36176c297891313063c72499c07d12a1206661a81b307c601da1b0c1b3184a31d21a0c0e517ba3c545f08dff00de09d411483d4826b07bc0c580ef0056028403c80050012000c0038025034204d492a85db0bd614e429e853f0a6620641b083bb068224cc0aa8153072625dc4bd83ef0c0607a24bdc68d1ce925de0388935883e11c2499c91f125b0e540a949138aee12aa1a0c3bb03d203bc050834086c3009407792550a7a14e42f685eb0bc6068409a81ef031600ac05080090006001c1b080eb18ea01bc489826f123e05540048003000e24b471d83eb083e115a496c0090006075c0db83ef1c9d244e0d0813524aa14e4075892d0eed0d8692a853d0a7217b40d0813501420d8240cc0ef0142244c40c83bb0732054c0f492550a7a14e40d081350683317c50383409033495429c85ed034204d440c80eb18ea01bc31381a1026a495429c80eb0a6614fc2f685db02a60dc436e8623126a1a2c1468932926b4914499c1ff06a5244e07792550a7a14e40d081350142247c13783a30eee244c075892d86e2054a48fc91f00fe01f450a491f946601ec55d491381de206692a853d0a7217b40d0813506c303ac63a806f0683388c71581b707dd07be0c58027005202a405580050012000c003836103de0d021c5c989076907be0778079033e0ee40c985c90b8616f42ec859f079a0f040ce838b11de24dc498892f0dc216140f78161125a1d3c3a887110e0e200440685d709ea14742af89330d52277449a438b81de01e40cf83b9032617242e385bd17d20c04050831d062e0c94550838b063a0f241dc815924621b3a1c5c19d0fbe1c7c399878306ce0e2c4e4904c8f4b1a3434486430a190d0640c83a507420e741cb83bf06fa0d840cf818b0056009c01480a9033a00140018913125223bc49b8927124a2484370836300fe057c495874f0ea2171c24587110e0e1e943d583b5060e0b7c49983410a761abc35585f51262165c49a491390320e941ce8397077e0edc1be8361033e062c077802b004e02a40ce8079000a000c0128aa30cc2244c2e3891f0319244e1d283a1073a0e5c1df83bb06fa244a330c8f712fa259c4af86e106c6057c3a787510e221c1c3d287ab076a0c1c16f897906821abc355897712f619842cb86ca923f2af429a80a1000a00240018007004a039c0ac848b08e22bac20f8e0914ba3802489c19d01421e0c48987df123e1c7c370836302be27243a887070f560ed4183898703d206cc037853b0d4e0b3c1608e06930f261c03f8954954720641d283a1073a0e5c1b0802b004e02a40ce8079000a000c0038aa31382171c56049c1938225f2560c0ef033e06345608abc95d742c40384ac18a6a03b424580a1000a0024001800702b21b3c2388abf883e01c47008e09036a0fc255ec02513f52a9623886070c552a8e0ce8783123e1c7c3998a5f860631c24f9c2fb05fe26de322829a928726dc14d8645038e0bfa40cc0ef00f2067c0c985c90b8616f42ef85d90b3e0d840c58027005202ac0ce80050012000c40c894311de24dc498892f0dc216140f78161125a1d3c3a887110e0e200440685d709ea14742af89330d5e1aa43328927126a0dc43654943804a009c01580ef06c220644a1807917d2067c4f9819294bb06dc1f8498389f611844c149c9833a1f7c38f878302be0e2c16f8a5e928701e40cf81930b8e177c2ee85db06e20f541378411122524e649c807f128520660778079033e064c2e485c30b7a167c1b0818b004e00a4055819d000a0024001800713922a8440c892311de24cc498892f06ce2972550c6e10dca263a531c339051529762c2815f14b714742ad4a558e1e205a40cc0070006002400280a106c201e40778be9033e064c2ef881913e716f40ac49c981de01e40cf81930b92170c2de85df0bb2167c0ce89c9124623bc49b8931125e0d9c0af86e10b0a1d3c3a881ef0e221c1c4968801101a13d42af86af0d52249c49a837513bb197c36549c980f2067c0c985bd0bbe2fa4050881902b1270637085d4936f070c17d45d592be25642ea89669033067c367827506e60f52367c06f245d0d860cf8169031603bc0158029015202ac0ce8079000a00240018007004a0d8418083b9063e0c8c18c832717d2064c2ed85dd0b7a172401489b7031600ac01380a9033a001400181590656206452b89a506ce1b3c0af49b78dc21b9453a4785871627ca367c005000e1d443a987070e121eac3cf83b50d9e0abc170924a8d9f296c1c58a548cd31c2441f457f82c2156e2eb875110b220321b0c19f01de04d492a85170bb6178c2f685390a7a14fc2998193072e0e741d083a506c107be2bf81ee86c3) (ReplayFast.packedGroup 6 0xf82497c63f0bf91d0e3878742925b007492a49298c8e0a72493c5ed07a60f34492c139003204f2491c5f90539246e30086412399241e25287ef80021fbc41086fa8e2721243894905855a46fa480c553094523ee304862891ef1bbc37485f70c5123ce37485c50be923be1c38303076923b613a81b303c1217e372851d0b42175a3f0c3b50d3219a43d647df8ab6059a0f2c1e703ca09d43f047d38bbe1ba455247a5877e177c0c847838c8a0a72369c5d718b213322eac5d70baa1b4a330c5d7245a17564ab880a87171e7415943618e22217c916434184de070c0f342af87161b5a0f7c4e701d1062e1cd8942826b244c2b9402983de062c0158027005202a40ce8005000604d418082af068224a44fe89a5063e0c9c0ba8a570baa29a21a0c301063a0c8c1928959121a23dc3308978855f04d418081ef031603bc0138029015206740028003000e00941a082af120223bc03d817500fa24844958361075e0d9c49183150642249407b8627125e14bc2df87a50a250d863708627126d0abe180819d0a7a0c7c18c8327055e05d403e89fb06c11b3e30181be86c3296453785d5134d0abe4c989f7140a27e41b386e502be1d443a987070e121eac3cf83b505c20aba1a0c135079a0f2c1e483b9060207bc0c580270152067403c80050012000c003831d062e0c8c192834106c21b3c3c18e091c02180c0ec81c104aa07e40ab87df0fa51e0e1918317063a0f341e5819d014201e403780710f06486c0fc8f2f02ae1f4c1f287df80fa25ac3ef478387920f041dc825503b208b2367c19d12921b3c03d838711da241c2ea891a8d9f2414479894712aa19860ba85d586ce1b941d7457f80fe01f448243619e2a076478b4341826a0ac6191831d01c904d60f7818b01de00ac0138029015606740028003004a04d4158892913fa269492a81770a2e14e429f8a6714d2162c372857e856304d40f7818b01de009c014819d014201e400280090006001c012925f120223bc03d817502ee01f4490892b05620d041b08b771c1238045b98603037e06f44b5837704da055c1ca83d486c3001c0018009000a0094077925f120223bc4958341091601c41b083bd077e0e541cd8157124a16e42ca80f70bea14bc497436180de09b403886cf02a50d065ee8f1517c23c645ef8603037e06f44b5826d06ee0d02158c0ef24be23bc158836101ce14d4245890101de055401181c9081616e449284dd01ee1434497436196fa2e047118e2b16fe180c0df81bd12d60b2c136834192620f542c283a3072a058449b89270e9e1abc388885f0da50ac6077925f127104d60f7818b0056009c054819d014201e40028003000e04d41a082b1121a23dc03d817502ee01f44a689730cc20d845bb8b751c022dcc2ea83b71265175613789890f060f5449f822106e609540e185d48cc323dc07283610f060edc1df83a3072a0e6c33047839312484c49f436184de01bc0a9839524610ac61a081ef014201e400280090006001c15888fb077a0efc3c189771c1238040db836112d605521b0c1ef068223ec09a80ef0056009c012892d06c125de1db806f03660b441a5815291f70094013802b01de07bc09a897706c20ac400387830006001405088fb00de0714701436186c20df247dc27511f525de3c182b1068207bc0508079000a0024001800712ee09d40378e0103ae380a4bbc8fb00de2ddc7048e0116e606dc1ea837102ae25ae24585b90e66260c2fa841f0a6a0fc247dc1b306ee1c7a3c1c13503de00ac013802511f600943c149638dde28e247dc0ef06c20df447d80e692b72e545cc83d492a3177c2f083d492130f8c2cc845291f7122c4bb47df91f6256c4b58a5f12c51f4e47689091216297c483463b8dde18ea367c42f040a0014004800706560dcc38f921b17da495c36783d517f211245fa46cf97e611245fb436180fe01f43e942b1826a0d040f7818b004e02a400280090006001c01282b1125a0efc1de80e5014201e40aa81530d9e0e641b0848b0b7211c42b38abf0a6a17d21b0c3610dc21f7a158c135068207bc0c58027000a00240018007004a0ac43c1c26f20d91cce2c9859507e10ac607280a102aa054c367837304ea1c7c1588b7716e60f5238fcbe517c60f52158c079014201c438f837324360ac238fc4910b7224d2158c19d0e3e1ccc1b3815f0ea61c243cf82b105020d4a158c2af05620c3432589870dda14ec353437d922201ec4a8436186fa067438f873306c20d9c0af853b0ea2261c383830d0f560ed21a0c13503de062c0158027015206740028003000e0d041be83b7077e1e0c486807b129a24ce1d18395073619844e04783831602840028003000e1e0c4998f15140e37fa499c78306820efc1de8135031602840048003000e009407385351266122c49c8e231c560b3c27286a70bea17142df897b0d1a38c24bdce3105ee389249cc48b01ce14d464e840a926704d4073878306820eec0f7818b004e02a400280090006001c012897b1c4638ac0d982cf20da0efc1db819d0e3e24e45c9807b126525ee07380a1193a281c7fc4783804a04d40c58079000a0024001800701ca3c5478c8dff0c061e0c245897b23ea260c4e4c5db082125ee245802512ef14d42084783804a062c0028007026a039478a80031bfe002478c8603004e1e0c1f891f50922)))) (q (q (ReplayFast.packedGroup 6 0x102c3748b15131e24cc53a49438dde1ba44c68a73162624ce01a8b68924b006c00c83cd077e0bec0b985ed0bbe143400b83d303260e2c3ce86ef0dd218345978a4d01ee306248dc79d046a23b6306861315652346273897890470f8449881ae8f3b006c646472d802e032a307c70f0e590e2e307879d078e0f4411a85f107a601c4642801b07151f3e0f4801b03c51e7637486eb16421bbc3ce8b1c8c1f1ba43758b210dde2c74307879d930e2aaa307c60f04461e7448d8cbb19461ba41e383bf19ea0d4c19c8af88f3b1ba43758b2119da1e7467547c98dd21bbc31547b7803a03323d2c60923751bce2f885ed00921042307c6ed0dd22c7c3758b210dde2c74675860f15561bcc30081b919da193c56646f38dd21bac5908ceb0de633b43cec6bb19e91bce1e383d10dd21bbc58e86eb164233ac3078aab046218242fe864b0dd21bac5908ceb174606943768b1f0bda0f4c1e6863f19ea1e9435f8acd03521bcc2738bff037e0fb44f180d51302014409e46f389660c3466f86df0bda179c2758cc701a2003c1f082b30f6e1e7437987070fd220f4250851d0d351e9631f8cdf0dd20b3c5ff865d12f22c6425c8cc68cef24c40d646718ea2216439d46378e16209a1c5c01f01990996295893884371a6c201884303ab20a43e541a98cee17e43384179803e0f441e6801703cd05ce37786ed0dd61ba436f85ed0bce2b9c5718ae511da2b6c24185270f4a06a40b9896503360c4c0ea8a9504ca183c31b88250e121cf43e48179024a0e2c201417982f20154374817312ca23b456d85f107a60f440128031019e23420bcc6e90dde2b8c4768adb09061bb457286eb15ce075454a860f0dbe099431b88270e1620443d788250e121cf441187070f021d440d48cf90c9e2b1c1b6817312ca0c4c0cd8527079a0f1c10d81a505b603440908179138d075637486ef15c61bac57381d512a90e2e1eb80d109dd075637486ed15ca05cc4b28313033623b456d85270dde2b8c241838b03aa015403689c711a209ac4a187250e4e1ca438387090e161d4439e87af102205e409141d587161ba43768ae50dd62b9c492864f158e05cc4b283130dde2b8c4768adb0a4e120c2f885e707a20f1c22d823507ae06940d9840314c21f3c13481d50ee71c3c3b949258dd21bb4572817312ca0c4c0d486ef15c623b456d852709061bac57386df0be2179c67c869b0c1a210c56e870b0f960e2c201892507ae116a1c5c6e902e625944768adb004a00c449988d082e71e9437486ed15ca23b456d85270dd62b9c36f83d1078e26244c9892701a2038c56389c706d20c3434d8173107a08d438381a50715264e3d286e90dda2b943758ae70c9e2b1c071892693131ba43778ae30dd62b9c54a89878c1e33aa492c6e90dda2b9418989c702e7015437486ef15c61bb457288ed15b6149c3758ae70dbe24e40b9860d11a201b456e41a98c961e9425986e90dde2b8c3768ae511da2b6c29386eb15ce17c42f38ceb0c1e183454a8add124a116c02a806d11a2271c0b9831106260c345308965158e06cc07181a8924b1ba43778ae30dd62b9c3768ae511da2b6c675860d15ba183c54a864b0f4a149c2f683d3079a139c4c3805500da23444e38173062624924c3c6e90dde2b8c5ff86eb15ce33ac3078a950bda0f4c1e883cd078e08d44e38987124b24944b24987834a1ba43778ae30dda2b944768adb0a4e1b7c18980d50d362b1c42181b30e1629843b88269006a07523d2c6e90dda2b9447686eb15ce2b7c32687a513070fbc2ff8cec8f4b1ba456f85e70be21ba43758ae70dde2b8c4768adb12f62b7422d80550dda2b941e883cd19d6183c54a806d11a2271c3d2831106260c345308965158e06cc02281e892f718341ec8cca92f317fc1f848ed91da00944bbc5f10bda10424b9c5f107a60f440668959811a023c317494780120f720b9c6eb0dd22b9c1b785910dde2b8c243826b033a1bb457286df07a605ca3d2c6eb0dd22b9c1b785910dde2b8c243826b033a1bb457286df07a6193429181738d3620f441f87070e121d44393880f02ca02d42eb813f02e601e43d28a2082f303bc37586e915ce1b7c2ef83d3077e16441b785d702ca0ed40bc813f031e2882476c6e90dda2b943778ae30dd62b9c2f885ed0bce0f4c1e68ceb0c1e183454a8add11da25dc4ac845b00aa01b446889c7033a09ac2c8836f12861c94383875102ca059c06889470a5625944b98019027123b637486ef15c61bac573860f152a1bb457285ed079a0c44189830d12f229844b28ac711da008492a497796d21ba43768ae515be148c3758ae70c9a1b7c34d88430e161dc441f87090e4e1bbc5718ceb0c1a2b743078a950be2179c1e883c712ee250c22d823507ca069467681d50cee06cc530494380aa01b4468819d128525e6188831314c201444b2497784d209ac530804f11a125ce2f885ed0815256637486ef15c61bac57383e312ab2b744a4c60d19d5251e37486ed15ca1bbc57186eb15ce1b7c2f885ed0bce0344277864b138e1a6c49c815d107e183c3068709152a2b74393845b00da23441358943890e02e249fc3690d8924e61b785910d361b1441e893790b2215a499c5f107a60f4403680ce8edb00541f087c123ee06c20d4cc67198e2ffc008876d035124c63b587bf900e1efa3b6c76d2406) (ReplayFast.packedGroup 6 0x25660178a728feb1ba437783d3079a17b4068813d131a035456985f107a205e406788e71626250c08581b300b62aca3c3c6e90dde17c41e883d302f2033c47386eb16720dbc2c881990bce177c4c7816300ba04fc1c5845b07c62c4c19f84e709ba15d4672855716650cfe37486ef0be20f441e98179019e239c2f683cd027a2d2c018898c81531ba437785f107a20f4c0bc80cf11ce1fd43a886eb167216440cc86ed166e179c32685230152263c266805d07ae116c1c540a98dde1ba42f683d3079a034406b80a882171ba437785f107a20f4c0bc80cf11ce1bac59c836f0b2206642f683cd02ce2d0c0688031015304f44c640a78dd61ba43778b3906de06640bc86ed166e17c42f683d307a21cec0548ad3014e263429583130246048401280d7019e2c9c473802f006229cc589810b034a06cc559805b0826098c1eb83e3071612043c3410b87a20f340f440a78dd21bbc0548ad3107a1bb459b85ed07a60f441e683c7077e029c09c877701c62c9c291810b06220114539410b87a60f342f6813913ba1ba437686ef166e02ae36f869a814f20f40bc86e90dda1bbc59b86df0be20f4c1e88109165e147405388e7019e012c53983110d31029e37486ed0dde2cdc0848b2f0a3a20343ae86eb167216440cc81790dbe042c1d4830702e6249c0818127149a16b42eb817f0156029c5a1410b907a1ba437786ed166e0424597851d0dbe249c4ee869681531eac3ae873b0dd61ba43778b3906de06640bc86ed166e1b7c2f883d307a20c344ac898d067e173428e8527165e2c4c4fc8105021629340b98389076a05fc03c80cb11ce27d405449f987a20f341e383bf008e1dda4fac6ef0dd217b41e683ab04ce0294539817f00a22934082925481531ba437786ed166e0cfc2938b130a3a2cbc2e6873b12b2263418687ab0eba1bac59c836f033205e436f8b7b020a042c526817307120ed40bf8267015229cc0288b42867f1ba437686ef166e0c343758b390c9e1b7c19f49c789ce116a4acc30d033214ac06a81208ee320a43b848ed833623b23c0c6ed0dd6136c31f866c8e7b0ed409187ad06db210439e42198f5a0ed20bcc6e90dde05e44ac85f107a60f4406681e3803632120bcc6ef0dd205e400d83d1077e005c473802513ea01245898485079a078c10c825511f508660d286e90dde271c4c6819b00aa1bac59c81eb04462acc1b68263043202e43c088590e4923ee37786e90be21f4c317417993ea1bbc2f883d1079a05e40f381c50fa627d437486ef0c5e1bbc37483d1077e071447d825493eb271c4fa89f792ee250a4fac6e90dde239c5398267138e263401786ed166e0c4c295819b00aa1bac59c86df0be217b400b805313ea02e43938709107e1a5c3268409193a2c9a4fac6e90dde17c42f685df090211ec1c58b2308e2112420446f38de629ca4f1c5f10bda0f441e681e70822250a4efc6ef0dd217b42ef83cd077e144c17f8b2f01ea05ca4e3c0550dd61ba43778b390dda2cdc36f85f107a60f444e3892712fa00640838109003a034452681730d1a2cbc06689ef032e0c1c1c4851d0b5a239c2c8836f24861f7c0588b6a93bb1bac37486ef16721bb459b864d0c9e2c9c0718ad28f47211c171870f0f451e8643087a0938f0f441e683c7077e1ddc02a86ef0dd21bac59c86ed166e17b41e983cd02720344022897d007e005c5398a4d11ce0c4459f8c191796099c0ba924313dd156e0cc81430b4e156c0b249c180aa116a4d3cc210dde1ba42f685df19ca269628684fb165d264e42288150e81263e1b78166927f193c49f498987a20f344fa49878eb6202a4c0c5f107a60f4404780ca8e531cf4420880e8e171c2c394497d8bda177c1e983cd077e040492a897b802e064a4bcc643095d1d6e430875a92e7011c080925491db049433881668c231bbc37586e911da184459c466f8dda1bac32082c30cdd259649883de9267033c47349258c0206fa474c6eb0dd217c42f6840b12aa2c5a132c50d0d0d0796468864b07161bbc37686eb0dd2079459c8b3b13e211fc0cc858f04ca006400b88e914ee0c4448dc6eb0dd2177c1df83d30326293c3768b3b0dbe17c42f684091796331c60c8b1702ee0ffc2eb869b0cd2203a308c611156d23a6132879d00360f441e681e28f3b0b3c30080e5008a06fa132c1e507a20f3413282cf0c02317c0df802103cd09961c5879d00e209923cec6e90dde25ca132c6eb0dd21bbc59c85f107a60f441e380cf046a23ac55b805f0c222e9a0f2c8d10c960e2c37786ed0dd217c42f683d1079a0f1c1df81e501ce03ac16782650eee0424083840b02e624cc59b8b1512f62ca2132c38b07a20f1c01f80710f390796468838b07a20f1c13280e503ca011401f807111d218043cec2350f3a23b637786e911d923a637786e907a20f1c0df891a83cb24942f883d307a20f341e383bf0eee00740848107019a05cc2f685f10816192c37686e9079a07944998b1514ea23a449cc03316d124ce2f685f108160c1c4aa86ef0dd21b7c58989df1622183428e8938924b0f441e683c7077e006c010877684cb137c468864b07161bb437485ed0bbe0f441e683bf059e0b0c071865d124a3214010850d0d0e0bf40b981e90bda17c420586e90dbe250c3068933060e25544ef826512f925565b48401198d24ce37685ed0be2)) (q (ReplayFast.packedGroup 6 0x1d5c384870d0f3e217415986c5034a08d4396416f8152029c07786ef0dd2179c2ef83d3077e05ba085c0a9014e03bc37486ef0bce177c1e983bf021605be09f818f149a050c2bb8b3282171ba437686ef166e148c3758b390c9a02a405380ef06de16440cc81790dbe17c42f685e707a60f3419f898d027203440b187530eae1c2438687f710ba133436283d708a60e2c0f2843d175502a605380ef0dd61ba43778b3906de16443768b370bda0f4c1e6810b027e02a4012816f164e0cfc4c681e102710cfe29181990626035c142c1250ce2058a0f0c6e90dda1bbc59b816f164e148c3758b390c9a02a4085813f06de16440cc86df01a2058c0738751008a1c1c539883d06221a6a0b7c0a902161bbc374816f166615bc05381790be217b42f381e109d613a422d81e483c303bc37786e90bda177c1e983cd077e005c0c9850d149a2cbc079898d0272277427389a681531bbc374810b014e05bc599856f03c21bbc374810b027e02a459382850dde1ba41e883bf078e0f3405380ef0eee26342f883d302f2033c473802f0de502a637486ed0dde2cdc1e883bf078e0f3405380ef0eee2634189852b0be20f4c0bc80cf11ce1bac59c836f0b2206642f6864d01ae02a40b187070ea61cec38481250fee00c42668b1307ae104a142c6e90dde17c41e883d302f2033c47385ed16860174535838a83c31ba437783d1077e0f1c1e680ef0eee26342f883d302f2033c47385ed0bbe2c4c01889a516c905be05380ef0dd21bbc2ef83d3077e05bc2d185a716460784526416f8a86042c0ac8543021604fc05380ef0dde1ba42f683d3079a0a1419f813902de263406a8ad3051a0a440b980f5165e1bb437485ed0bbe1a24289433f8a86042c0aa813f082a029c37586e90dde2ce41b78591033203440b1874f0e2220042ae849d067e17ec2ef80ef077e0f4c0c986ef0dda1ba42f6897d003e2634286868713bd0cfe2ef80a701de0efc1e9810b02aa064c04c842c850b042c05380ef0bbe0f4c1e383bf06a613e40aa81e18132064a0b7c0a701de05e437786e90bda0f4c1e6813916ee07844c6410b882a029c07781790dde1ba42ef83d3077e063c526810b1666050c2d38b8102de2634078817303c203545698c4d0dd61ba43778b39078e0efc3568b0f051a0d520f0c6e90dda1bbc59b83130a561bac59c836f0b2206640bc86df0be20f4c1e881630ea21c1c39d880d024a175c01280af126505be37486ef077e177c05380ef07a6063c52685a702861bac59c836f0b2206640bc85f10bda179c1e683c7027203444ee8163188e1d3c0f28711100215843568b0f08b60d542ff866e8217029c07786e90dde05e42f885ed0bce0f4c1e6810b02de263409c89dd188e079449f845a82df042c37486ef077e177c05380ef07a6063c52686eb16721bb459b85e701e62cbc0b781e1164d05be189852b06de16440cc86df0c9a035c0b184cb0ea1042e37486ef077e177c05380ef07a6063c5268141161e05bc08541e1894e15d20b7c3c7077e182c1ab410b8dd21bbc1df85df014e03bc1e9818f149a05ac0bc83d1079a0f1c0b7810b071610a44c088e700ba2dc400b801f0eee2d0c0f089591319042e20a86ef0dd2107c0858b2282df029c0b580ef02f217b41e6816f16e205745da828524aa27743ce8bd0850b1bbc37480a70be20f441e981790196239c0b58b7100ae000437d86fd0f2e05745da8141131a0394078829f057e0a145e0416f81de0f441e683c7077e005c00f877713c5042e37486ef077e177c05380ef07a6063c5268141161e05bc0b583d1079a0f1c08588550e221f9419f8017003e1ddc0f089f6867f1ba437781790be20f4c1e880cb11ce11ec231410b8dd21bbc1df85df014e03bc1e9818f149a05e43758b390dda2cdc2f885e707a20f1c085823508b62acc49f833f15a6193c636821717550cfe1e683c7067e0b6a49fc5e70bbe17fc3c08574867f03bc37486ef0bda0f341e382d3051a05cc078898d24aa038c4ee80471305042e05386eb0dd21bbc59c836f0b221bb459b86df079a0f1c49f86c515a6192c16982db051a27740b980f11319029e4a180a70e0e1d440bc86ef0dd217c42f3845b067e2dec00c80a902162c9c1f18b12867f27d437486ef02f20f1c1e8833f046a2acc2f883d300b6085c473898f181527d637486ef02f20f1c1e8833f046a2acc2f883d3183a2e9c02d88e7131f00640674943867e05e437786e907a20f1c1c58235156618440328ba690af1bbc374805d0086239a3fac60307e11e1e30183ee8e5b115c308838a867f0cfc00c8c18861b1cb447342b38c9e0c34159433f814e1c1c3a886eb0dd21bbc59c8591033205e43768b370be20f4c1e880cf11ce02a459387870c96193c56987f5131e016c55981b310ae2c4c4a180e3067d215e0bc86e90dde17c41e883d3019e239c3758b390b22066405387070ea21e1c32586ed166e193c56987f5131e01741c580a9164e17b450147f58dde1ba40548b270be20f441e98179019e239c3ee87510dd62ce42c885ed0bce0f3406887f5027a13bc4c683d707c60e2c02e848113ea11023c3c6ef0dd2029c38380a9164e17c41e883d302f2033c47388570ea21bac59c836f0b221b7c2f683cd0d861b143c380d1027a263406a8ad30fea104c1f1838b00ba27d63088b430366) (q (ReplayFast.packedGroup 6 0x290a388c55908391c3e35b921f09491c363bf86b70f4e214a384c6af0d5a012237eca971356017445a46df95321aac55846c5918e236c040889c8d371a6c451808111911a6e03e807f142d1a560b580890002474c39046778332035c18781248cdf196c33385fc827709dc0654045808a04ea207c49b04fe0332206c40d0bd6103a336c4891269197624885950be918d637386348c23068408281928bcf126406544cb8bb2177422b44c18a5e16fc24585f482ff175c4c3817e86d30da437182590c2623bc26584c08b1306641b1814502c5142e2f485d9072e25ea27ac51f01e60482261c19d00ba163c0b344c18dc6162432986c488ff00049028148887f18fc26f84ae87a70c4c29585d70e5204821e6c5330271012602486eb0dd20f4c2f885ed07a20f3400b801f003a2da420881e702762c5c53b80351321079633b83de82c31124038404982c21bac37486ed1676029c36f83d30bbe0efc0248b170906149c0f280250032064c5278ced179630640bb847f132200fc02288eb14ee09ac188843e88ff065c37586e90dda2cec29380a70906058436f85ed0bce0c4c34c883f108621144208829102a203c3e587410bae100c09284c307ae03442778b2a83cb1bac37485f10bbe2f2c0f28cd508e2118459241e58dd21bac2f883d107a603344758049162e2f2c5b4870912aa028c30183ed08922e8a024c977014e1ba437581e511d6121c13586ed16761b7c024804714ee2644188852b087f18d4413882910861a6210dc82b102a1caa0f2c3d30be20f448e840b584d6121c05a41e38b0210fa0b0c47f0dd61ba43768b3b02c2249c4c8831313e2192c05386df07a6177c1df80250032005c0c98a4f03ca2c5c10d8bff18322f2c1eb80d701e605ac0f18b2b166230fc253815483cb17c42f681e5081111fe37486eb0be217b423f8411162d11fe37486eb02c2249c4c888e907ae1bb459d83130c96029c36f83d30be20f4410d8bff0062045c47587b71831079637586e90dda2cec0f28311062629dc028899083cb1bac37486ed167607944c8852b004a1bf40cc81610c96029c36f85ed0bbe2ffc66f869b01ae20fc4228b2b108220541f1880f0e822c84091847f0b1e03bc27a850d16610796012819903ca192c37586e90dda2cec05386df009a23ac135848719e21a5431e883f0cda21041f187271642017405c421b8906149c10d41e582c21bac37481e50cd62b544f886eb0dd2249c4c880d517fd114e2b7842a83cb1bac3748b2b0dd61ba43768b3b02c2249c4c88313033617fc32580a70be217b42048b1712aa120c00c801717fe331c260891a83c71bac37485ed0bce13ac5958bff198e12e466f417389ce0fba0b0c6eb0dd217c42f681610bfe102458b81e312a905860f281610dd2143c22986ed0bda177c33791db04ca05ca0f2c1610dd61ba428783d30be20f440f244538dd61ba41e985f107a218fc320863d02e6079600e8019019a19720b9c5df0bda142c37586e9079a0efc0b941618dda1bac0b084530cde07940d4866d059e18fc31e86eb0dd217b42ef83cd077e142c386817382e60bf45278ae712fa1842386c6eb0dd20f4c2f883d1003a0064065865d8e1223aa0f2c16103ca17c42f389c682c3079438686e90dd601b447589f100aa03441e883c70cba10540538487033a1bac37486ed167617b42ef897d149e1c3c592841f166a16142d3814302c21d3c3ac88610f6a200440b855d10be127459881090a191c3e053848704d6067403e85b1016a1c8c43087e508c5197607280e7059e19ac32e924904591c3637486eb03ca01b4475870d0dd61ba41e985f10bbe0efc3848019002e11c40c98b25149e01f45e5470d8dda1bac2f885e7059e114427381a88e131bac37485f10bda0f441e681e9082229dc49c8b168e0f0844633450f8c02482a0b9c6eb0dd217b42ef83cd077e143c17e8b3102e603dc61146fd8bfe1e02379c8150ead19c631e85fc8c232cc44c880f51845132e49b87aa82f305e44f689d9028e268a0bcc1791462050c586445387a20f1c209c60104690c361f1845a83c30784186833b067a325a186ccaf066e32fa159c70f0ec907866168c4d067230c20bcc1450282292a0b7c33b23cd042e19e81f481571bbc3748628815302a44498065118502a602e805f1365029e37486ef13de05e437586e90dde2ce43768b370be20f4c1e883cd078e0efc05380ef0156033c3bb88e7131a02a41c5805d1686045c0178b7714e607945d5864f15a626243088ba6815317c40bc80a90bce115a055c0a902f217c42f3810b03321bac37486ef167216441b7816f015605940bc85f107a60f4402e830c815702a40bc85f10bce02ac085c457071502ae37586e90dde2ce42c8836f004a042c593816f03c226343768b370a560c4c14280d10bda179c055864b01aa2b4c1e683c705b613bc3018179085e0fb41598857174d0ace37486ef0dd62ce42c8836f004a042c593816f03c226343768b370a560c4c14280d10bda179c32584ef079a035456983c705b6180c21783ed02f21aec42b8bb081571d44383883d0dd21bbc012810b164e07844c686ed166e14ac18980aa850b066414241e182de02a405380ef0dd61ba43778b3906de16440cc81790dda2cdc36f85f10bda179c1e983d1079a0f1c09c89dd01c6034456981630ea6) (ReplayFast.packedGroup 6 0x5be2ab816e814f0a7c0754049814e1834024474582d6053c3a280fe8dfb1d9c8fc41e191ee11bc5e581e10bee1f4c22985f90be217b41e883c7077e01e439583570dfa2afc3e4822d0c0606e4204829b003625544a447c98be20f44039801b01991bf62fb87c883c323dc57985430bee1f4c229845d15c60f1c1df8ac700f21cac1ab88fb046e2afc37e81e10392248a37ec3d1078e08c42f8807901962b7c8fe8c4317021bf46164adf87a20f1c1188c1d181e2dec37ec2150df92b1e39588f7158e11bc5ec4ac78bee1bbc3748adf0dd217dc377862b0dda1ba42fc8ac695e717dc21587d391ee11bc2f885f911ee107c2588ae30bee1bbc37686e90bda177c39585130fa61a240e48abe9437289c50d80f512152b8e2fb8ae301552bb63068a9695d7112421449498e5607841e383bf06a61bbc3758af115ea25245744ae38bee1bbc2f88ae300421cac55f87d295cf116c2154ae5845a01ba571c5f70e561bbc374801f15bf2afc3154add844606f256dc17b0566175a56ac01507c12b4e0019200959b0ab40d74ac783921a22560c93307b91c2638486eb0dd22bdc3548af4957f1bbc37483d1077e09542378628957b1cac6514823802a208a55dc1cd239d1c3638681f6956f1c9c3bd4ab38c6e1d52558c55309492aae20f8570954b0d3c10147dd8aa6263a220c7dd088106760ce87b70f661c2c1b680b707620492551c5930aed2a86028832302792a5660c8c1707a91c7638e87da94ef3c2c0028d5c93c710d41f0841b0966278a53ad20103e929ce0ae8a6f80d629ae38c86f894d30afc14d4a67891a18ea530c2750461297e37d8749029529761bb826d07a929665cf8b9d07a9295e61d8c3907a9295625b865884fb180c4b1827d07da293e249863a949b10e421a8e4e949700048e289f4947311847754a33880235ca518c7d508352886160829892c7180c4b1827d04f206f2163c2c7124928562598a078a86128a502c4950275280e3be8799102d27f600984c513e927e610a806893ef00246be49f5886a0f824f8c28b13df476437d49ed93da00240028f2e93db360c0098d3893c7150c25749df83ea0a3c14449dd8a8612bc4ecc4b3138f24241f049b380261c0a4d5c4d9095d269e2ff84db07e126960088f3e934717fc1f64991817a01ba4c7d2530949263648483dc9313001437d43e987fa0fa24c3c41d24a2128a4c1c4bb094120fe2aa883e9303494420e497d8fde12824bdc71d0f8125de189879692b300340d84947800e1bfa4a1c08b0202064a49fc54308391f9e3f387b6927310bc25983f0926f150c2524935842220e2499d1c70831249e00a80071b2d246e15482869213471400048ef80161bfa475c543083523a610881b091cf10bc25987f483b7076c0dd48d38dfe1e6414348c98e061f6c20c48c78c6e18d2461c2c703b2249245ac4950199224e29f80e890c30b2c0e0485f865607d242ec7cb0f21216622783f090af0e740c94855800a1bfa427c435128d212e051806890930a7c14448419aa600247d1483f883a494440248398df200043bc8767106707d40d887df86561f7a417d1eb0ed520a605180030df21c640344827a3c206c2410c0070361206e3ec8618902f0cdc40ac28903ea0a7c10281c090230dcc118480f824e039a3c6c81310cd1bc611e878d0de1203610a84390c31202e2aa92531009202625091f107c1201e21c841882d305a40ad48058aaa12923efc29f053515fe0cc87de875f06641d743d383360f4a2adc5850ab5062e18b818a867f162c19f437d8afe0df233bc5250ced0116191804489eb066c27a47b5863a31d234cc6e50d311a4e372869282cb06640b241638332058a0afc19902bd059e0cc81668dab1b8436a40b3833a02ca34bc6e50d2d02e60ce80b8824b066c092411f8336047a090c19b0241048e0cd81228d871b8c36146338dce18ca3c7c7b50f1d1d663da87588f9b205440247a7902a1f323b1c8150ec51c0e3d387028f371e9c3cd474d8f4e1d3238ec7a70e391d2e403874a8e37201c38d47e790521f9a3c6c8290f191ff642087fc8fef21043fb480390b2200a3eec8590fb9200643088008fcb2084419474990421d22398c8210e611f6641c881a8e3320e438c471590961c523e5c849105d175e40b85d68f6f20442eb47b3901e175a3d8c80d0bad1ebe40585d68b6b20242da43b58f620ed2378c7af0769000637880008e071c0c00046f58dea00020bdc19702f505f60cb817c816f067405b46118b861842336c5b90cd904ee0d1813a8bcf068c2f343cd83420f3205ac19d016916262c285888f5b124448447ab863a428a067c1a3019d03260d180c8819b068c06640cb8346032a0c9c19f0325063e0cf818e8f531b9c8dc413d834204f209bc1a1026d04e60d081388d4f1bb435346a58dda1a92351c6ed0d4506360cf818c8323067c0c846dd8dd21b72366c6eb0d991b2e37586ca8d931bac36446c78dd61b1a207c1a3081d1e960e983b50f5a1dbe420876e8f3f0a2c14781f48f2f0ed42eb8a550f651e263d483b48f030ed43da87b2851f0a3c3cb477f90c21e22132c68905f209923bbc6b70ecb49343ec4757944e2bec03e88d28df71bec00047518146021a3a0c54308551cb615481aa8e571e94642472182d61c82394c56f08591c9e410884e8e47214c35b47218aae))))) (q (q (q (ReplayFast.packedGroup 6 0x41b610a843911ed1bb630186eca09b1bec39891d901c205141444b3f80122cfa7e6c7950fda0a24251829f1e5f12cc0754f1d869e2c5a78dc5c90db92ec62ca878709222ec278ac7290ade38e62fd84b09c630a6c18a829c9c5711242134cf9854e06c467ac289040a0cac1004b2587260704592892499e312e42514ced89a6140c2554ceb8aa63396251921f0d69337e2f985e908a2321266ac32b0511332e125862c998f0f141e7822d191932fe35d87f0957b067c1e283bd157932ee0d1819f049e11bc04f4caf978e15bc5db47cf8f9e014a655c32b02a5328e0728bfa993b1aec26282ad0cb1325e1e583c5079e0ef452c856f16f932360d1806e990b068c0384827904e0a2263bc2a7051131d632185fc98e3058c0bd875b0e9d1f3e1e583cf0f9d31b62d9839102f91b0e1b786c298cf08140d84c598c820a62626c3810769311e259829f01d92ffe2478bfe90ef155c2524233914203c443b422f845e0f0c1194c4388c2232228ac26b090e18d2288c5150bb614421a0c317068130fe2e481928223191c088829d24b20e5c0c88507187d0446323839d0222064461fc5bd096130ee2ab84a2986b089c11482d898631284616d1f107bd309e303846f0851308e27d84a0984312cc0734c1d8446080260cc3a50b92064260bc5970d99303e0ec831f03752e061118b808c43123431081ff043a18ea605c6010ce12e060ff82010be22e025ffc271012a032a55fc4b7157d2fe6111845a97eb16ec36e4be58c162f861d1839904052f7e29d85370f0d2f66305839b0726080a5e8c6030c162dec0e081bd04020dc45cc4bcb86ea08025e0c39f0db92ed63058bab975610a2139c6290c6209cc31d4bb18b6e0d64297852d0f0d2eae30187f508560fb429a85b90b26122c1ac4b298b6e2ca25d3c43707b92e061118add16e22e040e04ba38d7619624c3c553130d2e4e10081ff037a07045bd837117252e061b88b80973f18240ff4b998c162c5c0ff8b93872a2e0613782d896ff10bc0334b7b83820c740de4b7783be06fa5b8c22315ba0c740e04b6b8a5a144a3a6c74d0fb52da6200912696cb16641ac44598596039222ac4590bca11525a5c6890d1e2d0e29886a6967f10041ee4b3b891e033259cc11700792cde2a98b26966b080c1b981fe966708fc13c81fe9663092c0ff4b2f8c120802595c6090c612ca629783d0964f107492884a4964b0c5c5864b2384062c340ff4111873a04442e18192963b18241258b1d163e0e5c0108192963f182452e4b1d8b8e17243184b178c160802586c27506e60b62578c4c507bd2bbe0cf834f02a52bb60d09238957f2afc1f04ae989720f8255fd1f109452af61a98152953b007c63b4a9b8342039a54cc647095929761258202935b170c0c6496b8b7e0d624aac435083122de1cb85bd02a2063a0f2c01503c9221e13881fe8f6b0c6c353472b8a621a92384c5090e0f190c25646ef864a1a9a375c10302711ba62e0839f0d0a1b7236fc60b040607fc1b982770469197632e805d00ca22da32ec9ad00be221a306c53f027117d629f86a68be307fc1ca82008bdb16542cc84ae8bbf01d40388277019913062f184d9081303ac073831f24a90f567e684b71f9101260248a5c87a3012432e43c7809213021dfc04912d50d6e02487b486b301242fa42d980920f5216bc359076e0d6a0f8c2d907820b5a0f0c90907bd012655e804919ea0ce465d8b170c8a33c2024cceb157a2c5c2fd86ef0dd218ac11b8cf50bbe07840f887750ef6484439380490c321ad4055c42f0e810126383872b07a20f1c0f086eb0462177c58b85fb0dde1ba43158abf19ea17c42f683bf0d762a6c1a980ab00921aa436f8409161a2bc43068ae88157177c58b85fb0e561bbc374862b157e02ac2378cf50be217b433684490812006c4aa870915dd0786383820503c11c1e39583d1078e08b438386eb962e17ec37786e90c5608dc2ef80ab08de1cac67a83c7077e07c43ba877b24221c9c375842f0cda186435d8a9b06a62a743548a9895372a6c58b46eb962e17ec2ef872b19ea1bbc1e383bf0856150c35a86bb0dd60d4c54dc64119d91bae5768a9a83c3177c58b85fb0e561bbc374862b157e07840e281bc8dbf177c58b85fb0e561bbc374862b157e07842f885ed0dbe0fb400d84108dbf177c58b85fb015611bc3958cf503c21bac1e883c7077e19b422482310dbe0704148835296332b8c52449d78286275a58bc5df03c22c5630385fc96270f84588c7bf10692c3e8f58834905f20bc2514b0d8036255257dc64709612be610a81f295ef12dc40448fd933e03c447e4af382ca0e2e05a870b0ea90126024838a94db0c4c29586990c6a18dc4214a018c8e0a6a309c84d0ef207d430986b491f70cf40fb45df8bbe2af2456ca0114da01f445646ed89ba0fc22efc5df003e32122efc1eb0dda1ba42f885df07a20efc23888fb015609540e485fb0d1233c2571cb0b028227aa0f0c5f70dde1ba43158629013607842f885f70dde1ba431485df08e12b360088acc95bf15542514ac7802a0f724a4c6690f65248e25b83de91ef472c20d426583f208b20f0c1e10bf217dc37786e911ee18ac3958abf04ca32aa47bc5f70dde1ba431581e10bf217dc0f58abf19e2099637686e90bda177c13247078e0e33aa3e9c20108560cac3e4c5430d69) (ReplayFast.packedGroup 6 0x49b623586dca4d70f0c1bb80cd00dd49a629684eea4cf10ac21485b90ae9499618a837105a5498e17981ca997f154c65f52618486072a92ec37706e22c5a92dc24b039530b66118009080230b292cc2d3063e039a926c49508a1492e35d86b48fb306c430c87d90ed1491e4f78288a48b0cdc53a47c389f610043e1842f13191f0e21584290a86117425287c307f5490e19b89d4a47b17ac91bc4510bbd48d603a849500dd48be1c982d8939711144e5521f866e0a224b5c42d237225aa909c5d90bb613ba8f9c5e50bd613ba8f1c7c107bd06362de818ca3b70c6409c51bb895a46ec25851cb8742064a76cc1a101c93a6613880cc964b2c9474c82a71db146ee2c984ee9e370a2c679c1cd19970b740e54c53839a072a61fc50106b130f637f8834983f01d413b80709837165c3634c1182a615da606c24b16692fd62008d2a96630024200898c965708141958b16964b0aa41568e9090bb217432c4b19840a2cc2584c5f90d161a2429985c10a192c1e3de91e918452c0e27d890696031c0c56b4ae385e60a6256bc01315971fcc3e084a107ee0f7a562c32b14012ace29c80e49543164c2cc842a94d31aec19d86b494931c0c3f98804948f155420e4a458b7618a2520c11501d128c62328445085128b628184ac926f117449b842c94571d9c3c891de945315548eb4a278fb6106a510c7ef1875287e1a7829a943727d421a89eb94621eea4f4c33913a9279e19b89d793de477a4eac2112376472a4e9c20113a317c41aa49cf8d5a19624e5c44b06b127162ba80b0937f176c2ba49b58fb21eea4bec4fb12f926c6217842a932f087c12081fe92ef1fbc2514549833615223e9c60b0fa51e1637087848d7f066c35f436f83360dba185c19b061525c623b91da9097180459243d38dca0f4a3fdc00d23e51cf6001884a83c711d40f14325864a1fea361c52b0e7916462c886c282e717fc0b949498c12332a375c3190dd5245e1258b2a91ff191c534404583420112471c60b0855199629b8664874b0e9478d48d5874a30fa377c53b0ddd17d619385f48c1b0c9c30648bf87322fd2447c60b0405221629e8aa0908f180c1f6457b8c8228822bcc57b0bb215e23ffc64505ea0a623fec5270d311fee29b86a68fc3097c31a47438bde17cc208473d86261a6239dc125099a314c39d467f8d5e19fa397c00f138d1afe29583130e791aa6127809e8cff0e1436a4679a3c61cbc0004633834622fc02e89b08c3b006c5a745b38346067c52088e300f62b122a8c46f24651526295897689ff03c463840b18162067c0ab8c3c875b2d3c00d8c288757081410043a9834610bc90f8077243648ba1b7c3130a561f820bccab302c505c6068816282db18dc28a40b1816233ca0a3c4fb094902c62f0819f078a17a41de81a10d9a05e436e816d0cf219fc33e81130162051c19d833d0b660dbc0a08ae313ca271407b817086df067c0d081130bd20f143668a49143e290c07a81719836304460686bb052e18249098c1e828f067c0d085e9078a1b340d181950be60f3c51488d5161627444b88b0315ae1b8c2c8836f0a3e16b418283890c762c1c13584870f2d02c62f483c50d9a067c0ca81a10a92155c2a88147075218cc37180b102860eac50d8a270a3e1ecc3fe84fe81631b8c0cf81a10226068c0ca8997110a26fc4e780f1060a0e2428f84ff18361ffc3fd86bf0e861e243d780b10245051e0cf814682db05e42f483c50d9a067c0b68171028f051c0a286ad134105c60d186a902e20eb41d58143110a121c23d89d30c3a272a1d6c3a90a560c4c2f483c50d9a18cc37185510a92068c0ca85f3079e204c422863b0d2e1af43cb83ad0286221413589d2875b068c0cf889904d628aa0b8c5e9078a1b3431983a9075a05c2354c19f145a050c4ea4633833e275a1d6c1a30756050c1c68885136a121c30f89d28757068c0cf8899090e11ec515861d14490ea60cf81a111ea050c485417187560ea41d685510a92067c0ca85f3079e14ac4098845105618ec34b86bb0c6628ac0a189d282db17a41e286cd0346067c0ca85f3079e068431d888f108e28a446a8b0b12e22c2458386e306de0c4c295826b090e1aa430787430f0205c40b680b502ba0482423c1a3033e065419783350b6605045238a491146211c522488f834606540d089d113d627a444788ff13ce0cbc19a88478dc60c4c295826b090e1e04354c847105a1a5c35d86328b67067c0d08917028223fa185c6e5062614ac4a4869882f317a41e286cd0346067c2f983cf02f22c6435488d5061609ac565430b93a217a41e286cd161616441b7819f145216cc1c886e1032a0c2c4cc4acb8c762c1a185c19f145216cc1c881a112e2068c46a86e10bde0f2c0ca830506260c2c56b8b09159648d458384870d4a19943408b01245a2c0c28c878ca46b17cc1e7863aa4631e243d082e29633067c35786ab16311aa60cf86a913af275c517522f83460f141e780710469487e61b8b7d08723102909c6630bf9482e18a82fea40b0d1414d520386860a6a8f9c20f035947c618f80e30a7204f28f0c6090c59476e28d85a90bad474e30584288ccb0c8433286a6a3a309dc06751cd8a7213a28e5c21103e946fe304824f040546ee8f981b0923321dc2ab8918a37310ac244842ca16318442998105077204e2851c59508ad)) (q (ReplayFast.packedGroup 6 0x17fc8b44c0d8c12303267ac64315c52ace23c87e09463181c5184a41956603aa51ac543120d280e18f82d281fb03f452082868e9b28d495480092572280c00d801f1ba236a43a68d2a946b4aa495c8cf514060024007801b146a3442954d307257133d667a92a919ea4c1e501929f003e3b8c99a918c99eb280c8649051002a4a7a501d2b900364ae4501801f001213ec695816b256a37a2501d3072572007c67a86ff12fa12dc9b88a030c024dd477a53078c164ae400d8cf509f625f49b284b7080237946058de699eb4ae495492b919ea0cdc00f897d097207ac983930b26ee3cca983d3731d7133d695c8cf525530054004801b1b1133d695c801f26e233d425c897c99eb4ae400f801b09f64c1c9b28401255233d46a3530789f64d9c69552b9a57213ec98390a7066e4dac00980091e86366c00b8ec102d64da496b879d21a94da63f587f30e6a1e6c9b48288a6d74ae44be84b3097212dc7a1921521a94c1e95c936b001e004c0048e531e86366c98e801721aa3b0425b930721b14dae95c90d326d6366c00b8ec1266a43629b5c401253a2c1c9688f4321aa4c7472952b989f6414400a936b21b133d63058015264e4ae467a474d82d61d3251ac0090026378c6e88d4715be4c746f2474d866e15543a683db14694dee31886218c4218aa120c24105b14de61b98350a5731bd439a84b302d64c2c14f828325714dde7a893371f094dd688892cf066e4c2a9b9cec9266e3bca95cd2b901d14dc6764933522294c2e37d91d90e6e12cc0b5930aa6df150c984483f88c220fa67ac6ff19e94db61958b1ea6d7155c483536981f6045414f80e487570cac1d591c0a6cf10049b24a41853e29029b2c90726262632982c4b726094c2e984930b05114d8e25b9326a60b182c98253038fe61f04981533b88d648ca982c01505524cec3f987c126094c1e19d8557260d4d8614492a50d694d7e14f91c098630054618535d8a5a1a2a9adc1bf0382076461a5359a1a610f472953578dc21b8c35953558c0e19c29a9c00f0e054d4631e923ea62f47643938289262e1ad2522c41f148a15d29a7c33b23d94c9e38189c70fe610bc99384a2a69b09ec066534b8a8647b29a4c0091b1d4d1e4308c6105b14d1621b8e54a687002437f534182d6053a67ad1c10f3233d299fc33b223547fe2a9833923fd27161de85e9078a0d544e250cb8aaa432a99ec43d07b94cee8fb879b03624ce65958288a65f05ac99786faa66f480498053358aae0cec984c16b26121bea999c60721914cc600786fea65f1cdc07f532d867647f2989c543262521861108860884f17942ee84910aea109a40bc6fb0dfe205a995c35501614ca682b863d20a94c9e2a188e2a6371fb498d87f2a63b088c2874b81a63a2e0296ac00f25a94c9611181c0a647156420d48158efa1e6440a4ba385562e8a40bd1d90efa205a5c0c60917014c862ce845aa63f2e0498ec22319194c6e3bc879b102d4c5e35c9316a6330cdc19d9066a62f0a7c33a531588ba10bc8e95313885e238a988c37105a94c3e16a81baa61b1774228474d88361d340a749eb93d60f82985c29f093e03b408a80faa6131d240a7530782d628d2981d30307c14c1656a93038156128a980c21125594bfe21e92fd842e20a297dc4bb09454be621a92f7802613144e34adf886a2b7a97ac46124112bde27d8af694cf09e453352f38556491a978c4610839201640283f90839469e8b485ff234d4bbe2ed8192851f084419b92ad051e477a976c4610d294bae7d386011fd14ba619c81f6a4a7422c30091a695bf155492984b715bd4b9e1558288a5cb08540fa52e3a332180484152b780224ada970c00d041e47028b0d1610bfe467a96fc21723814b768cc85ff22bd1e9612d87a4a5b71fcc61152d9855a453a580c4b916014b5e25b8c22a5ab10f44e352d3842e2412968c43d13194b3e25c84b71f0d4b3613c863aa597422c3019168940f271c381842f0fe6281c21552c9a0be180c87952b3a5664232709c2a71c2520b625d8c228ee71ea40e9877310593d5615482a71ea94b1e85482171c952b5e25c8ad6a58b09d411a52c3a3f60212960c337248d487e155921ea57f10bc4ec52bd83ce06ea95dc01500263ca295cc11501f1490e1539242a0631df40fa46f7a1f61bdc81849e980220a9c4f452b7855a4702474c011054e23a267cc01119f14ad619d8918a567180c8b540bb817601ba958c1df058a06ea957c45d07f5295635d8a54a55b0cdc0fa430581f603fc1828124926f24dc1fd52ab8bee09ca954c4011b1129761958a5c83cb12dc0f252a78556037a952c79b10a54a8e20383eaa09b41343f984a2a54300142008af0a53f13ec5244b07880212dc583529d880212e4583cb0707bd4a6e2aa8976a53312ec4bb52978aaa482241fc4fb107d4a5619e8a749a83001c0088d40a52718ec31652918a5a13aa901c5f924054a3e2ec85e30a194a3610f820092a30b644a885ef0a194a2e2dc8aa2a513033403b528789d22a6a675c6bb19d54a162f285990bbd4a0e13c827f00e54a061cc8630a4ff17e42fb8349053a0e6c101527d86860ddc10048b580de22d403a527b86ee08b293cc3210d4d49de18f853324a949d621a898c93af0ce44eb527386e224a2935c377246a49aa588cb11193949c617281caa4df1ef435d87e50cb1) (q (ReplayFast.packedGroup 6 0x1c0464249db8d36323246bc4a7022519760d1865d13b6235c02d8a9e995f150c6578b6f17664d3c5ed4cdf8ade1bfc3cc8ad899b31a6c03b4c1180062d7a5a1c19f02a92b8e0d084dd01cd2b66143828b15520a9c603833b17b92aa61e583c5079e0ef44a5833b184928de195924a944f477c00389ee943b008464049c58a8605524ddc5ef0bd24a1a4adcabd115f17844e246ef8d3606f4608819f0bc217a494981550ae2054c19585f30d36068c03790a30a860f14366897515da17bc0e082c1051a1bbc25383f1137622bc34d8c9b19b2336c5cd8cc1042a1aec21e8aa8915f0f2c1e283cf077a22bc5b98ba925f2256a457c439115e289a4ddccd7180233dc5d28cc9086e4bda457d06d115d1bbe8dd868b0dde0fb2457cbeb00161c0a43fc1a3033e26ec50e887f00ca225c04088ae90ff068c0cf887f010221e250ec19f00be01f402e8994937722ec02e89ba9177068c45d8065111525d632289748d37320467793db0bde17841e58a1d18221a6c32282f316864864571868b0d1206cc31293c0943b17dc2fc8cde92eb190c9e9495f833e068450e895f121a03dc4ba4a1d946e2b640798a1c946f03d40788a36a7eb32cc5fb82ab19b14fce27d8ce6a7e32d8408b8bf6a7df105c48353eda39224fa9f4c7150de94f9621788f6998b4f9466253d5806a00cc43849bb833e26ec03d899ca52717841e285e9077a4a4a9e9c5e1078a17a41de83530ae202c2949c3570aee02c234dc3bd0bc2067c1e285e90d35337e9ed83c5079e17f4118860319bd30462f0819f078a17a41de8353182202c234dc57127a916ce0d1819f0d3616ca5fcc5e1033e17a45acc57102a92aee5ac8205085e2fe400a81a30342263400083fd0ece2aec0294bf987ae17cc2f493d317f2313c00d8b59a7d22d6420f93d3085e2cc45aa824b25254fae14f8ed8a527182c2f983cf25254fa61eb8b6d8be617a42284b59a7a602c40fd81f907ae17cc2f48bf9033e055405883cb0be60f3c31d81e9190218ac2f083c5077a0d5493186dc969b2de44148b5916da2d3c5a68b5d06724c225bccb8d17222de45be833726114f8e1678ed8a7c3054c2ba53d38e020f141e7823095d3006c9ee4a458026003c5b9470187ae081421781a127b6337c9f08a4527a61c045748ed927d2039a574c3d719be15bc1de83c507960f3c30a93dd00261bfc3be8c290216324a380c3d707960f141e783bd27ae4f8c57480130e014f8e5fd801327c54f4e058819f078a0ef49e953e9837212a42fe53e78f7e2cfa9f1cc7d15d31c0c3e08ae927bb0f2c1e283cf077a1c029ebc5ef0bd2068476c80e7059e13a2522c01f27b6006c21793dd27ce4f949f183d719be0f3c1de85f327c218ec2f0819f078a17a42fe81c5037e4f5c3368629148a1b740a9864506a54f5e058829127ad4f9e9ed83d719be0f3c00d842f0be618ec9f293e727c706e476c93e2a7cf4f842f083bd0bfa31d432386dd27ae19b431453dda7b6006c1eb8cdf27c24f740dc8ed9085e4f8c9f2c40116cd4f8e4c6800900262d1a9f0c19f078a0ef421093d4a7bb17cc1e7863b27b94f7e462808111354f762f083c5077a18b4315866d01620d4c90c86dca7b70f141e7822ca7b3150c19580b0a7af067c1e283bd016205541a853d581624f4e0aa8356a7a304ac27180e6a79f138427283588f471e8c34c53cd826603a29e5c27503cd4f261cc8356a78f076415a93c7037d224e29b8892a78f17e414c49eb886e27aa9e2d3b7027149ce179927319e94f0e32391bb09de4f042db939aa78300840e582f30a254efe28991baa77b071c0dd4b438c8e1a9467a866505822d0c54c46a58d4a1cac29b84aca777072c00d81e889af1b2460b84d70d994ee618f938aa76f14cc29c84ac849b14e412653b58c8a1a249c893b38a6249e29d8c64515c54ebe13d80ce9fef0cf419c8ff6a75b14b42cd8358a75716bc370826b13314ea634586dc934713ac4d184eca74f105c2c087b1100615829d2c2710c5d4e1e00b9386a747180c0de53a18032064a9c3c49b270d4e7e11181fca73b087493ec1dd037948be146815889af135c9be5203862a48ba865c5f724fa480a863c2e9056e0a6283bc64105353ff62c985bb06b109360718138848309341204ffb8c122ccc3154903920640147fe85531ff5240e48185590aae41da80bc60b0692091c101500fa4d24e6a806d00d21a2403c2ac90c6a01b405c2ab85532019405e8659016a737191c257496b954225aa9ccc595083e15da9cbc60b03fd4e5615a82e927154e4e384850905ea1ffc00c91f102254e4632282f30d1d482e494920b140126fe2c989bf09d94e3e0a9839d05394e3611082bb040217dc0e0538383ae4e0a9c5c64705314e0e10e93830bee06f23c7c78f10d14e26322923ea70f09fc065538586921b729c1c21d047e07fa9c0c64105820a64425829aa6ff18fc25685ff26cd4df631f84aea6ef01c4247808f0bbd4dd608b800501bd25ae296896aa6e7164c29685b706b14d9e9b383eea6e310dc20d536b86a60e5c0aa53699652111c1e3842ca6cf0fc459484ae986312dc6185365867642b25b2c3ef07da14b45b2530b88920fb2983c55726111d4691d8750a57312dc9814925859e2492503c4b7140d1e162d58784884f122c213529d80264a7259cc00516712ec65d887f4a553) (ReplayFast.packedGroup 6 0x67c030808702a615dc1ed8c33199e0cf464c86bd18f10f6e2f085e9065602c40cf8061010e054c2bb8a01143a0ef41ed86bd24162c5c1e581a3078a4e240dc82db00e2082235ec88f039224a21edc1a300e20cac03080871252067c0a980db05e62914624832b010e24a417980b114020a7c2a18a9507b60cf46038baf02ba19e400f8bda87b70f2c1e283cf077a2fb41ed8b8c8cf305ac52f43db943a17bc2f08513153212cc33c40db98e630a419e8c92810f02c42f0819f0bd24f82030c19f01b632ac043806101b60f6c3f78c9119661fac63d801b0d7a2d823f5ca9518f6007c5e28c8519ae2e6c00d843d27e21faa3f7c06101b6021c5a18543127a23744a787ef17dd253e5fc8c851722003c0d08c21264d23765fc88dd190a26ec9f1894f12a3003c00a8b84929f068438186ff0fe61e642518c470511237630587ef180a253c5f188dd1816003c5038c02929f2a5400a8b028fdf004c3f78cf0927b018406d8bf9010e2d0c09f8c85196e182c64b800f0dfe1e641448ce7053e1d4476c8bfa8ea30aac1538ce31816318a1edc0870ea20f6c004928711eb2d0400d8b8a87b7036c3a8808707b610d46428ba48fd706840d18873033e243c03d824b129d1d4606d8087001e10dc1ed4413a5f2106a1edd2f923ad021e0438c78875b068c03180591105021e0d1801f1786021c66080db08c22d0c2a1841d0fb61c0c038801b18222e52043ccb1152a018406d8a1d0796068c0cf83c5079e0ef40d088e30ade150c6618087046e223c195895109f6241c8f388fd046601c402b8b94810f0184471854323a6036c2b78cbb010d08ae3a886f8810f2a545e18cc308ba28741e581a3078a0f3c1de895109f6241c25287eb18f201c48fd824b172a021c02c8ac281b7018454a85e1078a17a41de83550162150c2bb91d3111e117411b80db196230cc667833b23fa32ec5e140db877a0f141aa80610bc217a40588577111e08dc8e9845d152a036c617822b001e1a544b7422b834601c45c84209878a0f3c20940db877a0f141aa80610bc217a4058857723a6036c1048c85175d0826447823723a6117405885431976321454a8b7d265a2dba06dc00f077a0f141aa85e10bd202c42bb888f046e117406d8cbb176e1be491d808701460eb206dc00f152a08dc22e86951976092c5dd40618bde0f2c1e285e9079e0ef41a9822b12b624f403082d509de2af41ed896d01b632b46158bed194e0cec50540db83424fdc1048c45180605744e688f501b626f2104d3f7041225a45ee42098412301c505c15d098a27324b6cccd193230cc5f982ab27ee05744de43db87b61bc66428b9487b72af411585ef0bd2018427783c507960b5449e895b077a0d4c1ed8c850de22ea21edc1a317ba2dcc6038beb00ee0ce410283da8f3f28745bc8b6e8de32ebc4b68b8c80c30f141de8353033e054c030461d96be185600d8c7880c324f411583c5077a0d4c0308c8517522e545d78b8d16fa0ce405885430f3e21449258ba480c324f41e2822b077a0d4c05885430c2a333464c8c33199e4fdc030924b1991185654a83c5077a0d4c0588543001e18546228ca7066e4c245e7801f191d18560078a9512b60f141de83530162150c1e583cf0c3a32b430a8c2a8c3b003c54a80b10a864fdc30e930904122f6c00f8c928c3b30a430e86bda6861e649f582888413003c54a80b10a8630041ed806126121b8c35e82090d6e4cc454a81950efa1e640fb8a63071e0b7c378493d878a0ef41a980b10a862a546588cbd192a41b4617893d067a003c984896f953a2efa4b6c33912d313141558ac88457256c1e283bd06a6067c0a983c5077a0d4c0d1822b127a25a40388b8c92d34fdc4b48b7d250e30ca4b4c1a312d201c45ca4969834625a40388bae92d3068c1ed820500ee2e823cfc543152a1d2c9a193411682005c5b743db952a02c42a181a102161e7c3be874b029e03c407b86ff12d225bc1ed84a712d924f66589287172108ae1e283bd06a602c42a1822b196232f464a8c2f001e0cf437f8a9f0efa2fbc08593e3041e3152115c0b10a862a541e583c5079e0ef41158c99195a30ac007861586764c245de801f0c2908ae9fb822b186601541e283cf0462282c620422ba7ee02c42a18a97199e08ac49e406190a2214c3a58705029a07d403086fe845701541e283cf040a08ac08593e30efa2fcc3a591ec952f4fdc54b4c018d6a4cc44284a978162150c0078055078a0f3c1188a0b248a083c6348a9f0a1e3002505c43d042a2a5a49eca95033e068466482150f3e282c078893ca7ef0cdc19c8c4aa7d315d405888e306ad4f6e2ff8b1487d312cc1f453d384962e7a9e0c20f03e54a1e9438c84a0b3067c82c8154a69f00348e052f98a862d0a943cabb19191c060d1921b0e01428e35d87d8a0db067c0a94c918ade2d0a609c3fd0f0d2a5650e83cb078a0f3c1de8a9494f7068c1e283cf02c208d24a9c5ef0bd2254a44dca1d18662f0c9848c12805b068c0cf81a1113600b44364a53803e32024dcc01f19212486217884680774fa401d48dd83462dcc90d8be2917b2ee40088bb2914f083c53a488d94a6229c018892090ff223445e806511b91b160d1819f10fe1b148368a7b00b626e2836c07b00fe28ea82cc56f12b533de76c905901cd33be0058a9fa3da1d1c37c4701991a)))) (q (q (ReplayFast.packedGroup 6 0x2b8c0694027833e0684016802700562432069c3bd07960f141e78a59152a28742f785e10a1a13ec30e405980522a541e583c5079e0ef433c805907b60f8c0698b7315c613ec52c40d387b62cf401483d7152a068c0cf8195078a17a427d84fd09ee2e7426d8ba9175e1b2c069887913362684240858d0881034e01483d70346067c0ca81a101a6243c436891d0902163c220c6bb08821ec21edc3db000a23d21edc1a107b5016601485ef0be6002c02c83e30822006c34a8ae317cd1a5654a8a9b00c713ec5fd40598346067c031887900b2266a031c1a3033e018c02b889c8cf32e841a8800b005228742f785e10be614342088ae315d118760d1819f0342228448a802711e91856632800d17410d460d1819f1142015c4cf4061834606843e7402980c200a455d8c8d0bd217cc22d8060805301845b686150052068c478861510d62e52014c6150052150c05883c5077a18745ca88db06a1187630a8cc70c3a32c457688968c3b00a42a180b1078a0ef41408351a0b20d4230ac0290a86067c0aa806116da185422e80290a8602c41e283bd09f20d5a30ac5e90be6018422d8615198200a42a1819f0df21de433c861d02aa30ca33ccc8d0052150c058832b040a07d465d8c988c3b1bd439a86f90ef248ec00087670052150c058832b152a068c5e1869502d608dc0428c8d040a07d464c921b18ae06b430e81cd152a00bc63c8ccb01f11856030842f119100a633c802911ba330c03c861519221fbc47c8b950346486c62b88f9172a1854646820511ba330c6488c3300f200a444d91c106560a7c5008cb10676333a30ac02900c210bc8eb8cc080532374661806112822f0c0148c3319222db2014ca9502d621cc5f98cc911ba330c54a81a3033e0f142f481a101ce137c66686cb0c2a2d7c01488a50d76333a3f7c7ef113525a632384df058619d24a0c01f18f1237646e88f98bd217cc4e0806091bb2e5443781a311ba23c690d8c57000e187246ec49d198e4f5c44bcbf310e7001430e486f96062a52435c0030c391fae02d863300ba1c06032886e8cf3294c5e146338346068402d88f100be21aa0a4ca950df61d240a4447f80ca0532205c21114e9036e06d889680b7068447c81a30342250402d8872829305ac0a493d90cf106d63d5805281b7068c0cf80db1336016c44e40db8346067c032805f10f1018603080db081618cc0da847f0e021fac94388dc929f2f142ac8bda91bb2a540d1819f175e2e6c2ac88dd26122dbc38187db0e221aa622e86a88e0306d43198061129e1c0446ec013002a2372380c94f00c2102c31981b508fe04fc54a870111c6150c06d9309184e2dba4a7d2870c651c0610481a3078a0ef45c68357129e01dc3808a01040a4d7c628447f836a102c030847f15de32145c6447f836a11fc31947eb834633645c6447fa50e2df20dac5e10bd206d44b485770c66003c030847f186e312c21b91d70aa61fac61c447f836a25a403080db0c6611fc0cf801f0bc217a42bb800f152a06844dd89bd132a25bc674855512fd26f603080db0c6606d44b4847f003e31ea4bfc907147a03cc4bf49bb886e31ea23fc5e10bd215dc0078a95137610dc61b8bc502d6273423f86470962057403284f117ee4cbc57682dd18ba0a6414f934e9377003c1e583c5079e0ef44dd89bd186e312c52b89d98aa6475a4dec9bd139b2a544e68cd312da33a24e6ca9526124c1c2aa8cda937b2f145148bc6937717842f48577132b4e6c259872e92df15648eb496d8ab24c224b4c061081606d45fc8aef193618cc21b800f0fd6150c20581b500c22bbc64d863312a310dc20d93530fb51fae4ec939a836b18cc007840b00c22a540cf81b515de324464f81550de3150c58141b5984e06d2104c5e1078a17a41de93e8836b102c3788c2b0bc217a4471857500c2191c02a8a1d0bde0f2c1e287eb049649245cf820912a24f0c8dd81b50a260b6c67a4951878a0f3c57682348fd730a4378c633001e102c06d8a95078a0ef43788357177a4dbc05846f1952a18cc00780db00c217842f488e30a8615d49848a9f0dfe2ecc3b58aed17aa2ee45dd801b19ea254414f8c668c67102c06d806119322bbc6428b9511b618cc471854315de236c37846339866333c2f081a3033e17a466085770ab202c444d87030df21f6c3a3841d0836053422e8065013e07e431946f19976226a205c40b0fd61bc24adc1a3033e1c0c90387db046e107422e809e912f068c0cf8a0f132a017444b47eb8816018406d87eb11b7002c0068bf315da315a3f5c6f90ef207d410a8cc88d7b068c46d8aa700b6278232ec1a111e201744a0440b8fd6003c06d895b01b61fac00786bd0bde17cc00d840b198a19724adc6ff0efa07d410a8c8892a317bc2f9840b168a100432e47eb80c21fac4a7c1a30026005403888dd96e62bb45c247eb81b6068c5d080770d7b081453a43db81ce2dca06dc0610656021c500829f1252067c0a983db190a2bb435e87eb01b60bcc65088dd189124f6303842881b7067c195815307b61af406d48dd867a4b845d747ef9866333c19e8c988fd73144637833d18491af60308aed0bc217a4058819f010e054c2bb8c8514020a7c58b82050d7a1fac5ca934f18ad1fae4a886ff0ed606c462746bd8bc217a4058819f010e054c35e857687b717842f4832b0162) (ReplayFast.packedGroup 6 0xa9c26d87f518b903c60168b430a86009c97a40dba5e232ca054c01f005a324463d802d1686150c0a487d5083a067c0d186a880cb00b45a185431922009c5e287030fb6106c21c8bcc80570f945e483e50056036c0548b8d167a00b40138029152a17840d1819f0be606846488ae308e22e6c5b98461075a1bfc38185430efa1f6c0ab84190656481c0fa807b10ea222c032811b06d611f42ad40db80562e3459e83e5005a04fc0138029152a17840d1819f032a17cc0d080db19222b8c34d847117362dcc2308a3b14220eb444f899d0df2098c1b585812476059404489110de608ec08c83b481b700ac054cb9d00b72a5427d8027146a021a015c3e5005a28742f785e1078a0f3c0158c91010e14342a1823100b501960138a9501e6017e38187c707f5016e0138a9501b613f402f80f3120e3372015c029152a28742f785e1034606542f983cf077a1a6c23880db08821b140bb817500fa095402d80f109fa144c286897500562b8c03288b910fa22cc23a858f0d021a1446080a90dca14ac3c686d680cb13f406d8a9500b603c40d1819500ca2224466836b03861a0434288a911be238418782610dca0aba032c3cb034606541e280651106070c340868505e621ec44880a905a20c3c13086e50dae220443483650f0113f654a80db00b603cc0d1887e80b7068c0d0805b0e0218ca27bc543010d0f96016819f02aa309c0138a950a860f9419584f71606009c669895b193d13de613854307ca00a457180170656009c27b8b9b12b62e3227bc3e506561a6c0d181a10fd62a54013801f27e2256c639405f80b6017c32e44418d7a22ec02f805d135d0f96836802c87b7180c01443ad804e475420e8b9a8753009c4838cb686a3009c48342098c7618ba0a4c0270df102c62f085e90ae2021e5a1802d805a31242f085e9010e15dc01685ef143a144c1de83c501620d5457d8a9527e60cac013819f03422734104898b14860524078844115c1082604385e10bd215dc01685ef143a144c1de83c501620d5457d832b004e27344dc894e82930ef41e285e10bd2021c2bb80b106aa00b42f78a1d0a262a541e5819f0342262c52189e501e22b8417f828d003e2b4406a8bb2810f00b4013802903460f141de816119f631245d686f90e8e05245718c05010e0d5c65480b1067a4d2a043c02d0052068c0b08c4902922b8c65d8086829300b46248cfb004e339c2ab886e8137118420c4087804e2eb45ea8c0502ba0522031c29f245501865148939253500b6030802d078a0ef403180b127120d5a031c02d00c217842f480d30aed01861a880290c06018c53d85ff0bee00b43228a1d0bc20f2c1e285e9077a0684043857504120d5c27c83e507ce07fc03080e701360b6c14c82f30045018e03183518052180c2ff802d07960f1457182db19ea3202031ca530bc217a42bb80b106564a4c01386ff0e0621443ed8063186e312c61c83a90467154c20d4063805217fc01389cd17b62f345e7894f249500b645780631902006c0164063878a0ef4995402d990200a401683cb0c06007c1e285ff05a63b642f786a70bf2009c54a85e1034617a41de854300c612b434583550aee0f9c16e816114f62c5c37f879f0f32036c5e4816b15b230ba031cc81005200b41e58603079e07a42f9863b0bee018c125862b0dd2072a031c029005a180c2538cb90e8632041e583cf03d2007c01481a30bc217a42bb81610a8612740138a1d0dfe337c37d879f0efa0b743a481cb195e08dc1f5842f169a018c55481f718a1018e10782171949015e3218b14805b17841e285e9077a22bc3218057249200b202bc8af0c8617f43039292805b15dc99540278466015c013802d00520f2c1e281a119ed009e119802d0052068c01381610bc217cc27e84f701620d4400f8c8d00c607e423885b3075a2b8c00d8903000e0f6a27ec02d004e2bbc66344f78466009c01481a302c217842f4857315c6015e00d8056846700b4627823300224f721d6c02d0052068c013816107960f141e783bd075a004462e8c250ab2252a1d6cbf717ba15646034233804e0d446468233005a00a40d18161190a17842f481a115c601642b980b103f20eb41ed80e709ce254c03043ad804a0eb2220c28d1db10f6e2f085e90052068c01381610ae602c41958a95033e2d845b18b4f02d6155450b88a300fe48921d6c02d189e001c5aa4351805a331c013423394a6018e014802d117a2b8c5e38a95034613ec0138161178a3214217805910162eda02cc02915c62fe202bc02d00ae2d440088b4680af00b41e583c5079e0ef400380050e3d00b601380290346058490d89da804f18540138ba1005a002c0018ae9168d00b6576802915c622bc001802d0342039c25980e5053e2bb40148ae3152a28741e583bd05ba0bec00d8b6316ba0a1c3cc91eb184500b60d080e501ce12cc14f93e315da00a45718003152a28742f785e1033e2d0c0a98543065601642868063075a015c01680f312a6258202bc1a31386015c4674063952a068c0cf81a101ee23f402b823280b32d8c8f28b5c805700a4301923f0bfa181c37740278c2a0164013802b001623d2015c02700562d9c014806315c62ff2069c6072431018e54a8a1d0bde1784286835100c600b650e85e10bde143400d8a9507960ef457682fb07ee257a015c02916e6)) (q (ReplayFast.packedGroup 6 0x1b940cc835d150e148c3d885d724420acc0b180d1014a035206bc37b06ea0de453f838313520504372819906ba0f0c0af8a8901ba035c3a7922112ae1d6c0be807900fa22c4066802508f22a1c291833f0f6224ec23b804d150111e61bd837506f229fc1c1835b077a05fe54585c1152603de35786d481bb0de41bd815f151226a42c580f70a5a2a1a06bc37906f6057c544837514fe0e0c4d481410dca06641e0835d02c6034406b8a8701aa148c1e680a501de03740bf88b081af0de41bd815f15120dd453f83831352050437283c106ba166c1ad852d077a2a2c2e08a9301ae14ac49d83cd01de141c43c40d786f60dd41bc8a7f0d5e0e0c4d4814106ba0f0c06b86d482bf0dec1ba837914fe0e0c4d481410dca06641e1851d0dae1d6c0af87af08f211d43064763949e2a0a0afc37906f626a42c58a8701ee14d40af40f786f60de44d48585151615f407b80868daf05f40bd807900fa03cc458893b019a01340afc3f31501035e0cc886310ce48843b1881302ca05f423d805500f2035a07bc37b06ea0de453f8383135205041ae83c30b6e16ec5448a930dae218c43392210ec605f40bd807900fa03bc07b80f3116229f449d80cb23b60154068815e90f305ec3ae92210eb61b940cc8c7102ca034427588790f5e149c2958a8112760f8c09e8a83009a0174458487988ee11d454083e315051a8e32f86a28f9f03bc1bd837506f229fc1c1817b0eba4884159875b0bd611cc2f289a903320d742c78c7102ca034402e88b1093612642478a8d15022a1437389710f5e2a242938529151e24ec32f87cf0a1213b20c5c141028a282454585bd032103761ae875d2442059402a82b30eb60dec1bc80dd0966035406883c10786062c09e804d1502148443c85d70dce4e1c546487986f60de41e1847d090618365418311949e2a320c5c5eb0a7e14f429980cf151e2a04544804b0dca29444b88311150a1e245ff825b14f1029653f838302820f041ae83c302f605f407780790272261430683cd0bd6145c29e8a8f15122a0407b8a7d014a22c402580cb14a2015418881650ea619a434c40a58dca29fc1c18141032e0d7403d848514f21ec49108165014a1e5c188818b14a121ce23e87b12442059402a805d01af032c45840d581aa24ec06b8a8681ab037406a894490df01ec12e80b682ff065c23d807d0b6205fa435c3270a7e4952425c3970325202e023925e8fdf040446a47eb8b321244043402b892a00aa3e7c53f064e1a8a3cfc19b0a56204a395c35b0b26129c24984290ae119f633e872a8b67121c2d9412381e6048a3c6c6430a0a12c235ac371072a0192251d1d923d21c9c14484a30ca61ad20d7c1af188e0f7a3c1c42901e210aa3c0c6070892051a3a8c4cf0a7a4edc2fc83ee8753136c1d447438012003c681426587820f24132471f86760cdc6d8470d96d236e2380c33706724112377c3bf07dd1b2e00a801121f213747ab46c5802a25940d846bd9e6a085470046a99e460a9c815469b8d360a9c15691488d373e1c1548f5e8d2b1a5415392d88d2b3d841548f8c88c711d420b84628cf3083c72a465da25210dc89a46338c3a39bc19b8e328c3b0cf419c8e288c2b0ed437981628be740fc108901e8bdf17bc10b820f203917be71782111c4d17a62d18475274d178612f8c4c8b6709ac05b458d87860f2416a4573863e26122adc4dd078d13f69c98509005a054457d44f78b7a170c57d4441869e0a72216c34702a5104e19e870c87cb0f446c08d8d055634e21edcd6f1ba636946c28dd5051e36d21e8c3d11b7a0ab469f43d185520a9c6a543cf895a4a2c25843cb88c22cda1e3c3c70959009e0139380878f009c9b34241804e09021e2c02716c90efe01393ce877b009c9d643ad804e25aa1d4c02726fd0dae0138ffc86b7009c9b94359804e480a1a8c02726d10bd6013935a85b3009c9a342d1804e272a157c0271869098e0138b288347009c5d841a1804e212a0cfc027164506560138b9882ef009c5864175804e2e4a0abc02717a105260138bb4828f009c5d54049804e012209dc02707a1046e01383c681e3009c1df40db804e23ca054c02706b5021e013835880cb009c16c405b804e190c21691b9096211ac61f405980122c1a016c2f50f0500ae03691d08053032c09d8886804f067c0d18027005a00ac038842f02aa150c38187db083600ac01681a3005201c4217816100de1a6c577819f004e1c0c3ed805b0dfe1e640a9832b00b2088c5fb8c7718b9016e043802c805700ac02d85e90be6115a02dc02d033e32ac014802b005a324421780a90c160194058805b19cd01960168aef1922009c37f881d0f32067c0328cb719c233a467186bb23be0a2430c8c63053e08141ed81c0816317fc33840a9805a32440138a950e061fcc37f877d1742067c0aa8543028e33849728c9e810f104c6594065938a02a2015c02d027e00ac27b808700ca02a464b406580562e6c0788b6f003e2e2a015c065005502a654a84fb06a10196032802d004e067c37f8799138a00b457780b10c1602a454a8cb709f60ea2054c0270e061fcc0d080db094a02a467340db952a06849f984fb015302a414f8751194502a6144832b163e31f2032c02d15de009c014819f19222b8c5a181530a860cac37f870301521e643ed806501b603c45fb828927ea) (q (ReplayFast.packedGroup 6 0x192c363412386f60de40268a81015e2a34241804f0b360ef40438a890a7216ac185893a81ef0e142d5866081eb0dec1bc804d150202bc5468483009e032c4d4837514fe0f041ae83c3010e16742cd8a83150e0f6429080d71526189c53c87e110561bcc3d385890806034406a80250279012e5438521090606640a285a31026175c41587590f5214542c4816514a222c406a805500964eba06dc1050799035e23e8199028a1abc2f485a510e62a142eb80790eb20acc13381651412017404988b081970de41bd86e7151a02be1e1863a80fb197c353404f86f20dec1ba8a7f135211e42ed859f0bb201345408199009e22c403e8a09070602bc43480cb01ae175c23b80f681af0de41bd85db0bb22a043708a9301b6170406b40cb8b3e0dec1ba837914fe146c54485b702fd02be1ae83c30eb20acc0b2826700aa01e4065407d8b3e06642de85c90b8e170c5458a93150a2a2435786e1070a11dc091404f86f20dec1ba8a7f135211e40268a8103320f041ae8485009e02bc49d852900fa28242e385c301af2a1405bc3f3151101f62ed859f0bb20e0c05b807d150a036c2df8a9315121b840798ada816f05f43b0875b0e161ebc1d980b6815f0d741bd837913520dd453f8479009a2a0406b816301a20f0402784850b3e06641e1816d1412029407a80af0ec105b62cf85bd0b92170c5458a9315121abc37083850247146c2ea40f5890a176c2cf85d9033201f40528a850eb6036c2df8a9315121b8428d87ae81af121453f89a90bb6167c2ec81990e9e1d64091895701ea282403e8a8501b616fc5498a890dc2146c2eb404f94fe26a423c85db0b3e0094018893b24aa04f407780d102c61d3c4ab875b01ea28241c1817a809b0dec1bc89a906ea29fc1e0835d02da0134458804f010e11e40c5816302ca034402a805d1506035c012813d061a035206bc35d06f20dec1ba8a7f135205b402688b1009e021c23c818b02ca0174541825b0b3e035c54985c901b62824542838302fa11ec3b0870b0b6621bc546861f14f1035e1ae837906f60dd453f89a9033205b402688b1009e021c23c818b02ca0174541825b0b3e1b8414285bd0b72098c5048a85151231b406b847b0eb62a3c3d785190a3e2a1c19fc93b0cbe17d2142c35d06f20dec1ba8a7f135205b402688b1009e021c23c818b02ca017454180550b3e2a2c35782850ac21054265428586f60dd41bc8a7f070a0a1212dc055010e167c19f8a090b7a17242e18a8b15262a241c2825a867f021c2cf838300fa2a1408d80db0b722a245498a8b04b71abc12d82858f9a219c36a425b8abe158424f84150f5a2a1a0c5ca7f010e167c3a78957024603d4504838300fa03de54280db0b722a4c07b8a8a81eb167c07a41238e9e1d6c4ab8a7f135211e42cf8267141203d62de85c9151602b633f8a92809f0de41bd804d116226a41ba8a7f06ba0f0c1db85db0a2e14ec297853d02462a3c544893b062602b403c804f024a1cfc057c70b0b6618ec54640ad813a058c3a9836d024213d407781931411027609f818a809f0de41bd853d127614ec54783130dca14bc54489a90246145c2ed819906ea29fc1ae83b700f2013c02e80ad015e2a0c04e81630b1204fc0a08a8b1412063c07783d30b524e64542409d8ea61bcc910836d076a1ec427a83810b52282453c809d1509013e29e893b005e2944012853b151e0c4c2978a890246145c0b3874f0ea61dfc1b6812101ea29f41a08a790702097411e404d86f60de44d4819906ea29fc1ae83c3076e013449d833f0bb6145c29d852f02462a3c54486e50626013c01280cf019a01540b387530de61d641b684f5141202440498a79150a17842d48a8d0bae11d43b1404f86261b9414288ed027e050402a818b1412033c048818f009e29e40778a510702096c35f44798282051450485bd15150cfe1e1833f019e005c2f3433f808605b4043859f06f20dec026893b13520dd453f83c106ba0f0c1db80cd003a007c045807513e628245388a7d02820e0c06a84fe84cf0e0c0be404d87820f0c026925f003a03320b6c37b06f226a41ba8a7f07820d741e185e30b3a166c2cb8a83151605140af87530eaa48841b6870b02da099c026833e84cf26a4543893b04ce01d40674267804a013c33b8a5082db26a4541816d14fe2a2c0a28a87033201dc458805d0902099c076893b1bfe385c5ba85250f6215342a78e0d1c16181c229426784ce0cfe075813c84cf009402880b904ce29420b6c0d101aa04f44428025009a2944458805d0902099c05c415f82ca058c02e80d101aa22c4026813c824714d429e80d482330dec1bc80dd01ae2a141ba8a7f070626a40a083c30afa17442c58585150e2a2c2dc835b010e2a2429c853512762a04079831302f61d7c1b68123004a00c4458808f019903761bd837506f229fc1c189a9028203742c78a83092a124c24488b1151a2a1403e817d02da1d8206ec47306f60dd41bc8a7f13520504372819907820d7435c80dd02321d743ad92210f5e058c293851d0a5603445408a89127612441e687cf1505046623985e514fe0e0c0a086e5033205f408c92210f62149c28e8a811512046c24c8a8500fa22c208cca7f070605040bd847301ba12cc372835d02ca058c068800b014a1bfc49d88350a5604643cf88450cb21a5a06eca7f0282) (ReplayFast.packedGroup 6 0x2e43d7875b014a282408280b6817316a42d88a89020a2822059c26b0dce2a1c2c585dd08e617940cc80af0172175c392922102ca04fc0a08145013a28245458105151204d42d484671509013e543858b0bd6173429085230a4a14645408a8f12762a2424884990cfa2a0c4588a93070a013c0af84c30282034406d8a08809f0d843a7403380960dec1bc804f151a125c54080330a4e14a419f8a8e80670dec1bc89a90096013c54684931506163c2468a85093622c424b8a810bba11cc0cc835d0166034426187550eb21c2c01985d712e216bc2d18a8915262a2c30d872a80670dec1bc89a90096013c54684931506126c458805d092e2a0423986e507662a3c05c865f064a00cc52840b386f60de44d4804b009e2a342498a830b1e126c458805d091a2a1424b8a810bd611cc2f2837514fe0f041ae83b7015a02bc3f180b307ae078c1f98a8b1512129c4d140b3876e0d741bc837b06ea29fc4d4804b08e6013c546849b1162124c541805d0b1e0f042f58497150202b4057848d150a17940cc91f309d6197c54786e50bae25c42d18a89094e2a2a057c7590c1e0594059807d80f20272027c04b06f60de4027849109122a04542807d016d02b60128031027a24ea03ec37b06f201f4545804b009e122454285a309222a0424a88b1135216143738473033202b45478527102620ac28a40ad86f60dd41bc8a7f135201f454580ad0b120344025804f09122a142d184951162161437385eb08e617940cc83c106ba197c351867d09da19ec5498509070a4f149d58661023a24ea056c37b06f201f4545804b009e122454285a309222a044d485850dce11cc0cc837514fe0f043a7922112ae1ec42938a8f0cfa02b2027c37b06ea0de453f89a900fa2a2c0a28585009611cc1ae83b71506013c2d085a30b4e2a245428a09091e122c4588a8100ba09ac0b28af30eaa01e43858611017200c449d404f86f60de4541837514fe26a403e8a8b028a1614373804b0bd611cc0cc83c106ba013c54780dd1412032c05788b100ba033c0b28a5b151102be1e0837906f60dd453f89a9009611cc2f586e700fa2a2c06e8a09019602bc54981450b0a17940cc8499091e2a045428527082e204c3d7882b10022acc2ae8a79093a189433784ec819f1b9c0cc805d02ca2bcc91080790f6242c4295893a819716140cc80d10b1248843d885270a562a044b9893a815f0dec1ba837914fe26a403e8a8b028a161402585eb0bca0e1435785a5015e2a3c32f86d510c6488440185890abe034424e84ec815f16941bd837506f229fc357838513521614373804b08e606641e0835d01ba282405780d10daa219c409879f0a3a24ec06d8a88815f169435783850daa163c239819910c6219c91088130986149c4588499150101f602585e50d8e0dec025807d092a17742f280af0ae2136c0378454815f01f4210866e80fb0dec1bc804f151e012c2f585dd0bca26a41e083b71506163c03e865b0cce02bc253857101962a4c06785cd0a4e14ac06e8a81127625cc50440cf86f60dd41bc8a7f070a26a4541858f0dce012c23981990cde108c54285af0cc1032e9aa86dc815f0dec1bc8a8f0dce012c2f585dd08e617944d4819906ea29fc1ae83b7151214740578a9327521b7433886070c4618942bb8a8514f204fc2d4838104be03742eb854914121d6449d81710dd502be28e86e7009611cc1bd8379135206641ba80f714fd01f602585e50d8d013e02585eb078201f2026c4891509012e1bc837b13520f04025858b150e0134547853700f901361bd837506f2013454989a900961614545858b150e172c2be8119141216f404385350a7224ec1898a8114fe0e143fe8361107501361bd83791352012c2c28a8b0b1e2a0c2c58a8707860dac29b8539151e24ec188837b06f226a42c28a8b0b162a1c2e98a6d04be29e4312866f1835012e1bd837913520dd453f835d009a2a0402780cb015e2a3406780870b36165c54580f500962a12067c37b06f2033c549804f076e178c06b86dd0d3a1b1a06bc37b06f2145c0268a81015e2a3424180cb1352066454780d710262114415863507621a6206bc37b06f201340578a8d151e035c0678a93009e26a41ba8a7f06ba0edc08f8a890a6624ec06a80ed0dba1ba47c586830d860a5c41e8f5f24420cec0b1411f86f60de45408a8f0a2e178c24185a9150a189c53c87e1104a19a40b640d786f60de40678a93009a2a040578a8d0906013c1de85370a722a24547893b14da0c2c12f85a914f2189c54240cf86f60de402780d7010e033c29b8123151d033e02780d7010e0dec1bc804d150202bc5468483019626a41ba8a7f06ba0f0c1db80cf024a2a3a067c517033214c429f8a89127603542d587b30bae15fc1b6875900aa058c09f81411412063c077811f004a00c406788b081af032c1bd8379009a2a044d4837514fe0d741e1859d0b36165c5418a871516148406b412586f60de40268a810a4e013c06589a906ea29fc1ae83c3024a021c2ce85971506035c545412586f60de4091837514fe0e140268a810a4e02bc5468483019626a40cc835d07860edc2f1817d151214cc49d80d5024a16bc542836f0d8609ac12f883d116229e49108095013a058a092c31303321ecc2a4857f06da09ac02a812511620094067417d8b56204c422816d8d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e627280e888ef16640434095891e0252201c2c30ffd066e0cd819709f61bd439a80fa87e70b0c62c43d3857e26da1e6c2bf0ffd0ef636d82f716950ec616193b0875f1eac0e5438b8aaa47248f58804870749ac169435982d62e2203cc079001200546c44079870601e41c58359096e308c3f487cb00420c9424e864b0012379c1d883af18be039417583b58bea2c221d9c2bf27610ec61928c61001201e41c58359096e308c3f487cb0042317c1d7c29f0cb21aec6f4438b804200246ae43618042356203cc00900f20d760108d5c80f301e400f80091a5501e61b08009064a01e419f8db9057e0d721bdc16b145d092620d8765249501e61c1832501de0cfc260838b06b201e419f824900123744230843512aa1f5c3938de90672495c92582050ab20dec6b9438b864a03bc26080091bce03545188569010e134c0ea438597e206f21c1c0091bc50dee03a88b500de075c06381bd01da2fc21bcc393073a054a1b5c6b50742054a1b0c0091bb10d66192835911860b3c0108c5e86bb0c4447f938b07260abc9de4359801237921a8c33913bd0cfe004800f1a210926004800f04923442193c1d905d6072a124c32500120924193822327064c749cf81ff0bee17ec63081c105b20acc1cc8b4b1bcd0c9e0048da88493002412482231b5109260048da92706092445a4325802600246a342ff85fe075c03242fd85fa0edc16a41c383860e8c188824300ca0dcc35a81c50375070e1d183110486019415d829b07460c441218065057617e419281c305290c96188824300ca0aec0df431185ca4f1a186c0a325861bd2173c2e7056e0a52177c3fb093e1072159c37106b10a5e2dc8489010d0a1610e8be100c903f639b91d901f9099e1c981c1037e0c5c0bb425f8a6e4d7212ac3b70786095212dc43d042a186210dc01315e1079e14d81650539078e30181c1037a0a7c0e69375167212cc60941d58c8612bc25685630a02021a0bdc4dd245217ec2fc842b02f60fba0cec4d31459062e0b584fb123105fe2b78443088e133c043815502fb170c2e38f1482f70f8c25784ab0bf60d420b8c6410bfe19cc0b980e905320c9c083880a82db10f459f4095812a3a620b2c315111e2c5c5ec804882bf0bbc1a48294828b21840df81c104ea01920a0c2eb05ee0aba09ec32303cd04d61f683ef09120efa092c12b01cd048e0aa884b02b1047e075801b01e9044610081ff069a0d1c088411d87860f2416940ed8bf215bc07684b0823302fc0384111847e0192082c44d00e903de2b289aa81eb49dc07340ed8bf217dc2b783ad095d037629980e681b716e433683eb07e2122c2fc8471095a158c08d40d795f60eb49cd40d58c0e016e21586430bda016a067c4fd02224e4a065c29b1c62012205cc7390eb605ea05bc103032502d624c8043019902ce0868856815f48b43c7823c815b1b241bd8bca814b0e8c36e40a19c4e1874719409d89aa0fc426a80918bf212ba03ec515043616ca02ec63f09be12b2027c52107b21b4a026c27f2749012e00c88d480670dec1bc837507820d7453f89a90332012c23985eb00662a1c2c5804f009a22c424d8499091e12545468a81150a2a0c37383d900ba034406a8139027a02e401287b703aa100a02ec37b06f2012c02688b109322a040198a87092a2a0c1ec849b151a1b9c1ae83c106ea29fc4d4804f0b16177423985e5033201742eb87b30eb21fdc0b18589098e04fc545849d0ae901761bd837900960134458848f150a1264540849b151a26a40198a870b1611cc0cc837514fe0f041ae83b70b5e16a42d88a931512282433e86e9151e29f4183837f0ffa440441e825f244229e40b1809101390136019804b06f20dec4d4837514fe0f041ae83b7014a01342e7807d15021244245849715062a14546805d098616bc2d4826b0eaa2a4c544870b0cfa02d43748a8f00f229f4183809d06fe0eba03ec3b706ba0de41bd837514fe012c01980a513522a1c2c5847300fa02740b187550c6e0284546826b0c6902861ae837b06f226a40198a870b160dd402580a5076e29fc03e809d02c61d4c3fb83c1009a013c2468493150a2a0c2d183d9151613343258c1a80fb0edc1ae83c106f20dec1ba8a7f009600cc052804d0b9e177423985e51352066403c807d150a16bc2d485a315262a24545867d0dd22a3c53e830706fe028454684930c3e2a0c6138a7900ba15dc12e813f075d0286135910080fb12242468a83151a01741c584c2809b26a40278a870b161774239819900fa03b40508a8d0dce15fc2eb805d0eb22a0c0b18491027e05045408a09031e041454483f30099028605089a9150e162c239849709262a04541807707b201742bf83eb172d01f64d4804f150e162c2f5807d027a24ec05686e716922a340188497150102b62f58473033215fc2eb805d0eb22a0c0b18491013a2a0403c80ad033901f64d48a870b1611cc0cc8025015e2a3437387b70bae1c2c3ac85b300fa058a057c0a1150e26a424b849315020fac541807707b2017470440a581420edc1ae83c114fe26a40278a870b1617ac239819901a2035409c813d004a02945468497091a124c54083eb150a2a0c03b83d9017201745cb80af0bad029606a83c10bd6034409e802502720edc1ae8a7f009e2a1c2c5847303321b9c059805d150612442448a81150a) (ReplayFast.packedGroup 6 0x11b619d82888237120c26e811b07d5119e233846c8907137424183f08a6b14d42978a98900b0aac307409d8ac60272400d1d301e2238a3ffc4cf25451ff630384290856119430d47f78bf618b23f8c5f707d91fae3018adc8fd344ec35d91348917137424547e78b2a166425547e38656223c37b47e18c8e079a3ecc4951d311f3e267861a8b1b16341bb82308f9b48ac5bd93108f6f17ec25747638ec639f410790848ec708543b18e3e8f6709d440847b182364c2a0bbc64702ee079a0cac087154207520bbc6af06860d240bb81948f5f085c15687d88cc3021c20886608123135404887ac8cc3135433047ad89aa2162276c065048218e431640c18182027a202c405010d106622384ec8273476c9dc813887eb1f6c3e0841907ea0f7235fc7db0d7d1eae25d82ab0fe11ea6321855a8f4f084432288388b4b10f42d247a3801600340018d388ebf1d7c4c4479f857e485a3c7c645053a0a649e492790d111d9614e837105311d8e10b82111cb91d8610a92ac8c3715a430d40a5814a09ca37bc6f70ec20cf419c90228ec32e3c80c40a5814a1b7431683bb149d1d7e8f492fa8ebb3ca40068e028eb7103c3164759842a083c8494753801e4b423a1c743001a000c6c147439c76001c685473f949e18b22d2c5d507b915262a48df90b4a3ac239dc1d703b20192166c1d703b2180417a82cd00c91ce61f0876d0f760a7c3bc885f14011cae16190768e4b1134039470b9cc239141088e8882cb49940b246f3a18a154c85e46eb8bee18ac8f085c50db91b9e14f82dd27151b9633e862a863b006c03c431b8bf212bc14d8375063505c61618170833f4e2412585f90bee0bcc9319217053a0c741a4819e8dc30af490246d581da034a07fc16b09f603fa340c2a90cbd12f62a1833d26110dfe38184b715950c1e32b837f060e1e8a0cbc4bd07fe0f7a0a5c1970332052a2d1c6d5230e1a04779846124a6469c00a85a30e061b848cb83d985de0f6456546e18daa461c3408ef308c2494c8d380150e061f043ed87c721a6123436b45a38daa461c3408ef324a6168c8d346d5a1a61b5436bc01b1bc51b5686986d50f821f1c92991a7002a17e42fb840116620f7c21784b3085211741fd84f1095a465c27d80211fcd1b5692991a7002a1c0a340c01f21a5032e2fc85f724fe032a18dc647095a4e2c0d4831b0d021a92369c6f90e061f5435fc7c113c51af61128b2e80db01b450246b9863e012235ac03f06324952357c317063a4e2a064c49501911a8e297850c8d3b1544613846f237e093c45b8b9f005700ac04f469784464f4a349c5f906320c7c14c46838c0224ba33fc06f00e208149f2467d8bee07fc59a8279259a28c411a467b911e13e4195854326810e3e1c7868888db11b4043467785564232337c0051af919a619d86bb0ab24d82333c0050e064132019c0330d9119462248c268c9f11ac043464d8c9a193c55686531569193e328864f155d19365488a8f0c9a2a1a331c007001a3422330c44f07d5197e10883508cb7001c6ad463393024bea313c217269d188e4c4873126e915ce30191f10ae60b1492f83ee8c3f22349ea88c5005e253230ec3c9078208d44e940f581ea03aa30dc563010d028631980a11cb20cec731461184da09c4037460f86721aec2c4460d8536099c90b438f8cc64eca057c38f015d0dae1dd836a88c7192c23145f58c861a2a17fc31705fd0bf618a82fc861b000c186428584420a122f4c2f3276914ee25d853a82e3139c0b845e7858a4f322f0c34b271d147e28f82968baf15bc0bd40b7873a02da2eac0150e85068616781a08ba700541ef423f847e3fea2e8c34327190dd61ba8c16852f165414b45cf8a6a1faa2e6c609132d172e00f8b1c85b34e0c16c435b89fe0d6a2e0c68f0d124a3c27f85c30a62021a2dfc60b15d516ce24c80c88b6347a44c445ab887227622d4c0170cd915262a4820f042237f22d3c5bf0b8218c22d2c20f042e3b2a03ec40100f914b619b920681bb14b406e436f8dca0dba2d1c0151885118e28d84bb098a4492189c5a308c5048618981208b4312440b984548b031af410782111c21118e23185810fcd167e53288ab006224aa0c8c5bd072e05440c8459b872a01221d1c3a300910df61be887510da020443841218d8614ac4c981208b2f085439e458990ba0a222c3c56b010d161632387db0e0a1f443b38211106515f6323868e8aeb16dc28985e30aed032e1a78aa5019608022b0c34502a50bbe38187c70fb60bbc565455d85ee0bac03240f581ea12b22a4cdf7042a3aea29fc2a910ba477a28cc2810a320aac1548e008a7720bc482424d80a60c7c12641dd80ca0abc0ee81ba8a674aec4d2904a88fb201c001843901461f4438b89f8835f1774303847c82230f041128110807b00243898767238a00f408a81ae8a530ff44904527a38a3cbc1f04523842e10e439e45219f563e841558f028a3f176c2f18aaa88fb11ac139404f88fa161c027451d873a019228dcf5d1ec612dc7ac45199c8a384c736426384c616dc22683c489ff17742f5850c89db110c04344eb89b64df2266c603057e099c14c437b8d760dea263ccd502b1130e292873a893f0ee41e082b706a5125e26e8786891b100400483fb083a13c42a183df096612aa245c3ef090717e425644818ad61e3223dd3770851)) (q (ReplayFast.packedGroup 6 0x28a610781f4944b1c0c37f80010fb61df438b8874943b487c7984a17801e2e9a509c33925cd284600a800f1c69283e526934494170ae414c49c386720cdc7cd49c193820a9c4e14921801e24820f1c20503c527ae00789ea919f131446748999426289403f8898873b30645f4839d0d1d28261628064940b12cc0f049f78ade035a4f6c9352321279695b8f5a93c7150c45249e1854e11b24efc33d240d2776153833b248d276e1ca862e93b3001478149cd800a371a3a2c559067a1d1243fcafb10fe2a624e5cf170026402a4e2c9c5000a002c68449c59a7e000c703493b927634fc0038f2c9277004449d48fd9c06000c69d47a391fa1e8c003801119fd270e155905493833ca41548f46937b412c0068e4e8cb7196c42049bb864a35b40028f1893730c946d980051eb126be1928dcf000a3dca4d4c3251ab6001478449a5864a368c0028f4c93470c946cb80051e7d268647989ec933f41d40038dce92ff25fc0018e5a933b0cfc6cb80031c9d266e4cd8015001236024cdd069000e36ca4b6c92712d926664cc8d1f002a34924ccc00700123aca4cbc9971a3e004468d4997800e00147464995932a001c0068cfc932b347c0018df6932735540018e1a9317365400490ae930b26146e7800f1a31261600180091ced26064c08dcd001e345a4c0c003001239d24bfcd07001e368a4bac9751a2e002c6a649758006001470a49739ace000c7124971a186003c72b496fa69241ca4b6c9f7209525ae0df93cb038125a6301916c92cb10d45604961853e188a43ac80708722be403f89f880c71e643be833903ea0a24102806290c71b4c86948158672200637f88148f9b42bc3b9c6d3216913b630484ec88eb180c3e6431388ea0c4a231c3d708c50c6e18d88628b5f20041f640af8b5e02ba2d2c0550b491d8e0f587628c1b1914306426984d21dca1b5c3b906d520462b7815489fb164c43a44f789fa13da028c05112491d0e2b78810813b111c04e45d58baa1d0a4afc60b01ad1ad608386b486b7129c1ad45ad8a7a25ca27ac645218d02e62d680f3017213d2293c00f0a4d18560cc8614877b0ee41de495b85b60ddc59749598da6414a4abc60912ab032c2fe49538da642a24a7c647126925363408f4492970cf44b649458bba48da4a0c5d90aca048a49dc0051b0124e6164880a806f045c01b492f8a6a1042495c00d0fb9236e37f88da8a3700440038d4288c7146c23184b92281248638187db086e27749b848e9855223a248ec24500c923b610b843d11d924663698f848d0f14dc3434915a392291a488c21f00c9243e2aa92f491db23b4000490d802e1a722a0cac715aa0ff4259854081e303c4985469d803a1a72481c8bf0c5523f63d18d03000a380247cce37000635fa47ac0031c8d23ce00a8d40913b12e444e930287571bfc3cc82a90756477a476c8ed238123c619b8c7691db0a7c29348e9945606c246fc2a92381236e3b5879919f122ee1278b9e91670034904486392d210fc1ba872a8fbb083c41c47a7a02222ec3d3903b1ffe067c30480b10fb91fb610293d283d307a40e546eb96661baa3eed027003640e46b9936d144d1e9e45d9011206640ec46d8fff20361e9c43188b3207a0ce42a984fb07962ac43ee87ed0c26007c75748b39f36154c459801b1aa122ce0039209003e118474e4863a07a40d481b868113d240e446f8f1e8f4f40cc80d8fff11b640ec80888b3093a3e543d3902d10c613ec5818b37000e11846b580171d551e9e00d90331f2a007c27d87a71af60f2c68e47a7a066001c58185530f4e4102459d02720764044459903491c3073493148df8bfe1ea2354c2a90d5123762a1922891b7008480848cf855a188a466c20f12b122ee45d902e918b13ec1e548c188c222f62a9920891773ffc00a90112066006c5199275206d0fd621a83f49173100417748b385e649cc49488af803622bc1ab48b1886e310a457c3b907760e540f4926291570aa458c91c086370b0c26f831a915323a479347778eee1072452c1f5156e492a451c0110dfd22862e68064913f2b5c44ed1f70f3633e244dc00d0dfd225e32184dd0e1203d23dac5bb0f69203e2e690cb24fe019227bc50909ed141e27d8ab08a07191c26e9229153215d428185070aee17942f683eb101e104235fc0150d7d224632386d2911b1acc445c84d1061222621a809a910f08148fc472f842210d400a872e8e730a7c562472f8b0a1ce420d84b30a864e6a351c4370e5d13fe167817324be07ba266c339144d0f1627f86a307890146167817300a207ba1e9c2a51331057e32284cd07a5051615f815f028922161e08c5e910719942fa4881857e099a2becafb153215f42dd8aa289ef2bec54c84f72725174e20085d290ff484c5514267a716099c500487d8c024c7a43dc2c516ed134626881d4880b101c202402d869e00b243cc42b23724c8223bc48908ed21d6253929090e716ec3474871a59a18aa437c3bb07860d4a436c37106a521a6107800d14e91bce37990ba90cf08441078e6a90c7154c2ac902490bf150c904485990b2217499f901c90bb0ce419b904090b3439c8a9833d20512116230805e907b128c911483ba4a22402334c2a90cd120ce9db813689ef13dc55147b58d0e1ed434747b78f6e114a0eac64303aa15a425748119c72114a327c4650c9d) (q (ReplayFast.packedGroup 6 0x69c92240fb9fb61bfc3cc833705120a7c37d873702d613ec4be80fb096604540748f6c84331bfc3cc8289054e0a843be82190e9a151a10cc4c31ab506ae01090f30e9a3f0207ec4b70ba5025687b911725fe3982041c1650042020c07e90350042406c37d800123b21d9c04a85ff0432139c0d583f0843317fc3c88289067222a204ac219012a0aa426691c10422410204ac6f90ef21bec7cc85f309f625f48e081f50966025210cc6a9238208442f98f210b623e5a0d5d1f5085e1e4a07ecd511aea35a46b8870309f608443f984a1238229d437d84b30356025614180fc810700840b286670e3a0f5c06882190dfe1df434a86ff0f321df404189e7066e4c041448fef053e3cbc4be40838dea47ec37f879922220aa448d91c123860b7410281cd0c0e072c11b80951cbe028c10b808302d63f0a04ac449012a01ca10cc6fb0e6e1bfc3cc877d0a8e19ec0b5897d09f603fc17082df033603ec26185250552279c8ef83052382470c5ad832d06da0862333c6ff0efa0084333870b22124c047bf89dd15511c2e37f87990efa1cb419b9301153a0a2499a82a71f1d199e37f87990efa1c7c3338695a212279c980919e8ccf199c19b93010d2a0a22333cf5523820814333844900e9025604a8aea8ccf3d5455386670976445c10b870a8e3f1bfc3cc83d10e3e0a223c9c5ef105238b23c8c2a70c0e19c4792472d8bfe1cb415386070ce23d5a396c6ff0f3211b49aa91208cf7369c9808dda8a8f355c9808d5e89871bec39b816b160625f427d8547098603ea0d5c2a707a235340b9c6070161059659180071a562c8c0038015004205943d381730cb6370c0b584610c12092c101832b244a15644cf4173835605cc52884dd181a49648ee417382ca1e9c5918007002a06ac01081730cb6370c41f8dc482e7008433d8609049630340b982028cf7001c33d8d5d0c12001c5a6824b27a630342e68203040a0cac8ef87930f221cd43b3872d039a072c16e855d01fe377a5a6cac9107e2b4233dcddd1ac220fc6ea4165964606ac30581651476175412593d3181a28c4101835517ca21c20b2cb23000e06ac6b98007002a00840b2865b1b8a05ac27d92b5133d05963058007001a00840b284e70bfe02c48fa8d1682cb19ec0b28b4c8cf72bcc68041658c16092c9e98203040a0cac8ef87990f221d2c3b3867b0e5a119423581cd077e03ac0b281ca969b2bcc68a48ab8c1222aa5a3c5f70bf6156a405c60b168d05ce010817309ce0d541dc880b01cd2d267978c2280bf1004598931500bd2cf6154846c835700845918011000e1e8c4798d370c12092c9e98c0d0b9a080c102832b16920ea46a583d123be1e443b381ab15b2073459e4b49932e00440038d3502d62b1427d92b51a9d2d1e1258c0d0bfa223c1aa867d17ca18aa571cf6f15c63e02413c2050656209a5a2cde9080245ba5a1c4610e212d062a180d4967b15740e54b3982aa0e5c5554a0381ce280c075493998ee228c3cc471d89ce05cc075893901cd086613082188a47201c38e8522966b137491485f907e12cae31f8b2989be03d21c1c3a9070504de3a8813696471bfc58ec7990ed62c26304824b27a6080c102832b1e3606b2510c0110c12236a1d6c63f075a4df226dc5ff09b647d23d8c6710aba1a7c58447439e5e2882048c4490ade03b43a180910f6238aa58cc021161b2c1c45a8885845a49ec4424b078792047462f440b8672102a474c24b27a6223c10288e895e711242df801b26ed2bc61548ae895df172c0aa48118b962042576c33910d123a619588e895d31bfc8e0879926712b8e3a68f0e95c33cbc61d4783a5fa10bc3c146bfa6021c1435f403b814600ea033cb2b00cd2b6e7e98a071f9123b600688ec953b0cdc9808a9d05112b6600880071a992b5639386b28ce7137c3394ad3a1de29447a74ad1801a001c6864abb802a2aea564c00d000e343a562c011000e3512561c4fb1fd52af610886189577001c6e24ab780423f4255ac007149329241fc9296956700540038dc28d371a6c0d84aaf867228a2556c1890ae12aae1a9837111092aa67c191a124864512454d041115240b2553c5811ea6085c7024a9f883210a254ec2a71e192a6e2008dd0952f08dc044415d89764a9a033c00502ba028c8f6931300cd2a5679580051afd22c600788b09527191c1a78441143e48bc0a9856b0165296e52d8d9092b70d3c50f8e3112b50e0e26e838323b927664ec8d528cdf19bc7944a8f8bfe4922546c56f00b528ee26e817b01b615a451d4a8b846a223c1dd83549513000c9044a878bc6176c2b84a8588c22a0e381848d8f8e1f6c3e0848c95030cec9a04a7fa7362dac57d4723867a05a63818722811305a404443ad875a12c253ec56f19da05540be810f05a21d0a53dc013160129e62ed812294e314249134a6d86b6144c2e1815491eb23d46c74a6580de022c0a945b18b6220b21c1c0e7063e0e0a115c003045520f62a9883c94bf10e400588c894b7001479c4a598966201252bc33914a72b4c9724a518bfe18fc2ad4a4589762e8a521c6ff042a40c23f8c44926ee05842ef8aeb09321fc251ed09d067a400a505c2e9141528ee8e980e70ea210623ffc7ff0ff913463038a3100b6134430d4a358c3628be26981d4945b0ba490b47838f060fb215cc2e905724e2a515c34703f9) (ReplayFast.packedGroup 6 0x96a017c083005e409a070c3f9120d037e230840112c902be0108fca810b00847e7402f805e020c8a386ff0efa0844085914c805f020c813802f01063b52017c02f01061c0c3ed913316864532033c909124500be017808321c900be0178083229618f4405402f805e020c03380af0e061f04042912900be174c27884b3095a190c8a540858df61d2438188530f82182c04280df00be174c27884b3095612b42a1864322b2297492540df8c1600848968fc900b605ac12585430fc6053a042d12b00be174c27884b30e0e4552033c0af14762bcc37f86fb00021dac3a48717010a3d848a78e6b00ce2412042c6ff0ed62bcc8a480851c0e1fb448240858ed6085c34d402f81060214017913f0e0602bc30580df257244a2017c083015e00bc381800101c2449420092ff1cce17348a1824b181a1574629803c81c31fcc041860b01be4ae49e98021040a3f248e0829f1691037e305912b00be13ec0108ada805f00bc48480de805f44ac7ac802f2249037e23185d2810b020c8a38083015e021407f913d0e061fcc06f80e081ff16fc224937681c34f4c6068021046a387408e8b4881bf000438b82170e7a189c217829f11c628540754085a27a1bfc3b586fb0e6e4524017824b27a600841028f07035a33cc07f402f8dea47ec37d87310e061fcc37f876b13064bec25d82ad159a0fe407080df028600bc04240af9b7a02bc6d993631b6e182c6df802100b6092c6ac854304060cac98440af815e36dc51d87ed07a24702057c6ff0ed61c0c3f993d3004208146ac81b1053e2d241e8408382ca020c0038219015e265c4cc8d210506349c1828d2f14a234b4694930107161df2141c3371332001c008800d1a5a0a3c9808d2f0ef6128419642198106001c6b940af810600540b28219015e0cdc14184c3075223cc559843f08c2150c912816b0545130e003801509862aec5598021107e356a261c00707b6118426185ff066e084498092570efa10bc8e483f1148e139c56243db800e3742141c007002a371c141800700220f6c23084db0c8637c41478dec89b7378c14793011a961df49f692288507001c14183db0987376c41f80211abd0a0e147930107b637743be8461122908660038011001a00540578219050612842ea84d11b99128652884db19fd0a0e10c8337000e0044006801509420a0c2ff8d1323ea139c6a444a184320cdc00a93010ef60a0c196c5ff065a112498584270bbd0cb62ff8007001a1e8c5648d1909ce155c98b863d1a2d0a0e55d899f03160a8a10cc0070432001c006801505063722151c0210cb50a0e3f88d1284330a3c6f240af800e36a2041c0831d5a020c0b282191d921be43bc93011dca491429682590e061f6c77f85590e2202bc39142198106059415182191d920cb476486fb00021be48ec8779260234b420093011dfe11b44f0810b05063a5a196c6f90ef24c041d48edc84330a8c0418165065a08621b6c0211d510cb638186fb0df21fcc8ec877926023bb419b8289053e0a9c77f8ae11d2d086676382190bfe4d5476742a381060db419b832d144e0a8a1b6c16501063b22196cd2f060b0a3c69642a38df21de49808efa84333b0c3a6811580423a82041c16501061e9c38186ff0efa1e6410c811505464c04182832d08c248242a1843f091a23c46a4432d860a1bfc3be93010f3200046e98401232649144ee846d05063dda182c6ff0efa4c0438187db060a11849048b430a8613ac8ba43058efa4c041d4915c85471c0c3e087db054643fc5a18db10802213c88d42a38e061f6c1518b43075243ea151d10713ba2b4a08ac16501061e9c08a87030fb60a8c5a1890f23390a8e37f877d260245fc37f877d26020cdc37d87490f321c0c42987f305120a2c15191930297155c47d887702961adc11c8784822b1e9c37f87990e061f6c1828b4302290c1687e910713ba11b47a7829f0e85086604187a702ca0862141c1a70079086637f877d04324c044f387030fb6463c5a191ae8433444415491c3039a1bfc3cc891b05ba43fc0e58021046e4bb47e04115921e4432041c083022a0864182863f0c9640f419c8a7504220a0a182c219022a0594182832d099a40f2196d043067217cc53a43059aee0aa48e082111ae9086608a81652035045604186ff0efa04544f3930104320cb418284010dfe1df4980833713ce1e640008607051249142d182a7034e31d401e8f90865b1bfc3be9301065a18fc30392a90bf90cb637f877d2602279c30385a318ea46ca10cc6ff0efa4c044f38219060b18fc141c6070b4617f210cc6ff0efa4c044f386070b4631d46f841158df61d2438187c1010605946d481150ba612cc10c937d0a8644540108a811f81045608a821980421bec3a486ff0f320864154846d222908667e2911f15022d0488e4115a1e603ee31f93da810703ec81a80fb010635cc010902f0c0e1f0c7ca40ab81562c0a07dc08302ca1bfc000877d0f32008407d811513ce0cdc9808ddb04321004598842f060a0a241538607085649142d18543034e4d549848282860b279c8cc4219a2c645840d5d35522c904566d390f11f7e2cc40b5842f0c0e10a422e830d26ee397207dc0210dfe1e643be80010356279c19b930105120a9c10c80fb0e9a100408a92450b46069c9aa8283807a3c4208ac401054e279c0008ae3007a)))) (q (q (ReplayFast.packedGroup 6 0x181c04181159b420d84044c7031606207c2a189b11579020e3038dc127a6092c6068af3040608d4195823f0da22b5437d404f8112013c041811503363b6c31f86d31de5066e6958eeb1db6056e20082ef16620fe49f7411581060ea4044804f1dd604460be8ef88113020c044802f009e044477140898112013c041811502b63b8a0b9c0211d45056e7758d2b0c0e192c76d8ef902b64d542d189e90cbe3a5414f802101ca317c1e483c10f61056e77e89e90cbe3a6c1b6829f1e5e30b208ac04f1dc6020c2ff804f26aa3bda044c089009e020c7648ee31dd6182c08a86711db634ac1258b1d0042100433e87c51d4a252427d92ae822b3b846988bd717a6008458e84011d521f143df91eb09f630b456384a507f612d41894089809e020c77b85ff0c7a2c549a88ec4809f020c017804f022a056c1d484610c7e48242a1843f011224647b5415b82b6118431f86ff0f3248242a1843f163a05cc7a686d31ea505ce15384c682b7118442f84ea822b020c027802f022a044437f8799231a18fc19c8a7518ee08440108b291eed0456041804f022a18fc05c802e822318fc05cc0ed1629013e0178083017204440278461119210bc044815b08c223242178173067229d410280750ec505ce6f091a101be459a0adc8d11f060ce453a82111efd013e38184612412154c2a588c9085e1fcc325808907b2056c668804f00423f7a0adc5ff11a2056c0108f12809f13ec0cd8c23009e21120adc4fb18460fa442241118172020c08881730dfe1e640ad80010356467419c828918ee29d410881a71bb607b47bf41ab8c964b740d5417382e606c20f6c401007906c68c6833914ea08448c341738c9605cc30385a326aa45cc6f687c300423fc20b9c21114ea0ce4010860722de3fb43e18de8822302e4088808282b745fc2059184822304448c385ff26aa46dc57687f11d1504461088a75067246340b991b0817302e4591910908c248242a9911481730454017808316464424303813f1b5202e488980b121e6397c1c68b308173181c05c90f30162444a041c0831dea04444eb8ef8822322ac7644083810600bc0ad802f0222020c0d88461011248244648543085e07b4230870322d612346f241ed966a3e1a044c2a70dfe1bd490491c10f3247ec2a18289065607b404441b1810600bc0ad8b232221020e0d886ff0f32020c11591df06724632115c083231106c60418114835b2c4495041158dfe1dac3cc8b0921fd044608881151dea0aa40f591c12386234c10281cd05ba072c2a48243116905f637d91e90aa62ac41fc9208822b020c088817d022a22ac76341158222020c0be81ad115604520d6c111010605f477181ad144e2c0c1958553163e3b420d6c8ab1a4105f67718eef1d9a2c748f580211e02141c75341118222020c01786ff0f3205f48ef833902b646320bec0832312118490491990aa646ba088c111005e056c04190ff115604420adc4610dfe1e648ef832b0552234c16e91c3039a1bd48fd92090a862a5c0e541118042020c08884610dfe2c7488588bd223d04468c091031fc62c746068a2123d63de461180958966280a041c02f01060254088815b02fa1c0c0d687c102c905f68bc840b22e1056e154856f0dfe470c4698799039a0b748ef81cb00420cac0ad817d23950596200856f0ba62b1c259842f0f6d04460888165102208ac30384010ade114c2178ac70f821e6c0d8422b8c0e2a346d741658ade204487c8a710f1a048a088c81101fb181c546911c812b020c04a811102ca3b6c77584b701fa34cc19c91df0f362b2a0b2cd2f1dde3b7c141829f164a03ac2598021185a3a9a088cb231d8e348476680fd1d850256041809502221bfc3cc91df067245bc1bf919c8223020c04a811102ca0c1407ec401055203f425b805918621f043de84f30f361f948ef8307123505961bf8af11b4d044647490f2812b0254041802f027e04448b581ad166210bc303847a82231bfc3be811102ca181c11591a3155e39fa115c0b90f86008471041659a2a2bb46f94111a2f22abc7394095810600bc04a811102ca458c115910a82cb00bc0418095022200bc0418165080208ac303832d167e0e36217847a865b1ee43de91bd23d224dc27d80211f8908ae58e85cd14621efc066921d167d059687b8b1d23d60594252854315dd059627d8462822337746d68dcb0c16044444e8d4b08f6280c010842f0966358427d8808812b0254591910a812b02540b240b98802028c01d80010e062cc40e787130f8e2b5c217803908521174186822b07f60e3405c41659646445a04ac165012a0cb421791d311c611742a184a108024bfc58e87c500420fec27d8e2089432c0c231c0211fb90cb697e8e7327ce2c720d8c1b123bd0a0e77d865f1e0106c61958158806700cc35d8a9081070a0c04186ff0ed60cb415484cd036208448d5432d8dfe1df419691b5155e1fc4744432d842229d419c91ae860b23a4884428385060c14474910e860b0a0c3f882a925be23a472f42a38ada4cea141c083128e2c748884083835a020a10ccd2d0d0234ca0d6c6ff0ed61e640d682a923be06c419c82111bdd06b66f9840b1bd5020e3f886ff02ca020c1548ae91b55059600086ff0ece020c1548ae90362085c6834083963a36b2017c083005e001c6dc4143946a016a085c16d136a) (ReplayFast.packedGroup 6 0x11201bc5810a3214841f280a3006d05fe3cc906720c63e7c7fa846d15020aac832854321ea3caa0a5c8110496303454593d28217137407a40ab83620084017822b0156052c08581e5000a05fc230818b1f5e30247cf8b370aa60ce48ff841d0eee08e43eb87db23b21c14145828903ea0d943c2418b88c213ec41f83cb164e1e9c52d8543167205620bfc02f02fe3cc2085c02f04961824010820303ca0cac002818b08c208bc058810b1f5e20f47d5410b88c2008427d8b37107e042c52d422fa13a06ac7d6418b8c12092c101832b004242047d28f310316042e08587a684571fc40554219800a3cca0a5c1b10156052c017802120f2118445e8faf03ef13ec1e5909083cb36446c288c51aa5052e01784490c0e10ac2a1802116063e9a055c0ab005e052c0018e40829700bc6c440ab8156052c0d8c02f2105052e230802f117a4242055c02f20f200bc37f877d0f3206c4055908920ba0ce43b181f4815700bc37f879903621be438c86070432034482f80210156234405881e481571bfc3be879910a21bec3a491e9029602ac7248b871c322e0c7228e430672298c58186bb03ee0a2417082df0a9a1acc11c83d281571be438c86ff0f321df437d86070156362c84b8c6b21263ea4051833914c6128c144920705c20b7c2a18545054a08e430a8b7f085502ae30392e5067236447d780ab0b2d052e19b924505120a2c1b2814b1c924b9484b4219805e1bfc3cc81b1106a181c10c86fb23d21bfc3cc877d004208ac0588e47213a363c52b9094845708ac7008e19105a3912115c22b1e7234e452b8f34845708ac19c828903ea0aac3ac422b9f5e20b484d4219805e181c795906720ca02c48318a4520c106c61258c0d27a6223c11a832b04ea06c20f2c42f1c8e42542cb8d8e8363332c145402f803600ba0cdd2d7229102be230870307b2310a027c461100d00ce4d3842f013500be0178033000e013c6918995132e26641c187f100421c74697810b04323482027c033000e013c4cd893b0cc61fc41c180211b6a36dc230822a809f00cc0038015005e013c05785d511e600844cf8b2b160e372c45a82a9040a0d446d18811044a37246e18a030d76118425986590a7e20d419591c9127e0562057c02f009e00cc0038011075202bc230819b070600841e881f11282353c6a58d490d8e1a0435d8acf1a7a172c12585cd14322ae403d8b3b1195066e003800d1a2102be05780910706146a057c7a30bae2b42027c04f0066025600380151b8d013e0278033012a013c20a8033005e0084057810b02ff1c74586410b8b96303438e81551406164c2b885bb0b72245a057c00700222b146a788c51a690256003800d159234641e584fb06b9013e0198007012a013c28d8dd31b4a375c010871d0d023752027c033000e0034303804f01621fc468b404f8fe2013a04ac007001a34445798dd0809f344c68c8d070d023452019c04f00663b52041c8d502a500ce019804f0106118404a8db9015e2a0c89440af8066013c0418db901be449a04ac4611b72025489488b9227d025606f9125225e154c581817e8107013c0178083012a18fc05c9132812b013c8998033009e449c6dc913d0c0e00843e18fce810700cc027802f010602540579137224644d489d87e9035a3d6c0cd90e102162c64732419b8c1244e40b2c60518e902be303856f00b61ca4229845d08d644b420081650f7246f41fd84f122aa45648a884ab035a11dc2698f64812b00bc02780330106025489b91232262016405740958c0e449c20080950336450489f914521c61aec108810b1cce11ec2178619136a2b1a0cdc19b229e016455b419b833600845038fd2833701640cd4095a24e4f4c1258c0d040a008489e81b1012a453c02c8fd0812b100411780951fa60f540f281ad0d8a0734783829f03960bac62f409580b24a7461680951ec508be8aa80591fa906c68ab80591fad05fe0108fc8822b008409140839b6a181c0418a8d1b7d020e3038dbb1b7a36cc6db84b71b821aec08a86070b96092c0aa82030a860cac672403380660ea4041804f227a0a0c010817d1fad020e01985ff009e020c056d3552265020e027914a8067013c041803308c208bc0bf80ad009e08bc17781b082ff36846dd821102fd08be019804f08c2020c9e9820502fe06c4056c383015906c68a492b71ebd05fe6de8dc11b761aec95b8d3f0706342421c920d100d00ce027802f01060a9c0198305036205fc189913482ff175c04881f1045e219c0bf431384220c4c048838313c90c4e108822f0626175c899431383e227940bfc56f0c0e48cc215846b02fe111c20c84ab0d8e14c432641b1a29e44dc07680910c0e06c2182d0ed21d2438487386bb0ade175c048860708563d2c72c842f0f5d0bbe8728211228d0a9e0178811226500ce0178dbd1b6a37042eb8091102207c41e8822f1a1236ec10b80328107013c89e8083009e00847e7828388c213ec59b914c845737046ac81ab89f62cda056d1470a4639a2041c04f228e013c89e8083009e02b4899804f0c0e06ac04241b18f0639b20d5c19b21ca084404487032382194c96d419ba1d2455c108808914ea1ab458140ad8c124f4c60680ad004244cc1258af30dbe08d413a823f03961ba48a4914d1f9e39a435d84fb01462392041c04f1b7a36dc6da8dc10d76)) (q (ReplayFast.packedGroup 6 0x3e601780330c8e2c54055822f047213c454c8afb20424484259854302d61c0c98486f5106e0cac19783350e6a24a450082dd053e19ac07c91c323824474130836f0cad08e60178033015608bc0f29020845f001c00d8da884570ea49d941e58c8e4cbc16e938b12521d9414f835723860e5462941ab801a4b7c373932e82e70bcc494927319ea191c05c8b1527920e3c9c8414ba716052c49440db8d5e49c2055c1770356496a02fccf505e60a7c06d89288067017c0198015005e05cc32282f327620a7414f832b0156067c884417380be466a08ac0c300dd017e08a805f00423a9202fc05f022a00cc00a84fb0e061fcc1fa8ab11dfd017e08a805f02e60454019805f005e3ba400d8d27253a016474983b11dcd04560198015015e00cc017811503ca017c8c5411580be0454017818b833e43fa08ac05f220a062c8ca802f01de13ec28885cb01b21e9c2bc872080bf00bc019805f0456005408a919a845700bc02f9109033e466a0d5c24b111e303480b860705ca0a4c03286eb1629017e019802f00be00541bf81ab002a2c040108f0b1fd20ec40b241ab8c0e005438187f325ae06ac322864100361f0c6f841ab83562c5202fc02f00be08ac0108fc0845700840cf8fea80bf00cc00a802f00be181c581855700361f0c11580d91b5108ae80d819f1af1017e27d9115033e017c00d8df483ef005449a41e5802a04520d5c0150e0624d43f992d70b45045632282f3022903661258609154900ce01980d9000e006c6e340d9805e036417986450066067c90b829d053e0cac05590f28223001c00d8dcc81b300cc8b64089907e3faa019c0330036001c6ec80071a56001c006802101120f6c2308d5d09f62cdc6f440898fe23442019c089005e00cc08880d882970a7c19589d4822319141799217053a0a7c195910913aa465a06cc089233500ce017819f049618240198aa50f4e3bc40cf87030fb6460c5a191a481130364044814b0356044477141ab805e19141798115004243fc2308fc109f62cdc88a414b9dee0364044814a831700847f2414ba31611840b281ab23610226044802f0296181c32282f3053217a4368829f053a0cac05580211f82443c27d92df222a397c38784490e81022601791130296181c044816580423faa044d1ad236246a435d8088829719049ed4115a42e0a7414f80db865602aa06cc02f033e00bc125860900662a943d380210e061fcc5618877236103562de81928157481c8e1823711c100ce017824b0c12080c1a493d3181a2bcc11a8b33047e49b44a4402f805e41ac0178eb9005e00cc06a801b0155035601780db01aa052c00d80d903ee04540b2833918b6361483f86ff0e0610043218b3114ea481c3cc88510f820f7c145828909660da43e484ae82cb416c5428d7e822b42045428d9081ab052c30380d50ade1ca4235811481ab00bc303814b006605940c5801b01aa17544d085691462075426981948317006c4b74165805e036c0a5803303ca00847ff860726321be400d80d50316150c984905f1f5e354c7d486131661036e0a58033005e182406d822b0042006c4d0907316560592115c31d01b7036c017814b0066006c837907903ef11840f8c703091a36220f2c02f211d036e125814b111e303440880db06a9062e7d19073151a016c9b78ff88297036418e802f210600bc0a580d90042006c0f281f103163e920f8c40109f6211483c418b91823eba0bfc0211f59052e01780d90042420c7d3801b026f181c3e18d8881b70ee41dd8bd927750366017803320dd029e19b80a7051102ae03c906e806f41e484181f71f4d00ce00d8021031600bc01b80ab0066036c4a08383075204dc3638a5b152a3ccc0f880051b1636341f286bb0c1e03644ae40db8066062c01780db01561e9c98c814b08c205fc44b908e82ff296c1ac89d88297361483f8005112e3cc2019c18b005e036c01b80ab006625041c183a90d8e07c409b814b08c21bfc90487990a8605fc321878d04330ef40c9815482ff427484c8f3714264192019c18b005e036c05587a70dfe1c0c37d87990fb61d2410c92f5188600cc5a18543085e05fc84d8b35243e3ce210cc6ff0f32416c83f83a9112e287483e418b805e00dc055818b070608646c4418b805e092c304803704060cac05583a907061bfc3cc82890cee3cca0a5cd8521023e9483d8f3120fa045c35d82ab12b900de01080ab0316036c1eb802f045608bc01b84610f4623e447a87a92596390423e8d88806f08bc23086ff0dea1be4904877d0f321c543ea85430296026c2178b350472298c19c92e905ba0a2453a8237039607341d48036847338dc0279060845f36148408e3d20f6295c82d422b81b602ac2e5824b0c1210b49e98203046a0cac599823f04ea25242e281cb08e20b742f2848902361e8c4f8418b81b61e9c01780ab045e08ac1d4818a845f1e8c44b88f4845700bc12586ff0e061e643ed814b06760a2c16e8c0d27a64b140e5414b9c924204027909681b702ac303814b089228c4575842b0f9e036a0a5c0210156052c0d8c6070ade1ca42358122829702ac0a5802f01f6062c30387a309ba039c26e817b01b61d442b48a9e83171bfc37a86fb0f321c543a4817f031640048028d651c463fdc529418ba6324914296828b051208dc16e81cb039a00dc26e80e70ea2) (q (ReplayFast.packedGroup 6 0x12d60028d1089570ad403241fd81960d3c2e88b7108824e7c0fe839b00c9129632384a385e2118a250c4a10aea21fa250d39b242629fa245c4fd0d0e13ba241d00f15f511f6157899100c911d603282af24f911c617886db1695118e1a5829c880f131432c43f187e20fbc2038418849b01b412642938ade0a4c2c6847502b1114e129891c888712e441d8232871f4b9421e838e883b0f0c1b992bc87f70fa41f2405f8262017a1a0ca3102850ac6538870907b62a8a137c4930c5d08763218920828b0afc158814518bd07f610e81bd04de07f218bd3250446432c2fb85f9037617c40ff8299062e07741a043f586761bfc3a1879910910ac616282b1037d0fa61108347165d0f96120822a87b7176c2db87b48457080c11581fe86a3182412086db06a2299c31543d9857e13d462f43d587860f04165822925790f4e2008da887a30afc2fc829905360e4c37080e5020e1a4c0ee8c5e849310d412443cf8dfe20721e5d36b02b10ec61658818873b0cf42ac88f6871f149c3ba438d89be48521c1c2bf0c190dbe21a84371d010db615781bc86d312cc96a436590c24e7443d806486c3113408c435d8306054a11cc60304710d461208630865b02745a3832c866b14bc208432f89ba122c2418913089a2722196c44902362baa189c5bb0c610c162d3851285df144c3f342e18c5618c4249847085bf182c1208871272d0b6e2dc83bf07d6011c07342a7869a03940978064854b1aec55e429383821b3c3d9815885070ce4972413d80a204f211fd1c923d6106c4738900835f0904317413d8a1e24940d78275027908e611c884707e213942024239888e110c20286ee845f2f7c353422b843a07c61a6806483df10bc0a341eb87ae283a01dc003007507a650889bc83cb18f450541af859e07ba0d5d04f033f007c017418b92be1f842a18a3682ff17644a24095812a4e220b9c9ad073905961a386bc82973fcc3a68f9c826f25ec39e411f8db206ba088c461130d042e322895481f7150c92540db8c0e190c2fe80db03aa17ac22187fc81b7133c1f387fc81b311ac27c40ab855611b204ac4f5101d017e26980e6806f00bc828403382d6493a017c02f00663ae2017c02f00be00cc0cf905f012a00cc01b802f0156017c00d82f30c8a0a743f8832b0066422c6c48a531c8100de0108036812b02ac019802f01b6036404a819f01f5025604a906481b3036482f40db805e02ac0f580db00be03ee1798cf524e605cc07d40db805e191c01980b920f200bc01980ab211e33d41798929075217a4368832b0036191c2309091211642346c487770d76150c359922910a2215479940ab8066042c75f810b006641cc019810b02fe00cc085802f01b6044408f8137029602ac832414b845e416a09bc111023e10541179064823f036483241118222047c18e80ef20fe181c801909d147a277c98482370a8606aa08fc31d08c21c0c00d811e82230c7400d864702221184381811f891a363a088c0b920fd036e019810b01b6421a085c0db0066042c75b8eb300362664019802f033e05cc75a86450da63aea085c03320de00bc019819f20be00bc01980db0216118400d807903e2420a085c111003641e430386d51b0e100400d8d8705e6191414e832b00f2481c4c68237085e498c21481cd26ee00ec71f40db806600bc02f802101b63acc74f801b1a3e01646168ebd09720ec474640dba0de036c00d8079015e042a088c2f30c8a1d9414e819f115d042e00d8079026e41e206dc2f300423e8c7d7801b242e21046a9829f080223047d280d325d63f9c25b926f1245017e847803381b600cc017805f05e6042c088801b1332052c7794111833e3b22085c02f0066036c1798929033e0cac67a829f0036033c02f82391d923bcc4ea810b132d03e632380b881b7017c77b409581b202ac117405f805e00cc07c81110036036c04a805e822300bc01980f919ea0bcc06d82390036008402f8011000e351c085c4dd023d03ee4948647279215f4115868881f3042c017803301f2036c07d8647017227b44a7846122e61c0c246801b1bd9042e017803301f2036c08580070036379a085c64701720ea4323918b235246b423082110b0a4adc20e88dd1f1103e60b2802f0066036c07c810b09e22bec2a180fb20764c2419e91b0821740ec0f581e501f7005408840f981b600bc01980f90f4e140c00d918b15b2252c8d840f9805e00cc3238b150c0e03e42788a9915f61f3c1f38465085103e600d802f0066191c06d81eb01f224a43b2835707720eec12881e881f300bc01980db0c8e062c0f580fb07860ddc15e80f881f70b9407d80210c8e042c16d418b803600cc0178a0101b607ac9c582ed06ae47741b983c30c8e03e645a87a303ca17bc41c40db805e00cc06d819f02e603e40c5801b21e6443c6d4801501bd03e6017803301b6067c0b990ff08c203e211cc883153103e61d482f312520cac67a86470bd2443c88891150da21aec35988512392228c20e88dd1ea1036e01780db01b2444a06dc02f0066008406d80f91f8e08be0108647049618240d5857515320f3c55185bb122d06ae57d85a714fd03e606d802f006600840558fc681b700bc019864701f21e9c06d84f115322bec1e78543154616ec48b91050d964bd206dd1130496036c32386090bfa203c74281ab2351) (ReplayFast.packedGroup 6 0x38c15e82b7053e17140df86470ba64edc54c939b01ee178408485430ad6019407a80870d26307c00b8679089a054c2178037040a0cac20d88f70fa21bf485040c7857a0adc13186470bc2019460f842f01ce136426e84b30b8a0b0c86a829f082a06fc22880c7092201bc102827500a625b41f1904b1496414a1f1c76d2182428c862426381ce0af415b8415037e110435782630cfa0a441a5857d00ca1a9c06183e300de09d402946af88820af40df85990d61098e073841504c61a9c15e82b709c20d8404381890cfa05541a585b900ca02f44c8826d013d1a9e16182bd056e1a1c27485e10bd601942288c1e84c7105422080e705860af40df86a709d21abc13186b180ea307c116426381ce0f9c2268087030a054c0aa828d04c6044a357c5c500451aa665f90ac8d4f105407385eb09c248da350c5e30bb61a6e2b881228d2b04040aa46938326005c20441038532039418c80eb0a720a6c0df810324aa005c285857d261a02da343c6410cfa0a441a580eb01ca14e427485d90b2616640aa894300e119f60ac81530b7a15c42f185930b2a039c0388101007e1022220c34f0a22054c2de85710b26165407380eb00ea0c7c15e821f088201942fd836b1549174e32385e10ba62a4a2e2c1bf033d1296269856f036229f457d84a514d916fe26e84b3208e428400a85bf1d8206c486489f5238e2222297c0eb01ce0c7c2e28a0320e20dc453243d5879619c41ea43078a5e2952143c289060e0a1a33dc37f21a919e601f806e8cef041c14a467187820edc15782cb0a3606ea093ca0301d6039c1db837124d6049c06a42fb86f20bec18c831501c919ae00b8d548ba71b8450f834f056e244453245bf803a005c32380f5096606fc6c990470ba624c42df4667868242aa1c4c4b70711037e00480de8cc714d492a4317857e0c5a32dc0db21b917a696382110cf1163e00e8ec089df1aec58544b9987a195a251c4b903c10f460dc8a2d055d0c8e32284a2837f0afc1e881bf01ca070419182af06960de414a4475802e3b0206ac15901aa054a1c4c015138d0d9e27784c308e9082e10593b11ded082e333802f1dee070e15d82c10c8a17a40e1829c82cf03ac072853909d217642b381550202048a0a7c61b027e198c760814f0c0e0bf416b801b0ca63bd40b38d2b1dee3be406d833b0d76103432d805b18362bd20a7c14f1dc5059e30d8ed4829f186c76a813f0c363be42ac833b0cc6194c7608ef524962144429874b23921c143cd814f029a4c8c145846d0712163c1b3842f086a10e415581670e9e1dfc335867111f64ab4105823c8ce33a3c3768ec28cd71a5c6fd4663805e3b0230dc6471d8200bc331866b271624a43b28ef70c3617a41cc873a8cd73b04333c2f31ded198e760865f804e00ba32dc4011db5194e760801b0c0218fc1c683a90ca63bdc338840d10663a5476a8edb1d4a3be47568d2b0c122fd408b833b05ae259a329c0211d81175e3238b148387070c1cc873b24c502461d485d701220a4a326c6030a422dc4992855b03fa0b52310c905006d186e67a9263004e070c2f445f5866e4d92092c4d3024914d618f8323037d0d56012800511f90c462f585dd0832051a096c2fd054604b217ec19f04964f4c60681af111e2f94142831106a90ba618882bf18bd0b3630088c3059a0db216fc6db035d05de1888176835f067c1258621122d05de0ec88c3064e31840e582fd037d04e6110828505bd04b60cf93d304964dec5f28285064e1b72014c0d70ad21f841a18177005217ac23287fd027612542498053025a04e40a1812f035d04b61a180cf025a06be9c281ae8053035c01485350c35065606b861b032a1a8417485f48a6b191c0bb8535276e014a30ac56f0245085e85a82171c99184e68280191c35184600c8fb68be7004c97945f1855246fc41388ba847f018c2a9823e8bdf075451784d9010e186c3c645d18c7a2a3a276c1a500221d720cac5010329050e32280d303ce0d0c93f860909ea050c23284ec8b9720c442686b08573182463a82b9101d091623782450c5906c653e81b08b8b005c00e8b2a8b7f1b842f085bf056e3e4c14c45bf98be019414f88871321029626880a48b0f1df43b5820f14521f7c8fc457d80ea01c4061857c8b0b022c05f858702a9160622487fe8afb08b493d8cb48aeb1a4c03240a58c0e15442378c27146215a405244a589ea190c2b784a50dc22bec3c680650a0202f42a5c2d100e10d0630383408a931b1c60d89aa8a8f182c43e453f9fda0ce47e0441d87720d42163c1df058d01061118b1700820f0492e841c8083088c92e81bb0082486a297c6bb103620c2296cb13080d149e0058a7281b315a406c44c7855613141f08abf0f82150c3cd84c68a4b180c9928b7102ca0b52290c5fb0bf24c7a233d1f5099e027422484671c5604643e7451d80261b4a28dc04100dd146615584c50c1d0e6e192839b1b8512ae301922b0d9e25ac1e08a6087370c940028f6884f7088c2e8827b0bee49fc0ff83170c2212aa13dc5d104464c7c5b88add0bf601bc13d806506924e7c1cd829c88830d3c2208e310a3914461a781588a0f05ac186450390a6492a27ec9f3052913ce5ef927889df0ad45bb41e393121bd453a87310e2a078a275c5530ebd136e3998570899b191c49044c3857648121edc3db0f19))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4037801d002e011c0a98155052e027c0fc83951555012e02e84d309b2011c0618107009601c401f80c501ca021c1bb856b0f1a05640aa83cb074a07ec2e3808f83f218c2025c107011e030c00c805d09b213740368109018e012c228848904dd031e26f84d3008e054c0aa83730ad604ec063821f054e038c0da4109808e04240a98373072a07e41a94109a61a472a083c05d09b21374059c075246a1142047c0c300ba13640478075246a146c1c2408f8166030c338801900ba137c26984d9008e088c1ea804d0ad6021c06280710b5204ec249810702a6472c04781b501c9041e1cc89da818702cc02e84d309b21374023802302fe021c91a81072192089c11182291d820f542a18109024e054c1958353072a0e6406141278202060c50480e48213428485480df1b25041e02e84dd016605fc26e90bf09be137430284d309b2021c91a8047004603dc0729071062a041c087926b023a08b414f8037040a12cc3b6842f00e24ddc91f840f0952056413281910fee12c2083c8d702a903de02381290202054c1b980c701eb087c0f840c786e63d041a940b38042006c017805d09be134c26c84dd008e05fc0439235044608a402683b906f209441d78c5e80bb011c063852f024e039c02e8109165610fc31f93b701d60c7c2db8513016619e410f816506a20192063c0b301d6088c90d850f0596148403a864d01ee4932059c0eb01ce0c7c059806f00ea098c24a81550ad61594043875108a102ce07580e7063e011c05980c70a5e007415780f50812061c1b585fb0bd6054c96683990c55031e07580e7063e031c01781b3055e0de4081c36b0395031e059804701d60ddc1e585650ad6150c073831f00461c24080812b02a6021c19583530b360e6486490ab018719fc207848f0c5d02ce02380eb06ee0f2c2b2856b01ce005c00c803f026201c4043866d092601341b5808f02a60e64317408f8fde18ba026c35301a9011e2e28047219201342b784a527350136026834f0a2211040a985bd1e3a223c10f8225012e472c1d082e700c901362e2808f009a0edc1e082bd0ac20d14072810109f9023e02385c52192040c2e281bf0166054c2b0815506560d2c2b68107006e023c13a816721aa0a7c15b8065183e10bc063820500de030c4b6827721822afc86742778422429485690a12496222c52a40c7818e07d43ba876723f2430445290c484eb0b0c075829909c6152a083c1550ace005c00e810701ca317c05b831907e5041e0a9834b02aa158415b8065183e264405e851f0b36027a05bc0eb239a0392059c0b301d6039429c80b702ce13a4045844b00e102de320872b0532054405b806e81670adc15e82c30536039c13a806f00ea022c22584e90bb602cc13b80650696118c1b581590a3e041a13bc27500de022c14d80e7058601d422584e90bb602cc29b80dd037e00dc21784b30b8a435414f83bb018609c413f896d07c609dc0ac829127521a34889821121a509de0a8851f0fee0a7213ac29b01ce12cc2e282c321aa0af414f81bf040a08b405b8c1f04ee09d42de842f0b9e014c4b683e320a10a6e16181bf057a0adc131822d016e307c13682790a3e108430287f70bf9098e080806f0cf2022c45a925507764bba081c5c5037e150c0ac8155068a0d2c026810300de01d421782630896022c01b808f05320a7c15b82c3051a0194061896d0536039c0808a7924a90a6e86a854302b20cac27485db01ba14dc9d4868d222627548608389219d0a6607580e5053214e435a4263820601bc03a84950a8605641a2804d0696055422885d90bc6166407386950d25040e02385c52192150c05bc55102b20d140df822d183e10bc102804d065605542e28037011e02dc14f82c321aa031c0fa87750ece48448fc90c1054a4312063d0a5215a42a418390a0816f039414c82a3016d023e320829102cd013602385c5037e432422486b0808f06fc02684150206110406380470cfa0d1457280e506960194097822d00ea22d4046808f020f293c3fb40c7809a011c07286e10bc2031c14c4103809a011c072864727161b842f080c786320192026c04701d6039429c84150b8a06fc02686470ba61374500938b02060cac35a81550a8619fc2df90a8809b1054023804d0cfa0cac0758c1f0d0e11341df85c50c8a17ec22080c70a8605541d285c704e5031e063867f2155031e60f80eb0792039429c803f04e209fc62f810102aa0a5c3fb404d808e0a6c1958299082a110460f842f079203ac07285390b8a1ad4083806f18be08141368279002e3b04063867f24ae150c22e804d02a9031e85290ad118a3ec2026c017009618ba023c415056e0af4131804d0bc201940238c1e809b0a4433e40478776098c06380e3082a011c2f185eb0bb604ac29e804d0326264435c827908a20fbc04c85f70c5901362ed85e316b1011e06380e3008e0554026801703021022026c2b7018e038c20a804702aa0134080815502b21024091850b26190136227844d0b5a021c1f785c70b924aaa023c42f082a098c22080c701c60b0c2e28543052e12442de85bb02a60cac146857d009a0064023803f07de19fc1da90aa809b10541318441018e038c2e2829f037e102400e803708361f443b3804d00de19fc10288211b2515f620a8263092217742ca8450892316542b84263818e) (ReplayFast.packedGroup 6 0x24c2ec85bd02a60cac04780750a1e10bc5f881c1053e007c86490d5012e106a047c0930b7a054c19585db0a86020c02980170056012c023820504520d4c1dc801f003a43242048c5f09660a7c16790d5013207d4047877a8133429435490a88127014c00b80930bc6164c00e8408812f1f5c047d1d90e4e023a049c083009615c2036c053002e012c2f285eb06c202fc038801d0912102403684e901ca27fc492408380a6024c2b68083088a0462041c0930ace020c04382cb1481024e029801f0056011c1ea408380a6159c0438c2700a6290402582c50a3e108403680bd011a022c032928102a501b60378053058a0abc0c3836b013d014e015804b008e0174036806f00e208a41e5859501261144041856d0f3a0b4405b81310366014c07340938b2a17742228570810701b4038802b008e01bc11483cb0b2a089c02e84510ada0b4406e80830256049c07281530566044a041c06d00de00ac0238229004601341dc837918be06cc081406d80da020c023802b01260f542ca849500ba1142049c083092a00ac023801b019a0eec1e18021009901b6041802b008e01b4287805d0096059c16583cb0842147c04980190fb21d6a049c0830056011c036850f00ba012c0b382cb0796108428f804d07760dac39f40838056012c0238075183e08a41e58083019a17942ee8a310ae1023e14480b2810700ac023807504520f2c02e804b0032006c3ce803f009a0bec07380e5018a13a429b835b03722a1c047868d0732020a047c649127a108c2fe405d8c060ec40158047079601743f8856d0471017601580470c060ec41e5804b0cfa136c1a985dd0b7216ec1dd8395041100ae025802b0126025c04c84e500ba054c0aa834d0ae2177406180930132139c023804b00ba054c0aa8543065612cc04b802b033e00dc86490d5011e10bc20d87d10fae1f543e5872701660aa47e68659219e1aec86840b3a16a492c85c408f80ba055401580930132139402585710b7616e4047807480bb011c049809909ce012c059810101ca06141df8105044641c4190810d021e11340388097043e02d41f685f90bee126c015805d0cfa4ea40fc862a8167025c049802b009619f41a6884b0bba02cc061d21b0c061fac1b2934c8167025c015804b012619f442585c70b860d1c46a809909ce011c0cf82fb011e02cc169826301c902ce04c809300ea0f9c04b84e7009600ac33e8347008e0f2445a82a706421a34324923e811f012c015867d03f6023a04cc093008e039c075831f013204042d682630e3a1e1c1128a028133039c075831f02a60d1c1a688a0812f024c015804b002e007404c8155012e2a1c2728408813300ac02580930cfa0d1c00e871d06c2011c0c4808b077e486c5014097812e012c015867d02aa15c42dc85bb117607ec31840978056012c04c867c8127030c07380e3012e02cc2f185990b2601d40498154816700ac059802b0186039c04b80c7069a0d1c072804b043e019416484e90bd62a1c228815501eb022c038409781c6030c07380970056012c942817f0d35038e06180e501ce025c015804b002e059433e834d018a1a8427482c900ca087c08a40c58bb2164c09140c38056012c0618679025e059407a867c8187025c015804b018605fc0918571150e4a1420440c38186089410f802b0096038c09980c481c7025c061802b0096102406381fb03f2024c0aa85930ae216e418940938056025c20480c703f2087c0c480e323c211dc049807081c74b345278118818f012c0ac81530b262ab2062ca8700ca0d340ac40c3812e00ac03a923508a202a62f185990811025e04b805d003200ac02580e701ca02a410f822500ca0b2400e9285247a13a2054c0e7005601d491a859908a1025e02e8129012e0d1c45040978202054a02ec34d06b900ae025860b005601740ac815511c613e48dc8397068e10bc224844b0b8e021c9d0819327a204ac01080b701ce0a7c25985cd116a049c1028097006d0176015860b0ada01740a88b1704064a3460e8205044a472c1d08065006e00bc07b801901ce039423d87f109660a7c164842f012f249c1f190d480bb15b42b3802b0c16012c023842d00ba006423d87f105a24f4406e812b016e044c18a83fb05a501760158097272e088c017802302a60d342168097272e087c032802b044600bc01b8205065615b42a1804b008e0a9c097829f01520b2407384b300a6474c03880c505b6435402e91f90ed2213406190cf24964342061c82f23f1014e03685cf00a5025e0a9834d065610b42b685430056012c02381f900de01d4138842f08920b443ec806501ba009400d8131054e0c0416492b101ce0a7c19080370966145c86a805d0a821db441187bd04c21f9432b81d30ee2210c34c405da17a4794857402b8c16012c00b801d08f6017428f809702a600ac04cc08d03f201ba015c02b272d025e04b88b7111d017602e81548097011c025856f036229f40ac8155002e0e5c555805d813213e2025c04700ba1364269804b0b0a01bc063815906e60f2c02e84d909a6012c2c28071018606240438493012e02648f040c780ba1364269804b0b0a01c40618189010e124c0c3809700de007c00e801709be12a425388b7237e011c17d80c7055e0b14072853510d617dc9d4862a818f2c1c44240c380ba1364269804b0b0a)) (q (ReplayFast.packedGroup 6 0x12c0d48043002a0f5c30590d7243218140f282410dca1b4437f901110a2155c35b40b781e20102021c041217e012c24e8043016e03fc1a7901081ff182c0f38b17111e17e413680ff046a00ac09640ff876e0f041bb80e5052a19dc4f940b7a1b2155c09f8043009606a424e860b01e20cac1a180ff021211242e6880f24ce02dc15b84788213436430590d7121a13d476082410dca1b4435b885110a61d2c4a381092682184a07fd21921ad03c60f380b58c8a435a019c6bb00663eda021c04b0352010c30580b5249248643208e571e924354156862721b502d627685ff21aa00043b38e531e864b4c8694043893a182c575844911c6243407885ff019603fc03889bf00860faa025c0410c16435c90c810b0185010685980410096182c2178149217e4d6498f88e30096474c09481188083012c02090bf016a04ba020c0410096182c00c814702324c7a0a3c04b028e43543ce8a7b1e85051e04c8e5280df0fa40bf4041809604e4020833f0cf6182c60540418096182c98f854701864354020806f1e8504e65988d9e825f24347608157040a182c0a3842f0c064c7c7db80191ca620a46cd40b58096182c0a384470622055c30180ef21ae243408f813900460fc420281df025e2dda025c1a9016a012c85f860b02f5012e0d48161005606c472981a902c202d406e86ff0ed6182c0258205239e2ba415083ab21aa00048e2881d036a168c9a890d6836b05b43a9843d04d2185a0d8c1a902c202d406e860b036902d630580b48353243401b41618c16058405ac0b5001a0eac0d490d482c305840d8860b03d206d61d5818921a905861eb8161202200541fa90d88363015405a90be82c3182c299817b11b63cfa08cc5470c06436402090d5217e3edc96b90d302323d0a094c41f00324dda05ac60b034a067c48681290022394c57585cd146211242358161016a0faa0b0c3bf1e8502d605a8160835f00ac69d41298c1606940cf81af025202c472b41298c1606940cf8128835f182c0d2819f121a11242d785ff025106a630581a5033e064605890d6831342fc2e890d6809708041a381ff0482434c1eb930521aa05ec01582c9009606244768e5683131a7c0d483691ca505ee44f8f42826f393410b8d95087a04dc2d2411b92e615546cc80031ca1027604e817b168e13742b480e70ea2106408d8428830f4d4c3e04185879a0f62020c02b0081060e00984a2812303b404840f781ee08aa0c0c60905bd05fe30483e4808f0ee402341678c1206ba0b2c52103f9056e9de819e82a71a5c0cf41518e560fcc0d0819e8277007c01793b105e6070a098c00902b504be00b8019049904b68fa84491542499a095cc1d005619c44e8412987564352025c60b009621e2093cc0b21a9047636681a882332c3c52241159be20ea46e6411380ae42aa087c0572029043649c8f4881670cec0594109801a1c0a028c05109fd041e381881f0c2d041613e862a82070f241e0823116f504060028f1281ef088451540f58d760854907828281c719044ab40dd83d200ac29940d580323ed2066c3872461031e48f93df11b10316305812c8187030c30582fc81870314061860121aa434c866901121b212dc2fc860b0aae30ec35d8ce50fe60cac19d935303ce307473440c5a022434c86c80c30c02435430590d700b6150c0628f430082050c72990b3001e0cec3818502818b1aec26289b325ee4b54429842f1ca6088c3e940c38c0642fa05ec0091b3502de93f85748083182c0208223062e274a059c50f0382435414f924b254a11b2054c0110755027e32183c68133003c1bf4097a3360dfc8d640938042007c06a408f83ae06f2046c46108e9020e00e866a80db23f41aa806c80df004c263406d80163412029c19f1e79012e1ba8b2e808f1914238403f8b32167433a402b808e00ac036806f246a00fc02580e5012e19e40a9886f019a014c1dc808e80a7012c03680e50cf201bc04b9235008e00ac0a9886f019a0074555404b807e01b491a807500de00ac02380990b2a021c2de8153093e21b41dd804b0cf2023c066404b808e01b401f8075013248d42ca8087005616f40a98053093e0dc416980e70ada139c228403f80da01d4029804b008e178c2ed8a4101322a1c224808d007e054c04980e709c6047404193a11169024e01f815300da024c520403f811a01b4520806f00a600ac023849f06e221b416983bb09c622d401f80e6811b290404680998056011c0ac837107950236520804b008e01b403a806f0056147c543842114ca0234940886c812f01b491a807500de03ac0728a410b3219e40438189030a03341e4925481270c7c131406d80a600ac7bd806c811f005c496408387720edc029804b008e0b4c05b406d8056011c0368083011e0352041c06d0032024c041926b0131020e029802b0106014c04f809300da011c169806527a2307c0c282d10032025c04392850202039a04bc5e50056012c0238096813f024c04cc10101c9025e2b883ca812700ac0238153011f0dcc1a94083879208b2036c01d002e00ac023806d1556054a036c01700da02a407a406d8312012c029804700da0ddc01583cb0ae2022c038842124f609e4122406d802e014c015801d18be0f241e0822c80a700ac0238053002e01b40ac8155030e0604555406d8106014c023854300da) (q (ReplayFast.packedGroup 6 0x432438180f10fb612cc3fa842f04664362061c0c321b1031600b896c8187030c071802d018a18045c0935112e1038e304819100590316062802d00521e9c30480e300c200a4864801700323b0407fc83f1f6d038e4b680b11b3d031601680250186001c0018005018a25b430480b120ad03160168601018a2e0470140c5805a4c7409e899c81870184014809982fa432204ac02d004e00b43208957012a018401480c2812b0254016802700be42fa04ac281005a05c40138095002e0264062866e81330184014802d004e0264061c7a71492432204cc0e30059025601680271d8200dc04c800d0022025204cc02900c20444864406f858e01ba030c041219900b602090cd005a414404c90d500c200a48649011217e02ce56f90d280c3026486a80292192180c05980c30006018480985ab21b1030e0128603170200a48648e251caa01840618355028a3932061c5550716214453490d88167180c5c08e530132435402080290166002c80692988167180c04c8029219202cc03090108167180c5c08099008200a486480b31d82005c00e8d9d0236264c21c84fb131d02ce301809921aa00a486480c321ae434c7a1901107060d9443085552166436420e80b2818700a486484610c062e04020897300da367408d8a47028a1f5c6ca90d90e4e29a204cc0c3021e000c04c90d5005a042430180ff005243243048175040a08840bf812502523b0400b8d9a825310e402787d12422186435d90d8824b3d1443d8d9c821f030c01490c9021e04447604119917a4362088c8c121b1043e00e810b8052432486c8553160616ac7dc41098052432401b80171afa436400e80030aa62c0c7ce40998186435404c90be81ff030c86a800b097603c601490c912ee03662a990d8818700b486a8029219203c40618e3514f6393c3018e551cae436425d85530d7632fc3d5829f0c1a3932061d0d501e212ec016802921920364061822321b222ec0888ec0818700a48648037209622ec061844321b1036686a80f10976034401680292192036401b9053237e0cac67590d881b30594292402d805a003400880d901e304fc07040eb835e3412070c0ab1e85025604a90d680a73934015805281b300b4008800d21aa436401481a50f4e43241c590d70f322cf485980959e86025472940cb9e7e00ac72740839e0a00ac70d402d8052432486c855301c200a486490d521b2020c06c8553034a4a5c3d388c11d8222ec2f88205019614ec01640cb9f66032c075402d834a03c42c78029219203fc01690b50a46393207fd0db0a46395a078c02b00a63d24322895a81d74e247dd408381b200a486490d90106230476040d98052432486c85531605031600380111a7605c46ca40c38052432421a81eb0446414a05bc4371266285a02fc01500bd02ae729802b202102a621a805b802e3672020d0d70c86010402d802910c64322020c041217d016e02090bf0c12016c02080130012003c00a805f1b36394c7a182230255017e4b68017006d016e32380410052432486b923f217e2484729827b05721812020c02907524354020864721ae48fc86989570c061e9c828805b1e86025472991dd053e189a02dc0292192004495b8703040a1f6c45d8ec116864362020d0d700820ea486a80292192190c859923f1e86434c30190d920a219a415490110c4e00ac7294041a1ae010485983a921aa182405490508083190c9204029818a010406c80c5217e00a402080c500b6150c2b780ab0fc20cac02f90d51e86435c8088cef09a2394a02fc0eb0082016c2b780ab0c8e4924061890d006e00a406290d920263c5c05b805e81d70314055804100b615bc32392490186243401483d70a66436407886ff01d6436a078c0c500520f5c020805b0ade02ac3239249018614cc3f0832b0a86436476080cf26121bfc7dc80eb90a2062a055c0c52166010402d856f07ae00a406290d90c1602ac86a86831e8614cc82889dd202102ae01480c51e86010402d856f018a436400980eb0d76404c4f780aa81d70aac262804100b615bc06290d90b12101c195833b106e2c5c8df810f23ee0814061862080b700a4062804121b2182c4af842b075a016c21790d521b642dc7a486bb098a0aac009852c81b3036c86b40b79116327202fc0c50082436430589f70316404a014c041018a00a40a190d68053010405b856f018a00a434e8ec101e2036402f842f23a61ff422e8465024a17bc7dd8e57202a141c6cf40d9808202dc2b7854300520314078809d133a4364860900b215e1c0c0c4833b10a6492c86a405f818a00a402080b70ade017c5988d6680bf031407880290d3a010405b856f0a863b0404e899d21b2182c37f805f10a217bc63a85eb08ca030c3fe8037092618a436886b7067642d46ca8401026d02de0148041013a0314305842b00b610bc02fc139218500a606280f10082005c05b860b00be006404e90d901b200a43fe842f021211948dc84930a8603fc63a8629018618b436881e9006e1874120925d02162c5c10280eb0966137c86a83e30552393485a92d5215d042e1958168821317bc1778086816f006400b809d0c1602dc30a40f181e203fe06290d681e30d04020c041018a433205bc5d90bba15b4573404b8bc612bc25884d324d1010e779814f1d590106062804121b202dc1a1834f0656) (ReplayFast.packedGroup 6 0x415a09bd04b13ce402a097c38d0d8e03c4196838d21aa436485f812f0d76434a097d0d906720cb4014828100560b5c200840d15e904b605290d48253180c233412581e2020c86a812520a20aa497090d304220a3c95b80e0824b020c86a90c9024a42fc86b86431242436443190d30672004c124855901c1049630190d901064354085d0d70c861ea41e38f4314b2434a080c33921b103360858fe1025204040968079024a1c0c37f88530f323fb419c8a6314ea491c9039357182a3f9c109830304b20332080c101025b04b409480228203049409482810052067c09b8fdf0c0602446b189c3025e040440041379fb204940cf81290c06205453b812f89ba47742b980e6825b007c7db412b8c022c52094c01b1f6d042e7db810b1fce10d4598801b1ab9042e7db81251fb2042c301801b1fd61ea453b88151fd904960148fc08217067c7db4109859e19ca06ec0171af902ee00e80828163020c1c680a90042006486490d90752268c3008029016242bc40a90a081630ea44d1810a8153009c058405b8e5e016a041c0a901060c6c05d8027033e3d0c31f81088177020c01380dd010602ec31f83a9033e045e825893521810376041831b0752009c0cf8532810702ec054863f0752020c300838d01ba006c0878117023727347b54117875202a405d808301ba180431f810f224e0ea405480bb01060374300863f021e20548b7410f803601e408786d3003601e440a91aa821f1b4c8a340dd875242fc054863f01ba0426009886281bb020c1c68f428107020c05480bb0752067c06e8109033e0ea408590af0752436420590c0821718fc4314109833e4142071c9a10056175205dc0f1033e00a4853838d01520ea4014801b134a007c37c87d51d9243cc444910e815300a487f90c9033e009c8c6913307520e34864860100360e6c40a40838106042404180290152007c85340a9810602a400f90108153020c00f83a9217e038c041863f10c60024054863f12424364009839d071a081419280bb1c05042600f90c88107038c01480830212429c01483a90036197c1c689a50ca61be43ea810b1686406a085c63f075200a487d86d32235042631f806f01c600a48648ec520663ef40b5801b0cbe0b5c1c691071b4a20cc8708f4f0676045c485408381c618041d480830502194c08490c920660cdc00d838d07362002084c2810c0218fc1d48029071a042400d810b1376200437b86d310b9042e230860107520cdc40b89af06b226a2084c38d08c2042419b8fb706b24362084c63f0752402c4e586d32025020e071808320660424013900882130ea400d865f0ca640a481180df1ad5020e31f806f01c600a404190c90036197c16b838d1b6a20cc3298fcb22763d6c08b816b1419020e071863f0752042400d865f071a26e432986f925ea1f542ac8083225e14748a9410981c60e34013863f075242bc79e851d2169038e1d487a701c600dc0178109021e3b04864810b0a66005418d90ae82333ecc7da872f1f71043e19b802f07523b048648461021614cc7db843f02d6150c912410ba5ea156486c410981c600bc078c029214d038e00f80b10f4e18fc1d480e301e203144ac90c881e318fc00a80f101ef00a44a990c881e3005431f90c90ee618fc35f90d281c70ea482583a901621e9c07180c5215e491410890c081c700a485040c39122414a058c3a90636067c29990c9033e0ea485f889121a5020e7b38b431d2100b630d8ed2805300b40148b1e80830bb414e4029805201040168021010607e40bb80b08107030c0148083005a01049c181c116f60dc4032834905a9030e0168041118602c6020802d0c124f4c1428166807720a4294803a812b1e342828872811b17742f593be805300b400d809500f21c0c3ed808d003e00a477b918b02a60dbc04d4095811a25a4020408d805a01049c18c0d049606041938064810700b4010802d0082020c04681d901ca0c6492d408d805a006c62f8083805a01049c182c505960194123808d0042006c3048181012a020c2fe409580820afc1678648811b00b4010808d00820b642fb85f90c0618040168041270630340b3824b00ca080c19388bf0962012c182408d805a006c01083b918be00b49e9804103661824016824704060e4c0e540838bee07fc0dc8c5e80df26b40c684b080c3180c2ad4041833e00b6016802921920234071806f01860374030802902324322016c06f00c200a486480411d8200dc230802d1b3e001c08c402d80c201bc3048029219201047608461005a02c44b68118808301bc04a8061005a192c02080292192020c8248609237e093c86c801d0656154c7ce84fb0e1e479c82b93290da20b7434786890b4e14c428640838186025403080292192007430491bf049e436419580f101ee3554003810b018624e404140f78aa604fc27d8ab10e1e1fcc368879b0c6231dc22e88b301c103c62a98d951f66001c581406f80de00b430080c300c200a48648b8101e23b041f4846102fe0b1c07b81090052432423080411b2e1bcc544410980524324030806f005a18045c080f11d82118406183e902fe0b1c45880f7933a393c45c8d0481e300b43008b810c1201bc06180610052432412790d901ee154c163801d133a2c0c0858e1a80df00b43008b81005a04f406180f100de01b2078c0610052)))) (q (q (ReplayFast.packedGroup 6 0xa487f856f203501ee21e800f042a29bc96a800f00f60f3c12d407b80f6164442d8637087a003c03e8a6b13f101f610a86ff103a145430b407b842a10f4007807d13f201ec083407d801e29aa03dc00f1486003c90086ab0d5a003c21e818707ba0ffc57c807d090e1b8c2c5819900fe01ec28a882b10261c0c1fb85b480d3046c010811b00d2049406691b0824b008c034914c823701a486c41138052439c36990e080d3003c24e811b067a044c10a843d25ca1df43ba871b0f7e4844034806b23de0f741f0825b0c2e12142c583ff0d7609ac26488c70ff1044e86980210225046e089802101e1044e0148023022643940118115801e4a5410a91468227044c01490a7067a434c10a843d25ca1df43ba871b242247bc12d86bb21aa0c6c7a14113819a4cc43be8113067a4b948d44113801e00048e280290225043e01381e88213233439c8a2881f74edc92a40ed86e6056a020c34b008103361798cf50386067a039d3310b0d0176014809b2392018c8554007800e42ca027c2b121ad010e00e8023800e008c18e8007033e013c00f805d004601cc01580430c860184066802921e640bc19b834122b611841ac916e80e7190c07683a90c06006c1e383db0bfa133c1de866105ea1134279807281db006c052c079023501de39d836c80e7211c24c8073028201da039c6890c4a0c9c1578072813f13440414023813e008c003819f009e017432183a90036180c1e384b3019a1bfc03187a90c860ef417a8f8b12c237a2011c09f0046001c02e804f033e0694052916f06722054923860125660d041558f6a814b008c8b4809f014a0174321804f019a456c2308083241245ac2a184af096645bc402894b1ed600ac81740a58046001c00f8edb000e067c027801f013e017432183a90c060f1c77a84b3077a0bd414f8ef90c1e3bca04fc0a50046001c02e819f034a033401490f32592020c00d87a9222236a404f8f50814b008c003819f009e007c014801b014a43ca011c05d0c86001c027801f00460244053c02921fe1b4c887402380ba001c027801f0046024600d8a3103aa4afc2ef402380ba190c003801f00463bcc3698ee28047013c38186ff0f821e6404180912312008c54d83df043612cc7ba802b014e40ca048c70300ba190c00386d308c2123436b405d8122001c0cf801b00ba00a409691128123001c0cf801b00ba00a42fb85f90c02180c889916d1bce46a48d687030da62cc4429918b085e03b4215870101f646c202ecde7000e01e40cf800500ba0ff48b684971f1101760038079033e01741d4863f0c02230c7b886a5021101760038079033e013c00f809100ba1bb47c44091809e0a04014840d21f245cc8bb8f7122f60ce401584c10d760b5c3638af480bb02942268f890c061eb402e84dd065e0cd43c3404f81223a140278007033e024400d80791302000c4ba86ed085e00a408a8df51bda03d46d74091800e006c0278007033e024430187a901bb037425a8e0e81bb002c0018d468123013c0038079005225fc4c291691b8e295c738404f821e1bfc3be80dd0052013c8b490f3050645ba027c04f01ba0a04003819f0dfe1df4014812f024a0a0c3b08029231a024481e41258052001c0cf860321fe015c889404f821e1be43ea86ff01ba001c0cf8029093a04a4097804f024a04de00f8ec8825f443c03191aa825300a424e90f322d2049637c87d500021c5c37f881d0efa0a0c10a8439144a4b9457c8761100e2034034841b0662117c2c1825d047a157c401878a821b00a4321810c821f049406e8029021e43fc10e9112821f049437f877d01ba043c2fc8921230e0a0c8c6410f824a00048e280dd004604a4321810f1ba205b48c3410f8502001c087819e825b20548d8412581ba049401186ff0efa04b46f182831bd104b600091c502da100401181290c861be43a3828100520f7c59884b3095e150c2b78859206e11fc53a4129a35205b46f3412581ba001c00d8001238a00a41e9933d221d044e00d8daf02da4462086cb311b5d037606e80291cbd037606e86ff1ce2001c0cf80631d0d037674386ff0f32001c0cf8339051229d414f820503b603742008d1081bb00048e280dd1d020f7421a8e7881bb0f5c003819f0dfe1e6419c8289053e29d410281db081a001c140819f067203340148815003e3a142fc80ed1bf605cc16b8e2d02d6288a052c449108e177c24c8070813f00a415586230966027c88940238036001e0928007004603c405280371c6a414c86c8a5701b9029686c80290bd203c419c88691caa27a43408e0321aa0ea421f81e90ade4914712402381e2001c09290d90c0e1a0c86a90d718ea180c86990bf1ca64d6407a4007824a001c1a090d6800f001c00b812521b2008c01b810d02260ce405289390a660ea44a6865a822700a42c090a0821b00dc0148015014a3cec49c85f5200e03b408940a5a1b20ce4923810d09a22702011d0d9004603c419c80a50c0243542f98f42814b20540098f42804704943c090be800f04940968007004604a405290d5217e43640788f430a32434a003c023025a049486c8029000e411c7948651014a412c829851921a9001e6cd8125000e19440924007800e00a40528551184e43542b7842f166204dc850412d824a00a433381251b361304011812f025a436419c8a270682) (q (ReplayFast.packedGroup 6 0xb4850802f1c9e08546cb8a4d082a267427b805b1e7e149c37c8a5320161f5419588eb02b1016e323939501f648e2029c02d133a2244020c02d00d6393201ec02d218500ee01690da805f00bc01ac02d21ad00be00b802d005e309c06d8a31068210bc0ea84b3006a268c016801d1212008c1f090ae806b190c01785510ac613441a080db1462075424586db0966015c613842f0ad2181c00b802d032a00d44d0802d12120f8485f4035802e11f41e88040805f005c016802f003a02c4011803b216600d49ca803d0cc202fc3928047055d00f6016802f003a008c01d90b30c06183415d93950c860254178847c80770074011802d2192190c00b803d13461f3401d802f002e00b49ca82af08fa01061e182bb257900f6017802d219200743218017007900ee017802d219200743218017007600f60c28023005a42d4857898b0da500ee017801d004600b486480b10c86005c4d18041095e1f3436d803d0a0a190c1788323125215dc19585ed00ea081453a803a808300bc05886db007a00b400b89a304a6435400e86430966129c93485ed21b24ddc03a80710c62081404585f702aa010430682f1053e1a2434884b88083008c0168029213e4a54804403d8c8612c42568593091500be01786430752007400383db006a005c1b08660806b14042678a98800f00b4003402f805e007404f80170056190c02a802d0052435486c8035208e42a479d8d93035a428201ac02d219200d4071803d005a43247a28f290e5e032a01ec02d0002471408b802d0a3a4a846ce4035804600b402990b50a3a42ba017c017005a25b401a802e807700b401480f7214100d600b8643003a00d43d3802d219242fc016801d0046027c86a864300aa030c02d872f023210044678c8719161c0c4c68f4500021bec41c87c1091a10cc2188417007a1d241068207032e117c0e7857f0f2e4364199814c806b008c016899b215e1dcc864402f805a00a48508643014d00b600f8061038e006c0168069004200ec04f802f00c2050401a804124d606ea016c01b00d200ec1a08021013e190c017806107b60bac17b802d01f6130422c873b00ca0db412185770bee489c34282e1183d01860348021004600ec04f80350c8600bc00d807b00c213041a08095005200b4037870d05ae15242bb8083095e01e4502407b80d2008401d809f004600d4321802f077a00b404a802900de01ec0ec81d70e760abc16b807f245626e43868001238a0204363808307be02442598577095d020601d80690c8617942f6928880ff49ac01d407b807600bc0348021013e190c01a81cb048601ec93582d506421a243128c75037222d203dc1cb046e01a432180210076027c0118035005e0ef4016802900de1b3c0dd89b9040a08a49bc86ff0efa135c0f980830122044a016c069004200ec04f8643006a00ac00d802d095a007c017807f077a01ec020868b04be199436791ba80830bac0a0930e805b007c02084a709e200bc0d18069004200ec00d80350c8600ac04680230e1a26e405c914722660204422802c811b006c0108023006a36e2040c021004600d406f8ed480ff0f0c11488b480f700bc0ec81d7055e22d2020c0690902008401d809f0c86007c10c403b803e008401180350076449c01d804100d2008401180350c8601fc73591531dae04540079029017201ec89a865d08021184560407f80d20084011806b00f901060348021004600d4040807e8077008401180350052010401d90e4808300840118035228d00ee01a802f008201a430187a9011a073401080230036271403e8069004200bc3018057004600d400086f90e2e1de43ea8ed5042a00ec43a8db4811b00a49d1858d0d9d020e01180291f92408c37b802d225e44a41bd912a810300a472c806b21cd01a601a80210046452a020c63f025602c201ac04105da00d4034828d012501a60668021006a067c020864703920b9400d80fb2472007c4a082ed098601940e380f901522804133815b0d9e17dc13c8903090500d60cf803500820bb41728a0100d203b40324069806a280402082ed00520f0c1ab403580820bb401082e5019a191c15d82c1057e01941218035162a181c30180d7011a15a45e082730c56107c941903b22da01a4742403580820bb417282bb019a008417f82c100360afc041403186fa031c30f80350062167c04088948107191c2508603078e0db426a80fd0105010601080cd0c8e007c9c58765005e006c2bd82b5057e02ec1dd804104a2072c0db81b3162a22d425080830bca03f62ee857714fd02ee00f802f0e764984032409b805242a4850806b1c95020e3238603078e13544978457108d01fe01480cd0042008c86f407d9cd20334729407ba16a006c6dd406b80fe01ec03492d5097e1314035807d25c901ae10a843d001e1df43ba871b242227e4035825b0c2e1454360817880fb003c535807b25aa131425f807f042a10f4034800f13f201ac1b181630eaa18dc03e407f8106150c034895100fd020e1b4939b095e25e4041843d00320432041c029004643aa03dc069005201ec04d901f010603f48814083810612cc351409b801e10f404184b307c21eec3ea8107082a026c05d80b1033d02ee05d8ec0820f18fc03d8069005243fc05c901a810701ec014911100d200a49be901b0ade020c384911280ff) (ReplayFast.packedGroup 6 0x2c5426d8122809b007c01e4031807a067c021801f0061010e2739214806300f40108007006200f40cf860318c208bc02183c50d1a1b6c0cf8c61009202ea018c03d033e180c63082f9006201261658c5e8063001c01e819f05ee0ecc3018c6100620be492f80430052039c1df8049009a109a024c007008600f40cf860318c200c417c925f01ce0efc23982f70e761b3c1d9855d011e13844fd804904ae258c1e28857005e16cc11781a500520344555804d00960df4027805100a6015c456830f03a21dc43b78843104a1b0c31a8b2c80af001c1fc84fb01e60c346ec40538a7e3f3a028c8990eae0fe4079812115f9013e00380a11c3e39ec27d8756806300f40cf860318c2010c02782f705f2215c62f82cb0aba023c0248007007a067c3018c61005200bc3c3804318be0b2c39d84e10cc6211c20c80c9026a0ecc026804b006235746ec8d73107e3742027c007007a067c42380430f0e0efc24984e10c0604d4630822f009e143462f868d0d1617ec316819f038a0e8c9d1404f804200f2025c0071daa3be47758ec9047e3b8a021c03d033e176c2ee8411108e047c01784ca807b00f4828803d005e00a407880412166436419c84ab053e0a243ca87791ca60a0c8694041a1ae057c828403da1ae00bc72980f1007a42cc0808868807b03c4019c645125500be015802f033e404401990c9007a067c01d9051156a366a01ec019005e067c01d80171d8200cc864802b01fe404201dc007219900ce22486511462181c575842b05b6177a017c03b02be00bc09e90d50c060ec401590d90d921e04003802905ae43242bc900d006600f480390a9067613ba01ec007067208fc58586bb219d00ce003900d0af200a4019909e807700bc86b403380520b5c0198b0b0d7642d2017c02b003e00840178ef70f0200d68c58007207602248cd402f8c060ec463080770042014417b8251077a1b6c0e585fb020900b6853819f1ea20ecc8894013804e4352003c02d0052014c853802d21b2004c01690bf006a190c0038211005e0044006802d075243540708f43067a278c914402f805a00a48538053006a190c0038935000e00b401783a921aa014c10890b311be001a017c013005a42fa009c02d0026001c01490d7214e434c321802f03ee42ca017c007005a27a486c4013805a434c0168007002a00a40358013214e42cc011d33701c1004e323802d000e00540148935214d001e01680231e8600f40038041005a00ec86480f90c0e3b0401780132022435c06790d901ae12f47db403d805a010a01dc02d000e00dc760803b082a02c486a8023217e434c01e8f42808300ec01690bf008200b40118f43000e00dc0168ec1219202c486a803d21a501060208034808700ec85f4041807600b485f802d000e00dc0178607151a43640198c0b21aa008c7a1802d0be642ca01dc007006e180c0208647078e12cc016802304ce3d0c14f8281007643241d48ec1006a011c02180cf08c2434c7db862314be366c1b3807c808700b430190c904ce191c1e3803521b20ea41ed84cf057600bc0038ec10052010c3c782dd1546489c27890110e8a3eda021c02d0c8e0ea40274041800e00dc01683a921aa42cc301802f0216436201dc007006e180c1d4802300521e0402082930075010630185d68077001c01b802d0c06015c86c8781005e00cc020860300ae00ea020c02d004600bc72b92e50efa23bc7a44023800e00dc0168023008202748644041805a001c01b802321b21bb421786030f522204760805d216500ce19c833d2011008e01a802d21a600b41c690d5000e008c06788ff11021e7c19583930bee00cc864804121b200b41c690d5049242fa020c02d071a43540038023019e23fc3cf8393110217dc01990c90c860f6c0c993950a86489c4d5804b0d0a43642a480870d7615642a78473008200ac3708a4d08aa019451f8b2104ae18e41c8922d1636231c4324041805a4042019c32b005a001c760802906822a342f7806121b20d5c23283c304aa00cc3168543149e1092011c643005a0e3486a80290082008c384850914e206742c980432192181c1a08a8d0c9e018486c82d70bea152435d8b0507f22bfa021c02d217e10540118a710a861c24259802d071a034450d89eb0012016c00c80ea808300b4859403d9112471c4fe402f805a03c2003c02d21a600a401690a7005a00f4828802d00820ea486a802f005217a400390c921b215442b7854301b6229419e9014800f01040178043003a001a021c02d0752435486c86bb1ca6203440f91f70e0a0422020c02d217e01ac01780430082191c034802d007a031449a8e34807b010c01e4069805a026a030c02d1c4a01ac805405b805a435c321804e80a700b4869403d802e00f2020c02d008242ba01ec035005200bc01e8603020600b41d490d50c861ea41e390d9003a01b425984d5099e42cc133829f1e860aec2298053010e11a4023806500b618e431786d100c20cac0ac854300d21aec2e5865880d300b46ce86231f71018601683a921aa00a403086bb215236740f18fb880c3223432c405b80ca063c06040538c860ea41ed403d805a00f48648c27005e15442b1845b092615bc2a1846f0c0e4364314862d0da208dc016809b0826404201ec02f005a00f485a8e55099a430201ec02d005e014c857803d0052))) (q (ReplayFast.packedGroup 6 0x12ec94c898323521aec2a2854d07ee165c32a803908760c2a006c19f000600047c48005000e29ec8b686ff00c646c2004c01f033e001c01480010012082c74a8a7b00963b6a004c009033e001c00180011eea462c0028a7b02761bfc8ad913300c64632004c19f000e000c00080091f1204ec7af81311ed608fc7c5400988c2067c0038003000a2304464842f0012002e0108fec8013000c00280070e061fcc53d8c2309661fd48b74007800e00047be803b233604ec89e819f0006001401491090dfe00248af806323390026003800300023df401d919b000a1c0c3e0819f034a4a84598919925c64d548be8435232d000e00380030012006c6ec40098012000c6f3813b1b7200a46d480011a8e067c53d8dc70c0637a411f88151ba21e0406e40098036000e6cd80171b3600a485380011e8600ec53d90bf190631fc86b80091ca6002c37f8003006e180c86c88150132034c85940099d8200a485380011e8600ec53d90bf00124324230800d002200dc86c8553047e18cc00990b2801b3b0400490c9022200ea004c0011e8600ec53d90bf0c0e1e04224801920a210ac7db80110de1000e3be876b0ff6233451493c106120d7c1c087a48003001c0048001000601e4006819f002a0074200800f1cf61d4c8cb400f8002067c004800300f200541bf8703159600ac0078007000600240008079033e1c0c5658023012d00ae8c48023859e3cba007c001033e0024007800300f2003400a801d06fe1004014860718163a0c88887530b4620548d7401d800e379c6ec8dd106fe181c6058de4802b001c00a80010012000c03c801d004637640578d2a8047001c2008131147202da00ec007001a000c0048d11026239ea00ac01f0001000e007800d00120004014802f1b8e43cc7388003067245ba001c003033e069452992cb1001003e017800f224e00040cf802f076645b2007c0070012000403c819f001e05441d98096801f003c0038009001a00bc386914b1f9e36e489e8e6900b22cc43a99149086e168c056400d80020084006400f80420002006c0090002067c00683c1009100360068001001e067c011802b0e760024014802f002a224c17a81bb0bf2081411382af05d200b42f381330652444c25982dd0062007200ac001033e00bc14f82bf058a005405d40238002003400785eb0056067c1dd8033053e0afc01185f7036e18ec128862b073e072a019c3b90012317a016c0070aba0ed412f80e8801f178c0cf82cd059e138c1db88930239003601580090002067c014802f001a1164007873b005a0544167850f01d2081425981c7038a0b5c01a9113006200ca01ac0070db618f42e083a6806700bc8b6403180f200c451981e080634914381870d23c500b6000819f0056003400780e5053e0afc0db80238046001c004800100f200a4017802d0e1a44f40339148805b00b47e092c11f2900b6003802d206a35cc02c9038805b001c3a692c12211008e0038001033e00a4017915f205e3f6489390f309f64c6c43b916e801f00040cf802b001a00bc49280e5053e0afc00781cb002b0b7400a801d800e457c8178fd9224e13ec0b7916e802b001c004800100f21bec46991e91f9e066c89e400f8002067c00680e5058a11640e4800104a202ea006c007001200040cf8029005e495433180451186303c18c820503960ed411b911303e61df437f807922d9002600d8001807600bc85f80010012414447690d28013000401790bf001e0dfc86a860121ae4d5486480d912a1000601790bf001a42cc01d800101a2002486b80e114920dfc99981268013034400480e11b361d34308400181e2003485980011ca6001c864802f00561e9c01e896d018a017c76090bd107e0352000c03b1ca600bc0688015217e00bc02f8000802b0cdc07040018056034400080150046052a00ac37f21aa168c9aa90150e9a3eea000c0ef0032007476080370dfe000453a9207248e1e64106820704760a840d3828b05c61e840f68b5716a61e22006c0d1005e00c439583f30342003486b8029219200b4201832b006642fc01a8015015600f6524803a806b001c86481ab006e3e74062929f015500ce3228055021e00cc998858720a100ce453904a806300a4068802f005a435c322803100aa00cc0f480350fba412a01ac007006600c401480d1005a435c322803500e606aa01ac031005e015401981e90cf500ce0188055005e003486a90c921ae0f3485f803b06de3edc0078af6806300bc85f800d0076435486480d101660382006d0d7005e42fc0068031006a435405e8032806b0fcc39581a120a100ce1bf803a806300ec006802f124e00cc078400d81e2005c0068031006e00bc85f803b21ae0054019c0d30c8a0dfc0fb85a28063009c15f90d709ea011c729867103b9003600b802f001a00dc15f90bf21ae26dc195838f21a50036006820f016a20e2017c031003600bc01981a5027a435401d80f10082394c86990b321b208fc07a90c9266607ba019c031003600bc82880f11ca600cc466876b11364142019c0310036435c017829f006643542ff88d10c7a4d542d0803f08ad00ce018801b01e200bc72990d7055200cc8594031807a00840038031009a3bdc01e819f0c063184017804318be0afc3248b15006a013c2ee85db09961044423404f800e067c30180430c92) (q (ReplayFast.packedGroup 3 0x4144301802701a6435486484eb21b1002600180250002067c0048607001a04ec605800f014a002c00991268017000c0128001001e02940cf80090c0e003460581a5000e00440098f6b22d64b2c2d884bb100a002a009c703000e00049678aca8023001c00180250002003c052819f102a2d147c5818322dd003e0cf80090c0e003460580070006009400086030f02037400788150e061bfc37d8f8b235e20dc3cc87310b6212ec155815d050e14ac32b400f82763d7c8a485b101090036004801f033e001c00180011f123bdc0028a7b22da1bfc38186f90dea1e0441a87f30e321c5474280a3001a452c01391ad2362) (ReplayFast.packedGroup 2 0x300520004003800901e2444c7a8819f0276001453d81a521ca1c0c9648837222a002c88884bb05564bcc4e79298801744549aa90ff118204da004c0070006000400490d71e8629ec00290bf0dfe002c85990d921a627a403190508017001432290d3126a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37615 : (runProg 6 (evenMask 217) (s37615,get4 s37615 0) p37615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h35 h50 h51 h57 h67 h78 h99 h116 h118 h119 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u52 := (R u51 (R u49 (R u35 Z2578 35) 49) 51)
  have u55 := (R u51 (R u49 (R u35 Z2587 35) 49) 51)
  have u59 := (R u51 (R u49 (R u35 Z2589 35) 49) 51)
  have u19 := (R u51 (R u49 (R u35 Z2591 35) 49) 51)
  have good : Claims4 f s37615 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3733,(R Z7406 u118 118),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1093 u69 69) u81 81),Z5202,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u35 Z1822 35),(R Z6214 u118 118),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2557 113),Z6903,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,(R Z4755 u78 78),(R Z7545 u125 125),Z320⟩,⟨Z1254,Z5433,Z1254,Z1254⟩,⟨(R u48 Z2045 48),(R (R (R Z6426 u19 19) u52 52) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3035,(R (R (R Z7022 u52 52) u116 116) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u67 Z543 67),Z4921,(R Z7662 u118 118),(R u67 Z543 67)⟩,⟨Z1413,Z5733,Z1413,Z1413⟩,⟨Z2218,Z6715,Z2218,Z2218⟩,⟨Z3326,(R Z7171 u125 125),Z3326,Z3326⟩⟩,⟨⟨Z761,Z5028,Z7800,Z761⟩,⟨(R u32 Z1574 32),Z6044,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z6795,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3528,Z7275,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3823,(R Z7432 u59 59),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1126,Z5257,Z1126,Z1126⟩,⟨Z1905,Z6284,Z1905,Z1905⟩,⟨(R u119 Z2823 119),Z6929,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z353,Z4778,(R Z7568 u19 19),Z353⟩,⟨Z1309,Z5466,Z1309,Z1309⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6470 u52 52) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3088,Z7056,Z3088,Z3088⟩⟩,⟨⟨Z588,Z4938,(R (R Z7687 u59 59) u125 125),Z588⟩,⟨(R u96 Z1452 96),Z5816,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z6736,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3385,(R Z7197 u118 118),Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5071 u78 78),(R (R Z7826 u118 118) u125 125),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),(R (R Z6078 u52 52) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z6818,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3572,Z7309,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3861,(R (R Z7482 u118 118) u125 125),(R u67 Z173 67)⟩,⟨(R u119 Z1178 119),Z5287,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1950,(R Z6330 u118 118),Z1950,Z1950⟩,⟨(R u113 Z2928 113),(R (R Z6953 u52 52) u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z389,Z4810,(R (R Z7592 u19 19) u118 118),Z389⟩,⟨Z1342,Z5549,Z1342,Z1342⟩,⟨Z2154,Z6538,Z2154,Z2154⟩,⟨Z3176,(R (R (R Z7101 u19 19) u52 52) u116 116),Z3176,Z3176⟩⟩,⟨⟨Z621,Z4957,Z7715,Z621⟩,⟨Z1489,Z5954,Z1489,Z1489⟩,⟨Z2292,Z6754,Z2292,Z2292⟩,⟨Z3437,(R Z7219 u19 19),Z3437,Z3437⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z5128 u78 78),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1648 96),Z6128,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),(R Z6838 u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3641,(R (R Z7337 u52 52) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z264,Z3881,(R Z7507 u118 118),Z264⟩,⟨(R u32 Z1212 32),Z5362,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u35 Z1990 35),Z6372,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2985,Z6979,Z2985,Z2985⟩⟩,⟨⟨(R Z484 u9 9),Z4875,Z7635,(R Z484 u9 9)⟩,⟨Z1372,Z5693,Z1372,Z1372⟩,⟨Z2177,(R Z6634 u118 118),Z2177,Z2177⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7135 u59 59),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z693,Z4993,(R Z7749 u118 118),Z693⟩,⟨(R u32 Z1521 32),Z5998,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,Z6776,Z2319,Z2319⟩,⟨Z3464,(R Z7243 u118 118),Z3464,Z3464⟩⟩,⟨⟨Z1036,(R Z5157 u78 78),Z1036,Z1036⟩,⟨(R (R Z1737 u33 33) u50 50),Z6176,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z6868 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3677,(R (R Z7371 u52 52) u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3757,(R Z7412 u19 19),(R u1 Z39 1)⟩,⟨Z1098,Z5209,Z1098,Z1098⟩,⟨(R (R Z1865 u99 99) u116 116),Z6237,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6907,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z4759 u78 78),(R Z7551 u125 125),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5437,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R (R Z6430 u19 19) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3047 u115 115),(R Z7028 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u67 Z547 67),Z4925,(R (R Z7667 u52 52) u116 116),(R u67 Z547 67)⟩,⟨(R u32 Z1424 32),Z5744,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2231,Z6720,Z2231,Z2231⟩,⟨Z3333,Z7178,Z3333,Z3333⟩⟩,⟨⟨Z765,Z5035,(R (R Z7805 u52 52) u116 116),Z765⟩,⟨(R u32 Z1578 32),Z6048,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),(R (R Z6800 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3536,(R (R (R Z7281 u52 52) u59 59) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z153,Z3830,(R Z7439 u118 118),Z153⟩,⟨Z1138,Z5263,Z1138,Z1138⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6298 u19 19),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6935,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z359,Z4790,(R (R Z7573 u19 19) u118 118),Z359⟩,⟨Z1316,Z5479,Z1316,Z1316⟩,⟨Z2115,(R Z6486 u59 59),Z2115,Z2115⟩,⟨Z3108,(R Z7066 u59 59),Z3108,Z3108⟩⟩,⟨⟨Z594,Z4942,(R Z7692 u118 118),Z594⟩,⟨Z1463,Z5851,Z1463,Z1463⟩,⟨(R u48 Z2260 48),Z6741,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3395,(R Z7202 u19 19),Z3395,Z3395⟩⟩,⟨⟨(R Z904 u17 17),(R Z5089 u78 78),(R (R (R (R Z7835 u52 52) u59 59) u116 116) u118 118),(R Z904 u17 17)⟩,⟨(R u32 Z1628 32),Z6090,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),(R (R Z6823 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3614,(R Z7315 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3866,(R Z7490 u19 19),(R u67 Z177 67)⟩,⟨Z1186,Z5305,Z1186,Z1186⟩,⟨Z1957,(R Z6342 u59 59),Z1957,Z1957⟩,⟨(R Z2942 u125 125),(R Z6958 u125 125),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z401,Z4821,(R (R (R Z7606 u19 19) u52 52) u116 116),Z401⟩,⟨Z1349,Z5601,Z1349,Z1349⟩,⟨Z2159,(R Z6550 u118 118),Z2159,Z2159⟩,⟨(R (R Z3206 u118 118) u125 125),(R (R Z7112 u52 52) u116 116),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4967,(R (R Z7720 u52 52) u116 116),(R (R Z639 u5 5) u9 9)⟩,⟨Z1503,Z5963,Z1503,Z1503⟩,⟨Z2305,(R Z6759 u118 118),Z2305,Z2305⟩,⟨Z3446,(R (R Z7225 u19 19) u59 59),Z3446,Z3446⟩⟩,⟨⟨(R u67 Z979 67),(R Z5138 u78 78),(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1652 96),(R (R Z6146 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),(R Z6843 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3654,Z7343,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3886,Z7512,(R Z270 u5 5)⟩,⟨(R u32 Z1219 32),Z5379,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2013 119),(R Z6382 u118 118),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2991,(R (R Z6986 u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4902,Z7640,(R (R Z509 u66 66) u73 73)⟩,⟨Z1390,Z5708,Z1390,Z1390⟩,⟨Z2183,(R Z6650 u125 125),Z2183,Z2183⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7150 u59 59),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z724,Z5003,(R (R (R Z7754 u52 52) u116 116) u118 118),Z724⟩,⟨(R u32 Z1532 32),(R (R Z6008 u52 52) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2332,Z6781,Z2332,Z2332⟩,⟨Z3491,Z7249,Z3491,Z3491⟩⟩,⟨⟨(R Z1041 u116 116),(R Z5184 u78 78),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1759 u97 97),(R Z6184 u19 19),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2480 112),(R (R (R Z6873 u52 52) u116 116) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3697,(R (R Z7385 u52 52) u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3761,(R (R (R Z7417 u19 19) u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z1102,Z5214,Z1102,Z1102⟩,⟨(R (R Z1869 u99 99) u116 116),Z6250,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2750,(R Z6912 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z334,(R Z4765 u78 78),(R (R (R Z7556 u52 52) u116 116) u125 125),Z334⟩,⟨Z1287,Z5441,Z1287,Z1287⟩,⟨(R u112 Z2067 112),(R (R Z6442 u19 19) u59 59),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3052,Z7042,Z3052,Z3052⟩⟩,⟨⟨Z557,Z4929,(R (R Z7675 u52 52) u116 116),Z557⟩,⟨(R u32 Z1431 32),Z5778,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2239 u99 99),(R (R Z6725 u52 52) u116 116),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3341,(R Z7186 u59 59),Z3341,Z3341⟩⟩,⟨⟨Z774,Z5056,(R (R Z7810 u59 59) u118 118),Z774⟩,⟨(R u32 Z1582 32),Z6058,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),(R Z6805 u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3553,(R Z7290 u59 59),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z159,Z3845,(R Z7452 u125 125),Z159⟩,⟨(R Z1145 u118 118),Z5267,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1925,Z6308,Z1925,Z1925⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6944 u59 59),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z372,Z4800,(R Z7580 u19 19),Z372⟩,⟨Z1332,Z5501,Z1332,Z1332⟩,⟨(R (R Z2135 u73 73) u97 97),Z6494,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7083,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z606,Z4947,Z7705,Z606⟩,⟨Z1477,Z5862,Z1477,Z1477⟩,⟨(R u112 Z2274 112),(R Z6746 u59 59),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3417,Z7207,Z3417,Z3417⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z5097 u78 78),(R (R (R (R Z7842 u52 52) u59 59) u116 116) u125 125),(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1636 32),(R Z6100 u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),(R Z6828 u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3618,(R Z7320 u19 19),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z187,Z3871,(R (R (R Z7495 u19 19) u52 52) u116 116),Z187⟩,⟨(R u119 Z1192 119),Z5314,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z1971 u118 118),Z6354,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2962,(R Z6964 u19 19),Z2962,Z2962⟩⟩,⟨⟨Z459,Z4848,(R (R Z7617 u19 19) u125 125),Z459⟩,⟨Z1354,Z5638,Z1354,Z1354⟩,⟨Z2165,(R Z6567 u125 125),Z2165,Z2165⟩,⟨Z3211,(R Z7117 u125 125),Z3211,Z3211⟩⟩,⟨⟨Z660,Z4971,(R (R Z7725 u59 59) u118 118),Z660⟩,⟨Z1513,Z5974,Z1513,Z1513⟩,⟨Z2311,Z6764,Z2311,Z2311⟩,⟨Z3452,(R (R Z7232 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1011 u19 19) u52 52),(R Z5143 u78 78),(R (R Z1011 u19 19) u52 52),(R (R Z1011 u19 19) u52 52)⟩,⟨(R u96 Z1656 96),Z6160,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R (R Z6857 u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3661,(R Z7348 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4737,(R Z7526 u118 118),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R u96 Z1235 96),Z5410,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2025 u99 99),(R Z6400 u125 125),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2995,(R (R Z6995 u52 52) u116 116),Z2995,Z2995⟩⟩,⟨⟨Z518,(R Z4906 u78 78),Z7645,Z518⟩,⟨Z1399,Z5713,Z1399,Z1399⟩,⟨Z2189,(R (R (R Z6668 u52 52) u59 59) u116 116),Z2189,Z2189⟩,⟨Z3317,(R Z7156 u59 59),Z3317,Z3317⟩⟩,⟨⟨Z738,Z5007,(R Z7760 u118 118),Z738⟩,⟨(R u96 Z1546 96),Z6032,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2342 u125 125),Z6786,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3512,(R Z7255 u59 59),Z3512,Z3512⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z5192 u78 78),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6192,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R Z6881 u59 59),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3704,(R (R Z7390 u59 59) u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3810,Z7424,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1116,Z5245,Z1116,Z1116⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6272 u52 52) u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6918,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u67 Z344 67),Z4773,(R Z7564 u59 59),(R u67 Z344 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5459,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),Z6454,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3077 u52 52) u59 59),Z7050,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z568,Z4933,(R (R Z7680 u59 59) u118 118),Z568⟩,⟨(R u96 Z1445 96),Z5801,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),(R Z6730 u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3375,Z7192,Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5063 u78 78),(R (R Z7820 u52 52) u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1602 96),Z6064,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),(R Z6811 u19 19),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3560,Z7304,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3854,(R (R Z7476 u52 52) u116 116),(R Z163 u3 3)⟩,⟨Z1151,Z5274,Z1151,Z1151⟩,⟨Z1934,Z6322,Z1934,Z1934⟩,⟨(R u119 Z2876 119),Z6948,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z379,Z4804,(R (R Z7587 u19 19) u125 125),Z379⟩,⟨Z1337,Z5519,Z1337,Z1337⟩,⟨Z2145,(R (R Z6510 u52 52) u116 116),Z2145,Z2145⟩,⟨Z3158,(R (R Z7089 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z614,Z4952,(R Z7710 u59 59),Z614⟩,⟨Z1484,Z5871,Z1484,Z1484⟩,⟨(R u112 Z2281 112),Z6750,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3432,(R Z7214 u125 125),Z3432,Z3432⟩⟩,⟨⟨Z927,(R Z5106 u78 78),Z927,Z927⟩,⟨(R u96 Z1644 96),Z6114,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R (R Z6833 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3633,(R (R Z7327 u19 19) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z260,Z3875,Z7502,Z260⟩,⟨(R u32 Z1203 32),Z5344,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1975 u118 118),Z6364,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6971,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z474,Z4860,(R (R (R (R Z7622 u19 19) u52 52) u116 116) u125 125),Z474⟩,⟨Z1358,Z5666,Z1358,Z1358⟩,⟨Z2169,Z6618,Z2169,Z2169⟩,⟨(R u119 Z3254 119),Z7125,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z4981,(R (R Z7732 u59 59) u125 125),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,⟨(R Z1517 u125 125),Z5982,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨Z2315,Z6768,Z2315,Z2315⟩,⟨Z3458,Z7238,Z3458,Z3458⟩⟩,⟨⟨Z1017,(R Z5147 u78 78),Z1017,Z1017⟩,⟨Z1723,(R Z6164 u59 59),Z1723,Z1723⟩,⟨(R u112 Z2472 112),(R (R Z6863 u52 52) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3668,(R (R Z7356 u52 52) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z300,(R Z4751 u78 78),(R (R Z7540 u52 52) u116 116),Z300⟩,⟨(R u96 Z1242 96),Z5418,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),(R Z6410 u19 19),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3026,(R (R Z7010 u52 52) u116 116),Z3026,Z3026⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4912 u78 78),(R Z7650 u59 59),(R (R Z533 u3 3) u9 9)⟩,⟨Z1406,Z5724,Z1406,Z1406⟩,⟨Z2202,(R Z6680 u118 118),Z2202,Z2202⟩,⟨Z3321,(R (R (R Z7162 u52 52) u116 116) u125 125),Z3321,Z3321⟩⟩,⟨⟨Z743,Z5018,(R Z7767 u125 125),Z743⟩,⟨(R u96 Z1558 96),Z6038,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2346 u125 125),(R Z6791 u59 59),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3521,Z7269,Z3521,Z3521⟩⟩,⟨⟨Z1070,Z5196,Z1070,Z1070⟩,⟨(R u51 (R u35 Z1782 35) 51),Z6204,(R u51 (R u35 Z1782 35) 51),(R u51 (R u35 Z1782 35) 51)⟩,⟨(R u113 Z2508 113),Z6889,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3712,Z7401,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7409 u59 59),(R u1 Z36 1)⟩,⟨(R (R Z1094 u69 69) u81 81),Z5203,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1844 u52 52),Z6222,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2558 113),(R Z6904 u19 19),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R Z4756 u78 78),(R (R Z7546 u52 52) u116 116),(R (R Z321 u3 3) u5 5)⟩,⟨Z1255,Z5434,Z1255,Z1255⟩,⟨(R u48 Z2047 48),(R (R (R Z6427 u19 19) u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3037,(R (R Z7024 u52 52) u116 116),Z3037,Z3037⟩⟩,⟨⟨Z544,Z4922,Z7664,Z544⟩,⟨(R u32 Z1414 32),Z5738,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,Z6717,Z2219,Z2219⟩,⟨Z3327,Z7174,Z3327,Z3327⟩⟩,⟨⟨Z762,Z5030,(R Z7801 u59 59),Z762⟩,⟨(R u32 Z1575 32),Z6045,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z6796,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3530,(R Z7277 u125 125),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3827,Z7434,(R (R u67 Z139 67) u99 99)⟩,⟨Z1127,Z5258,Z1127,Z1127⟩,⟨Z1911,(R Z6288 u59 59),Z1911,Z1911⟩,⟨(R u119 Z2827 119),Z6932,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z354,Z4779,(R Z7570 u19 19),Z354⟩,⟨Z1312,Z5467,Z1312,Z1312⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6472 u52 52) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3101,Z7060,Z3101,Z3101⟩⟩,⟨⟨Z590,Z4939,Z7689,Z590⟩,⟨(R u96 Z1456 96),Z5834,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z6737,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3392,Z7199,Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5072 u78 78),(R Z7831 u125 125),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),(R (R Z6080 u52 52) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z6819,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3579,Z7310,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3862,(R Z7487 u125 125),(R u67 Z174 67)⟩,⟨(R u119 Z1181 119),Z5298,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1951,(R Z6332 u118 118),Z1951,Z1951⟩,⟨(R u113 Z2933 113),(R Z6954 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z391,Z4812,(R (R Z7595 u19 19) u59 59),Z391⟩,⟨Z1343,Z5553,Z1343,Z1343⟩,⟨Z2155,Z6542,Z2155,Z2155⟩,⟨Z3181,Z7108,Z3181,Z3181⟩⟩,⟨⟨Z622,Z4958,(R Z7716 u59 59),Z622⟩,⟨Z1497,Z5956,Z1497,Z1497⟩,⟨Z2295,Z6756,Z2295,Z2295⟩,⟨Z3439,(R (R (R Z7221 u19 19) u52 52) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z967,(R Z5132 u78 78),Z967,Z967⟩,⟨(R u96 Z1649 96),Z6130,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z6840,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3644,(R Z7338 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z265,Z3882,Z7509,Z265⟩,⟨(R u32 Z1215 32),Z5363,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2001 u55 55),Z6374,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2987,(R Z6981 u125 125),Z2987,Z2987⟩⟩,⟨⟨Z501,Z4878,Z7636,Z501⟩,⟨(R (R Z1385 u19 19) u59 59),Z5704,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2178,Z6642,Z2178,Z2178⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7146 u52 52) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z694,Z4994,Z7751,Z694⟩,⟨(R u32 Z1522 32),Z6002,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R Z6778 u125 125),Z2326,Z2326⟩,⟨Z3465,Z7245,Z3465,Z3465⟩⟩,⟨⟨(R Z1037 u116 116),(R Z5164 u78 78),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1749,Z6178,Z1749,Z1749⟩,⟨(R u112 Z2477 112),(R (R (R Z6869 u52 52) u116 116) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3679,Z7374,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7413 u19 19),(R u1 Z40 1)⟩,⟨Z1099,Z5211,Z1099,Z1099⟩,⟨(R Z1866 u99 99),Z6240,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2726 113),Z6909,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u67 Z331 67),(R Z4760 u78 78),(R (R (R Z7552 u52 52) u116 116) u118 118),(R u67 Z331 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5438,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),(R (R Z6431 u19 19) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3049 u115 115),(R (R Z7029 u59 59) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z548,Z4926,Z7670,Z548⟩,⟨(R u32 Z1425 32),Z5745,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2236 u99 99),Z6721,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3335,(R (R Z7182 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z771,Z5042,(R (R (R Z7806 u52 52) u59 59) u116 116),Z771⟩,⟨(R u32 Z1579 32),(R Z6050 u19 19),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),(R Z6801 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3538,(R (R (R Z7282 u52 52) u116 116) u125 125),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z154,Z3831,Z7441,Z154⟩,⟨Z1142,Z5264,Z1142,Z1142⟩,⟨(R (R Z1922 u69 69) u97 97),Z6302,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6936,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z360,Z4791,(R (R Z7576 u19 19) u59 59),Z360⟩,⟨Z1317,Z5480,Z1317,Z1317⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6488 u59 59),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3109,Z7071,Z3109,Z3109⟩⟩,⟨⟨Z595,Z4944,Z7694,Z595⟩,⟨Z1466,Z5852,Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R (R Z6742 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3397,Z7203,Z3397,Z3397⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z5091 u78 78),(R (R (R (R Z7836 u52 52) u116 116) u118 118) u125 125),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z6092,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R Z6824 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3615,Z7317,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z184,Z3868,(R Z7491 u19 19),Z184⟩,⟨(R u119 Z1187 119),Z5306,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1959,(R Z6346 u125 125),Z1959,Z1959⟩,⟨Z2946,(R Z6959 u19 19),Z2946,Z2946⟩⟩,⟨⟨Z403,Z4836,(R (R Z7611 u19 19) u125 125),Z403⟩,⟨Z1350,Z5603,Z1350,Z1350⟩,⟨Z2161,(R Z6552 u118 118),Z2161,Z2161⟩,⟨(R Z3207 u125 125),(R Z7113 u118 118),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4968,(R (R (R Z7721 u52 52) u59 59) u116 116),(R (R Z640 u5 5) u9 9)⟩,⟨Z1504,Z5964,Z1504,Z1504⟩,⟨Z2306,Z6761,Z2306,Z2306⟩,⟨Z3447,Z7227,Z3447,Z3447⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z5140 u78 78),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1653 96),(R (R Z6148 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),Z6845,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3656,Z7345,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4733 u78 78),(R (R Z7516 u52 52) u116 116),(R Z272 u5 5)⟩,⟨(R u32 Z1221 32),Z5380,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2017 119),(R Z6383 u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2992,(R Z6987 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z4903,(R Z7641 u59 59),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z1395,Z5710,Z1395,Z1395⟩,⟨Z2184,(R (R (R Z6656 u52 52) u116 116) u118 118),Z2184,Z2184⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7152 u52 52) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z735,Z5004,(R (R Z7756 u52 52) u116 116),Z735⟩,⟨(R u32 Z1533 32),(R Z6024 u59 59),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,Z6782,Z2334,Z2334⟩,⟨Z3495,(R (R Z7251 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z1042,(R Z5185 u78 78),Z1042,Z1042⟩,⟨(R (R Z1760 u66 66) u97 97),Z6186,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),(R Z6875 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3699,(R (R (R Z7386 u52 52) u59 59) u116 116),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3762,(R (R Z7418 u19 19) u118 118),(R u1 Z44 1)⟩,⟨Z1104,Z5224,Z1104,Z1104⟩,⟨(R Z1870 u116 116),Z6254,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2754,Z6914,Z2754,Z2754⟩⟩,⟨⟨Z335,(R Z4767 u78 78),(R Z7558 u118 118),Z335⟩,⟨Z1293,Z5442,Z1293,Z1293⟩,⟨(R u112 Z2070 112),(R (R Z6446 u19 19) u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3073 u52 52) u59 59),Z7045,(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨(R Z561 u73 73),Z4930,(R (R (R Z7676 u52 52) u59 59) u116 116),(R Z561 u73 73)⟩,⟨(R u32 Z1432 32),Z5785,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2240 u99 99),(R Z6726 u118 118),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3351,(R Z7187 u125 125),Z3351,Z3351⟩⟩,⟨⟨Z775,(R Z5057 u78 78),(R (R Z7811 u118 118) u125 125),Z775⟩,⟨(R u96 Z1599 96),Z6060,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),(R Z6806 u19 19),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3555,(R (R Z7292 u59 59) u125 125),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z160,Z3847,(R (R Z7462 u52 52) u116 116),Z160⟩,⟨(R Z1146 u118 118),Z5269,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1929,Z6310,Z1929,Z1929⟩,⟨(R Z2864 u55 55),(R Z6945 u125 125),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z375,Z4801,(R (R (R Z7582 u19 19) u52 52) u116 116),Z375⟩,⟨Z1333,Z5505,Z1333,Z1333⟩,⟨Z2136,Z6502,Z2136,Z2136⟩,⟨(R (R Z3127 u53 53) u57 57),Z7085,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z607,Z4949,(R (R Z7706 u52 52) u116 116),Z607⟩,⟨Z1481,Z5865,Z1481,Z1481⟩,⟨(R u112 Z2275 112),(R Z6747 u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3422,(R (R Z7209 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z920,(R Z5101 u78 78),(R (R Z7846 u59 59) u118 118),Z920⟩,⟨(R u32 Z1640 32),Z6102,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2411 48),Z6829,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3619,(R Z7321 u19 19),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3872,(R (R Z7496 u19 19) u118 118),(R Z193 u66 66)⟩,⟨(R u119 Z1194 119),Z5330,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1972,Z6356,Z1972,Z1972⟩,⟨Z2965,(R (R (R Z6965 u19 19) u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z470,Z4853,(R (R (R (R Z7618 u19 19) u52 52) u116 116) u118 118),Z470⟩,⟨Z1355,Z5649,Z1355,Z1355⟩,⟨Z2166,Z6602,Z2166,Z2166⟩,⟨(R Z3234 u59 59),Z7118,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z4974,(R (R Z7726 u118 118) u125 125),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,⟨(R Z1514 u125 125),(R Z5977 u19 19),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨Z2312,Z6765,Z2312,Z2312⟩,⟨Z3454,(R Z7233 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R (R Z1014 u19 19) u52 52),(R Z5144 u78 78),(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R u96 Z1657 96),(R Z6161 u59 59),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R Z6858 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3663,Z7350,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4742,(R Z7529 u59 59),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1236 96),Z5414,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,(R Z6402 u19 19),Z2030,Z2030⟩,⟨Z2996,Z6998,Z2996,Z2996⟩⟩,⟨⟨Z519,(R Z4907 u78 78),(R (R Z7646 u52 52) u116 116),Z519⟩,⟨Z1401,Z5714,Z1401,Z1401⟩,⟨(R u35 Z2191 35),(R (R (R Z6670 u52 52) u116 116) u125 125),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3318,(R (R (R Z7158 u52 52) u116 116) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z739,Z5013,(R (R Z7761 u59 59) u118 118),Z739⟩,⟨(R u96 Z1547 96),Z6034,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2343,(R (R Z6787 u52 52) u116 116),Z2343,Z2343⟩,⟨Z3515,(R Z7256 u125 125),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5193,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u35 Z1770 35),Z6194,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2485 112),(R Z6882 u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3706,(R Z7398 u19 19),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3813,(R (R Z7428 u52 52) u116 116),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1121,Z5247,Z1121,Z1121⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6274 u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2815 119),(R Z6919 u19 19),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R u67 Z345 67),Z4774,(R Z7565 u125 125),(R u67 Z345 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5460,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2076 112),Z6462,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3078 u52 52),(R Z7051 u59 59),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z569,Z4934,(R (R Z7681 u118 118) u125 125),Z569⟩,⟨(R u96 Z1446 96),Z5812,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z6731,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3378,Z7194,Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5064 u78 78),(R (R (R Z7821 u52 52) u59 59) u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1603 96),Z6070,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z6812 u19 19) u52 52) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3561,(R Z7306 u125 125),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3858,(R (R (R Z7477 u52 52) u59 59) u116 116),(R Z164 u3 3)⟩,⟨Z1162,Z5277,Z1162,Z1162⟩,⟨Z1940,Z6324,Z1940,Z1940⟩,⟨(R (R Z2892 u116 116) u118 118),Z6949,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z380,Z4805,(R Z7589 u19 19),Z380⟩,⟨Z1338,Z5543,Z1338,Z1338⟩,⟨Z2146,(R (R Z6512 u52 52) u116 116),Z2146,Z2146⟩,⟨Z3163,(R Z7090 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z616,Z4953,(R Z7711 u125 125),Z616⟩,⟨Z1485,Z5872,Z1485,Z1485⟩,⟨(R u112 Z2285 112),(R Z6751 u19 19),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3433,(R Z7215 u19 19),Z3433,Z3433⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z5107 u78 78),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),(R Z6118 u19 19),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),(R Z6834 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3635,(R (R Z7330 u19 19) u59 59),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z261,Z3877,Z7504,Z261⟩,⟨(R u32 Z1206 32),Z5351,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1976 u118 118),Z6369,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2978,Z6972,Z2978,Z2978⟩⟩,⟨⟨Z475,Z4868,(R (R (R Z7625 u19 19) u59 59) u118 118),Z475⟩,⟨Z1359,Z5671,Z1359,Z1359⟩,⟨Z2170,(R Z6626 u125 125),Z2170,Z2170⟩,⟨(R u119 Z3255 119),(R (R Z7131 u52 52) u116 116),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4983,(R (R Z7742 u52 52) u116 116),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1518 u125 125),Z5983,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨Z2316,Z6769,Z2316,Z2316⟩,⟨Z3460,Z7240,Z3460,Z3460⟩⟩,⟨⟨Z1018,(R Z5148 u78 78),Z1018,Z1018⟩,⟨Z1730,(R Z6166 u125 125),Z1730,Z1730⟩,⟨(R u112 Z2473 112),(R Z6864 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3670,(R Z7357 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z308,(R Z4752 u78 78),(R Z7541 u118 118),Z308⟩,⟨(R u96 Z1244 96),Z5422,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),(R Z6418 u19 19),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3028,(R (R Z7016 u52 52) u116 116),Z3028,Z3028⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z4913 u78 78),(R Z7651 u125 125),(R (R Z534 u3 3) u9 9)⟩,⟨Z1407,Z5726,Z1407,Z1407⟩,⟨(R u35 Z2204 35),(R (R Z6710 u59 59) u125 125),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3323,(R Z7164 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z747,Z5019,(R (R Z7768 u59 59) u125 125),Z747⟩,⟨(R u96 Z1560 96),Z6040,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2347 u125 125),(R Z6792 u125 125),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3522,(R Z7271 u125 125),Z3522,Z3522⟩⟩,⟨⟨Z1077,Z5197,Z1077,Z1077⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z6206,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u113 Z2515 113),(R (R Z6895 u52 52) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3716,Z7403,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3739,(R Z7410 u125 125),(R u1 Z37 1)⟩,⟨Z1095,Z5205,Z1095,Z1095⟩,⟨Z1857,(R Z6226 u59 59),Z1857,Z1857⟩,⟨(R (R Z2574 u116 116) u118 118),Z6905,(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R Z4757 u78 78),(R Z7547 u118 118),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5435,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2048 48),(R (R (R Z6428 u19 19) u52 52) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,(R (R (R Z7025 u52 52) u59 59) u116 116),Z3044,Z3044⟩⟩,⟨⟨Z545,Z4923,(R Z7665 u59 59),Z545⟩,⟨(R u32 Z1419 32),Z5741,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,(R Z6718 u19 19),Z2227,Z2227⟩,⟨Z3328,(R Z7175 u19 19),Z3328,Z3328⟩⟩,⟨⟨Z763,Z5031,(R Z7802 u125 125),Z763⟩,⟨(R u32 Z1576 32),Z6046,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z6798,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3531,(R (R (R Z7278 u52 52) u116 116) u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3828,Z7437,Z141⟩,⟨Z1129,Z5260,Z1129,Z1129⟩,⟨(R Z1918 u97 97),Z6294,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u119 Z2828 119),(R Z6933 u19 19),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z356,Z4782,(R Z7571 u19 19),Z356⟩,⟨Z1314,Z5470,Z1314,Z1314⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6474 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3103 u116 116),(R (R Z7062 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z591,Z4940,Z7690,Z591⟩,⟨(R u96 Z1457 96),Z5837,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6738,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3393,(R Z7200 u59 59),Z3393,Z3393⟩⟩,⟨⟨Z883,(R Z5078 u78 78),(R (R Z7832 u59 59) u125 125),Z883⟩,⟨(R u96 Z1608 96),(R Z6082 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z6821,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3589,Z7312,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3863,(R (R Z7488 u59 59) u125 125),(R u67 Z175 67)⟩,⟨(R u119 Z1184 119),Z5303,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1954,Z6338,Z1954,Z1954⟩,⟨(R u113 Z2934 113),Z6956,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z392,Z4816,(R (R Z7596 u19 19) u125 125),Z392⟩,⟨Z1347,Z5561,Z1347,Z1347⟩,⟨Z2156,(R (R Z6546 u52 52) u116 116),Z2156,Z2156⟩,⟨Z3184,Z7110,Z3184,Z3184⟩⟩,⟨⟨Z628,Z4959,(R Z7717 u125 125),Z628⟩,⟨Z1498,Z5958,Z1498,Z1498⟩,⟨Z2301,Z6757,Z2301,Z2301⟩,⟨Z3443,(R (R Z7222 u19 19) u118 118),Z3443,Z3443⟩⟩,⟨⟨(R u67 Z968 67),(R Z5133 u78 78),(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1650 96),Z6138,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),Z6841,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3649,Z7340,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z267,Z3884,(R Z7510 u59 59),Z267⟩,⟨(R u32 Z1216 32),Z5374,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2006 119),(R (R Z6378 u52 52) u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2988,Z6984,Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),Z4892,(R (R Z7637 u52 52) u116 116),(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨Z1388,Z5706,Z1388,Z1388⟩,⟨Z2180,Z6644,Z2180,Z2180⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7147 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z695,Z5001,(R Z7752 u59 59),Z695⟩,⟨(R u32 Z1530 32),Z6004,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2328,Z6779,Z2328,Z2328⟩,⟨Z3467,(R Z7246 u59 59),Z3467,Z3467⟩⟩,⟨⟨(R Z1039 u116 116),(R Z5178 u78 78),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1750,Z6180,Z1750,Z1750⟩,⟨(R u112 Z2478 112),(R (R Z6871 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3680,(R Z7375 u59 59),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7415 u19 19),(R u1 Z41 1)⟩,⟨Z1100,Z5212,Z1100,Z1100⟩,⟨(R (R Z1867 u99 99) u116 116),Z6246,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2748,Z6910,Z2748,Z2748⟩⟩,⟨⟨(R u67 Z332 67),(R Z4762 u78 78),(R (R Z7554 u52 52) u116 116),(R u67 Z332 67)⟩,⟨Z1281,Z5439,Z1281,Z1281⟩,⟨(R u112 Z2064 112),(R (R Z6432 u19 19) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3050 u115 115),Z7039,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u67 Z555 67),Z4927,(R Z7672 u125 125),(R u67 Z555 67)⟩,⟨(R u32 Z1426 32),Z5746,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2237 u99 99),Z6723,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3337,(R Z7183 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z772,Z5053,(R (R (R Z7807 u52 52) u116 116) u125 125),Z772⟩,⟨(R u32 Z1580 32),Z6054,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z6803,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3540,(R Z7284 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z156,Z3832,(R Z7443 u125 125),Z156⟩,⟨(R Z1143 u118 118),Z5265,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6304,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z6940 u52 52) u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z365,Z4793,(R (R Z7577 u19 19) u125 125),Z365⟩,⟨Z1327,Z5491,Z1327,Z1327⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6490 u125 125),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3115,(R (R Z7076 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z599,Z4945,(R Z7695 u59 59),Z599⟩,⟨Z1472,Z5857,Z1472,Z1472⟩,⟨(R u112 Z2269 112),(R Z6743 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3399,Z7204,Z3399,Z3399⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z5092 u78 78),(R (R (R Z7840 u52 52) u59 59) u116 116),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1631 32),(R Z6094 u59 59),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2408 48),Z6826,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3616,(R Z7318 u59 59),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z185,Z3869,(R Z7493 u19 19),Z185⟩,⟨(R u119 Z1189 119),Z5309,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1963,(R Z6348 u125 125),Z1963,Z1963⟩,⟨Z2958,(R Z6960 u19 19),Z2958,Z2958⟩⟩,⟨⟨Z404,Z4840,(R (R (R Z7612 u19 19) u52 52) u116 116),Z404⟩,⟨Z1351,Z5624,Z1351,Z1351⟩,⟨Z2162,Z6558,Z2162,Z2162⟩,⟨(R (R Z3208 u118 118) u125 125),Z7115,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4969,(R (R (R Z7722 u52 52) u116 116) u125 125),(R (R Z643 u5 5) u9 9)⟩,⟨Z1506,Z5966,Z1506,Z1506⟩,⟨Z2307,(R Z6762 u59 59),Z2307,Z2307⟩,⟨Z3449,Z7228,Z3449,Z3449⟩⟩,⟨⟨Z989,(R Z5141 u78 78),Z989,Z989⟩,⟨(R u96 Z1654 96),(R Z6150 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R Z6846 u59 59),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3658,Z7346,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z289,Z4734,Z7523,Z289⟩,⟨(R u96 Z1229 96),Z5391,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z6392,Z2018,Z2018⟩,⟨Z2993,Z6989,Z2993,Z2993⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R Z4904 u78 78),(R Z7642 u125 125),(R (R Z511 u66 66) u78 78)⟩,⟨Z1397,Z5711,Z1397,Z1397⟩,⟨Z2185,(R (R Z6664 u52 52) u116 116),Z2185,Z2185⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7153 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z736,Z5005,(R (R (R Z7757 u52 52) u59 59) u116 116),Z736⟩,⟨(R u32 Z1534 32),(R Z6026 u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2336,Z6783,Z2336,Z2336⟩,⟨Z3496,(R Z7252 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z1044,(R Z5186 u78 78),Z1044,Z1044⟩,⟨(R (R Z1761 u66 66) u97 97),Z6188,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z6876 u59 59) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3701,(R (R (R Z7387 u52 52) u116 116) u125 125),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3763,(R (R Z7421 u19 19) u59 59),(R u1 Z45 1)⟩,⟨Z1105,Z5225,Z1105,Z1105⟩,⟨Z1871,(R (R Z6269 u52 52) u116 116),Z1871,Z1871⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6915 u59 59),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z336,Z4768,(R (R Z7559 u59 59) u118 118),Z336⟩,⟨(R (R Z1301 u73 73) u81 81),Z5453,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z6450,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z7047 u52 52) u116 116),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z565,Z4931,(R (R (R Z7677 u52 52) u116 116) u125 125),Z565⟩,⟨(R u96 Z1440 96),Z5787,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2241 u99 99),Z6728,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3352,Z7188,Z3352,Z3352⟩⟩,⟨⟨Z777,(R Z5058 u78 78),(R (R Z7817 u59 59) u125 125),Z777⟩,⟨(R u96 Z1600 96),Z6062,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),(R Z6807 u19 19),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3557,(R (R Z7301 u52 52) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z161,Z3848,(R (R Z7468 u52 52) u116 116),Z161⟩,⟨(R Z1147 u118 118),Z5270,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1930,Z6312,Z1930,Z1930⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z6946 u19 19),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z377,Z4802,(R (R Z7583 u19 19) u118 118),Z377⟩,⟨Z1335,Z5506,Z1335,Z1335⟩,⟨Z2138,Z6504,Z2138,Z2138⟩,⟨(R (R Z3130 u53 53) u57 57),Z7087,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z612,Z4950,(R Z7707 u118 118),Z612⟩,⟨Z1482,Z5868,Z1482,Z1482⟩,⟨(R u112 Z2279 112),Z6748,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3424,(R Z7210 u118 118),Z3424,Z3424⟩⟩,⟨⟨Z922,(R Z5104 u78 78),(R (R Z7847 u118 118) u125 125),Z922⟩,⟨(R u32 Z1642 32),Z6104,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2427,Z6831,Z2427,Z2427⟩,⟨Z3620,(R Z7322 u19 19),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3873,(R Z7498 u19 19),Z247⟩,⟨Z1195,Z5340,Z1195,Z1195⟩,⟨(R Z1973 u118 118),Z6358,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6966 u19 19) u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z471,Z4854,(R (R (R Z7620 u19 19) u52 52) u116 116),Z471⟩,⟨Z1356,Z5652,Z1356,Z1356⟩,⟨Z2167,(R (R Z6608 u52 52) u116 116),Z2167,Z2167⟩,⟨(R Z3235 u55 55),(R (R Z7122 u52 52) u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z4976,(R Z7730 u59 59),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,⟨(R Z1515 u125 125),(R Z5978 u19 19),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨Z2313,(R Z6766 u19 19),Z2313,Z2313⟩,⟨Z3455,Z7235,Z3455,Z3455⟩⟩,⟨⟨(R Z1015 u52 52),(R Z5145 u78 78),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1658 96),(R Z6162 u59 59),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2463 48),Z6860,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3665,(R Z7351 u59 59),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4743,(R Z7530 u125 125),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R u96 Z1238 96),Z5416,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),(R Z6404 u19 19),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2997,(R Z6999 u59 59),Z2997,Z2997⟩⟩,⟨⟨Z522,(R Z4910 u78 78),(R Z7647 u118 118),Z522⟩,⟨Z1402,Z5715,Z1402,Z1402⟩,⟨Z2193,(R (R (R Z6672 u52 52) u116 116) u125 125),Z2193,Z2193⟩,⟨Z3319,(R (R Z7160 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z741,Z5015,(R (R Z7762 u118 118) u125 125),Z741⟩,⟨(R u96 Z1549 96),Z6035,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2344 u125 125),(R Z6788 u118 118),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3517,(R (R Z7266 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5194,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u51 (R u35 Z1771 35) 51),Z6196,(R u51 (R u35 Z1771 35) 51),(R u51 (R u35 Z1771 35) 51)⟩,⟨(R u112 Z2487 112),(R (R Z6883 u59 59) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3708,Z7399,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3816,(R Z7429 u118 118),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1122,Z5248,Z1122,Z1122⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6276 u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2821 119),Z6921,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z346,Z4775,(R (R Z7566 u59 59) u125 125),Z346⟩,⟨(R (R Z1306 u73 73) u81 81),Z5463,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2083,Z6464,Z2083,Z2083⟩,⟨Z3081,Z7053,Z3081,Z3081⟩⟩,⟨⟨Z581,Z4935,(R Z7685 u59 59),Z581⟩,⟨(R u96 Z1450 96),Z5813,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z6733,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3380,Z7195,Z3380,Z3380⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5065 u78 78),(R (R (R Z7822 u52 52) u116 116) u125 125),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1604 96),Z6074,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),(R (R Z6813 u19 19) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3564,(R Z7307 u19 19),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3859,(R (R (R Z7478 u52 52) u116 116) u125 125),(R Z165 u3 3)⟩,⟨(R (R Z1173 u19 19) u55 55),Z5280,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1943,(R (R Z6326 u52 52) u116 116),Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z6951,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z382,Z4807,(R Z7590 u19 19),Z382⟩,⟨Z1339,Z5544,Z1339,Z1339⟩,⟨Z2150,(R Z6530 u125 125),Z2150,Z2150⟩,⟨Z3165,Z7092,Z3165,Z3165⟩⟩,⟨⟨Z617,Z4955,(R (R Z7712 u52 52) u116 116),Z617⟩,⟨Z1486,Z5879,Z1486,Z1486⟩,⟨(R u112 Z2286 112),Z6752,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3434,(R Z7216 u19 19),Z3434,Z3434⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z5116 u78 78),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1646 96),Z6122,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),Z6836,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3637,Z7335,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z262,Z3878,Z7505,Z262⟩,⟨(R u32 Z1209 32),Z5353,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z6370,Z1977,Z1977⟩,⟨Z2982,Z6975,Z2982,Z2982⟩⟩,⟨⟨Z478,Z4870,(R (R Z7630 u19 19) u59 59),Z478⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨Z2171,(R (R Z6630 u52 52) u116 116),Z2171,Z2171⟩,⟨(R Z3260 u125 125),(R Z7132 u118 118),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z676,Z4989,(R Z7743 u118 118),Z676⟩,⟨Z1519,Z5986,Z1519,Z1519⟩,⟨Z2317,(R (R Z6773 u52 52) u116 116),Z2317,Z2317⟩,⟨Z3462,Z7241,Z3462,Z3462⟩⟩,⟨⟨Z1027,(R Z5154 u78 78),Z1027,Z1027⟩,⟨(R (R Z1735 u33 33) u50 50),Z6174,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z6866,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3672,Z7359,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z309,(R Z4753 u78 78),Z7543,Z309⟩,⟨(R u96 Z1245 96),Z5431,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),(R Z6422 u19 19),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3031,(R Z7017 u118 118),Z3031,Z3031⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4915 u78 78),Z7660,(R (R Z536 u3 3) u9 9)⟩,⟨Z1409,Z5729,Z1409,Z1409⟩,⟨(R u35 Z2207 35),Z6713,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3324,(R (R Z7165 u59 59) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z748,Z5020,(R (R Z7797 u52 52) u116 116),Z748⟩,⟨Z1572,Z6042,Z1572,Z1572⟩,⟨Z2348,(R Z6793 u19 19),Z2348,Z2348⟩,⟨Z3524,(R (R Z7272 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5198,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1818,(R (R Z6210 u52 52) u116 116),Z1818,Z1818⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z6896 u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3719,Z7404,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7411 u19 19),(R u1 Z38 1)⟩,⟨Z1096,Z5206,Z1096,Z1096⟩,⟨Z1859,(R Z6230 u125 125),Z1859,Z1859⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6906,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z4758 u78 78),(R Z7550 u59 59),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5436,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),(R (R Z6429 u19 19) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u115 115),(R (R (R Z7026 u52 52) u116 116) u125 125),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u67 Z546 67),Z4924,(R Z7666 u125 125),(R u67 Z546 67)⟩,⟨(R u32 Z1420 32),Z5743,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2228,Z6719,Z2228,Z2228⟩,⟨Z3331,Z7177,Z3331,Z3331⟩⟩,⟨⟨Z764,Z5033,(R (R (R Z7803 u52 52) u116 116) u118 118),Z764⟩,⟨(R u32 Z1577 32),Z6047,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),Z6799,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3533,(R (R Z7280 u52 52) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z152,Z3829,(R (R Z7438 u52 52) u116 116),Z152⟩,⟨Z1133,Z5262,Z1133,Z1133⟩,⟨(R (R Z1919 u69 69) u97 97),Z6296,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u119 Z2833 119),Z6934,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z357,Z4785,(R (R (R Z7572 u19 19) u52 52) u116 116),Z357⟩,⟨Z1315,Z5473,Z1315,Z1315⟩,⟨Z2110,Z6482,Z2110,Z2110⟩,⟨(R Z3104 u116 116),Z7065,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z593,Z4941,(R (R Z7691 u52 52) u116 116),Z593⟩,⟨(R u96 Z1458 96),Z5849,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z6740,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3394,(R Z7201 u125 125),Z3394,Z3394⟩⟩,⟨⟨Z894,(R Z5080 u78 78),(R (R (R Z7834 u52 52) u116 116) u118 118),Z894⟩,⟨Z1624,(R Z6084 u118 118),Z1624,Z1624⟩,⟨(R u48 Z2405 48),Z6822,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3613,(R (R Z7314 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3864,(R Z7489 u19 19),(R u67 Z176 67)⟩,⟨Z1185,Z5304,Z1185,Z1185⟩,⟨Z1955,Z6340,Z1955,Z1955⟩,⟨(R u113 Z2939 113),(R Z6957 u59 59),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z395,Z4817,(R Z7605 u19 19),Z395⟩,⟨Z1348,Z5597,Z1348,Z1348⟩,⟨Z2158,(R (R Z6548 u52 52) u116 116),Z2158,Z2158⟩,⟨(R (R Z3205 u118 118) u125 125),Z7111,(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨Z634,Z4966,(R (R (R Z7718 u52 52) u116 116) u118 118),Z634⟩,⟨Z1500,Z5962,Z1500,Z1500⟩,⟨Z2302,(R (R Z6758 u52 52) u116 116),Z2302,Z2302⟩,⟨Z3445,(R Z7224 u19 19),Z3445,Z3445⟩⟩,⟨⟨(R u67 Z970 67),(R Z5137 u78 78),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1651 96),Z6142,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),(R (R Z6842 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3651,(R Z7341 u59 59),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3885,(R Z7511 u125 125),(R Z269 u5 5)⟩,⟨(R u32 Z1218 32),Z5375,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,(R (R Z6380 u52 52) u116 116),Z2007,Z2007⟩,⟨Z2989,Z6985,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),Z4900,(R Z7638 u118 118),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,⟨Z1389,Z5707,Z1389,Z1389⟩,⟨Z2182,(R Z6646 u59 59),Z2182,Z2182⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7149,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z697,Z5002,(R Z7753 u125 125),Z697⟩,⟨(R u32 Z1531 32),(R (R Z6006 u52 52) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2330,(R Z6780 u19 19),Z2330,Z2330⟩,⟨Z3488,(R Z7247 u125 125),Z3488,Z3488⟩⟩,⟨⟨(R Z1040 u116 116),(R Z5183 u78 78),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1755,(R Z6182 u19 19),Z1755,Z1755⟩,⟨(R u112 Z2479 112),(R (R (R Z6872 u52 52) u59 59) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3684,(R (R (R Z7383 u52 52) u116 116) u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3760,(R Z7416 u19 19),(R u1 Z42 1)⟩,⟨Z1101,Z5213,Z1101,Z1101⟩,⟨(R (R Z1868 u99 99) u116 116),Z6248,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2749,(R (R Z6911 u52 52) u116 116),Z2749,Z2749⟩⟩,⟨⟨(R u67 Z333 67),(R Z4763 u78 78),(R (R (R Z7555 u52 52) u59 59) u116 116),(R u67 Z333 67)⟩,⟨Z1284,Z5440,Z1284,Z1284⟩,⟨(R u112 Z2065 112),(R Z6438 u19 19),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3051 u115 115),Z7041,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u67 Z556 67),Z4928,(R (R (R Z7673 u52 52) u116 116) u118 118),(R u67 Z556 67)⟩,⟨(R u32 Z1430 32),Z5749,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2238,Z6724,Z2238,Z2238⟩,⟨Z3339,Z7185,Z3339,Z3339⟩⟩,⟨⟨Z773,Z5055,(R Z7809 u118 118),Z773⟩,⟨(R u32 Z1581 32),Z6056,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),(R Z6804 u59 59),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3543,(R (R Z7286 u118 118) u125 125),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z158,Z3842,(R (R Z7447 u52 52) u116 116),Z158⟩,⟨(R Z1144 u118 118),Z5266,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1924,Z6306,Z1924,Z1924⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6941 u118 118),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z366,Z4799,(R Z7578 u19 19),Z366⟩,⟨Z1328,Z5492,Z1328,Z1328⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6492 u125 125),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3121,(R Z7077 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z605,Z4946,(R Z7696 u125 125),Z605⟩,⟨Z1476,Z5859,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z6745,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3412,Z7205,Z3412,Z3412⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z5094 u78 78),(R (R (R Z7841 u52 52) u116 116) u125 125),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1632 32),(R Z6098 u125 125),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2409 48),(R Z6827 u59 59),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3617,(R Z7319 u125 125),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z186,Z3870,(R Z7494 u19 19),Z186⟩,⟨(R u119 Z1190 119),Z5312,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1968,(R Z6350 u19 19),Z1968,Z1968⟩,⟨Z2959,(R Z6961 u19 19),Z2959,Z2959⟩⟩,⟨⟨Z405,Z4843,(R (R Z7613 u19 19) u118 118),Z405⟩,⟨Z1353,Z5630,Z1353,Z1353⟩,⟨Z2164,(R Z6566 u125 125),Z2164,Z2164⟩,⟨(R Z3210 u118 118),(R Z7116 u59 59),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4970,(R Z7724 u118 118),(R (R Z644 u5 5) u9 9)⟩,⟨Z1509,Z5970,Z1509,Z1509⟩,⟨Z2309,(R Z6763 u125 125),Z2309,Z2309⟩,⟨Z3451,Z7230,Z3451,Z3451⟩⟩,⟨⟨Z1003,(R Z5142 u78 78),Z1003,Z1003⟩,⟨(R u96 Z1655 96),Z6158,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2459 48),(R Z6847 u125 125),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3660,(R (R Z7347 u52 52) u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z4736,(R (R Z7525 u52 52) u116 116),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨(R u96 Z1232 96),Z5394,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2019 119),(R Z6398 u125 125),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2994,(R Z6991 u125 125),Z2994,Z2994⟩⟩,⟨⟨Z512,(R Z4905 u78 78),Z7644,Z512⟩,⟨Z1398,Z5712,Z1398,Z1398⟩,⟨Z2188,(R (R (R Z6666 u52 52) u59 59) u116 116),Z2188,Z2188⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7155,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z737,Z5006,(R (R (R Z7758 u52 52) u116 116) u125 125),Z737⟩,⟨(R u32 Z1535 32),Z6030,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,Z6785,Z2339,Z2339⟩,⟨Z3510,Z7254,Z3510,Z3510⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z5189 u78 78),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6190,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R (R Z6877 u118 118) u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3703,(R Z7389 u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3764,(R (R Z7422 u19 19) u125 125),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1114,Z5230,Z1114,Z1114⟩,⟨Z1873,(R (R Z6270 u52 52) u116 116),Z1873,Z1873⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6916 u125 125),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u67 Z343 67),Z4769,(R (R Z7560 u118 118) u125 125),(R u67 Z343 67)⟩,⟨(R Z1302 u81 81),Z5455,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2073 112),Z6452,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3075 u59 59),(R Z7048 u118 118),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z567,Z4932,(R Z7679 u118 118),Z567⟩,⟨(R u96 Z1444 96),Z5788,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,(R Z6729 u59 59),Z2242,Z2242⟩,⟨Z3372,(R Z7189 u19 19),Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5062 u78 78),(R (R (R Z7818 u52 52) u116 116) u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1601 96),Z6063,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),(R Z6808 u19 19),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3559,(R Z7302 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3849,(R (R (R Z7474 u52 52) u116 116) u118 118),(R Z162 u3 3)⟩,⟨Z1148,Z5271,Z1148,Z1148⟩,⟨Z1931,Z6318,Z1931,Z1931⟩,⟨(R Z2866 u52 52),Z6947,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z378,Z4803,(R (R Z7586 u19 19) u59 59),Z378⟩,⟨Z1336,Z5508,Z1336,Z1336⟩,⟨Z2144,Z6506,Z2144,Z2144⟩,⟨(R (R Z3131 u53 53) u57 57),Z7088,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z613,Z4951,Z7709,Z613⟩,⟨Z1483,Z5870,Z1483,Z1483⟩,⟨(R u112 Z2280 112),Z6749,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3427,(R Z7213 u59 59),Z3427,Z3427⟩⟩,⟨⟨Z924,(R Z5105 u78 78),(R (R (R Z7848 u59 59) u118 118) u125 125),Z924⟩,⟨(R u96 Z1643 96),Z6110,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z6832,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3632,(R (R (R Z7326 u19 19) u52 52) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z258,Z3874,(R (R Z7499 u19 19) u59 59),Z258⟩,⟨Z1201,Z5342,Z1201,Z1201⟩,⟨(R Z1974 u118 118),Z6362,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6969 u19 19) u59 59),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z472,Z4859,(R (R (R (R Z7621 u19 19) u52 52) u59 59) u116 116),Z472⟩,⟨Z1357,Z5658,Z1357,Z1357⟩,⟨Z2168,(R Z6610 u118 118),Z2168,Z2168⟩,⟨(R (R Z3236 u55 55) u59 59),(R Z7123 u118 118),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4978,(R Z7731 u125 125),(R (R Z668 u69 69) u78 78)⟩,⟨(R Z1516 u125 125),(R Z5979 u19 19),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2314,Z6767,Z2314,Z2314⟩,⟨Z3456,(R Z7236 u59 59),Z3456,Z3456⟩⟩,⟨⟨Z1016,(R Z5146 u78 78),Z1016,Z1016⟩,⟨Z1712,(R Z6163 u59 59),Z1712,Z1712⟩,⟨(R u48 Z2471 48),(R Z6862 u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3666,(R Z7352 u125 125),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u78 78),Z4745,Z7539,(R (R Z299 u66 66) u78 78)⟩,⟨(R u96 Z1241 96),Z5417,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),(R Z6406 u19 19),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2998,(R Z7000 u125 125),Z2998,Z2998⟩⟩,⟨⟨Z531,(R Z4911 u78 78),Z7649,Z531⟩,⟨Z1404,Z5716,Z1404,Z1404⟩,⟨(R u35 Z2198 35),(R Z6678 u118 118),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3320,(R (R (R Z7161 u52 52) u59 59) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z742,Z5016,(R Z7766 u59 59),Z742⟩,⟨(R u96 Z1556 96),Z6036,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2345 u125 125),Z6790,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,(R Z7267 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5195,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u51 (R u35 Z1773 35) 51),Z6202,(R u51 (R u35 Z1773 35) 51),(R u51 (R u35 Z1773 35) 51)⟩,⟨(R u113 Z2507 113),Z6887,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3710,Z7400,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3817,Z7431,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1124,Z5253,Z1124,Z1124⟩,⟨Z1899,Z6282,Z1899,Z1899⟩,⟨(R u119 Z2822 119),(R (R Z6926 u52 52) u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z350 u69 69),Z4776,(R Z7567 u19 19),(R Z350 u69 69)⟩,⟨Z1307,Z5464,Z1307,Z1307⟩,⟨Z2084,Z6466,Z2084,Z2084⟩,⟨Z3082,Z7054,Z3082,Z3082⟩⟩,⟨⟨Z587,Z4936,(R Z7686 u125 125),Z587⟩,⟨(R u96 Z1451 96),Z5815,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z6734,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3384,(R (R Z7196 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5067 u78 78),(R Z7824 u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1605 96),Z6076,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,(R (R Z6816 u19 19) u59 59),Z2401,Z2401⟩,⟨Z3566,Z7308,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3860,(R Z7480 u118 118),(R u67 Z172 67)⟩,⟨Z1175,Z5283,Z1175,Z1175⟩,⟨Z1946,(R (R Z6328 u52 52) u116 116),Z1946,Z1946⟩,⟨(R u113 Z2927 113),Z6952,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z383,Z4808,(R (R (R Z7591 u19 19) u52 52) u116 116),Z383⟩,⟨Z1341,Z5548,Z1341,Z1341⟩,⟨Z2153,(R Z6532 u125 125),Z2153,Z2153⟩,⟨Z3167,(R Z7093 u59 59),Z3167,Z3167⟩⟩,⟨⟨Z618,Z4956,(R Z7713 u118 118),Z618⟩,⟨Z1488,(R (R Z5930 u52 52) u116 116),Z1488,Z1488⟩,⟨(R u112 Z2287 112),Z6753,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3436,(R Z7217 u19 19),Z3436,Z3436⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z5127 u78 78),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),Z6126,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),(R Z6837 u59 59),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3639,Z7336,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z263,Z3880,(R (R Z7506 u52 52) u116 116),Z263⟩,⟨(R u32 Z1210 32),Z5358,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u35 Z1988 35),Z6371,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2984,(R (R Z6976 u52 52) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R Z483 u9 9),Z4873,Z7633,(R Z483 u9 9)⟩,⟨Z1363,Z5692,Z1363,Z1363⟩,⟨Z2172,(R (R Z6632 u52 52) u116 116),Z2172,Z2172⟩,⟨Z3264,Z7134,Z3264,Z3264⟩⟩,⟨⟨Z692,Z4992,(R (R Z7748 u52 52) u116 116),Z692⟩,⟨(R u32 Z1520 32),Z5990,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2318,(R Z6774 u118 118),Z2318,Z2318⟩,⟨Z3463,(R (R Z7242 u52 52) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z1029,(R Z5156 u78 78),Z1029,Z1029⟩,⟨(R (R Z1736 u33 33) u50 50),Z6175,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6867 u59 59),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3675,(R Z7361 u125 125),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z310,(R Z4754 u78 78),(R Z7544 u59 59),Z310⟩,⟨(R u96 Z1247 96),Z5432,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),(R (R (R Z6425 u19 19) u52 52) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3032,Z7019,Z3032,Z3032⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4916 u78 78),(R (R Z7661 u52 52) u116 116),(R (R Z538 u3 3) u9 9)⟩,⟨Z1411,Z5730,Z1411,Z1411⟩,⟨(R Z2212 u59 59),Z6714,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3325,(R (R Z7166 u118 118) u125 125),Z3325,Z3325⟩⟩,⟨⟨Z749,Z5024,(R Z7798 u118 118),Z749⟩,⟨(R u32 Z1573 32),Z6043,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),Z6794,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3525,(R Z7273 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5200,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u35 Z1820 35),(R (R Z6212 u52 52) u116 116),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2556 113),Z6902,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3724,(R (R Z7405 u52 52) u116 116),Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37615 ok37615)
