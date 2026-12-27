import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29662 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8855148803294062952464) (lf 129749754937448) (lf 2113540)) (node (lf 26940786663461) (lf 6862972516317008347180) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 909817295487451172) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255135803) (lf 882783599672721422) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 7895963151853741735960) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 9371873831031705026614) (lf 7583703085) (lf 7583703085)) (node (lf 12544200349672429731860) (lf 111061479784522) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3375377) (lf 909809593067388950) (lf 3375377) (lf 3375377))) (node (node (lf 47832447000599) (lf 9371729701549977747484) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528610971) (lf 725160912994074632) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241755165) (lf 74773770420232) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 90166933209124) (lf 3350935) (lf 3350935))) (node (node (lf 33537051025429) (lf 9297978755151535980574) (lf 33537051025429) (lf 33537051025429)) (node (lf 9445588753034933305504) (lf 141296774201358) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1639378441399271468) (lf 1062926485121712140) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3285391) (lf 111057654333482) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134925950981) (lf 7527055287578597376016) (lf 40134925950981) (lf 40134925950981)) (node (lf 163831125213227) (lf 9298077842039919706156) (lf 163831125213227) (lf 163831125213227)) (node (lf 1695823) (lf 17247830054) (lf 1695823) (lf 1695823)) (node (lf 16980599005) (lf 693635711978651668) (lf 16980599005) (lf 16980599005))) (node (node (lf 927837190414786698) (lf 9371864807339775852568) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1378133375436881971) (lf 8855419042361449857082) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122060287959190) (lf 17247879272) (lf 122060287959190) (lf 122060287959190)) (node (lf 3277083) (lf 1062931982679949334) (lf 3277083) (lf 3277083))) (node (node (lf 963870386419859607) (lf 9371783744745506291740) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107373) (lf 1157554855733985288) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 639588116256112652) (lf 6376054815) (lf 6376054815)) (node (lf 3227975) (lf 90166933471268) (lf 3227975) (lf 3227975))) (node (node (lf 34636696870935) (lf 7896125284738862252062) (lf 34636696870935) (lf 34636696870935)) (node (lf 1468220762757857351) (lf 88520618491924) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1648379043718479918) (lf 666610817558544398) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3539321) (lf 5503500338) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10403029131) (lf 9298059812248247402512) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 9371783754641110941742) (lf 103915460010125) (lf 103915460010125)) (node (lf 114363102478478) (lf 129753177489450) (lf 114363102478478) (lf 114363102478478)) (node (lf 1056881) (lf 81369363791892) (lf 1056881) (lf 1056881))) (node (node (lf 114908697059469) (lf 6862900449926877265948) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437260579666835849238) (lf 9298086866831360507980) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564270233) (lf 639585919380340744) (lf 14564270233) (lf 14564270233)) (node (lf 3227941) (lf 84667898609690) (lf 3227941) (lf 3227941))) (node (node (lf 7969822190145161576584) (lf 8855419025868775440412) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 88520081686540) (lf 8523341871) (lf 8523341871)) (node (lf 106390194915959185433296928) (lf 6051225687487578062860) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277139) (lf 7382384678) (lf 3277139) (lf 3277139))) (node (node (lf 105014031999119) (lf 9371909846634584522782) (lf 105014031999119) (lf 105014031999119)) (node (lf 118761216090308) (lf 88520753217558) (lf 118761216090308) (lf 118761216090308)) (node (lf 16980287669) (lf 738668407033200654) (lf 16980287669) (lf 16980287669)) (node (lf 3539327) (lf 137447141605426) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9887797112474236461060) (lf 6862891440528599253016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 61026049777679) (lf 9371927869829187059758) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948559) (lf 137449758998578) (lf 16174948559) (lf 16174948559)) (node (lf 3416479) (lf 738672805616582678) (lf 3416479) (lf 3416479))) (node (node (lf 86321931657363) (lf 6420241642551826022428) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416524441) (lf 9298122900026426048596) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356811) (lf 738665111182671880) (lf 138003676356811) (lf 138003676356811)) (node (lf 3391789) (lf 1125984577425915930) (lf 3391789) (lf 3391789))) (node (node (lf 120407060603027) (lf 6862972508620426952734) (lf 120407060603027) (lf 120407060603027)) (node (lf 96718788214909369626001440) (lf 725160913396727822) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642313) (lf 76969169731596) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473761) (lf 4698030122) (lf 3473761) (lf 3473761))) (node (node (lf 24741763391493) (lf 9371765736944066543656) (lf 24741763391493) (lf 24741763391493)) (node (lf 119860593524939) (lf 1157536165243994138) (lf 119860593524939) (lf 119860593524939)) (node (lf 1761463) (lf 882783596853936142) (lf 1761463) (lf 1761463)) (node (lf 7600761199080276983824) (lf 129749620506694) (lf 7600761199080276983824) (lf 7600761199080276983824))))) (node (node (node (node (lf 1409359877) (lf 6420241635954756255760) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 9297942734051098345516) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629963) (lf 90170758905892) (lf 130306960629963) (lf 130306960629963)) (node (lf 139654890217658) (lf 78072708120590) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 43433863667727) (lf 7600842268271616311320) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702701) (lf 9298239977124063477814) (lf 11879702701) (lf 11879702701)) (node (lf 14564368533) (lf 111061479833674) (lf 14564368533) (lf 14564368533)) (node (lf 3490065) (lf 82470754467862) (lf 3490065) (lf 3490065))) (node (node (lf 1252047979033116695) (lf 7822239228152575868956) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1126004373065261210) (lf 88519813185544) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853149) (lf 882780299258789896) (lf 14832853149) (lf 14832853149)) (node (lf 3473729) (lf 7453367401470543560740) (lf 3473729) (lf 3473729))) (node (node (lf 85837127663781805736280084) (lf 7822257243650597011486) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734143692805) (lf 88520216166414) (lf 46734143692805) (lf 46734143692805)) (node (lf 139104127393965) (lf 1062926485121810444) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408241) (lf 7382646826) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205152083120300036) (lf 7822239221555506102288) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 33538124898341) (lf 9298140892434703007788) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232104534087) (lf 141304022384678) (lf 52232104534087) (lf 52232104534087)) (node (lf 14093889002893577404510) (lf 738671710131486740) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 9346855575561) (lf 9371873814539030609944) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661720085) (lf 9372026955618059157562) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401625) (lf 1126029660020228204) (lf 5973401625) (lf 5973401625)) (node (lf 3440925) (lf 738675004102967322) (lf 3440925) (lf 3440925))) (node (node (lf 31337759301653) (lf 8043699236229295472668) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091061) (lf 725160913262510092) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 639588118403596300) (lf 14967070935) (lf 14967070935)) (node (lf 3162443) (lf 3355787302) (lf 3162443) (lf 3162443))) (node (node (lf 52231030431771) (lf 7896134291938117009438) (lf 52231030431771) (lf 52231030431771)) (node (lf 1646665) (lf 909815645347594260) (lf 1646665) (lf 1646665)) (node (lf 111225898279995991998988336) (lf 675618014128947214) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3391869) (lf 137447141326898) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13624369291) (lf 9371864802941729341456) (lf 13624369291) (lf 13624369291)) (node (lf 1062952877965025444) (lf 7822347324439237607470) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1712209) (lf 137449758998570) (lf 1712209) (lf 1712209)) (node (lf 2105585) (lf 1125981278890770452) (lf 2105585) (lf 2105585))) (node (node (lf 7674638256168252833928) (lf 7822131141761518780444) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655849) (lf 9372026965513663807564) (lf 3825655849) (lf 3825655849)) (node (lf 51133398278171) (lf 7231790284410349322248) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162407) (lf 909811792090644506) (lf 3162407) (lf 3162407))) (node (node (lf 50029859676187) (lf 9372026939125384740892) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 909815644810723340) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 7453178237092054122508) (lf 2105567) (lf 2105567)) (node (lf 3424597) (lf 111055641034790) (lf 3424597) (lf 3424597))) (node (node (lf 8191210140627843072142) (lf 9371927861033094037534) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 118761216090248) (lf 88520753266710) (lf 118761216090248) (lf 118761216090248)) (node (lf 16644735156) (lf 8707601871202370748430) (lf 16644735156) (lf 16644735156)) (node (lf 6420151563962208682000) (lf 107757643022404) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 112709673787531) (lf 8043483061248158040088) (lf 112709673787531) (lf 112709673787531)) (node (lf 12752126127) (lf 9371765743541136310324) (lf 12752126127) (lf 12752126127)) (node (lf 14027432081) (lf 107762944720964) (lf 14027432081) (lf 14027432081)) (node (lf 3547567) (lf 82466727837718) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283283) (lf 7600833263271384809500) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064487979) (lf 9372081014206750490710) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126021967399051466) (lf 882780298319020040) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3195187) (lf 882795691481808932) (lf 3195187) (lf 3195187))) (node (node (lf 120407194820747) (lf 8043564129339985739806) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564833) (lf 1157509776159227918) (lf 1564833) (lf 1564833)) (node (lf 1621361844068098120) (lf 882782497342373900) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3178857) (lf 129749620244522) (lf 3178857) (lf 3178857))) (node (node (lf 1315075283132653572) (lf 9371846801737359360040) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 119860593516682) (lf 141297579786266) (lf 119860593516682) (lf 119860593516682)) (node (lf 13872528070709319761976) (lf 1062927584633110542) (lf 13872528070709319761976) (lf 13872528070709319761976)) (node (lf 8855139796094808195088) (lf 111057654399050) (lf 8855139796094808195088) (lf 8855139796094808195088))))) (node (node (node (node (lf 2483134469) (lf 7600833256674315042832) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802157192) (lf 7600896322462261133356) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912724033677) (lf 17247387686) (lf 114912724033677) (lf 114912724033677)) (node (lf 2072701) (lf 1062927584633438222) (lf 2072701) (lf 2072701))) (node (node (lf 87420906365067) (lf 7600878297068635340824) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879686289) (lf 8043681238323460374586) (lf 11879686289) (lf 11879686289)) (node (lf 14295802005) (lf 17247830098) (lf 14295802005) (lf 14295802005)) (node (lf 3326229) (lf 882787997719232534) (lf 3326229) (lf 3326229))) (node (node (lf 100615985504407) (lf 9371765730346996776988) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107771) (lf 88519813414920) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 909801898499457032) (lf 16980353229) (lf 16980353229)) (node (lf 3178821) (lf 9224254832549881741348) (lf 3178821) (lf 3178821))) (node (node (lf 121506572230797) (lf 9150422816960100646942) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463588810756) (lf 141296774479886) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 138554371571884) (lf 76973196771340) (lf 138554371571884) (lf 138554371571884)) (node (lf 3506545) (lf 107756837699634) (lf 3506545) (lf 3506545)))) (node (node (node (lf 110512261177481) (lf 7527109330774125920272) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403915789) (lf 7822239238048180518958) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271330887) (lf 141300398063658) (lf 61029271330887) (lf 61029271330887)) (node (lf 14093889002892771967038) (lf 81367216242708) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 44531361898505) (lf 9371909843336049639448) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058213) (lf 8855365006862502707272) (lf 12685058213) (lf 12685058213)) (node (lf 8120901705) (lf 5460866824533992112136) (lf 8120901705) (lf 8120901705)) (node (lf 3359007) (lf 738675006787321882) (lf 3359007) (lf 3359007))) (node (node (lf 84628054252200188107210760) (lf 9298086840443081441308) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 725164211797442572) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 7231790286609372577804) (lf 14967038111) (lf 14967038111)) (node (lf 3293515) (lf 129749620178982) (lf 3293515) (lf 3293515))) (node (node (lf 86440483642843358226989070) (lf 9371873817837565493278) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 40136939708425) (lf 1125988427461771284) (lf 40136939708425) (lf 40136939708425)) (node (lf 140753663295664) (lf 675618016813301774) (lf 140753663295664) (lf 140753663295664)) (node (lf 3506557) (lf 111058056986674) (lf 3506557) (lf 3506557)))) (node (node (node (lf 24740152582149) (lf 9371900831738748370960) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709976289488437388) (lf 9298086850338686091310) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 111061479538738) (lf 5436448841) (lf 5436448841)) (node (lf 3219847) (lf 909808494092828692) (lf 3219847) (lf 3219847))) (node (node (lf 84672462880915) (lf 9150296715071022415900) (lf 84672462880915) (lf 84672462880915)) (node (lf 8120639541) (lf 9298122896727891165262) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694859) (lf 675614716399370248) (lf 67626072694859) (lf 67626072694859)) (node (lf 3309863) (lf 1125984577425653786) (lf 3309863) (lf 3309863))) (node (node (lf 1270064574955225115) (lf 7895963155152276619294) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 9371806279240076607646) (lf 141296640081932) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2105565) (lf 738667309400621068) (lf 2105565) (lf 2105565)) (node (lf 3359067) (lf 111057654333478) (lf 3359067) (lf 3359067))) (node (node (lf 270361) (lf 7379481348182792060968) (lf 270361) (lf 270361)) (node (lf 1486237360290627659) (lf 141297579278362) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 17114800343) (lf 882783596853903374) (lf 17114800343) (lf 17114800343)) (node (lf 7822104113566684741648) (lf 1062957271447388228) (lf 7822104113566684741648) (lf 7822104113566684741648)))) (node (node (node (lf 95118293082253) (lf 6862900447727854010392) (lf 95118293082253) (lf 95118293082253)) (node (lf 12752117902) (lf 8043618185729653817398) (lf 12752117902) (lf 12752117902)) (node (lf 5839167571) (lf 111061479538758) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 82470351716374) (lf 3326217) (lf 3326217))) (node (node (lf 117110136348821) (lf 6862972507520915324956) (lf 117110136348821) (lf 117110136348821)) (node (lf 67624193450035) (lf 88520082333708) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241869909) (lf 74770146476040) (lf 6241869909) (lf 6241869909)) (node (lf 3424565) (lf 882795691481841700) (lf 3424565) (lf 3424565))) (node (node (lf 6862900449933387776138) (lf 6862999530218191224862) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548449) (lf 88520215838734) (lf 1548449) (lf 1548449)) (node (lf 1941613) (lf 76972793675788) (lf 1941613) (lf 1941613)) (node (lf 3342697) (lf 107757643005994) (lf 3342697) (lf 3342697))) (node (node (lf 11544101029) (lf 9298086847040151207976) (lf 11544101029) (lf 11544101029)) (node (lf 59929625469003) (lf 141297579835418) (lf 59929625469003) (lf 59929625469003)) (node (lf 2056315) (lf 78070828908558) (lf 2056315) (lf 2056315)) (node (lf 6198817656675055681552) (lf 1062960569982451786) (lf 6198817656675055681552) (lf 6198817656675055681552))))) (node (node (node (node (lf 4630814725) (lf 9297933711458680799248) (lf 4630814725) (lf 4630814725)) (node (lf 32438747504683) (lf 7527172396562072010796) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132676) (lf 141300800765990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 14020102025499227422780) (lf 675621311321653268) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 113810124955787) (lf 9297978751853001097240) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439284441139) (lf 9371864826031473524794) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 137447141425185) (lf 47834326425623) (lf 47834326425623)) (node (lf 3424537) (lf 1125982378402562070) (lf 3424537) (lf 3424537))) (node (node (lf 118208171532435) (lf 8043618171436002656284) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 88519813513224) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 74774173515784) (lf 8523604059) (lf 8523604059)) (node (lf 3293509) (lf 909817290185850916) (lf 3293509) (lf 3293509))) (node (node (lf 8117414157133615939724) (lf 7896107270340352737310) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13691846853) (lf 141296774529038) (lf 13691846853) (lf 13691846853)) (node (lf 62129856700463) (lf 666610813532012558) (lf 62129856700463) (lf 62129856700463)) (node (lf 3408249) (lf 1062957271447273522) (lf 3408249) (lf 3408249)))) (node (node (node (lf 109962438246537) (lf 9371783738148436525072) (lf 109962438246537) (lf 109962438246537)) (node (lf 90673421238059478307602444) (lf 8043618181331607306286) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 141300800765994) (lf 114912858300559) (lf 114912858300559)) (node (lf 2105473) (lf 81371242774548) (lf 2105473) (lf 2105473))) (node (node (lf 82209907429036952849072136) (lf 6346391615862070296604) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772698647) (lf 9372062992111659581512) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368585) (lf 5534662808028219293704) (lf 14564368585) (lf 14564368585)) (node (lf 3490079) (lf 84665751093274) (lf 3490079) (lf 3490079))) (node (node (lf 119307280507017) (lf 8043744272225569259548) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309039) (lf 88520081588236) (lf 4228309039) (lf 4228309039)) (node (lf 778329) (lf 675616913275142156) (lf 778329) (lf 778329)) (node (lf 3359055) (lf 111055640870950) (lf 3359055) (lf 3359055))) (node (node (lf 86441664369572614550765582) (lf 9298113863140357341214) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57730333745221) (lf 88520752775190) (lf 57730333745221) (lf 57730333745221)) (node (lf 679987) (lf 7453178238191565750286) (lf 679987) (lf 679987)) (node (lf 3408255) (lf 7382646834) (lf 3408255) (lf 3408255)))) (node (node (node (lf 42334217707533) (lf 5829873772398985314328) (lf 42334217707533) (lf 42334217707533)) (node (lf 25841409253391) (lf 9371900848231422787630) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 129753177489458) (lf 5436416017) (lf 5436416017)) (node (lf 3293443) (lf 1125981278891032596) (lf 3293443) (lf 3293443))) (node (node (lf 46731190542357) (lf 6862945485923151052828) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 9298239990318203011150) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357961242) (lf 738665109035188232) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244331) (lf 909811792627712026) (lf 3244331) (lf 3244331))) (node (node (lf 87421711769739) (lf 7527046288075924013086) (lf 87421711769739) (lf 87421711769739)) (node (lf 499761) (lf 88520082178060) (lf 499761) (lf 499761)) (node (lf 1777825) (lf 76969169698828) (lf 1777825) (lf 1777825)) (node (lf 3318163) (lf 7382646822) (lf 3318163) (lf 3318163))) (node (node (lf 1319065) (lf 9297942731852075089960) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 141297579343898) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711868599) (lf 78072305205262) (lf 16711868599) (lf 16711868599)) (node (lf 6420169578360718196752) (lf 111056177938502) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 918820095555379338) (lf 8043492068447412797464) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288719377) (lf 9371846809433940754486) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 17247830086) (lf 1744981) (lf 1744981)) (node (lf 3326221) (lf 82468875354134) (lf 3326221) (lf 3326221))) (node (node (lf 954862087519273109) (lf 7895990175650529263644) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 67623924949019) (lf 141303082745889) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241820749) (lf 882780298319118344) (lf 6241820749) (lf 6241820749)) (node (lf 3506487) (lf 882795691481907236) (lf 3506487) (lf 3506487))) (node (node (lf 8043618171440365453450) (lf 7600878300367170224158) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2105529) (lf 882794047180668942) (lf 2105529) (lf 2105529)) (node (lf 68726792233005) (lf 882782498282045452) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342701) (lf 6979895338) (lf 3342701) (lf 3342701))) (node (node (lf 161631296618535) (lf 9298122875837170237480) (lf 161631296618535) (lf 161631296618535)) (node (lf 59928551661581) (lf 141298250367012) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727731871803) (lf 1125977980355887118) (lf 68727731871803) (lf 68727731871803)) (node (lf 7526983229984559317008) (lf 137447141605458) (lf 7526983229984559317008) (lf 7526983229984559317008)))))) (node (node (node (node (node (lf 1204363) (lf 9297870661063897497616) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 7527055302971760164908) (lf 31338833174565) (lf 31338833174565)) (node (lf 121509793849541) (lf 90170758676516) (lf 121509793849541) (lf 121509793849541)) (node (lf 140204713140443) (lf 78070829072398) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 25840603766799) (lf 9297915701458217795608) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288670225) (lf 7896161326730020814902) (lf 3288670225) (lf 3288670225)) (node (lf 12544200349672429617172) (lf 141300801011786) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3408145) (lf 82468875419670) (lf 3408145) (lf 3408145))) (node (node (lf 47832447049751) (lf 6862999529118679597084) (lf 47832447049751) (lf 47832447049751)) (node (lf 104466222637210) (lf 1157506477221642248) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389369885) (lf 1062924286098292744) (lf 8389369885) (lf 8389369885)) (node (lf 3375425) (lf 1062939679261081636) (lf 3375425) (lf 3375425))) (node (node (lf 51129237069845) (lf 9371765731446508404766) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613893) (lf 909815644944941070) (lf 1613893) (lf 1613893)) (node (lf 139104396091597) (lf 76973196492812) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309935) (lf 111058056986666) (lf 3309935) (lf 3309935)))) (node (node (node (lf 22541666230281) (lf 7600842263873569800208) (lf 22541666230281) (lf 22541666230281)) (node (lf 163831125229611) (lf 9371864818334892130348) (lf 163831125229611) (lf 163831125229611)) (node (lf 44535523139655) (lf 141303082745894) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980598973) (lf 738671705299648532) (lf 16980598973) (lf 16980598973))) (node (node (lf 927837191354318991) (lf 7896134288639582126104) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1482805) (lf 9150566947541339553850) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 137449758998632) (lf 5973401685) (lf 5973401685)) (node (lf 3293467) (lf 82470754730006) (lf 3293467) (lf 3293467))) (node (node (lf 963870386419851410) (lf 7896107269240841109532) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107357) (lf 88519813742600) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 7231763265011608305676) (lf 8523604047) (lf 8523604047)) (node (lf 3260743) (lf 1062939679261343780) (lf 3260743) (lf 3260743))) (node (node (lf 52228882915351) (lf 8043699237328807100446) (lf 52228882915351) (lf 52228882915351)) (node (lf 179225630408775) (lf 141297176625172) (lf 179225630408775) (lf 179225630408775)) (node (lf 1648386740299874350) (lf 675618011981463566) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3187075) (lf 6979895346) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624254603) (lf 7600977371862391160848) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 7600959373956556062766) (lf 130304812884133) (lf 130304812884133)) (node (lf 999913480378728590) (lf 141303082745898) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 2105599) (lf 81370840186900) (lf 2105599) (lf 2105599))) (node (node (lf 97316511015049) (lf 7379409283991684235292) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292311) (lf 8855419052257054507084) (lf 12819292311) (lf 12819292311)) (node (lf 16711884953) (lf 639585920856735752) (lf 16711884953) (lf 16711884953)) (node (lf 3260709) (lf 1062934181702877210) (lf 3260709) (lf 3260709))) (node (node (lf 7969822190145161560200) (lf 9150566931048665137180) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341855) (lf 882794047046451212) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 693631310979350540) (lf 1827037) (lf 1827037)) (node (lf 3293523) (lf 137447141163046) (lf 3293523) (lf 3293523))) (node (node (lf 122606218043535) (lf 8855419026968287068190) (lf 122606218043535) (lf 122606218043535)) (node (lf 972891882211803272) (lf 141297311350806) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16913465556) (lf 738668407570071566) (lf 16913465556) (lf 16913465556)) (node (lf 5756068777307456864272) (lf 129749754937394) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 9887797121270329483268) (lf 7526974227183351070744) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943850287122169870) (lf 9298239972726016966702) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 141304022384690) (lf 14027448465) (lf 14027448465)) (node (lf 3449251) (lf 7231862349700968775702) (lf 3449251) (lf 3449251))) (node (node (lf 99516071190675) (lf 6862963500321660567580) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622825) (lf 9372026969911710318676) (lf 16711622825) (lf 16711622825)) (node (lf 122610245001371) (lf 738665112659066888) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 1062934181703385114) (lf 3457325) (lf 3457325))) (node (node (lf 102814874558603) (lf 7379481342685233922078) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564861) (lf 725162012908371982) (lf 1564861) (lf 1564861)) (node (lf 66528037642281) (lf 76970511908876) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490145) (lf 111055640870954) (lf 3490145) (lf 3490145))) (node (node (lf 29139809902597) (lf 8043618178033072422952) (lf 29139809902597) (lf 29139809902597)) (node (lf 981897982156300426) (lf 88521021472794) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139654621479094) (lf 78070023536654) (lf 139654621479094) (lf 139654621479094)) (node (lf 7822122127965194256400) (lf 7382646854) (lf 7822122127965194256400) (lf 7822122127965194256400))))) (node (node (node (node (lf 2483101701) (lf 6641602564839673528336) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 9371765739143089799212) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849485) (lf 10804871206) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144052860663316666) (lf 909805195557945358) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1216014782356914191) (lf 7822203197156533583896) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11879702697) (lf 9372026953419035902006) (lf 11879702697) (lf 11879702697)) (node (lf 14832804037) (lf 141300801060938) (lf 14832804037) (lf 14832804037)) (node (lf 3522833) (lf 1125982378402398230) (lf 3522833) (lf 3522833))) (node (node (lf 87421443301523) (lf 7896026204447548293148) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094124085) (lf 88519813251080) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 74772294189064) (lf 14832804045) (lf 14832804045)) (node (lf 3506497) (lf 882795692421578788) (lf 3506497) (lf 3506497))) (node (node (lf 85837127663781805736280076) (lf 7896044219945569435678) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412128261) (lf 78073983287310) (lf 46734412128261) (lf 46734412128261)) (node (lf 138554573168844) (lf 76973196591116) (lf 138554573168844) (lf 138554573168844)) (node (lf 3441009) (lf 137447141425194) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205152083657170948) (lf 7896026197850478526480) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 24741897609229) (lf 9372026947921477763116) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 10804936746) (lf 61028197556295) (lf 61028197556295)) (node (lf 14093889002893577404478) (lf 81367216209940) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 26939175854093) (lf 7896161310237346398232) (lf 26939175854093) (lf 26939175854093)) (node (lf 11363464596172608782372) (lf 8855355999663247949896) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5973385289) (lf 1157562559026380908) (lf 5973385289) (lf 5973385289)) (node (lf 3473693) (lf 738675004639838234) (lf 3473693) (lf 3473693))) (node (node (lf 48929945329673) (lf 9371864809538799108124) (lf 48929945329673) (lf 48929945329673)) (node (lf 12684992669) (lf 1157506477490077708) (lf 12684992669) (lf 12684992669)) (node (lf 14967070927) (lf 8707502790911056789516) (lf 14967070927) (lf 14967070927)) (node (lf 3195211) (lf 107756703268902) (lf 3195211) (lf 3195211))) (node (node (lf 34636696838159) (lf 8043708244528061857822) (lf 34636696838159) (lf 34636696838159)) (node (lf 44535120453701) (lf 88520618819604) (lf 44535120453701) (lf 44535120453701)) (node (lf 111225898279995991730552880) (lf 7453160223793056235534) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3416479) (lf 111056177938482) (lf 3416479) (lf 3416479)))) (node (node (node (lf 909811796654784651) (lf 7822347307946563190800) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1062946280693858444) (lf 8043708253324154880046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465225) (lf 141304022384682) (lf 5436465225) (lf 5436465225)) (node (lf 3162371) (lf 882786896328556564) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 7895918118056491204636) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 9372062994310682837068) (lf 3825655833) (lf 3825655833)) (node (lf 51133398212635) (lf 666607517144612872) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211559) (lf 84667898675226) (lf 3211559) (lf 3211559))) (node (node (lf 50031738724379) (lf 9372080982320913285148) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 909804099200434188) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 693631313932140556) (lf 1826977) (lf 1826977)) (node (lf 3539285) (lf 5503500326) (lf 3539285) (lf 3539285))) (node (node (lf 1318945) (lf 9298239963929923944478) (lf 1318945) (lf 1318945)) (node (lf 972891882211803272) (lf 738678859909857306) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16913170612) (lf 738668411596603406) (lf 16913170612) (lf 16913170612)) (node (lf 6715299469142098378768) (lf 107759522070596) (lf 6715299469142098378768) (lf 6715299469142098378768)))) (node (node (node (lf 95118293049483) (lf 9371648634557661675544) (lf 95118293049483) (lf 95118293049483)) (node (lf 11812593806) (lf 8043618184630142189620) (lf 11812593806) (lf 11812593806)) (node (lf 16174948553) (lf 141300398358596) (lf 16174948553) (lf 16174948553)) (node (lf 3383707) (lf 882787994900414486) (lf 3383707) (lf 3383707))) (node (node (lf 99516339658901) (lf 8043555121041219354652) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064487963) (lf 9372026973210245202010) (lf 33539064487963) (lf 33539064487963)) (node (lf 999920078253801626) (lf 74771488620552) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277107) (lf 909817289648685092) (lf 3277107) (lf 3277107))) (node (node (lf 120409073901723) (lf 8855220868584682405918) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 738678859104550926) (lf 2105535) (lf 2105535)) (node (lf 1621361844068098088) (lf 76970511974412) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3211625) (lf 7382384682) (lf 3211625) (lf 3211625))) (node (node (lf 1315079681179164676) (lf 9371864816135868874792) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1679437) (lf 1062938033081122842) (lf 1679437) (lf 1679437)) (node (lf 13872528070709319761976) (lf 882783596854001678) (lf 13872528070709319761976) (lf 13872528070709319761976)) (node (lf 9150287701274697891856) (lf 1062960569982271562) (lf 9150287701274697891856) (lf 9150287701274697891856))))) (node (node (node (node (lf 4630618117) (lf 7822194185559232315408) (lf 4630618117) (lf 4630618117)) (node (lf 101166882300068) (lf 8043618180232095678508) (lf 101166882300068) (lf 101166882300068)) (node (lf 130306155323533) (lf 107762944606246) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727731888189) (lf 78072708218894) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 96216999387275) (lf 7822239225953552613400) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686381) (lf 8043699252721969889338) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573102740) (lf 129753177489490) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3293463) (lf 9224254824853300346902) (lf 3293463) (lf 3293463))) (node (node (lf 118208171548823) (lf 7527109337371195686940) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074925) (lf 141296371548168) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 74773770682376) (lf 14832738461) (lf 14832738461)) (node (lf 3195205) (lf 90165456977956) (lf 3195205) (lf 3195205))) (node (node (lf 103914386137229) (lf 9297996769550045495326) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459212463857246212) (lf 1062938032275816462) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1135039063399170220) (lf 1062926485256241164) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3539313) (lf 909834881834975282) (lf 3539313) (lf 3539313)))) (node (node (node (lf 110512261243017) (lf 7600896307069098344464) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723149) (lf 9297978763947629002798) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028197523471) (lf 10805100586) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114816735) (lf 882786895388819476) (lf 17114816735) (lf 17114816735))) (node (node (lf 44531361882121) (lf 9372026936926361485336) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148056213) (lf 9371873840927309676616) (lf 12148056213) (lf 12148056213)) (node (lf 5973286937) (lf 630578717978099720) (lf 5973286937) (lf 5973286937)) (node (lf 3408159) (lf 8707601877799440515098) (lf 3408159) (lf 3408159))) (node (node (lf 84628054252200188107194376) (lf 7896161312436369653788) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 1157509776025010188) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 666609716167868428) (lf 17114587343) (lf 17114587343)) (node (lf 3342667) (lf 7382319142) (lf 3342667) (lf 3342667))) (node (node (lf 86441664234464075638292494) (lf 7896161313535881281566) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 57730333745223) (lf 141297310810134) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153054011597390000) (lf 693632411296284686) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3539325) (lf 1126010965704917042) (lf 3539325) (lf 3539325)))) (node (node (node (lf 42332338626565) (lf 8855419019271705673744) (lf 42332338626565) (lf 42332338626565)) (node (lf 1433647) (lf 9371873826633658515502) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 10805198898) (lf 7583965261) (lf 7583965261)) (node (lf 3227907) (lf 81370840449044) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 9297870667660967264284) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 9371909873022863589454) (lf 3825541145) (lf 3825541145)) (node (lf 50033349713947) (lf 675614717875765256) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 882790194863439898) (lf 3326247) (lf 3326247))) (node (node (lf 1270064576834273307) (lf 9297915704756752678942) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516153) (lf 141296640262156) (lf 516153) (lf 516153)) (node (lf 1810593) (lf 738667310205927436) (lf 1810593) (lf 1810593)) (node (lf 3391835) (lf 111058056986662) (lf 3391835) (lf 3391835))) (node (node (lf 270353) (lf 7527055300772736909352) (lf 270353) (lf 270353)) (node (lf 181424653697099) (lf 84665751052314) (lf 181424653697099) (lf 181424653697099)) (node (lf 17114800311) (lf 78070023503886) (lf 17114800311) (lf 17114800311)) (node (lf 7895891089861657165840) (lf 107759522168900) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 112711552868493) (lf 7600770210677578252312) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 9371783759039157452854) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 141300800766022) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 82470754369558) (lf 3178765) (lf 3178765))) (node (node (lf 810733705035423890) (lf 7527055294175667142684) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 34638576050203) (lf 88520619204628) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 74772293959688) (lf 6241869901) (lf 6241869901)) (node (lf 3359031) (lf 90164651442212) (lf 3359031) (lf 3359031))) (node (node (lf 8043492070650799079562) (lf 8043591150937750011934) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105533) (lf 141296773971982) (lf 2105533) (lf 2105533)) (node (lf 68727060930637) (lf 1062926485121548300) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178861) (lf 107759119401002) (lf 3178861) (lf 3178861))) (node (node (lf 12080971941) (lf 9371873823335123632168) (lf 12080971941) (lf 12080971941)) (node (lf 59928551710733) (lf 1125988427864424474) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523849851) (lf 78072305303566) (lf 8523849851) (lf 8523849851)) (node (lf 6346391609265000529936) (lf 111058057232458) (lf 6346391609265000529936) (lf 6346391609265000529936))))) (node (node (node (node (lf 1122313) (lf 9371720687753653223440) (lf 1122313) (lf 1122313)) (node (lf 1342104577880981547) (lf 7600977387255553949740) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8117504253868195217548) (lf 5503238177) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 114852675792889672121417788) (lf 675621313469136916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 113811198697611) (lf 9371765728147973521432) (lf 113811198697611) (lf 113811198697611)) (node (lf 3691421747) (lf 8043708259921224646714) (lf 3691421747) (lf 3691421747)) (node (lf 12617996333166656897046) (lf 137449758998610) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3490073) (lf 909809593604456470) (lf 3490073) (lf 3490073))) (node (node (lf 819742003801809042) (lf 8855274910680699322396) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107757) (lf 74775448403976) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 5534662810227242549260) (lf 6376087583) (lf 6376087583)) (node (lf 3342661) (lf 909817291662245924) (lf 3342661) (lf 3342661))) (node (node (lf 8117414157133615890572) (lf 8043681222930297585694) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14228717765) (lf 1157562552718147598) (lf 14228717765) (lf 14228717765)) (node (lf 69826438094895) (lf 7453151216593801478158) (lf 69826438094895) (lf 69826438094895)) (node (lf 3424633) (lf 107759522054194) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109962438312073) (lf 7600959357463881646096) (lf 109962438312073) (lf 109962438312073)) (node (lf 97318390243469) (lf 8855274920576303972398) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439694991) (lf 10805198890) (lf 122609439694991) (lf 122609439694991)) (node (lf 1056895) (lf 882786895388885012) (lf 1056895) (lf 1056895))) (node (node (lf 82209907429036952849055752) (lf 6420178592157042720796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638307680295) (lf 9372081006510169096264) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 5682236760618164142088) (lf 16711885013) (lf 16711885013)) (node (lf 3522847) (lf 84667898576922) (lf 3522847) (lf 3522847))) (node (node (lf 119307280490633) (lf 8855401011470265925660) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 141296639721484) (lf 4228309023) (lf 4228309023)) (node (lf 761945) (lf 7231799293808627335180) (lf 761945) (lf 761945)) (node (lf 3457359) (lf 5503336486) (lf 3457359) (lf 3457359))) (node (node (lf 87421577519247) (lf 8043744273325080887326) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259970569) (lf 909815645481811990) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980582613) (lf 693632413443768334) (lf 16980582613) (lf 16980582613)) (node (lf 3441023) (lf 137447141425202) (lf 3441023) (lf 3441023)))) (node (node (node (lf 42333143932933) (lf 6346382606463792283672) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049810471) (lf 9298122879135705120814) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 141303082745906) (lf 7583965201) (lf 7583965201)) (node (lf 3318163) (lf 1125981278891212820) (lf 3318163) (lf 3318163))) (node (node (lf 46732801155093) (lf 7895963154052764991516) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639145) (lf 9372026966613175435342) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 7231862342004387381256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3309867) (lf 84669375332378) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 7600833264370896437278) (lf 102815008792731) (lf 102815008792731)) (node (lf 1056829) (lf 141296640311308) (lf 1056829) (lf 1056829)) (node (lf 2105553) (lf 882782497342275596) (lf 2105553) (lf 2105553)) (node (lf 3375457) (lf 137447141425190) (lf 3375457) (lf 3375457))) (node (node (lf 1319057) (lf 7822239234749645635624) (lf 1319057) (lf 1319057)) (node (lf 113813212455051) (lf 882794047985975322) (lf 113813212455051) (lf 113813212455051)) (node (lf 2089175) (lf 1062927584633077774) (lf 2089175) (lf 2089175)) (node (lf 6715317483540607893520) (lf 111057654333510) (lf 6715317483540607893520) (lf 6715317483540607893520)))) (node (node (node (lf 918828891648401546) (lf 8855148807692109463576) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7583703087) (lf 9371864823832450269238) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 10805428294) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 82470351749142) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 8043564128240474112028) (lf 1237015) (lf 1237015)) (node (lf 67623924883483) (lf 725156514947497992) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369941) (lf 74771488718856) (lf 8389369941) (lf 8389369941)) (node (lf 3522871) (lf 90164651507748) (lf 3522871) (lf 3522871))) (node (node (lf 8043618172539877081226) (lf 7822239229252087496734) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1450145) (lf 882783600947789838) (lf 1450145) (lf 1450145)) (node (lf 1639378441600868428) (lf 882782500161093644) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3162479) (lf 129749620408362) (lf 3162479) (lf 3162479))) (node (node (lf 161631833489447) (lf 9371909852132142661672) (lf 161631833489447) (lf 161631833489447)) (node (lf 100344827939109294114897932) (lf 90170758414372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523833435) (lf 7453367389375915655182) (lf 8523833435) (lf 8523833435)) (node (lf 7822131135164449013776) (lf 129749754937426) (lf 7822131135164449013776) (lf 7822131135164449013776)))))) (node (node (node (node (node (lf 1196170) (lf 6420223621556246741008) (lf 1196170) (lf 1196170)) (node (lf 22542605918217) (lf 7600842279266732589100) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 141298250874916) (lf 130305886871749) (lf 130305886871749)) (node (lf 139105067032763) (lf 78072305467406) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 43432789811215) (lf 9371702677753190219800) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703081) (lf 9298113876334496874550) (lf 7583703081) (lf 7583703081)) (node (lf 14564368581) (lf 1062960573539254346) (lf 14564368581) (lf 14564368581)) (node (lf 3440913) (lf 82470351814678) (lf 3440913) (lf 3440913))) (node (node (lf 1252030385236410391) (lf 8043591149838238384156) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 137451705696443) (lf 725162012505718792) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832853205) (lf 74774173073416) (lf 14832853205) (lf 14832853205)) (node (lf 3408193) (lf 90167335862308) (lf 3408193) (lf 3408193))) (node (node (lf 33537051025421) (lf 7379535385880762466334) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412161093) (lf 1157536164438687758) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104396091565) (lf 909804096046317580) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342703) (lf 6979993642) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40133852274697) (lf 7822203192758487072784) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 8855364991469339918380) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 10805428262) (lf 61028331806791) (lf 61028331806791)) (node (lf 9445872513899808129212) (lf 738671706104954900) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 927837191354310794) (lf 8855364980474223640600) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 29140480991253) (lf 9298140900131284402234) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401673) (lf 141304022384744) (lf 5973401673) (lf 5973401673)) (node (lf 3375389) (lf 1125982378402660374) (lf 3375389) (lf 3375389))) (node (node (lf 1253401) (lf 8043681221830785957916) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 725157614727577612) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 639588117598289932) (lf 6375989279) (lf 6375989279)) (node (lf 3293511) (lf 90167336124452) (lf 3293511) (lf 3293511))) (node (node (lf 34636696870927) (lf 9371864810638310735902) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167279687) (lf 88520618557460) (lf 179226167279687) (lf 179226167279687)) (node (lf 1974385) (lf 675618012249899022) (lf 1974385) (lf 1974385)) (node (lf 3219847) (lf 129749620408370) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10403045515) (lf 7896125277042280857616) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 9298077843139431333934) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059751022734) (lf 10805428266) (lf 122059751022734) (lf 122059751022734)) (node (lf 2105597) (lf 1062930883168059412) (lf 2105597) (lf 2105597))) (node (node (lf 7674638256168252850316) (lf 7526983236581629083676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104465954168982) (lf 9298140910026889052236) (lf 104465954168982) (lf 104465954168982)) (node (lf 1794139) (lf 639585921259388936) (lf 1794139) (lf 1794139)) (node (lf 3309861) (lf 882790193923768346) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 9298140883638609985564) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 1157532865769537548) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 693631311247785996) (lf 1827033) (lf 1827033)) (node (lf 3342675) (lf 107757643005990) (lf 3342675) (lf 3342675))) (node (node (lf 8191210140627843104918) (lf 9150566932148176764958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114362699776136) (lf 1062938032812687382) (lf 114362699776136) (lf 114362699776136)) (node (lf 16913465524) (lf 7231862345302922264590) (lf 16913465524) (lf 16913465524)) (node (lf 5829855753602429288464) (lf 1126029657402867762) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 9887797121271134789636) (lf 7600761203478323494936) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 91277957943850287122137102) (lf 9372026949020989390894) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 141300398080068) (lf 14027432137) (lf 14027432137)) (node (lf 3482023) (lf 738672807764066326) (lf 3482023) (lf 3482023))) (node (node (lf 117108257235091) (lf 7379472334386467536924) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622809) (lf 9372081013107238862932) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356763) (lf 738665113061720072) (lf 138003676356763) (lf 138003676356763)) (node (lf 3506477) (lf 84669778165786) (lf 3506477) (lf 3506477))) (node (node (lf 120409073885339) (lf 7600842271570151194654) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 1157507577135939598) (lf 1564857) (lf 1564857)) (node (lf 62129453998121) (lf 76971317215244) (lf 62129453998121) (lf 62129453998121)) (node (lf 3514795) (lf 5503336490) (lf 3514795) (lf 3514795))) (node (node (lf 29140078338053) (lf 7600959370658021179432) (lf 29140078338053) (lf 29140078338053)) (node (lf 113263389532298) (lf 141297579606042) (lf 113263389532298) (lf 113263389532298)) (node (lf 2039929) (lf 78070828843022) (lf 2039929) (lf 2039929)) (node (lf 7895909104260166680592) (lf 137447141425222) (lf 7895909104260166680592) (lf 7895909104260166680592))))) (node (node (node (node (lf 4630585349) (lf 6862963493724590800912) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 7379535393577343860780) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871693) (lf 17247322150) (lf 130305886871693) (lf 130305886871693)) (node (lf 138555311210682) (lf 909805197034340366) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1216014783430656015) (lf 7895990173451506008088) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879702673) (lf 9372062982216054931510) (lf 11879702673) (lf 11879702673)) (node (lf 121510330671253) (lf 1157562556744679498) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227925) (lf 882787995840184342) (lf 3227925) (lf 3227925))) (node (node (lf 100615582834835) (lf 8043600157037493141532) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124077) (lf 882794046778015752) (lf 4094124077) (lf 4094124077)) (node (lf 16980353237) (lf 74773770584072) (lf 16980353237) (lf 16980353237)) (node (lf 3522881) (lf 882795693897973796) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736230924) (lf 8043618172535514284062) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459212463857270853) (lf 141296774299662) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138554573168812) (lf 1125976880844521484) (lf 138554573168812) (lf 138554573168812)) (node (lf 3457393) (lf 7382827050) (lf 3457393) (lf 3457393)))) (node (node (node (lf 92919001391241) (lf 9297978747454954586128) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964965) (lf 9372080991117006307372) (lf 59926403964965) (lf 59926403964965)) (node (lf 43435743043599) (lf 17247387690) (lf 43435743043599) (lf 43435743043599)) (node (lf 14093889002893577273406) (lf 882786895388786708) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 44531361898509) (lf 9371900836136794882072) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363464596172608667668) (lf 9298077857433082495048) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8120901717) (lf 137449758998638) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 7231862351899992031258) (lf 3490077) (lf 3490077))) (node (node (lf 48932092846101) (lf 7896134290838605381660) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091053) (lf 725162012774154252) (lf 16980091053) (lf 16980091053)) (node (lf 17114587355) (lf 639588120282644492) (lf 17114587355) (lf 17114587355)) (node (lf 3244363) (lf 4697964582) (lf 3244363) (lf 3244363))) (node (node (lf 52231030431767) (lf 8855364983772758523934) (lf 52231030431767) (lf 52231030431767)) (node (lf 48933166964805) (lf 141297177133076) (lf 48933166964805) (lf 48933166964805)) (node (lf 111225898279994892218925104) (lf 675618014934253582) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3441021) (lf 111057654333490) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155085) (lf 8043708236831480463376) (lf 1155085) (lf 1155085)) (node (lf 1062952877965025420) (lf 8855364992568851546158) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965263) (lf 107762944606258) (lf 7583965263) (lf 7583965263)) (node (lf 3187075) (lf 81369363955732) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 8043492070646436053020) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 9372081008709192351820) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978075) (lf 675614713446580232) (lf 67626206978075) (lf 67626206978075)) (node (lf 3227943) (lf 84669375070234) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 6715371534432717832222) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 1157536164304470028) (lf 12819226783) (lf 12819226783)) (node (lf 1810649) (lf 8707556834106585333772) (lf 1810649) (lf 1810649)) (node (lf 3359063) (lf 7382548518) (lf 3359063) (lf 3359063))) (node (node (lf 270367) (lf 9372026940224896368670) (lf 270367) (lf 270367)) (node (lf 1663051) (lf 88521021112346) (lf 1663051) (lf 1663051)) (node (lf 138555109834932) (lf 78068144455694) (lf 138555109834932) (lf 138555109834932)) (node (lf 7526956208386795044880) (lf 909834882371895364) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 112710479093899) (lf 6198817661073102192664) (lf 112710479093899) (lf 112710479093899)) (node (lf 104465417232526) (lf 9371864822732938641460) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027399313) (lf 1157554859760517188) (lf 14027399313) (lf 14027399313)) (node (lf 3178761) (lf 82468070014998) (lf 3178761) (lf 3178761))) (node (node (lf 117108525703317) (lf 9297933718055750565916) (lf 117108525703317) (lf 117108525703317)) (node (lf 33539064422427) (lf 9372063014101892137072) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126021967399051418) (lf 74772293926920) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3309875) (lf 90165456715812) (lf 3309875) (lf 3309875))) (node (node (lf 120409073868947) (lf 9297942726354516951070) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548473) (lf 88520215805966) (lf 1548473) (lf 1548473)) (node (lf 1621357445551554600) (lf 909804095509250060) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3228009) (lf 137447141163050) (lf 3228009) (lf 3228009))) (node (node (lf 1315079681447600132) (lf 7822347321140702724136) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 59928551710789) (lf 1157554856941944858) (lf 59928551710789) (lf 59928551710789)) (node (lf 2040025) (lf 78070023602190) (lf 2040025) (lf 2040025)) (node (lf 9297861653864642740240) (lf 111058057052234) (lf 9297861653864642740240) (lf 9297861653864642740240))))) (node (node (node (node (lf 2483200005) (lf 7895981161854204739600) (lf 2483200005) (lf 2483200005)) (node (lf 101166882300040) (lf 9297996777246626889772) (lf 101166882300040) (lf 101166882300040)) (node (lf 130306960629957) (lf 10805100582) (lf 130306960629957) (lf 130306960629957)) (node (lf 14020102025499227553884) (lf 1125977980356149262) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 113809185431691) (lf 7896026202248525037592) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879653521) (lf 8855355991966666555450) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 141303082745938) (lf 1761367) (lf 1761367)) (node (lf 3375385) (lf 82468875583510) (lf 3375385) (lf 3375385))) (node (node (lf 118209782161559) (lf 7822257242551085383708) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074909) (lf 909815644542287880) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 74774173335560) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 90166933372964) (lf 3227973) (lf 3227973))) (node (node (lf 8117288054694580748428) (lf 9371783745845017919518) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111747322053) (lf 1157554856136638478) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826572574799) (lf 666610812726706190) (lf 69826572574799) (lf 69826572574799)) (node (lf 3252619) (lf 107757643006002) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92369178460297) (lf 8043618164838932889616) (lf 92369178460297) (lf 92369178460297)) (node (lf 90671650296583557193433100) (lf 7527109347266800336942) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61029271330831) (lf 17247551530) (lf 61029271330831) (lf 61029271330831)) (node (lf 17114816703) (lf 81369363726356) (lf 17114816703) (lf 17114816703))) (node (node (lf 82208726765350394861289480) (lf 9372080980121890029592) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 846777897163456660) (lf 9298122893429356281928) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8120901657) (lf 7231754255613330292744) (lf 8120901657) (lf 8120901657)) (node (lf 3440927) (lf 9224110711864247484442) (lf 3440927) (lf 3440927))) (node (node (lf 84122774184073) (lf 8043735265026314502172) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 738678858970333196) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 675616912469835788) (lf 14966972575) (lf 14966972575)) (node (lf 3391821) (lf 107756703334438) (lf 3391821) (lf 3391821))) (node (node (lf 86441664369572614550798358) (lf 8043735266125826129950) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259986953) (lf 88520752709654) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007699) (lf 7231817309306648477710) (lf 1007699) (lf 1007699)) (node (lf 3359103) (lf 6979993650) (lf 3359103) (lf 3359103)))) (node (node (node (lf 24740957921293) (lf 9372026932528314974224) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060967) (lf 7896161322331974303790) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448785) (lf 10805379122) (lf 5436448785) (lf 5436448785)) (node (lf 3252619) (lf 1062930883168321556) (lf 3252619) (lf 3252619))) (node (node (lf 15944596496389) (lf 9371657643955939688476) (lf 15944596496389) (lf 15944596496389)) (node (lf 8120639529) (lf 8855419053356566134862) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694811) (lf 675614718278418440) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162411) (lf 882790196742488090) (lf 3162411) (lf 3162411))) (node (node (lf 1270064576834289691) (lf 6862963501421172195358) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 516145) (lf 1062938032141598732) (lf 516145) (lf 516145)) (node (lf 1777873) (lf 738667312084975628) (lf 1777873) (lf 1777873)) (node (lf 3490139) (lf 6979993638) (lf 3490139) (lf 3490139))) (node (node (lf 1319071) (lf 7600842277067709333544) (lf 1319071) (lf 1319071)) (node (lf 181425459003467) (lf 88521021210650) (lf 181425459003467) (lf 181425459003467)) (node (lf 2040023) (lf 909805195020779534) (lf 2040023) (lf 2040023)) (node (lf 5829873768000938803216) (lf 1126007667170099268) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 112711552966797) (lf 7822131139562495524888) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 7896107283534492270646) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 10805198918) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 82466727870486) (lf 3244301) (lf 3244301))) (node (node (lf 954848893111279762) (lf 7600842270470639566876) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 32439015923739) (lf 88521021857818) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369947) (lf 74773770354696) (lf 8389369947) (lf 8389369947)) (node (lf 3424567) (lf 909817289648717860) (lf 3424567) (lf 3424567))) (node (node (lf 8043618172539944263826) (lf 6863008537417445982238) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1515697) (lf 88520215904270) (lf 1515697) (lf 1515697)) (node (lf 68727060930605) (lf 76973196328972) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244397) (lf 107759522054186) (lf 3244397) (lf 3244397))) (node (node (lf 12081004709) (lf 7896161319033439420456) (lf 12081004709) (lf 12081004709)) (node (lf 44535388872717) (lf 1157562553523453978) (lf 44535388872717) (lf 44535388872717)) (node (lf 69827377979483) (lf 1062927584633176078) (lf 69827377979483) (lf 69827377979483)) (node (lf 6862900443329807499280) (lf 129749620686930) (lf 6862900443329807499280) (lf 6862900443329807499280))))) (node (node (node (node (lf 13745036271621) (lf 6715398548333900709904) (lf 13745036271621) (lf 13745036271621)) (node (lf 1342104577880981547) (lf 8043699245025388494892) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8707854109071898132620) (lf 10805198886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 14020102025498287898684) (lf 675621315348185108) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 783713206245908618) (lf 8043618169236979400728) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3959857203) (lf 9371873833230728282170) (lf 3959857203) (lf 3959857203)) (node (lf 12617996333166656798742) (lf 137447611514962) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3522841) (lf 909809595080851478) (lf 3522841) (lf 3522841))) (node (node (lf 963857191877664914) (lf 9150422815860589019164) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107741) (lf 88519813693448) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 6051171644292049518604) (lf 6376054863) (lf 6376054863)) (node (lf 3162439) (lf 909817292064899108) (lf 3162439) (lf 3162439))) (node (node (lf 1302559) (lf 9298059819944828796958) (lf 1302559) (lf 1302559)) (node (lf 14228750533) (lf 88520618459156) (lf 14228750533) (lf 14228750533)) (node (lf 1648386740367253582) (lf 666610815679496206) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3449251) (lf 1126007667169984562) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294652559497) (lf 7896107262643771342864) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 130304007577765) (lf 9150422825756193669166) (lf 130304007577765) (lf 130304007577765)) (node (lf 122059751022794) (lf 17247649834) (lf 122059751022794) (lf 122059751022794)) (node (lf 1056893) (lf 81368558485524) (lf 1056893) (lf 1056893))) (node (node (lf 79724190736521) (lf 6641539521041959993372) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 8043708269816829296716) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368537) (lf 639585916695986184) (lf 14564368537) (lf 14564368537)) (node (lf 3178789) (lf 84669777625114) (lf 3178789) (lf 3178789))) (node (node (lf 6789122479188201341064) (lf 9298122869240100470812) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8523341879) (lf 88520081621004) (lf 8523341879) (lf 8523341879)) (node (lf 761937) (lf 675616915422625804) (lf 761937) (lf 761937)) (node (lf 3195219) (lf 6979731494) (lf 3195219) (lf 3195219))) (node (node (lf 105014032031887) (lf 8855401012569777553438) (lf 105014032031887) (lf 105014032031887)) (node (lf 114912455598217) (lf 88520753037334) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980582581) (lf 693632414920163342) (lf 16980582581) (lf 16980582581)) (node (lf 3473791) (lf 129749620686898) (lf 3473791) (lf 3473791)))) (node (node (node (lf 42334217674757) (lf 6420169582758764707864) (lf 42334217674757) (lf 42334217674757)) (node (lf 61026049810447) (lf 9371909855430677545006) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448525) (lf 10805428274) (lf 14027448525) (lf 14027448525)) (node (lf 3326211) (lf 693636809342795798) (lf 3326211) (lf 3326211))) (node (node (lf 10182981059645284720644) (lf 8043537106642709839900) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416622761) (lf 9372081009808703979598) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139083) (lf 738665110377365512) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326251) (lf 1062934181703204890) (lf 3326251) (lf 3326251))) (node (node (lf 120407194837147) (lf 8043555122140730982430) (lf 120407194837147) (lf 120407194837147)) (node (lf 466993) (lf 1125988426924900364) (lf 466993) (lf 466993)) (node (lf 1712289) (lf 76971317182476) (lf 1712289) (lf 1712289)) (node (lf 3408225) (lf 7382827046) (lf 3408225) (lf 3408225))) (node (node (lf 1351717) (lf 7896026211044618059816) (lf 1351717) (lf 1351717)) (node (lf 120410282221707) (lf 88521021374490) (lf 120410282221707) (lf 120410282221707)) (node (lf 2089143) (lf 78072707858446) (lf 2089143) (lf 2089143)) (node (lf 6862891436130552741904) (lf 111058056986694) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 918828892453707914) (lf 9297870665461944008728) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288703017) (lf 7822347328837284118582) (lf 3288703017) (lf 3288703017)) (node (lf 48933972254741) (lf 17247879238) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 882787994900512790) (lf 3244303) (lf 3244303))) (node (node (lf 30238650343447) (lf 8855220867485170778140) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 1157502079175065608) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 909801896485994504) (lf 6241820701) (lf 6241820701)) (node (lf 3359035) (lf 909817289648783396) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 7896026205547059920926) (lf 1286173) (lf 1286173)) (node (lf 2105521) (lf 1157532865903755278) (lf 2105521) (lf 2105521)) (node (lf 1639378441600868396) (lf 76971317444620) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3211631) (lf 7382548522) (lf 3211631) (lf 3211631))) (node (node (lf 161631833538599) (lf 9372026945722454507560) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912724082885) (lf 90168610930724) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523833403) (lf 882783597793673230) (lf 8523833403) (lf 8523833403)) (node (lf 7895918111459421437968) (lf 1126029657402867794) (lf 7895918111459421437968) (lf 7895918111459421437968)))))) (node (node (node (node (node (lf 872488965) (lf 7379454313390888255504) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 8855220876281263800364) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 1157554857613033508) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654890217690) (lf 1062927584633339918) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 43433863553039) (lf 7527046284777389129752) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703057) (lf 9371900852629469298742) (lf 7583703057) (lf 7583703057)) (node (lf 119311307415701) (lf 1157554860163170378) (lf 119311307415701) (lf 119311307415701)) (node (lf 3457297) (lf 1062931982679687190) (lf 3457297) (lf 3457297))) (node (node (lf 1252047977422454807) (lf 6863008536317934354460) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1126004373065261210) (lf 725164211529007112) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853197) (lf 1125974681821003784) (lf 14832853197) (lf 14832853197)) (node (lf 3440961) (lf 1125990074983792676) (lf 3440961) (lf 3440961))) (node (node (lf 51129237069837) (lf 7527109338470707314718) (lf 51129237069837) (lf 51129237069837)) (node (lf 42336097181701) (lf 78070828769294) (lf 42336097181701) (lf 42336097181701)) (node (lf 132507057627309) (lf 76972793937932) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375473) (lf 129749620506666) (lf 3375473) (lf 3375473)))) (node (node (node (lf 40134926082057) (lf 8855220860888101011472) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131685) (lf 9371873825534146887724) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523106831) (lf 17247879206) (lf 44535523106831) (lf 44535523106831)) (node (lf 2089087) (lf 738671708252438548) (lf 2089087) (lf 2089087))) (node (node (lf 1187857) (lf 9298086838244058185752) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 9371927876426256826426) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901719) (lf 141303082762348) (lf 8120901719) (lf 8120901719)) (node (lf 3391773) (lf 82470754910230) (lf 3391773) (lf 3391773))) (node (node (lf 13745439023113) (lf 7600977378459460927516) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 1157503178955145228) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 7453124193896525578252) (lf 8523603999) (lf 8523603999)) (node (lf 3342663) (lf 1125990074984054820) (lf 3342663) (lf 3342663))) (node (node (lf 52228882915343) (lf 7822347315643144585246) (lf 52228882915343) (lf 52228882915343)) (node (lf 179226167328839) (lf 88520618721300) (lf 179226167328839) (lf 179226167328839)) (node (lf 62129856946281) (lf 675618012786769934) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375485) (lf 7382548530) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13624270987) (lf 8043699229632225706000) (lf 13624270987) (lf 13624270987)) (node (lf 846773498580074636) (lf 9371864819434403758126) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122059683872910) (lf 17247879210) (lf 122059683872910) (lf 122059683872910)) (node (lf 2105593) (lf 81371242840084) (lf 2105593) (lf 2105593))) (node (node (lf 7674638256168252850312) (lf 7600770212876601507868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655861) (lf 9371927886321861476428) (lf 3825655861) (lf 3825655861)) (node (lf 51133398278219) (lf 666607514997129224) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326245) (lf 84667093368858) (lf 3326245) (lf 3326245))) (node (node (lf 32437673631771) (lf 9371927859933582409756) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 88520081850380) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 693631311784656908) (lf 1827025) (lf 1827025)) (node (lf 3391829) (lf 107759522054182) (lf 3391829) (lf 3391829))) (node (node (lf 8191210140627843104910) (lf 9298140884738121613342) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118760746287240) (lf 1157554856673509398) (lf 118760746287240) (lf 118760746287240)) (node (lf 138555109834932) (lf 738668409717555214) (lf 138555109834932) (lf 138555109834932)) (node (lf 6346364587667236257808) (lf 137447141654578) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 95117487743115) (lf 7895909108658213191704) (lf 95117487743115) (lf 95117487743115)) (node (lf 104465417232526) (lf 9372080992216517935150) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948557) (lf 909834887673495620) (lf 16174948557) (lf 16174948557)) (node (lf 3514795) (lf 82466190966806) (lf 3514795) (lf 3514795))) (node (node (lf 99516339626131) (lf 7527046286976412385308) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 9372026971011221946454) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 74770146443272) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457327) (lf 90163309232164) (lf 3457327) (lf 3457327))) (node (node (lf 120407194820755) (lf 7822203200455068467230) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564849) (lf 725164211931660302) (lf 1564849) (lf 1564849)) (node (lf 66527500509225) (lf 76973196263436) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539297) (lf 6979731498) (lf 3539297) (lf 3539297))) (node (node (lf 10773132750418941878276) (lf 8855337967672552390696) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 119860459298954) (lf 88521021653018) (lf 119860459298954) (lf 119860459298954)) (node (lf 1693423836756377656) (lf 78072305238030) (lf 1693423836756377656) (lf 1693423836756377656)) (node (lf 8043483056850111528976) (lf 7382827078) (lf 8043483056850111528976) (lf 8043483056850111528976))))) (node (node (node (node (lf 1409392645) (lf 7527046280379342618640) (lf 1409392645) (lf 1409392645)) (node (lf 101716168319113) (lf 7527109346167288709164) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323589) (lf 10804936742) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654822838458) (lf 78072305565710) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1216014783430770703) (lf 8855220865286147522584) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686313) (lf 9372080996614564446262) (lf 11879686313) (lf 11879686313)) (node (lf 14832803989) (lf 10805379154) (lf 14832803989) (lf 14832803989)) (node (lf 3277077) (lf 882787997316579350) (lf 3277077) (lf 3277077))) (node (node (lf 118207768879251) (lf 9297978754052024352796) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124061) (lf 1157532865501102088) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 909801897023062024) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 882795694300626980) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 8855274911780210950174) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459208065542299652) (lf 88520216346638) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 131957301805228) (lf 1062926485121990668) (lf 131957301805228) (lf 131957301805228)) (node (lf 3482023) (lf 129749754937386) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187435657) (lf 9371765723749927010320) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964941) (lf 7600878309163263246382) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556239) (lf 107762944606250) (lf 61028197556239) (lf 61028197556239)) (node (lf 115457138711704186097745982) (lf 81369363693588) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 26939175854089) (lf 8855401009271242670104) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622757) (lf 9371864833728054919240) (lf 12416622757) (lf 12416622757)) (node (lf 5973385241) (lf 141304022384750) (lf 5973385241) (lf 5973385241)) (node (lf 3522845) (lf 7453223280784909303834) (lf 3522845) (lf 3522845))) (node (node (lf 84628054252200188107210772) (lf 8043708243428550230044) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 1157507577001721868) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 666609714020384780) (lf 14967070879) (lf 14967070879)) (node (lf 3260747) (lf 5503270950) (lf 3260747) (lf 3260747))) (node (node (lf 52231030431759) (lf 9298086841542593069086) (lf 52231030431759) (lf 52231030431759)) (node (lf 57729259987013) (lf 1157554856539291668) (lf 57729259987013) (lf 57729259987013)) (node (lf 140753663525040) (lf 675618016410648590) (lf 140753663525040) (lf 140753663525040)) (node (lf 3473789) (lf 1062960569982206002) (lf 3473789) (lf 3473789)))) (node (node (node (lf 15944059559941) (lf 8855364976076177129488) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062952877763625100) (lf 9150512897748741242926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465169) (lf 10805100594) (lf 5436465169) (lf 5436465169)) (node (lf 3195139) (lf 81371243003924) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 8855148809891132719132) (lf 10403111059) (lf 10403111059)) (node (lf 3825639449) (lf 7896161339924160348238) (lf 3825639449) (lf 3825639449)) (node (lf 52232909840411) (lf 675614713715015688) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 84669777723418) (lf 3260711) (lf 3260711))) (node (node (lf 1270046982769180699) (lf 7822176178857304195102) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325167) (lf 88520081948684) (lf 17114325167) (lf 17114325167)) (node (lf 1810641) (lf 738667308058443788) (lf 1810641) (lf 1810641)) (node (lf 3424599) (lf 111056177938470) (lf 3424599) (lf 3424599))) (node (node (lf 270365) (lf 9372080983420424912926) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 88521021145114) (lf 50033081294923) (lf 50033081294923)) (node (lf 2089209) (lf 78068681326606) (lf 2089209) (lf 2089209)) (node (lf 7600743184681767469072) (lf 107759119515716) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 112711552835723) (lf 6420178589958019465240) (lf 112711552835723) (lf 112711552835723)) (node (lf 104465417232526) (lf 9372026952319524274228) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948497) (lf 1126007669787672644) (lf 16174948497) (lf 16174948497)) (node (lf 3211529) (lf 82468875321366) (lf 3211529) (lf 3211529))) (node (node (lf 117110136316053) (lf 9371720694350722990108) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576115755) (lf 9372081028500401651824) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029609626) (lf 74773770321928) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391797) (lf 90163309264932) (lf 3391797) (lf 3391797))) (node (node (lf 120409073868939) (lf 9371729702649489375262) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548465) (lf 141296773939214) (lf 1548465) (lf 1548465)) (node (lf 1621361843598065704) (lf 76971317280780) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3309929) (lf 107756837699626) (lf 3309929) (lf 3309929))) (node (node (lf 99517413531813) (lf 7896134297435675148328) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 88521021702170) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039993) (lf 909805195020877838) (lf 2039993) (lf 2039993)) (node (lf 9371648630159615164432) (lf 1126010965704982602) (lf 9371648630159615164432) (lf 9371648630159615164432))))) (node (node (node (node (lf 4630683653) (lf 8043555114444149587984) (lf 4630683653) (lf 4630683653)) (node (lf 828759099802157192) (lf 9371783753541599313964) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 130305886822541) (lf 111061479538726) (lf 130305886822541) (lf 130305886822541)) (node (lf 14020102025499227553852) (lf 78072708399118) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 96217938911371) (lf 8855256894083166552088) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686377) (lf 9298077849736501100602) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 10805428306) (lf 48934106587207) (lf 48934106587207)) (node (lf 3408153) (lf 82470351978518) (lf 3408153) (lf 3408153))) (node (node (lf 100615985488019) (lf 7896044218846057807900) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 74772293885960) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 1125974681821265928) (lf 6376087639) (lf 6376087639)) (node (lf 3260741) (lf 1062939679261245476) (lf 3260741) (lf 3260741))) (node (node (lf 8117414157133615939732) (lf 7600959365160463040542) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 116561924391109) (lf 88520216395790) (lf 116561924391109) (lf 116561924391109)) (node (lf 69826572574767) (lf 666610812995141646) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375481) (lf 107759119401010) (lf 3375481) (lf 3375481)))) (node (node (node (lf 109961364504713) (lf 9297996761853464100880) (lf 109961364504713) (lf 109961364504713)) (node (lf 90673421238059478307651596) (lf 7600896323561772761134) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929432590) (lf 111061479538730) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153061709118423230) (lf 81370840121364) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 82209907429036952849072140) (lf 6198817663272125448220) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 9372026963314640552008) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 630578720125583368) (lf 14564384981) (lf 14564384981)) (node (lf 3473695) (lf 84665214222362) (lf 3473695) (lf 3473695))) (node (node (lf 119307280507029) (lf 9371900838335818137628) (lf 119307280507029) (lf 119307280507029)) (node (lf 8523341883) (lf 1157515273583230988) (lf 8523341883) (lf 8523341883)) (node (lf 778333) (lf 675616912738271244) (lf 778333) (lf 778333)) (node (lf 3490125) (lf 4698030118) (lf 3490125) (lf 3490125))) (node (node (lf 86441664369572614550798350) (lf 8855392005370522796062) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729796874309) (lf 141297310842902) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007667) (lf 693632412638461966) (lf 1007667) (lf 1007667)) (node (lf 3383707) (lf 129749620506674) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42333143965709) (lf 9372080975723843518480) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637770743847) (lf 9298113871936450363438) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965257) (lf 17247830066) (lf 7583965257) (lf 7583965257)) (node (lf 3260675) (lf 81371243102228) (lf 3260675) (lf 3260675))) (node (node (lf 29139004497941) (lf 6420223628153316507676) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 9150566958536455831630) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 693629116385280008) (lf 67626072629275) (lf 67626072629275)) (node (lf 3195179) (lf 84667898839066) (lf 3195179) (lf 3195179))) (node (node (lf 87421711769747) (lf 7379472335485979164702) (lf 87421711769747) (lf 87421711769747)) (node (lf 499769) (lf 1157554856002420748) (lf 499769) (lf 499769)) (node (lf 2105561) (lf 76968632827916) (lf 2105561) (lf 2105561)) (node (lf 3539291) (lf 129749620506662) (lf 3539291) (lf 3539291))) (node (node (lf 1319069) (lf 7822203205952626606120) (lf 1319069) (lf 1319069)) (node (lf 181425459019851) (lf 84671052791834) (lf 181425459019851) (lf 181425459019851)) (node (lf 2039991) (lf 78070828810254) (lf 2039991) (lf 2039991)) (node (lf 6346382602065745772560) (lf 107759522349124) (lf 6346382602065745772560) (lf 6346382602065745772560)))) (node (node (node (lf 774704907479523466) (lf 7895918115857467949080) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719401) (lf 9298059833138968330294) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157846528083) (lf 10805379142) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3293453) (lf 882787994900447254) (lf 3293453) (lf 3293453))) (node (node (lf 954862087250813074) (lf 7822203199355556839452) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 67623924949035) (lf 10805583914) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869853) (lf 74774173007880) (lf 6241869853) (lf 6241869853)) (node (lf 3473719) (lf 90165456748580) (lf 3473719) (lf 3473719))) (node (node (lf 8043618172539944263818) (lf 7379517371482252951582) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515681) (lf 141296774037518) (lf 1515681) (lf 1515681)) (node (lf 62129722466349) (lf 1125976880844259340) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309933) (lf 5503500330) (lf 3309933) (lf 3309933))) (node (node (lf 30239724216359) (lf 9371900844932887904296) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 90170758348836) (lf 51132458639373) (lf 51132458639373)) (node (lf 69827377979451) (lf 78072707956750) (lf 69827377979451) (lf 69827377979451)) (node (lf 7379409277394614468624) (lf 7382827090) (lf 7379409277394614468624) (lf 7379409277394614468624))))) (node (node (node (node (lf 40133315338245) (lf 7379481334988652527632) (lf 40133315338245) (lf 40133315338245)) (node (lf 163830319906859) (lf 8855355984270085161004) (lf 163830319906859) (lf 163830319906859)) (node (lf 8707854109071898083468) (lf 8657715238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980599021) (lf 693635709831168020) (lf 16980599021) (lf 16980599021))) (node (node (lf 927828394321764490) (lf 7896125281440327368728) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3959873587) (lf 8043735281518988918842) (lf 3959873587) (lf 3959873587)) (node (lf 14564384919) (lf 141303082745960) (lf 14564384919) (lf 14564384919)) (node (lf 3244315) (lf 82470352076822) (lf 3244315) (lf 3244315))) (node (node (lf 963870386017198226) (lf 9297996768450533867548) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685107381) (lf 141296371826696) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 639588115719241740) (lf 8523604055) (lf 8523604055)) (node (lf 3211591) (lf 9224281854147646013476) (lf 3211591) (lf 3211591))) (node (node (lf 17044242358287) (lf 7600977379558972555294) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834058006599) (lf 141297176592404) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648386740367253550) (lf 666610817155891214) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3506553) (lf 111055641034802) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9597722763) (lf 8855337954478412857360) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 9297996778346138517550) (lf 130304007577741) (lf 130304007577741)) (node (lf 999913480378728590) (lf 17247830058) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1056889) (lf 909808493555761172) (lf 1056889) (lf 1056889))) (node (node (lf 97316511015053) (lf 6715326497336932417564) (lf 97316511015053) (lf 97316511015053)) (node (lf 11437260579666835947542) (lf 8855365009061525962828) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 16711885001) (lf 639585917232857096) (lf 16711885001) (lf 16711885001)) (node (lf 3195173) (lf 84665751126042) (lf 3195173) (lf 3195173))) (node (node (lf 7969822190145161576596) (lf 9371909845535072895004) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228243487) (lf 141296639754252) (lf 4228243487) (lf 4228243487)) (node (lf 1056857) (lf 675616917301673996) (lf 1056857) (lf 1056857)) (node (lf 3227987) (lf 129749620244518) (lf 3227987) (lf 3227987))) (node (node (lf 122606218076303) (lf 9298122870339612098590) (lf 122606218076303) (lf 122606218076303)) (node (lf 119310502109321) (lf 82472029798422) (lf 119310502109321) (lf 119310502109321)) (node (lf 16711852213) (lf 693632415322816526) (lf 16711852213) (lf 16711852213)) (node (lf 3506559) (lf 7382827058) (lf 3506559) (lf 3506559)))) (node (node (node (lf 42334217805837) (lf 6715317487938654404632) (lf 42334217805837) (lf 42334217805837)) (node (lf 61027123585063) (lf 8855419035764380090414) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027448521) (lf 17247879218) (lf 14027448521) (lf 14027448521)) (node (lf 3350935) (lf 693636811490279446) (lf 3350935) (lf 3350935))) (node (node (lf 10182981059645553156100) (lf 9371702679952213475356) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16711622837) (lf 8855401042256591503444) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139035) (lf 7453223270889304653832) (lf 138003542139035) (lf 138003542139035)) (node (lf 3375405) (lf 84669777985562) (lf 3375405) (lf 3375405))) (node (node (lf 102814874558611) (lf 6715398556030482104350) (lf 102814874558611) (lf 102814874558611)) (node (lf 1056825) (lf 1157562552583929868) (lf 1056825) (lf 1056825)) (node (lf 9445732885817342951584) (lf 1062926485121449996) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440993) (lf 107756703334442) (lf 3440993) (lf 3440993))) (node (node (lf 29140078370853) (lf 9297978760649094119464) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416439435) (lf 909815645750247450) (lf 120410416439435) (lf 120410416439435)) (node (lf 17114521783) (lf 78068681359374) (lf 17114521783) (lf 17114521783)) (node (lf 7526974222785304559632) (lf 6979993670) (lf 7526974222785304559632) (lf 7526974222785304559632)))) (node (node (node (lf 918828892453732493) (lf 6715371531134182948888) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288702993) (lf 9298086854736732602422) (lf 3288702993) (lf 3288702993)) (node (lf 51132995510293) (lf 111061479604298) (lf 51132995510293) (lf 51132995510293)) (node (lf 3293455) (lf 82468070113302) (lf 3293455) (lf 3293455))) (node (node (lf 47830836387863) (lf 9297942725255005323292) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393243) (lf 725157614459142152) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369933) (lf 74772294025224) (lf 8389369933) (lf 8389369933)) (node (lf 3391803) (lf 90165456814116) (lf 3391803) (lf 3391803))) (node (node (lf 15944730714125) (lf 8043600158137004769310) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105505) (lf 88520216068110) (lf 2105505) (lf 2105505)) (node (lf 1639371844329504812) (lf 76972793839628) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3244399) (lf 111056177938474) (lf 3244399) (lf 3244399))) (node (node (lf 1384489) (lf 9372080988917983051816) (lf 1384489) (lf 1384489)) (node (lf 130306155323595) (lf 882795697723179044) (lf 130306155323595) (lf 130306155323595)) (node (lf 69827243499579) (lf 882783599270068238) (lf 69827243499579) (lf 69827243499579)) (node (lf 8043492064049366286352) (lf 137447141654610) (lf 8043492064049366286352) (lf 8043492064049366286352)))))))
set_option maxRecDepth 524288 in
private def p29662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a2c1be837316ae15d42e68a0b03de09420afc6430c922a2c22d8647151a12d40e8835d0c8a2a3c31c855106fe0dcc02680bb0d061a1434386610cc6199435386e10f521a643848761026604c406981ad122201d40368197141600140af8575063608dc62d8a7305ee185a0d6c0fb0c8a190c54786390a920dfc1b58503063a15040c58361035a05140e289828f130d74321864915161914547855b0aae154488585750ae6282c53d910f0f16107c026807300ea20bc48881d3050e140c18e87890d061984353818d01a6124a888c06f0009443e32386450b851e260268073105e074c3c4510b86ba327a883c3a5220b0e44881c7110e3943f616a82d713c200cc44d4c05850a0a1c4f08031105d1e2e1ae86430c922a2c3228a8f072a29ec2b98c9e8f13116c05d435d8c86191c54686490c8a155c2a8858b06ba12b425884b5150e29e444d8395092603bc2e2435da20a034c87e85710c86191c54686491516191454786390ab60dfc1be878b1222073c281831d220618741ae82d505ae1ea43d889e11136198433387890d5a16b40c6845708b6013453c882f006603223c5d10501a61924322858b0b1a43f42b886430c8e2a345458639220e17ac3cc879b0f3e198433186670f521e2c34d910b11360744099801b180a20bc886c28708b616b2885c6450c862a3c31c80ed01d62a1c53484fb22130c5c30e510785ae0b4444d80eb14d1441632486450b161634321855106fe0dcc882891100ea066a882d0fd0ae2190c3238a8d0c922a2c3228a8f0c72155c1bf83790a060c7430e91030f520d7416a82d70cc2278444d8789028616b4019845714f1440e18e85030bd618743cc91018f561ea2602c55b06fe0df403980c88d8f41d40fd41e7980a31ac5d680150d8e079a87fc6c520df1d6438c46c78d8e41bc1c950fd8c86191c5468649151619142ad85570ac229e42c585c321f70e541e0469d8cd21a7287cc1ef042543de323864521eb0acc2e250f3829617e45fa50f18a060632603cc4316ae08ac60350ef8aa20dfc1b9819b019a06623a0c0010e821e0432b506587de08ac054880e8cdb1e8c33646d38da641941d250ed808a001262fc5b718bd14ce32185330abd23b68768311061a23b2876c8e30636247a875c63f094e145c2a050e988ca437a873c36b0a92071a0b1c16302be001285ec541217a120a872c5410c5a1ed43ad50e3864e075c0738161032d21be043808510dd4386144824ca1bf0e541e14b45808200120bbc1ef056905d60bb800302e9265e22f852b21b6265c2af83d909720e722d9c64908d616ca5a1cb43168a0e0286ec6490b65436e2828507073943661ec843ea1af21cc0418888a1ab1c141b050d38b72351a868c5a70b411b7636e90650745433e0818890a19b09640fc499788be10fa4b1c997010e02144b14997932e020c52150cb8c5a42e685c8360a19307bc10b50c7808201da862c6690ecd430e331879aa1831eac37050bf83ae144c03a8198a17b1d7485dc7ab0e8d1d8e33387630a811cde03580048dcb13fc2bc823907f61b943b28736a1731c0c3dac7b70f693c7e79384d31e3d42de33087990bcd1a7e3ca869ea16b124407a4b37966e2cd41c050b3851e0c940f78246a16307640a08557070142be0c682ad0d5242b63ce86f0827b076409e4b9f885a0e8a5cecb9d173e0e02855cc0b181a0e02854c34506052e8e5d08ba3070140fe1e9903f044105060ec8140a14f10b47e4467b8cf61e9439550a5811e428e84c8720a1431b2c395509f863a425284ec08f21371b3484cc7950cf9425e1d186518e3e194439583d28dfb1edc37e46318c7618c284ac63d0a060d840c6870521271eac353509186c21e343c78708a11f1eac3c4474d8f6e1d3239cc7870f6e1ce2846c6d50ee71e8c3b9508ba07e0f52844d0430dad421e12c9085a0861b5c10f464d843e1b5432687730b01420e15981f4a103096c1308b72a0ff15442a4816709d9291e32486450c86299c5328573148d41f639683a28e4b1d64392507ba0920f5a83cd06d0445194e3298000a0ef096411150758d7a1b22839c00f20ae0004823869ea0e306740aa465f8cbe1b72837c65f0e3541b636d865b8002196632d8658a0d70f5c81f8222a0d3197c36950678da60e9c832c65f0e4d418e3d2867a8e5b1c943ac86d08db31e54396465580321b640f486550d814186322864306e60dac82fc3030c114176203839ca0b707b482cc6bd0da9409e000902703d9415e0bf81528e871d643a150558f021d02829c25b043d414613081fca09f0ebc1d1504d82fe003c06f46e98d961ba235ec7a30d7919ce3d186728dd71e04375504b87aa4126000872d208f1e543295045817a00fc05050438d9607e2531d03d07ad2826324864514c62822820d02f071d40fe36d903d8eb21cc281dc3ed07a940e6215903787ae40d61d39033a02e1caa818c3d5072640be39487118f461c42816c0170725298e32486450aee15e45314a09941215cc503502b83d640a600090278d7a1e8c325502582fe0192811c03f000940861f68392a03f07f480ed00b0445406e32386450b89406636d8222a02f1e9438f50158f2a1b62809c1fd0caa1b32808c22f07e62872807c25b200e40360fe900b8dae1b2e3d286caa01310ac1d3500784b6088a802c42b07ad400e2ad85570781) (ReplayFast.packedGroup 6 0xcc0168ab710aa09fc0d748498c8a190c3248aef0a06073402685cd0d4e1984341803f00360df41b5806700de21540ad8455017609e4417c26714c91ebe2b8861c835f1924321864515de140c22c86390962073c3ae85410a422b9c3828683063a155c1bc80bb016e006c01281af11660d840a082cd022a057a3cdc6490c86156c2a8837f06fa0dcc20d83dd008e01241ed8aeb018a06648738adb10aa25244e6808502922da234dc7650d351e2602380048b9b0c740c645678c92190c2e685610acd173632486430b9a2ada371c37d06f2432236fc4570eb51a2e2a086878d321e743af46658cca1a1a2b9c6690ead115e3db86b082ef05dc88741e78082439a0bbc1e70ab6155c1e0817685e304d4065811e82ef056c0f381770f12406c074835d047232542dc8c5a82ef056c32486450ae605dc2c585570ab60f0c22b86470c8a0df41bc86e30dbd05de0bb83bb05e115ce2ab855b07861924323864306fa0de45878c6518d60ed455b8ab90ac61a2c4f444578c9219143218abb0ae62ada11cc6490c8a190c11c845715dd1e3687f83908dbf156c2ab83cb0c92191c32186df193e2bb455b85678ace27f2371d0f5042d1b7e2ad85570796191c3218c9f18da2c841dd85cd15711a2e87b82168b9b158c4f440eb8c8e191407680eb0b8d115e2bb8a2c84731924321823885e30ec463c42818c92191c3218aed116627f455b8567004e2c7a11cc5730af228aa0f3c491221d06ce1c981aba1fe07aa038c0710f12190c3228acd0c922b241be837304a2288c2ba8c0682c719a4345415b80e2056c3c481e682b701c43c486430c8e2b2c3228acd0c922b241be8379144615d464f85610ac62abc4f58217003600c460386490c862b24424845b0f1219145668a230aea2be418d82810c72013403d80bb0086010434185cd0cc21ea430b40718c8e190c5658649159201c44f585630f1901c64f0804d03ba190c3238acb0c8a2b343248ac90c7201c455784570ac2056c51181ef2035056e1408575063608e42d6908f0dc101c64f0804d03ba190c3228acd0c922b24038801b006221240e9828708b602ec34186610dc2056c53681ef144615d418d823882b7190c0388033114200c40ad884880e3278402681dd0c8e190c5658645159a156c2ab837f06fa0de40b18849018e00fc038892b00fa140c18e81ef14da0b440d580d301ae20ba0d5c1cf215d01c62ad837d06fe031c04089e1009a07743c486430c8a2b343248ac90c72155c2a8837906e601c451182810aea0c6c57c8b2104721b7c37181f50cd6199415986b10f5e050c5d781970c3a228409381450a6e2f1c0d981bb1349058e4f0855106fe0dcc053816303de01fc03d80410566065a0b1c64303a6278402681dd0c8e2b2c3228acd0aae0dfc1bc8a6d062e0b440ad88a10286034c15686f10cc61aa40b190f11255058e323864501da171a0adc6470c862b2c1688645159a0c5c3248ac9050e074c4f081dd0c7215441bf8373096a06ac06980d71256065c0208a0b0cc21bbc3d482ab02b605761b087070cc61e6c2f3415b8c861914566863902c626940ad815d15322b1c17884f50c31058e321833502c62a62505c6470c862b2c1688645159a0c5c3248ac9050e074c31c870506c2058c0028a9902ae0cd44d241ab8c8e190c56584b505a2191456683170c922b2422d828703a6278402681dd0c7215241bf836b055a1bbc33086830d2e1c1405b812f06c2020407d81ab039226924f0c78906fa0dcc12686430c8e2b2c3248ac90f1a1584557856313d6226c42487890c8a2b342a8837f06e6288c2ba8b5700aa24ac841819a9137156c1bf837d00620322417c14311411e3662b85b919211e2e1c790ff03d11e2632286490b151cd635387ab0d2d17ae332878c8b9b17c43218645159a15442a4837306d60c242778a990bf22b1a1aec37d06e600140f381ef0072019c12641e786fa0dcc12441ad82fa08942ba805500fe2d5a0bbcb13161e0ebc58f415fa21e11e432186491516191c546815f14f21584258835d0c8a2a3c2ad8551193e15d42b98a0b14f605dc20f804d00e601d44178911035a0b5416b82d113c2226c53481ef01de079a0bbc6430c922a2c3228a8f06ba191c546815f14f2158464f857314f615d4505910f09620de41b984910b9a01340398075105e24440d685c505aa05dc4f045cd8c8619245458647151a057c53c85610c8a2a3c1ae8c9f0aea282c1be83730499057e2ad815f0036155c1e443fb819e00120d6c6450c862a3c18e85030c922a2c22d828703a6191c546863906fe17ac3cc879b0cc2198c35386850ebe062c05b8541028a069c04090e71305057e1ae86430c8e2a343248a8b0c8a2a3c2ad855706fa0de43c4856313c2057c59083cb042e15d42b98a0b14f607bc1ca85cc82bf190c3248a8b0c8e2a343c4856313c219145478c05006600c444d882f03a2116c0af8a7b09fe15cc0d6804d01761a0c330873507f60e0c80141ad8c8619245458645151e15cc1ae837d06e62d5c02c824d1415057e32186491516191c54687890ac62784018882f0066226c87e8c0506ba156c2a8837f06e6057c20f841d072a06b43c58a0b00aa2444877819914e70124002478b8c8619245458647151a158c4f0835d0c8a0df41b9825103de17320d6c6450c862a3c323835d0c92)) (q (ReplayFast.packedGroup 6 0x44e32286430c922bbc18e80b50ab60dfc1be80c510aa015413f8b3b046a09e459341118c8a192405a855b0aa2011c2c6841c816302bc2ad837d06fe02d432186490c8a2bbc28181cf005a198435385cd0c8e2bb418e86ef03ba043c53780b110aa03143d486390c3a15c408881ef06ba159c0748bac82231914321864915de0c7401686610f52140c31c861d0ae2191c57686ef03ba043c53781cf0d4e173405a855b0aa20df41bc837306d628ac11c822f00e21074023800501d22e8a058c6490c86029c02a80b11455043e16882ac816307bc01c40af8c92190c0168661015e2b8c2ad837d06fe02d406488550f521a9c3228aef063a140c31c855706f218742b8810f01a6050c45980d714de02c41e5839502b6015c11c8afd03de008c4fe40b18c8619241bf83790aae034c0a188b301ae29bc2ad837d016a032442a8ab7050202c40f780551455043e32186490ab60df41bf80b5019221543228aef0a06073c2a885cd00ae01c420f8395156e124432186490ab60df41bf80b5019221542ab837902862c0c01288b2815f190c324855b06fa0dfc05a80c910aa1ea43a386a70c8a2bbc18e8503039e191c57686390aa212b430e8571015e173424180570706107c03840af8c92190c2ab837f06f2034c06c80ae8163190c324855b06fa0dfc05a80c910aa1914577831d0a06073c2ab8379031a2bf40698025015f050c459402d8c8a190c3248aef063a073c05a864715da156c2ab837f06fa1a5c0578a6f005a22cc25a82d7026204bc00d80d901922b8c42a8023004a27f455b80b103ba07bc5158055079609fc1c1839502b6115437240b186fa0de410b402d8c8619240578a6f0c8e19142ab837f06f200b409f80ef0b8500b63cc80b50c86191c3248aed0c72156c1bf837d021e2b9c25380b110aa0324383802d13fa0b542f440b18c86191c3248aed021e2b9c25380af14de1d74359864515de140c0e780b50c72044c0a0835305aa0b344fe815f022a044409a89cd0a4215040dc80b1015a2bf20a0c6430c92043c57387990c86191c3248aed094e20ba08ac37f06f2155c0a1801b0c86191c3248aed094e1d74341864515de140c0e7863900662adc22c854121d602e42908aeb0102273408590e702d20012089c6490c860de41b9828304fe27f451581ef056a04d4371410f8c8619240578a6f0e0a1914577831d039e02d43238aed0c72156c1bf837d022604544e6815f059a0cec1b0810f026a032442a828304fe27f43718a2a821f190c32480af14de1acc0e780b50c8e2bb42ad855706fe0df41bc8143021e2154062870701022eb45a9817f0361043e05a86490c860a0c13f89fd216628aa057c7050d661a5c32286430c922bbc18e81cf016a191c57686390ab60dfc1be82d10d6222cc4958539094e12b42588ae715c62adc087879b022604544e6815f06760d840dc8081018a21540a080ae8f3702d42ab837f06f204fc0bb835589221e6c002410f8aae0dfc1bc810f01ca04fa0a0c6490c86155c1bc8355050602ac4fe81b9006627340898140815f190c324864715da24ac2588ab7094e2b9c29c86970d6222cc16887050d661914577831d039e02d431c8b2f022604544e6815f06760d840dc8283015e27f40198afc9257190c324864715da0b443cc882f8c72179a383c02d005e159a358c2d1039e12d406b812e8d33033c5a241e78f3a1a6208cc0cd0009045e383836081d70dfc01f81e6816b19243218647016a1ac400280eb139a045c08c85e281d7190c32480eb1166191c57682d7096a18e485b86450c8619245778373016a1ac400280cf0aa20dfc065819712920c7428180eb1166074402686390a921a9c3d4818b0c3205242f884ed15d51ac632486450c860dfc1be836b007e0104358826721ce29944e6808310aa01a4033815b0b2608e46218279184502d6321864901d622cc05a86490c86155c2a4837906d60b140af810109422b9a358c6450c86192457785510a920dcc1b5803f0082010c830830909de2e6c55485f915d509e6324864306fa0dac0408259105d02d65d986490c860df41b580b516ca099c4958bb6816b02d41b5837d04d102d6321864901d6299435880810c86191c3248aed01d622cc16b84b503a2013400d80bd0262215434c82790cc61a1405a492b84b22992450c1d1026602ec424c6990f3a1a12358c55b0aae0df41bc821507920a02075c0eb0d6204363218647021e04342f146fb8cd21bea358c0eb01f60134324864306fe0dcc1b58005007e0104021884921ce25244e6892b02be0454573852111421914321864915de0c7428181cf0c720dcc1b5818b0d4a1ab433586670d621ec40da8619066a17c44d2c309155124ae32286430c922bbc18e8503039e18e42a88549067624ac0c586a50d5a19ac33386b10f6206d430c851b0be213bc575492b8c8619241b9836b1143051c1818aa88de71edc37940eb86fa0de41b9836b01d642c2424c55106fe0dcc020806d02ee065a075c0eb000a0dfc1bc8557027e191432380e501c6171a0d7c4ed0be21862075c37f06f2155c09f80d30c8619242a4836b007e07244e681af01d625220d7c1cd0082013432286430c922bbc3238aed0c720dcc281831d0b9a1a9c3308705109228ac0d789fd05aa09f41b0833b066a057c8548aa8835f190c323864915da) (ReplayFast.packedGroup 6 0xdac623826d0c723032330c963107518e61bf90e706e60dac840906112ca23d41848147146d17a60cf85cd811e0004823867c8b8f16841e983c7a07a1e0a1e2c3c50aaa0f1a2d5c45d21b1164e23285070abd15ce32085aa8acf09ec2d4419b83ae066a29cc291049912b618e861a894f150436f81b887eb06d426c85730d750d760e980570a0206321aac5410d0e04ba061c0c3041a00e217ccca104b63082168c55b0aa20df41b9824d083a01c2166c6d303f50aae2038281808601e213cc79104a31d943444177850e116c05b4141828205dc08741b18a0617340d8861c8473140c18e861d031206c63d881af8eca1ab205ac0b5128e24840a688d4816b02d44ca8149154d05de32286430c1505a61ca841e821f043c0b482f905f630b20b4cc4b05ea318a0afc14d17e9050632286430aa2152430484ee822719a435d410f97a22fd417b8bd881df2f942688bf480e31924322815b0b2608e403840e9a12216b205ac14b028e2722058c643120219143218a6714c243cc52040af82962fd2038c64306fa0dcc5ab824d005f00bc3f7805f103500be02b805911dd00b601780b50c861924016894921de0dcc2a8837f03361914323807106aa171a038c6430c9200b44a48373016a15441bf819b01e2443a017c6430c920dfc05a855106e600b44a48177033500b605a86430c92156c1bf837d06f20dcc1b5802d01f601c406490b110aa22cc017815b00ae2bf40938177165500be2ad80b5005e154420e85710c86191c3248aed06fa0dac1b98379005a03ec03890b111660b5c25a864515de0c742818639016101c601786450c861924577831d0a0602d43238aed0c72156c2a8801b015e2b8c07788b3096a0b5c074807102261072074c1cf0c8a190c3248aef0a060c74074810f031602d41be837300be28ac12686430c9219145778503063a006c0578ae301de22cc3238aed096a0b5c31c81138ae202c6058861c821f1a9c33087990c86192400d80af15c603bc459864715da12d416b882e821b2f841f98b3281df03a4017802d01f61914321864915de0c7428181cf016a191c57686390ab6155c2a8837f06fa0de41b9813f01de034c53781890d521ab433186670de21ec4087861d03ba15c4128810c81d300bc01680fb0c92190c2a8854906fe0dac07440af805e00b407d86430c9215442a4837f06d602bc074c145038a27340a484eb15d502be32186470c922bb4256864515de00bc01680fb063a140c0e780b50ab6155c2a8837f06f202bc459813f01a6062435486630e92120c1c1841b02ed02be25681cf05ae03640998735031100be01786490c8602bc5758049005a001427380fb0c92190c2ab837f06f2033483f813f139a22cc07e811102bd02be3248643015e145c573802d01f6155c2a484a0815f1914321864915de02bc55485f901d102be057837306d60c12088c37906d60b12074c02f028a0f3432286430c922bbc18e85030c72136c3a8866b0f4e1862057c4c50c8a190c303402f805a03ec32486450c8615241bf836b038a27340178aeb029202bc3038bf4815f1914321864915de0dcc1b585f10bf22692017c02d01f61914321864915de0c7428181cf0aae0dfc1bc802f01d222cc09f80d303121ab433387b1015d00be3218649005a03ec1bf855706f203a4459813f005e0f740bb402f805e0012074c6430c9215243228aef0c8e2bb431c8551096a0b5c27685f101cb0c742818110805f190c324836b0a9200b407d837f038a27340a38aa903461914577831d0a06191c576863906e60c1c2f880d101a600bc57180e901ca29bc45982d1096a044630c80b1a16e1ea2017c6450c861924577831d0a06073c05a864715da18e42ad837f06fa12b430c87a90f5a1ec433086630cce1a5c3ae87490d5a150424185cd07ea01c41ec8adb089e112c42a8ab70192226c017801b13fa22cc16a8132815f0c7428186390aa215240d7402d8c8a190c3248aef063a140c31c802d0cc21ea43d780af016a1924321837d06f20dcc1b58251145602c40888b37045a2cfa088c0b10c86192405a837306fa02bc1288a2b045e08c45fc40b18c86192401686610f521914577831d0a0618e430e40af805a19843d486450c861924577831d0a0618e43d780b1015e00b433087470c8a190c3248aef0a0602d43238aed0ab615441be83730222107c1c1839515c612b424180d9116600cc12681f0822300b4330815b0f521914321864915de0c7428180b50c720df41b9861d049a08e2058c02d0cc21ea43a386450c861924577831d0a0602d43238aed0c72156c2a88ab7096202c4571861d0ae20e6c20f815b070a08e424185c703de0502086c41d0472056a058c1dd005a19843d486ef0dc21914321864915de0c7428180b50c8e2bb431c837d06e602c40a0811114de0b4488480d70c320aac2b888b3021a00140b480450226093451541698be2190c324837306d60c1c55482f905ee2f42086c37f06f2034c2ab810d027d050605780b50c92190c3238aed0ab60dfc1be856717862d4c0bf803917d2031408ac04507f504460ee802d0cc21ea437086450c861924577831d0a0602d431c81ef1456044c30c861d047201c408880050be200b433086a70c8a190c3248aef063a140c0e785510a920dcc1b58305155217e457584ed028a033c0c5822f176d))) (q (q (ReplayFast.packedGroup 6 0x25e2c5824c812b00bc04080670c921914321837d06d60f3404a826d013601040b7814106f21634086809701de09740758a5314a217d452540978c86025c5134379813605bc020802f00ce1924322837d06e60894126858b07d60de41e987310eb21b6c10f825d18be32ba1bcc02f085e10b463e415f843217dc52840978ab60f342a8841d0c92286c5128a050b2e025a086c09b0082156c1e685510c9219142c6841d06fa00bc040836b04da019c217810d012e03bc12c8a02828315442a483cd013605bc274409b805e02540339061013504362178c2681370df4040836b04da0f342a8854906e60c24277809b021a28dc54d825d0d0d04361e685510a9213bc1bf808121ce10bc343898d011228e204dc3cd0aa21524277837f0102439c32286430cd60974217857514a6294452580998bee057a017c099008e156c017854908790266017809500ce1924322864306fe156c2a8837d06e60dac5c2804300920f6c1ef80c5164e06645b4858b0c0e09345ca8b9b061201c411782fb0d5217d450a409588420f34049803f008a025404c809b00ce192432281410b1a418408642d187e608bc344410d879a15441b9837f03320b442ad841d0c9219142a4836b061213bc33183790cd204344188913152a06b454b410d879a043426b867c8cd3192432286ac86f3198c2ad83cd0aa21074322821906f229142fb86b08cc70f342a8854909de1914331810d0cfa135c3544663879a15442a484ef0ab6107435d86b086f30f3408682fb0cf9050603383cd0c9219141be8373044a09342c583eb07a61cc43ac86db04420b9c0a040938ab61524221402f812600bc0229061008e322c022855106e60dfc01f819900ce0df41b5830904d200b65f08c8d05f615442a484ef0c8a00b460c825b00d328e42fa8a3e805b190c01680b10b322a72017c09300ce1924322864306fe156c2a8837d06e60dac1368b99170a010c02480c5164e06641bc858d172a08bc01786630c0e0f740388069143d198e5b4864306e60dac5cd830905f6280450b859b142100be3248643005e28242cd859714490de60248b6906e6010c59380670c921914321837d044a09342c5840507d60f745be860700262e6c17d82210db61d6438c8b911702056e1d7838e812719a4331804520c2024a077cb5b045e329a04bcb5b07e6329a049c55106e60dfc01f804503321924322858d0ab60f3420e80670a920dac18484ef0da61b7c343815b015e024c04b80ee82b71924322858d0ab60f342a8841d02b60de407546df82b619245618a93157a165433546d3879a15442a484ef06e60dfc0cc86490c8619f408682fb09ae2a6c5508919154e284c2ca805f16b503be1e6855106e60dfc0cc82d10ab61074322854906d60c2427780ef0d621aec36985f50bfe2a5a369c6490c8a2b0c4948ac5035a211a35dca0f0bfe2872358c3cd0aa21524277855b083a2d7c5fa8cab202208bc507814d12b103be1e685510a9213bc1b9837f0332156c20e86490c8a19f4077810d05f6135c356caa112322a940d68834821b04345f640ef879a15442a484ef0c8a1aa426b80ee8d53284c2fb8a288cfb2d7c1f98caa8cc7191433480670c860df41b9836b04da2e6433e804120be019c334837d079a0dac1368b990cfa01045b485510a920dcc331467d8c9219142c68b95079a156c2a88b6f083a2c9c12d822f07e6280a334c6450c860dcc1b586690082417c334803f00822da41e680670aa215241b9836b0cc70c242778b9b0cc60bec26b8a9a8cd3089403386490c8a190c1be8373049a162c1f586690cfa182430382e7098a1a2684582208cfb0df41b582690aa201141b9836b06120dfc0cc86490c8a0df4126858b07d6089403386890e621d6436d867c8d4f003c0314689879a15442a484ef07aa0f4c34380af815e166c2cc802c815f19240588595147623f42ff80ae8d0f2fc426b8cae8cfb043c110466b97e20bec6574669879a012c0b78b9b0cd20f542688b8c8cd3019c39887590db6088417b8b768ccf208442180890ff1198e5cc842b170103ae5af86490c8a156c2a8858d083a32ac1f980ea8aeb192432189b1135a165c4b243798bea2b02033c6490c8a198c03383791886162c2028575009605bc31ccc4b0b6a30f20b7c6450c8618240b786068aeb15440228bd10c9219141bc8c430b16198c2028c39188e0fac323855b0a92418462584ef09ae0f5439587a50e3e30fc61a843d08560e8c56a856115ad0de61be806706e60dfc2a8837906d6311c2ba804700922dcc1368bd10332199c8558c35086618e22bacc4706fa0dcc2b8824d167e156c2a88549187210741f98669087a03ae0ad86490c8a2afc034c595143615d456040678cc6156c2a4837d06d6010c01f8c3916e6311c221826d085e19ac62180670b4e30fa033c0eb0c92191452689ad15b2020c427806900ce2afc2bc8a248cd7192432284170b15198e331803f16e6010c61c8c3f18621924321855b0aae15241be836b188e110c136842f186a0f041d78a431566165c558466398621924322855b0aa20df41b98b3f0cc630e420d83ef0b16310c1268c3f18621924322855b0aae30d41e083af155a28642ba8aaa8cd3311c2158c348cc70dfc2a88373008e01245b981990cce198c62384331869199e023855b0a921112331cbd106fa) (ReplayFast.packedGroup 6 0x251e1dd870c92571b641ea492185ba08522d9c5b3052e0a4c0f8473b844a1cec2e5489b802e21be3ad870890ab0abc0f9484f845e018a3bfc77f0e6520be2f285c28aef0f4c2bb85a0904f197c3c24821a05207a23dbc7b700f11b9621686e50745206e00b8e248f6f0cac12447af8a360fd23d6c75b07251eae23584b907811ea600a8e2c8f4b1af438247a39e8a09646fe40bf817e01da3cec75b071d1e6e00483088f2b169c2b6419182e6075c0c8855e8f1f06b436d47818cf21c6a3bfc65f043d1c1610287048efb097410f477588560e823b5c69306c11da612c81fc8ecf403410f476587d611e41ce4761a0b2087a3afc13500751d7681783d28eb71c440004759801e196a3aac22d03d91d4e12c821e8ea30ed41d24749844a1d243a7c1ff03e11d261f5857707320ea42b64747885a40d41e9473b8c22160239ac0090be51cc60dd809c85ff0bfc18083808e3f130c07b4719a2021862387c0090cb51c361f6800d071d1c2e11687068e130fb423d902c8e0f082c382c00b03d11c0e13d81168e0319dc36d46ff8152001c329864f00c51bd6151822503e91bc6190824c8ddf04d407a46e7845e0fcc2c046e587a61b8e1d486e187d60e6236fc5b1202e0e92369c041019a063c0bc46bb87e60f4a35cc42d074d1ac6248839c87eb07341fa40e58c7a03920d8c1cf03611abe0e790948473073c11c46ad90de435a354c1cf213d159e3208566895b18f42564119808204620c5c1cf031506260e78188831b073c0c6462d8c7618b2317c63b0c5d18a631d86288c5718ec31545e78c7e179a30bc63d0c2d02ee0e980ba816f074c05b45ad8c8216b2099c1d1026504be0e8812e8263074409846198c7a186230ec63d0c39185631e86148c3718f430d45a98c8216a2351c70f0d5d1a863b287548d271d9435c45f38e0217ca348c7010d2119e638086788ce31c04338468f8eb21a8a343c7590d2519de3ac86768cff1e3c39d467d8f1e1b9a33ac79d0e9d19be3ce86f48cd71eac3a946698f561bfa331c7b70ea119763c086a08cb31e0434746578f2a1dd2327c7950ce9192e3d2876a8c931e9433746478f461da22a0c7670a8119163b085408c871d7c2a046398eba150231bc75b0a810d8638583608c4b1c241b040018c9600022f9c65d000116c63278000836b07340da41b7839a06da05cc1d3017106e60e681b88b5714ac2d5417783a605da2d7c6412219165625c90e88193076c06440c783b6031a0cbc1d7032d03160ed80c4832b075c0ca419983ae06620e4c1d5039107160ea81c48aeb19242d8455b8c9216ba0a1c1d9028504fe0ec813e838f07540e345578c8618da2a8c6450c49152628490e289df0cac85f44478c221832220c3610a82431438643df8e060d821bfc3610e1e1c321bec1bb013d0de601f80bd00f50dce130825d1e5909c62238547088109ae135836704e10dae81983d68613195c00042f9a20a0e8a136c019072106ce84e81fc835b1d6433f416f803206ca0b6c20903f5019e00c8392805b1914321837306d6019c3048607060605b4016415f874e050680b86d682230e9c2d0810f81de1c82086d07d03f9024e049872081df1e543bf40eb8d961c4a058c1fd015f000432c86d0812b00440f440938f2a1dfc2d1407189320262033c63900ce024c03881108127190c32385e300ce155c2a480710941019e033809306fa0dac13483730612191432185510a92043c04a8a3f148217d42768a38812b019c0498c5f04b616dc608409386fa0dac1348373061232bc6148093021e19243238a3d1476401c2b1908880cf0dcc1b583090c92191c321837d04d232946508be905f2308463c82fb044602545208a3b0dae0adc2ca87a50bc61c7c033409ba0261dfa04cc3a7012f000438f87a50c9d02566528be905f6407a049ccaf04b630a2038c0cf005b00b4002406b8f4a1df2034d06703f9019e24a83a6809717cc552402f8f4a0ea438f83a2805b00b40b79060805b0df4017808106d609b404a80670c9219142ad8551005a01040248b4d0126322c12e804b0b1a10746438a47045e01aa025c067012a00b40248c8b005e0974112821f0dae1e9438f802f00ce0254645825d0102024c1be836b04da19243238c8318e610cc1d18a4d0ac2293a016c02f0102019c32486450ab61524034858d005a11142a8837306fe010c0cc808106fa156c062836b0612439c13686490c8a012c1ee807104ba02bc058806b104623d451b815f00aa2d7a038c55106e60dfc0cc8bf10cd603bc47189550292284a025c55106e60dfc0cc808106fa156c062836b0612439c13686490c8a01c4025825d00d6025c5268a51104606b447a40978b2a209c042896a80d7281c2ca8a04809715441b9837f033219ac5ad80ef141e238c02b880c805b192432280690b1a0dcc1b5830906fa00bc040826d012a019c5f08093191632340258c8704ba00b417d8a0900da28d2034c02f01021924322837d06e601a4049804307b6025a034c09b06e60dac184837f005e0204873837d04da019c322855100d6010c0cc80eb016201a4057857514a2292c04c8a3680d31914657866b00d102be0588649015e165452f40eb805e019c12e8259184d01ae1b9836b06120df4017808104da02540338c8b009601ac016409b8c9219142a8854906fa0dcc27783dd0086)) (q (ReplayFast.packedGroup 6 0x11643d0c13302fe02ea1efc1d50c820bae61489c2831b075414181470aba0dec0c68641055b43744e1418d850607540a3887903b61ffc012899b0036035c18785590396075c2ae837f06c21d2c0d7835d1252063486f89b4831b15742a984fd031a013420f838309050a0e43c837703b607540e581d706f6076446687e7066a0f7c4a282eb0b7a16ec48280f9126a0c2c16780db095e2bcc14188dd18522504143811703ce42b409982ad0036077410b428380460a0c5c8813285d7075c0ea88cd066a21e42ae837b128643744a087a1061a0c2c17588eb120a30d446e856318a930d61b8837b148d1e860eb81db0fce0a1c25a82d70c7e072c1bf87a116bd0f7e0ea81d7119a0cd443c831107be250c16b84b51869315e25a8b5e986b18f40eb81db0fce072c2ae837b21ba30d44a043df862218f430881d503ae233419a81db0fce21e402581cb0aba0dec1ef860b016a32a486e8ca31282169c143862b0f721f04880837f0c320b3c27d8905189716fc49a4c4783b6076401b43df862218f40ea81d7119a0cd40ed87e710f2072c2ae837b03b2174c2e8890d024203f416590dd12822ed414382f507be310e37982be8c87190c33a849a8097012c61fc5f1187b152c1b48556923f076c0ea87f5050e263a48ec1d503ae26440a4891c90e307540eb891e90c307540eb81d910c205244384c3982ee05fc0974c35850e0572618c943028e2712616c1470a06271a43cc1d503ae076443c814710d130a62ae837b21b9012e0ea81d7016a154c1b885f10aa2309c611804a8ed703f4165876b0371309e0ea81d70bfe17dc55e4c2383aa075c2fa891f923e264a610cbdf16620fcc5f547758e4e0e8a328c42b07360e741d483eb0ca21dd2137c34f04dd30662848196959b14245664c11845607a2606c25d0b41301e284819881930a440644c05890a122c2af4bf9880a0f9a33dc42f04c219ea5fad05b044104160cf810497e30f9c22e83e897db187c3064be98a0e1072383c3bb04161c1c2b686bf8c961afa230c4610ae92c4e0068b1287c7101c1f146c3845641340f686590d852f96563852b07cd0256118809497c316e45a04bd983b6075c03c4bd18b72313a5aec5b516b92f1e0ea81d910e604044d44bc38e4a0e8a5dbc1db03aa027a5d9c1ff03f22f325d7c3a9006d2eb683a81e8973708143c54b9997ba0ec45834b95831206d422b86a49723079c08b4b8d863a18625c2c7110d7a0e4406d81ea95f7076c0ec81ff004600f457d4b8188f20a8c07c4b7d8c9216c2588c3bb075e2c425bbc24503e9093e3fe80fd0fa5092e125836f049d2dce216809896df10cc827484985ae12d4098884901712da6041833f03712d9616d828b04292d7e16b85e696b7101c1cc4b57848608f41c04241847609041c04b538d221c6a5a8c47901e92d3639083a2967f2cfc5a6842f08663e7a5a6cfb1085a3e9a59fcdf71bda10ac6f74b3b873a0f9c1cc84b90a56141422f855e966f39a40678eb89667169c2bf419b8a26066a597c50f03352cae0fa82dd03e12c9e235857486530ca456c4b219f460ec47cb4b1f83e20c940f94b1387620e3a587c12700552c0e1d783908cf70f5c33d808e95fb108457cc0a701412bb623d839295d731842da8c528f4b08140fc87a50d912b9e1d7856d07462b6e392876e95b316442c684670ae92b5e1f683d2947b0af451e4ad5807e02f41bc8079159b0cac0cb4acb808e0f9a564c331058e435211bc5032202424c860861b03160bec11b4ac7880a0f92261c32d0b1215420a1c4c305ca050a562c4c3027d064620b8398805b00b40c842ff805a0bfa2c9c02d0b25265e01689968abf00b42af4381805a0e02561c13911dd2b06355818a957f0fac21083e48df31a4c37c4abd954e271a48fc149123d06ae00c81ab07212aee2b6874f0afd2a76293834321c92a4e46580fd10cd217e45f80ff10bd24a649489a3028e2a4a4aeca9d11cd255645c895d0296255255cc08501061dfa477c0bd006d1fbe47780730fdd2ade0c581770d5719943554129825211022b7c1ff0add2ace17d8222956310ac84b4aaf83fe07e2556c3a907452aae248839a95531c14005902886fb01141be4aa7954a051c4a24a9d8292256254dc7730e512a66117877e952f00641c74a958ec61e7c2f34a8d8082063c03e4a7ba02e0e8a53cc6570afd29be0cf878f84461e3c04749958bea2652536c043080e0f92534c42d212d298e23c8a61802e297e3ad8390949f0d0c31647198e3218e2525c7b50c59291e0f78248948b081c0fc4a438e221b523c5c0190f15290683487708eff1dfc1e94a3f833e023a3c9c20703f51e4636281e88f0f09840fc462fa20218e2309ca630db5159e13d85670f0e1e443c987b506fe1d8c309862e947b02bc0fd46718ce21c9a51dc141043d28de021840d07c928d61d7838f145b440c1d14a2b808e0f920cac19503320c9c07b4a2986560932513c0970745289621583d294472f0c5e083808cf319e43994a1fa202435250cc0ef0db24054217825d0aee087a50bd06d044128560bf80651423193c3294a0b8ac20e323a7c2250e9d2826184865d02a1281e5a88b4f07011ce65f28be3070115ce21b87390ae528162e0860c940341b410f49eb87e60fb46b449e180021c4481049ad897a04fa4d2c1ff056e07ea4a4d0b90c5d) (ReplayFast.packedGroup 6 0x1aac5b387530daa1dcc2c0801b009a0a0c056866a8d57075c0ed82ab0ab215740ec83c111dd19ae5e68bcf03ae0dec1b48b6704ce020c83b88f10daa13dc3b985810afe0c74143845b03161aac05d412b83aa075c0ba804b179e0a0c3268b310cd604ac11088e30db6013c32d466b979e193459881d711d6013c3358169140119ae0eb88eb009e111c5e7464d83b6075c0218076888f2d9c18bc083140104ae141851b066a0f340ea81d702ea012c5f58bcf02562d9c0db86b30cd604b43268169808e076c0ea8316825b13d42fc84da8257012c0ea81d702ea2f3c1418beb0106087c36a87730b0202b62fc81d503ae05d42238bf28157012c0ea81d702ea2f3c1418beb15ea072c1b8837b03b21abc598824d11ce221c50e8a0f009e13dc28d8335061e04ac5ef81690be22b2c26d8b670eae19ac05580ad0d460dfc31c812d031105a61b885530aa22fcc2fc8a2082572bd40e58ab9036e1acc35b8457212619940c48719089e05a431b821f02561b5405c8773050e15fa38cd04907a51abe5e78bd9007e010c5b38ab917bd182e26887388b3f16dc5ea459d807e2edc21083170efd0f860ea83710aba154c1bd841d049a2562156c42f04ba1dfa141c1d505060ab21aec55706ba17e42fb89c886bb26544c6416984a6076c0ea842102d10ab602581d503ae05d41b8855d0aa60dec156855117e643744c789c30bf2272a156c60f06ba0ab402581d503ae05d42238beb17de07540ed855d06f64374400862703ae16743bd87730af615f41f58057044a01fc598435d855a012c0ea81d702ea111c307855d06f6437421081db03aa20041ae896b02d3028c0b4435d83aa076c40089c30c4e2fac1298bef0842076c0eb859f0ef61dcc2bd857d07d6015c1e7822507c201fc6a442ad83aa075c2ae837b055a4374467431784a60272156c1d50507075c0ba804b17d606365f785a717cd05a60438b66809707540eb818d02d205340a58c29119e076442c804b0bb6177409088cb117e04045e48bc50b4e2f02025c1d7031a05a40a681d5029630a4467804b0c1e0ab20b4c1db03aa15741bd82830fea182c0ea8283031a21840eb88c102d2247425a831709ee072c1ae80b50a3214fe3b1879f16bd0d760c6886102d2247425a82d7062e07540eb8283118213dc0e5835d152912ce34e81630f410d760c681d50506145c2ed898a82d30c5c0ea8283031a075c38c816906ba145c28c898b0ba202d218bc1d5050615741bd86410a7d05a60ea828303ae23040c68861095e12a42598989131626142e880b51852247c0b485bf0bb216ec4b8897510e20c5c06b82cf067a1aba0b4c1d503b61fd40eb88c10aba154c026805702d2261a38cc1d503b61fd42ae837b0c17116c29f435d831a07540eb8283118213dc0e5855d06f61d8c31c85410f62424c85d81630d3a0d7429fd0dd131d0d760c681d503ae0a0c46084f703b61fd4430804b050e07540ed87f503ae23045c689930b7616f44c48971059e0c544a1835c85070dc42a982830a7e183c2a8453f83ae06340a48c2912360a0c025860b055b32a465685a719450a0e0eb818d029215741bd828321ba246a141c18d0292075c14188f103b61f7428d8861055a247425a8b5f0bb617743cb8917120e115c0818b6885070a0c0c6851b029221840eb837b055a247425a8b5f0bb609bc2ee8797122e02044838457020606e2156c36903ae0524430837703aa0dc41bd81d90ba61744483812101fa2f145e485a714450a0e0eb818d02920cfc0d788f0831b06342ae837b055a07640c6889d05062a8c25a82d7138a075c48c81db106a07544c681cb06e20dec143845b0a7e06a418a8319030206145358a131142008c52389e28a7f076444e81db106a07544c681a503420cfc19d8849147229c400d802316ca278a0d4c1a908b60a1c22083610306061c128869b02ee067c09741a9850e06a40d381a306c2094434d8c38850727140c681d9113a075c0ed883503aa2634025853f05060b2c1678a7114d630a42e98aa1016a116c29381d9113a075c48c81d5131a072c2df85bd153e2a9c27e84af0e3127160c6855d06f61904156d0dd15410a0e0c686190a7e0a0c0ed8835009630a4156845b154118660ea898d03ae0d0c19d80b50ba629c229fc1d7031a24640ea898d062a0c7453585bd154d0ab60ec889d03ae24640ea898d03960d8486a869b22020ab454f84fd095e036422081a3025d0bae34d82510966250a156c5bb154e140c30c428383b620d41438c291541063602581db03aa072c43c8283028e0c3c3ff818d0a7e14ec25784b5136a271415683df128a0dfc14382ea928b075416785bf12e50f7e0ea87b30b762512156c1d503ae0cc419b897f0ba602d20c6c1d50506051c0ed87ff10f2012c0e581d707be06341a982cb05ae0b3c4bf89c512e630a44e1845b0ba602d42ec89bb0a3e18b43df87630b7a30b20c6c283028e07540eb818d06620cdc4bf85dd016906be1bd836904d10636141814703b607543ff855d06f6063414382ac831b0a0c0a381d5031a25cc43c81db0ffe072c1ef830f022e079c1b08251128606bc1bf874b0f662bcc2e089b509fa0d720c6c1cb0506051c1ef830f022e079c43c80d7031a04ca1aec0d902660d74241801d0f392bce141830f028e012c0ea8c2d128b18644e34943804a)))) (q (q (q (ReplayFast.packedGroup 6 0x62c4aa8055046d05de055804b03b607540e581d70aba0dec0ec898d113a20d40c08177030a062431f84b517da30f405a8343035215d455041878c4a11043328187016d0c56281861c830b02ac30c81770302076c41a81d9113a07544c6804b0ae2072c0eb8bed187a02d431d812d15420a1c0d4837f0a7612bc3d98a9f0c3a16ec55241778302076c41a81d9113a07544c680ab009615c40e581d706be0b2c16b82cf02ee062453585d3016a149c2de85bf03162a7c28184af01b218740d887b100aa015c3b18a131252116c2c38aa0830302ac025835706b20c640c2831503020c745098a6b154a1614550831703b620d422d81d9113a228425784b5153e16fc0c44317942629ac0ed883503b222741bb837b0036008c86489e28507187422a862e81d30a1c22d80e884cf160c61140b383aa075c055804b17da099c06d8149187a02d428c863b03b61fd427b8861039607642dd85bd01f226244b884af01b20b3c05940db8156099c430804b17da15c40ed81d50396075c0ec87dd118230f428d80b50c760a0c2dd85bd01f2245448184f1095e0b3c06d80b39762135c26a8ba90902035c3a590bb16521a7431c80b302650a0e0ea81d711820d0c28d8871184613d4141861484cf012c5f680ab0ae207540eb814b029a30f405a85ff0a320cdc13388d306220ba630b828394961e9a133c1d503b2075c42c85bb0b7a03e446488bd036f036c5d8418d83aa075c4a081471385062605581891545062e05581d503ae2af20c4c1d503ae30c20bbc0ab03aa075c53889750292241a0bac04307cd02ae0258bed015505a61bd836904cd04b62ae837b0ae904ae14385a881af010c20683e6815707540eb81750b3e2fca025c55d03ae035c0ed812b044a01dc021803f0a9604b422181d70256089406b81db03aa05d40258bcf00ee010c5ef807f07d60f4c3959063007e2d9c055883304320232096c1d503ae05d402580d7025608940ed8077007e2d9c021817717bd04ae06b80ab03aa075c0ba804b03b604ac1f58bd9008600fc5ef8b67025a05a44268177885a2f72096c12b07d60dc41bd804b03aa075c0ba80d717b2010c5ef837706d2182c02581d503ae05d406b812b07d62f640218bdf079e2fac1f8804d01560a0c0ed81690fc204b441941698256035c1f58bd9008600fc2a5855d088504b619a851b061e062c35286fd0cc60bf42dc84d88257035c055804b03aa075c0ba81db025620c44238bd90fbe010c0b48bde82570dc4055804b03aa075c0ba81db0aa604ac2a88bf3025a30f40bb85f90bea20e20bbc8370bfe215a096c04b03aa075c0ba8bf301562f3c0ed883505ee2f52095c12b0156076c0ea81d702ea012c5f58c29031a214a095c0d7009a02ac0ea81d702ea012c5e782830256076c0eb87dd0be22fac11086d50ee604b418e8580825b076c0eb87dd09ee146c0c586a50cc613642dc8bd482570a0c28d85f101ae0134055804b03aa075c0ba8bcf03b6076419a812b0f8613dc187812d031504ae141851b0be2035c02680ab009607540eb817503b604ac5ef82ab0c1e2f6c614817709ee0c3c0c584db0cc61a920bbc3350a3617c40ed81d70fd205dc26d8757022606d407f80fd0fca177c3ed417797d6076c0eb84f509e21fb42c087e30eee16ec83787eb14162f9a095c37106f6012c0ea81d702ea2f3c1bb836902ee04ac263873882ef0ba45ea412b82d20a0c19a851b0be2035c055804b03aa075c0ba8bcf03b604ac1fa84d901fe03f43ab86a10fca1f6c08987bf036e177c15686290fdd04ae14183350be2012c09586b30cd216e417e412b809607540eb8175179e04ac141416985060cd428d80d7009a012c0ea81d702ea2f3c27b830f03161a9422b812b825606da096c6a508ae198c0db84db02570ab45f740d78156012c0ea81d702ea2f3c5f581db06e215742a9837b1662093411780d7083a308440740d783aa075c0ba804b01560dec1b8824d17d62f3c598822f03b6203440b812b0be21f5c18784f70506146c0ec87c7079a136c3ab86a30312035c06c880b140a204a095c1db06e2154c2a88bf30bf22062055c04b03aa075c0ba8bcf05062fac0ed81d9015604ac5ef81690086011c0968b3116ce2c1c1178083010a00dc10f83a90dae29ec5ee416987d60f9a096c043008e2cc40548b6682570fac5f58bcf03b6075c1e683ed18422f6c03f822500f200fc1cc8b670106087c36b86cb015a076c0ec8bb3006902b62ac855d079102ae0ea81d702ea012c5f58bcf0506076c0558225045a08bc5e58b3100ee00fc0218b6717be020c04281f107a61cac3658bb28157012c0ea81d702ea2f3c14181db0aba154c05580ad17be107455c859d16cd02b60ea81d702ea012c5f58bcf0506076c1b8837b0256093402682ab17b602b4583800d062e146c22383cd010205a45ee8b130e2a405432b821d0b0215fc096817702c61d5a18bc04b03aa075c0ba80ad160e2fac0ed837b06e204ac12682ab17b601345e782830ab2157418b8bdd17320f0c58989250e2a195c2c0857f0a062adc1878a90862f003418b40ad83aa075c0ba804b17d60dec1b8812b049a01345e7828306d2006c5e686ab16ce099c04187530daa1dcc2c0857f050e116c05d80ad11f628e41888503158102b60ea81d702ea012c5f58bcf06f60dc4095824d179a) (ReplayFast.packedGroup 6 0x18fc0a581db0faa076442c82d702c6255425a804b0ae20ddc1bd814911a6036c32285eb0b0a233c1438185088222dc18590f91179058e186827f06fd052605980ab022e00740a581d503b2075c0a6885905ae12d40ed87d50c7e012c2b881cb0622186c1bf87b1050e09fc3b188cf12aa11542c388c4825b02cc0558117003a052c0ea81d903ae053442c82d7096a076c3ea863f009615c40e585ff0a320cdc09688d309ea0c4430d87b10f661d8c1bf845508b609fc46288cf0b0e2552096c01d066e045c28c85ff016602ac0a581d503b2075c0a6885905ae076c3ea863f0096072c09684f3118a160c2c488cf12aa0a1c18690ca825b012c0558117003a052c0a680db066e14642ff80b303aa07640eb8859096a18fc0e590e481b7075c0ed81d50faa115422d88c50b06233a00ec0b30c7e045c055804b0ae2076c0ea81cb03ae218425a82d717da058c0a484f70fea30f405a8519003a009422c812d01b61d8c1ac827f0f6218744aa858510e1007608b81d503ae02ac0258bed02c6052461e80b50a32076c3fa84f70166218425a863f0396007422a853e803b045c0558163029207544c284f7016621842ac855d130e00740c083830781036e0ea81db0fea072c4c7891f08b6036a0c0c1d503ae02ac0258bed022e058c0a48c3d016a076c3fa84f70166218416b84b506ee0dc41bd8369026626241ca8c6f09ae308c633858901ae255402a8b4282670364099848321761a5a00ec1d5130e26140ed87f5096a15642ae801b003a1e7462b83cb0f320e5485d898901b2120a0b1c1d703b61f74055811710c2058c011818111b1058e0ea81d70156012c5f68c3d016a045c460851b03b61f74059886105ae12d431f85710396060c0c4891b02c60d6413f88e30b0e1614489828310e1058e0eb81cb10c2076c3ee81d51182146c0c4891b0686058c22a818704ce244a0c4c28708b6058a0c1c0ab00962fb408b84cd0992326a0b1c1830a82058c05c418783b6075c3ee8571039614f422a89130b0e160c476887106fe1ecc30d41858ac616ba096c02508b2036e25985408167045c05580db0292052c2ae837b016615d448f40b381b602ac08b814b029207544c880b310e20c7427b804b0ae218743d387b503ae2fb461e80b51846146409683530c5904b606d80ab022e052c0a481d5132202cc438831d09ee012c2b8861d0f66075c5f68c3d016a18ec0ea81cb06f60da41bf834104d2258206dc1170156036c096417780261eb2096c1d503ae24740a688d0822f02ac0ed81d702ee24643f3812d022d060e0cf81a70d1604c20c0c37706f6006c10a411783aa075c0bb88cd03b221a40ed87e7123202ac1bb837b0302060c0cf811706ae0c3418588eb120a16f40c484b5030a04c400d8023219223720c2c1d702ee060c04081d5119a076c3f3808311f6061c48c80ab016a06140d3833514961a520c3c37b04dd045e08b818583ae05dc0ea80ab030a24620c1c1d702ee246405581d5030606162f88c3d0bfa02d20c1c1d702ee246405581d910d2076c3f381830046007446e865b0d8a045c18682ed061623ac0f4890503de2fda08bc1d903ae05dc4348181030a062416b863f1232075446683350396045c86181d903ae05dc434818518ae06220c2c1d903ae05dc434804b17da16f42dd8905126a03e40db418383ae076c0bb87e7030602e434087b504a224640ea88cd066a076443480ab030a062442480fd01fe068c48689390c5a177c05a41858302075c0bb891903aa233419a81cb030e062c1b0830b0309062e0eb80ab03aa18ec2e780b4830f07640eb817710d20b3c0c2c5bd120906060eb817703aa23340558187016a06140c085371232062c1888335009615c4174418783ae07540bb88cd03b61f9c0c38083035e23ea0c3c17703ae062c0c284fb126a075405584ff125214dc48c83110c7a060c466833503b221a40ed87e703961dac48685d303120b5c31286650172006c0128595124906160c58185030317c42a5836903aa075c055818b02ee060448c418583ae05dc48c83110c7a060c0ea88cd066a076443480ab009615c40e5861b0f621ecc1bf82cb05ae0b3c4868189120a174c05a85270ec612bc625418383ae05dc48c81db0fce02ac1bd845b089e0634230892e830317dc2ab80b482ef02ac0bb8147030606140c081d5066606bc4b4418583b607540558177028e1ffc02581d70c8218f40c689c70b0616144d1807f00ae2bc20c1c1db03aa02ac0bb81470ffe04b6143812d031906060ea80ab02ee051c18788790396075c0c0853b095212bc25a89bb136a06242e88945016a0dfc1ef85bb184d06060ea80ab02ee051c43c804b0ae2075c0c082cb05ae0b3c4bf818912e6174c05a85bd031630b461384ad0f4e1ed4316851f0bb226ea0c0c1db03aa02ac0bb81470ffe0c3c43c85590396075c2ae862521aa0d842f5869b05d6266c0c08185030e1104280818309fa24a409989b50036437a0c3c0ab02ee012c2b8855d06f6061c2d485750319061e04081d5015605dc0a3854b0aba10d422289aa830b072c0bb830f21aa06041bf87b30c4a19940ed81d50156051c3ff804b0ae2152c0eb8369030e02dc29b805500ae255449485890316186c2f8835c8303076c0ea80ab02ee051c3ff830f009615c40eb845508b624a40c685830b0e)) (q (ReplayFast.packedGroup 6 0x245627383e6922716e47cf490d8462241e00b83f902fe1e041c94905815e2912278c4f10725240e2da8fa891db23b476348fb845a23c612e8a008f63081c12d87b091db033471e48eb8cba0552471c2f5200d237612e822291b30af482848d19cfa032c71d48cf876a049c104802a919b08240fc48a189a640ea2efc8a10bbd16be1f685ae91870f5481983f08cf319e41ea48c1885a41ea45ece81019638fa45bce81019e3b22450c0cd0196397244ec42d0a192086103882090f339d40678ebe90e33a140678ecc86d70dac1d04869885a40da05ac5a70169218676480cd1c7d215e75880cf1cc9214e1f58378902f205c73c484d9d1a032c72548499cde032c71748479c5e033475d48399d3e032c72948379db6033472948358a3a190a419ce5101963a6a3f1c22d0fc520c671380cb1cc9206e1d783f0903303347134817819638d2409c5f3085a1ccc1e9480d8e662892405c3f9209a2d4c1c948018b723fa2350c0130d411ffe2dc8f188feb08bc03247ef845e08823f6ce83019639023c0c78100c91fae008822b05ea0a945fa47e9802208ac81347e7802208ac3f1c65b204e0a7636d829d04411f7e2db8ea48fbb1f7406680cb1cbd1f7670d80cf1c41071629a81c48fb7182c10386c90d7a1aaa0d7c207035d1ece10387b1975a29123d0c25303111e7e1d78a5e8f2f0fac3d6478b87f21eb23bac3af08691a2e1d4868a8ed70fe40ad47579e6208c46ab4755897212f4477474ba14a0e8a263c003098e0fa23a0c43304c217a237ec01910351b0e00c80171c451ade2198b6f021e4342359c43304ba29ba357c4e707d11aae00a82a503d51a962db8ffe8d470bd450b458587621612350c3af0f3914fe1f5853e8d3b0bd41168bf48d373bfc34bc5b71e4d1a2e05380388cd73e542db8fd48cc73ed42db8ff88c8b00642054629802a0d76152835c8303000c0c0412b875e1c9c38d83a3157e04aa312c22d0c3b196c36d87528c37097421981108c3308b43a944b7884212da30bc015054a1d52305c2bd0f2517fe05e80348bf3000c3d68abf013101de05e80768bef405c1d045f59c4a032c73045df9c32033c70f45d9845a174e17a82208b5f0ebc2d745d188f6130a2dec0170b7711ec3d645af802e1e722c0c5811d5516a676780cf1d11167e74280cb1c85167673480cb1c55165674480cb1c8d162672280cb1d0d16165168b128b070ebc6714581819e39822b1c1ff006915861d8800d144d155e1d18adb0f2915462dc8dec8a8300dc01a83a903fe1e2a1abc3570afd14fe21084da865737c40b0c5b71c2901d6001816100f601e419580748a7b16d42dc8df88a7716e46e1451b890e146a29bc5b91df50586001817502c201e228dc3bf072d133605e800302ea133456a451988f6297a27fc0bd09fd145e1d883a28a230ed4513450d89a641ea284c24907bd14061da86de89ff23bc0a4c149007113de2a1854f087904f609e8034898f000c26344f58be60ec43ba44f194f21c5226dc3af145a04aa26cc3b105f102d62d080b5148913362848078898f02f4241852f013d130e3ad80668907000c24144c18b4e15fc32d8776896f094c82244b58f0a43421d0c499074d025e04b83a08967096c50043f5875e06061fa8180895b1d6c0b14483817a411404f834d03891206269870907da11664958714888f134c3a08476830306043ce4435812e0fc2205c3af0eb604ac200c3eb07ca0fd62108a2687e312641d2413f88f612641d78017220d01d60cb80750a1205d209ec13d027e130401c43e3896e124a1efc07700f60f0e289819686ff1564250436188ba10621afc3af0dbd0d76116902686b3075c0ed807686af195c36043538a9201f21a2c3af144d0d0e1d8879c866b059419a4337868a0e02141c40105050cd6191819686671c6c1c843199b7236fc2158db6862f07640eb80f28623118c222430f89a60f52186c25b14890bae17d900685d3096c6f242e58a0a142c1f342e189a6412a075c019075e2914075839085af0e7c1eb42cf87d6019a141c40b0abd09e6276801c84df0ea43ce4133895e04ca074c1d301d1099e00786c284a3073454e402d808200b211cc019170908de1858ac8836f2cec1f241b1863a06c208bc45d022d02de14380b6835f004460841a9880a2f920d3c0cb0009063631e82388317010c1f14189845e087a0c3c503095906161728ac483071444261418187d60f920b1c00d07760e420a5c005006e0334067814985c204fa096c32d0a1a1542095c3af152d045e22f839881b710cc1308068816f116c05b8279025502d607786cc816709140f840ab83ee04c416086f30d29012e1fe839908be0f9200ec1d503ae02ac09680b5022e00740a6814b187e012c28b85db1195012e0558117003a052c0a681d503ae012c19981af1175012e0ea81d7015602cc08b801d029607640a6885905ae12d40ed87d50c7e012c2b88559039615740a4816312aa0c3406d84f509e613c446988c51192160c46780e90ac243ec46140db8f6615c40ea81cb03ae150430d80db11a5058e0eb81db03aa1f540e581630a82115422d88c50b0e233a0b1c1d503ae06020a4c0b30156045c00e814b03aa07640eb814d10b20b5c0ed87d50c7e012c0e5816312aa05240c0c4f509e6234c2c488c4829302ac0eb81d5022e00740a681cb0166) (ReplayFast.packedGroup 6 0xf3c23d80d3120e1c2400183831df63e9454e8b910546099c6b5470981ce16e453c847b002e3d843ad8391075e3d9a2fccfbd0bcb0ebc0c0413f8ade167c1d7813e8adf34bc0658d38879f39fc0658e3c8717187c2c6413f80260602073c13f002e039c2dc88ed003226d45358adb1496206c3908727202a41a44dd8918827f0e2c3ba80e7079e11ec09f43cf8b722b6a09fc38b027e16e41e78fac8717039c2dc8f371f463e9c09f8f9f07163bec4c58f60871723b423d89070bca0e4c38483eb1f4a187c2c8822507161eca09fc5b901ce241c00185f90e760ebc09f881b17661c7423c87110c8e056c1f589150e7a26d42b78e1e8e7b039c09f85b9149629ac40d872720d2291412d89188e7716e407380fb15b6034c23d80d10bf2241c00186af176224522fcc9070b72039c476847b00063b1c3cb89148bcb1c4c3658a450717096c7b0438987e20c3e819830e81cf282c0a285f90e7a0e241c583f10e421b6418780190b7203ec0738efd1f623ce44e380d081cf0e241f88721202a1c743b98647071611e407d89070032004c2dc80d101ce2a5c4178f050bca420c159873a905f1cfc4179083056608942e5821f0c3e096c79f4a978b722f2c78040e781a23d9c7b5873f01ce3da2417cd4f17223c0a39fc5a7105e15a239ec73d0b7217e45058435075e0e141708fac8e7b1cf45058435141603ec0a280d10b720ebc7808bcb1ecd1cf65058435120e16e450583af1f7e3cf47b384b3152e08ac5d645e59aea2e447e1456f856617240f985e50add17e65058499155e1cf42fc814517922f1239ec4d308ee1cf439f90170db20e941c3830e9793004c2dc849901f6000c0688bc917960ebc40d871d0e461c4482a838d08ee0fac26283e71e72271c7d84bcb8b723cf44e28fbe9793126448380031dce3bf47808d4f1e0a2e441d7881b04b63c0c38e85a70e22044455f838c978b16e45058bc506d63daa5e2c49900063d9c1d7881b0e3a1c8c3889055071a11dc1f584c507ce3d8a557ca0b1766126422385f900062abc04c87ad08420fac1f28f511fe6262c78d4bc18b723d9a5d9c3af220a206a557ca0b0932111c2dc800301321eb421083eb07ca3d8a2fcca0b0932006422389070bf22ecc2f984350ca61d141d7901508ee13147f98f51152a26145578ff09767282c2fc85b9093200642238f6297630fac210839322060e822fcc4990bf12eb67de8b911ae117e600c85f8941716e45058f36973318d43044af395e615d2505c14501f62e6400c85b91df63d847d3825b14152e662dc8fa31ec2196c3688fa71316096c5228efa972328dc2068a238c3e162c2c8829308c1281630f859093c7096c0fc85650b41241e48385b513c616e450243cf893217cc04c87ad0e8a0f3c23b49e3920e16d42dc89e31f5204fc7e04a0f9d8e033c73f4907941e241c23d80170b6a16e45c685f30e362e441c84a0f901616d40a285b9173200645118f43141e096c7e34b998b6a16e45c6843517230ebc7e04b8d8b6a16e47d44b85802617ca5b4c0cb000602f426682830876070c04f4b6585ce415a286c42b0a190dae269842b06d52d7e30f858a96a708ac2594b4383be037a59dd0430b612c1e11283eb0b212bd6122908295e7153c56a4af189a60f5a073c003002600646b080e71ddd0d4e06b840d048a0d4c5bb40c7852a031a56dce43019a3b32564c61d0cb6089436881f103fe1e1a54ec61f1539039e1228b77081a039a562c2591c252b064c68f24953b172c2e282e515392af6112858e957702bc8284ab7815e1da2559c61f0b952abe1738bec954f13ac00e4aa58b6e3fba551c5b719352a864c68d14953f067c0aa43078b6e345a073c0e700f909e61b4855306e20c1c13c4a9d8976124a54bc22d09651b1e36381e886af0d5c0f4482f905e15ea54ac25b12552a4617d868894f339d40658e3094e30adc09048eb833e23ac1844a6f8026196a535ce47019a3b3a52fc5b51e851bd600b86f4949738ac0668eb8948f16d47d94a398b723ce2516c5a71575288e2dc8a218b6a3c1a50ec5b90b6a3f1a509c6310372044e08987c0940b3a2c0678ed0920f16e42da8a04901716e42da8f6c8deb202c37a8906941f03ec505c0d113870acc4e19082940b39240658e8a93c739240668ed09393004c3c549c79ec62716159908304b6270e0f9822503fe42124ddc25b043e1d3c0fc49b59d56033471249ab9cae032c75149a39e4a263477b499b84b641b4559499585ea2612096c5c9025a17124c9cf8b0b6e3d92310c5c90b8a188424949918b6e396a4c7c2b103e920be308882e8d4b1a947dc498d85ea0af4807498b84b612cc2d882250d962abc0f8409b84b60af404d85a09313096c058c2bd0161261e1c787130e2a192c32b8aba930b41b4803497f8b7238f24bace95019639324b9ce95019e3b5a4b8c5b91fb11cd626983ed2061058e23d81630e6a1c6a4b5c207123d25a675180cf1dbd258681486aa92ab0bd48369076928b1e0c8684943819a3b5a4a0c0131aa517a612c85e8927300341dd879c926b196c12e9018925f42342bf492b845a087a47dcf5711f63d62429c22510a524a67db822d0e091afe35f8794924b10bc7f1491f815e1e1a3aec75d152d247614f8bf487730ee423e83909237139c06b49199d7e0334718414b829600e248bc2591489))) (q (q (ReplayFast.packedGroup 6 0x924123841717fe002c1ec822507d60dc41bd8249048e105c6338c2f0be6196c39986db08851c161818aa68dff094c05845bb980616e45fd43db97a231d21ecc383044a0fac0ea81d706e215742a9836900de106c2dd88b707b20f6c00e86ff02e60c0a37fc01d05ce0ddc0ed81d506e20dec1b48075120e03343828b19140e30ec37f865b17121b6c04e82530435241e00e837106d20c0a45bc5bb06e20dec037822507d60ddc0ed81d506d222dc0018075013e2c645c486ff140d233e59e8b41165a2cc417a88ea916f01bc2a9855d070622dc20d466183b6075433048b786e20da40028a7307ba21c6181801c905f005c0098b2880df01bc2ddc3830ab2076c2ae81d904230f0401b406f842201bc11283eb0b75207e00e837106d20c122ddc7f70b760c5c03a882f187516ee382881f0b7520be60e8b89163231d412c8b131486087a40fc81f183a18745c4481f8be6194c38d901515da0ddc1b8837b06d22d843a98b9c8b770ddc1b8837b06d230ec2dd8ba2862f0acc18b47f783b607541bd83690f3f09a404e421da0da08723b0cb11163a0ec463b4705801a005c580466192c6198440f80890fed19860ed81d50cc1084610883eb06e20dec124840d0f3d110e1ea8221098a0b9c00e402d8ab2152c0ea83710aba0da400e802d060508462a9855d07060f3420d806f083209141f581db03aa0dec1b48269013a08941bb837b0e0a20bc10884428e0b2fdc60482ad16d5110e2a5855d079a110c1bd836904d20ddc1b88705188a2c248558b71085e098410289d48e0b1d841568b23184a1c1482c87528ec32e5c57f8b6d04b61d84382482f844a15023a3c74718f62dfc1568c328e8f0ddc0ea837106f60da40ec881b188a42ac5b88bb5085e09843a3888901fe259240dc7c1172e2db412d842b0efd1f0621682ad0efe0964612479f844a30043cf854183b607642a0479f962a300460b8b9b07763202246c137091203d2243c487091a157a3ccc2e30ed70a3c10a475b87de40c23a2c39d07811cf66ea8ddd0856374a318c1ef0b950996132867d0f7a18c221bc39f086d071e021800482b305640e3415189a6054239dc20d03e11cd61478a288e3f010c0d3471780320d1219bc00f0b610b6616c83368e13096c0fc46fb8c3e2fb4304852d0a0a13aa37ac92f043d135626a8eb51d62134475744d59e3e135c26a8f18838b02740e280a08a1f1bec3e041978a1e065a11cc0170cda081411c802a81bb049c00480dc8d8f10ac05b46af8e3e1722346c3ef07a911ae235858a8cab3ca42dc8f2e8bf3063c0b945e78b723ca22f2cf7504c23caa2cec25904ba3d622b7c25904c23daa2b4c22b0c3908d617382348acf067404744f1856607ca266c009119d125e009876a826713f409940e98c8203a2128c63b04a112060048b0e836318f40d8432d8092245218dc0490d5d0c4605e803885af18f42b342d585ce06740bd423589ce1b4a0c0c28f065a093209fc321060503ae30f860681cf081c36340e5a0521c1203ac07501ce16e42ef847b002e283c07288b710e20ebc1c88713202e16a421583a281cb16e40738075141e177c00b85e510e101d60c080e500ea04fc2dc8235002e11ec39a881b01d508d60728075027e16e407388bd07da228439587290b2a1cec2cf864b0ee61a341d78a2c830316e4073818108f629e20c0c13f0302005c03a87350b723d8a0c0c5b901ce29e2072c075027e16e407383cf09023e7a03ac13f0b72241c16b847b01ca060400b80750f3e1c5a03ac0170f3e005c06981451e0201d44868d708303039c2dc80e505ae11ec00b80d3027e051473f8c4f1e6e3e9c7d185a702c633ec0c08efb0dea2b246b58ded099a2da41f58ac30752261a0c0c22d152a081c32a40e58b723dac7b382d7002e241c2dc813f08f63d841d783910e361a4438a86570e26192c80b85f10006169c3ca856905aa1e2c17c83a50842125c1f285e707d61e64278857b218209f4072831b168608d203ac00303021eb41d883eb1a020f941f38075099a138418842d7827e16e40738003079e16542ce859f075e29e412d873d021e10841f283eb05ae0e3423883a50e3a191c3b98a2c85af1c4c38a86cb202a26ea087d0d1021e0e8a09fc7450bf204fc38485b90ade005c40d875b08f6134c16b481b9e7216264c58fb08adf1d142fc813f0b72039c48385890e76004c006861f0ade0914059908315b20834663474581ce16e434685f9027e1d1423d873a8e8b039c2dc8709027e17e434680eb09a61d6c16bc3910be61d1439982d708ed03ae79c8efd1f62096c0758fac8e7722f426985f30e6640142ca468d8032005c2fa45f98bf2039c2dc83cf08f6005c09f89071f3e3e94269861f20620fac1f78591048a35aa2fcc90701ce16e41e7847b002e034c09f81451df63e7c7d28fa709a6187c81883eb07de3cdc7d1858b0b2235ac4b58163052637b45798cfa827f1c242dc80e70bf21a3409f80170bca1c5e79e898b1f7d04fe2c4813f06a7000c1a9468d920e1c242dc80e700060f3c23d801701a60e0c7d28f371f4e187c5c88a9d04b635ac151904d0d1a196480a8717043e2c1c1c945f981ce16e439d873d002e17e440d85e51e01206e23d801701a6241c38485b900060e0c0c083af175a099c3bac2a315391cf62fa80190bca167a39dc0e70b72) (ReplayFast.packedGroup 6 0x18e00c81ea804b178401280cf02e2051c6268c51015a30ac0ed81d70aba13a40318115218e2d04168835917d20dec30f8ad886b313141ea872b0c9607c40ed839909da31641178359101d13b61d481ff0b1e16942b68c5480c70094067817109d2178462880ad185617845fd81db03ae431c5a0801104560b4426285e103b607541ea87290e6619cc32f8063043e094c3828359898a0f54399865f043e07545ba8ab9010e25642d5895a85a30fac1f9881082e3139c13c41478bc20094067814716820e0c61584c503b607542ae855303b202b4628841b07de0f54397905502d2011408e8b75092a05c45fd822b20ca1504585417198a60c5c5d2847b08ed05a62a9855d028e0e0c20d8c51015a2d0461584c503aa075c0b884e905ce1814168859118b1051e020803480df0fac81840258bc2076c0eb8661004a010c1558c4d006b076c0eb835900de01e2012c5e118a607540ec8b41004a313403a8013189e00d458583b10dbe125408e40358bc2313c6298075006a303a012c5e11682152c2a984ed0cc230ac0128225045e31642028a04804b17840128bfb168219841b8855d06f6051c12684050c3e15d42c5414783ea19842f08bd503b607541bd836905662e940bf8147008e1e7a0a3c1d503ae22e40ed87d716ea05a404188e0804b17845a0837106d20c0c0eb837b03b207741238025019642d2012c1dd0bc22f542ac81db03ae15740ec8ba502fe1f5c42d8907161600941e481469023281462c414783aa075c5068957028e2392404c0ad00fd201e1b8836900920c0a3e0c0150131036e2028398806b076c0ea81d90236047401a82b7092a036a182c30500ea2f6c17a8c2e860b2f8c17a8c3a84f309e40ea81d706e20da42748305009205c213cc54b04f117860ed81d503b216e43e08b19101200d401b81ff0752201c09082b718ea30740658bab0006076c0eb81fb0bc21b4464b800f002e1c945a78c6907460aac2158c7e900f16e43e08b1918ea325c24a81db03b200dc1d48c1d100e0e9414f8721202a401c61d480983aa076408d811d056e125460e8c75100f076c0ec8035006e07fc1d482cc8f8316e420e8c7501962eac00480030bc3325c0ed81d5183a17845c48bb7013a108412987c08bc3178421987c1900e16c22f0c261192d10760ea81d90236178408e43e18aa6157420e80ad03b60fcc1e987330f8208bc4078ab907c11f065d0800f0be51d1e1f982591531110e0ed81d508861d1c3e0805f0fe6022440447c183b607540eb87d901121f523a3c1d503ae016404280571171110e1b980570f810dce0ed81d71022017c3f042118b4e1bd206ac0d514ea03fc4bb40d5820203f44cc40ad8e8e000c056831701a9036e1bb81db06f607640ff8215175e0b3206ac747044a110c00181d503b2035408e80db092a305c6058c25182a1ae41088a3a81ab076c0ea854b0aba10f41bd836904d2028c221892f116e03541b9825904ba30921b9c1db03aa076410f88891046259436b901707460e9c1d4802501fe00dc58240d586f60da413481d703b231ec1b98ba711ea222406a88f0925f257c638892f18f5257e2168433191122de1bd836904d2152c2ae843d03aa075c0ec8c37188a30cc5da8ba1085a084447a888912ca035440fc0ff0131036e0ea81d90236047415b8495103e311406d8c32903f1d4c40ed00b0ed1110e0ed81d50a96157421e837b06d209a40518b6d172e110c5b8481b819e05ca403c1d503b2405c36583a703fa125453847c183aa075c47a8083118d1d9e1d48a268e8f02b42a5837703b6075c1b8855d06f60da40ec843d04d22edc3a382450ece30dc62290ab18662dc459e892f04c223d441180a900ae2c245d78a688ecf02b43a382450a96157421e8bb706f60da4134822503b6075c3b387c1100e31ec6128b9716b210b412c881a900f1f041bd836904d2076c0eb892f100e2db4592825b103723d402b8822900f0dec1b4826903b6075c0ec8211043e23d444488230dae015c80b86cb16722d1c0fc8aad15f51d9e2a5855d087a1d9c64447478e8e00123e0c81b16fe0ab463d474786e20dec12681db03ae01e41f5854b0aba10f45db836904d208943e08c3707961d1a3e0c80718f632243e08b96900f152c2ae843d0ece0ab440d8b7e8ecf07540eb81d918e2305c5c1843304c2187447a888912ca1d9c06a80fd1752069c5dd470f945e2074042895e8e0f2e242dc8b748e0b011404e46c7857a1d9a274c54b0aa613a440f466186d2152c1b885530e09158e5b88b6d16ea2d9c4c68b6288872d8412d821f0dae1b2c36d81db03b21c3c384856315fd00b6001854b0aa6010401643cb8a960dc42a98369019e1c12108c37706e20dec1b483ca815b0dc41bd8249048e08440c8890701590f2e12e82612155085e0cf81d5178e25e2108c8b708860dec1b88247009a0924112855903b6075c2ae81d900f200fc10881690ae215642a5837703b615741bd821707961d8421f866116d62bfc5c18b8f16fe1c1c10588070d8e2792497c42b085e2dfa016c4eb0059184e309821e922b09643d948b788860dec1b88247044a30bc5ec803f16f22ffc1bb81db06f6076448a800b116e2c3248ac61d182524361738a1688870f641bd83710492091c20b8443161a241e1bb81db06f6076445bc2130069110e1ec837b06e2)) (q (ReplayFast.packedGroup 6 0xdc41bd805f00920cb425083db00aa0934563842100b202b44d088cb00ae1ff202cc02d07320ea40ed81d900b202b404b87d2815b178424c880e812f075c0ec886700ae227a02cc04f0bc203fc04b405587b6013c2f081a100aa021440f805880bf00942ac854b0aba02b421f81a10502021425080558bc2068402a80ff03b6075c168405583b6076402a805f02d10b160f5804503b6075404f8421009e01c42f0405980aa016440e428183ae208c1b9805900ae23a213fc1eb008a1fda13cc7d715d5093e549890a846710b41e94217880a162a0f5c661004a0ddc1b482c50bc215642a5855d06f609a412784a104f207ac2228233042e10cc64b85b918b909e60ed81d5008e0272127c5e1189e30cc63d8c15131a2f720f5c02503d508ce1bd836904d200941bb82c50bc22d9c5e68bd510220af41ac41eb8ac62e5a027c02d03ae076c0278053855602b48638704809f014c01a85e1004a15642a5837703b607540eb836903b20b1425081eb046603fc42f804f0f9508ce0ed81d71216013c41541eb8bc2076c0ea81d703b2040c549804f049d018681e8a2480a7014c030800f03d501860f585e1004a15642a584a100c20c14555802c83d70da41bb837106f6281c2f080250ab2152c2508b47093209e2029c23306ee0dc41bd836904fe07ac016800f00a60e542f08281060b2e9c24c8baa8503075c0ec82b301f1014e0ed81d503ae0a043ea805311890a060ed81d500b6013c3fc427f806a0dfc03042798bc200941bb81d506d22d041628b39057a25f2119c5bb002200d20f5cbe1140d04a606690ec80c3076c0ea81d70ffa013c4654035968216e45a7402d805a018409483d90aba154c01a864d083d00d60168061081a04a41ec80350032004c4179083166900d6030812907d61e74094855d0ab20f046238760805b018409485530aba106c0168034839707fc843405f80be1f1a0b4c1db03ae076402a885b00b21f0a030c06102531814626406180c20064009812902d220bc59a80ad210505a60ed81d7101104a603080130032005c0f58281166a0184009837706e20dec1b482810fca0c5a030c2790bc20dc41bd836900c20cb4094804d02d2072c0cf865303421a7c1238303003a131454f881502fe07ac18b83050a81072e13c8061065a0da41b8837706f608ca0b4c06102d2011c383416980c20f94210816918ea17cc39383a3075e323a0b4c5e10b7205a424c8c4e82d301841f2842101322f42094c27900c204a42f0837706e20dec1b48169164a210c5a3842100e2281a0b4c32d004a05a400e880707cd05a626288ce82530184021803480c3076c0eb8061025205a44048b3082d305a4094827906ee076c0eb837106f60da4056807f16922ca4503889b11c105a609481db03ae076406680ad00fe2d2407a847903b6075c03f8279140a27845aa412980c20dc41b481cb0be61ccc0b48bdf02520f520b4c169019a072c0eb81d916a21eb20e5c0ad04f20fbc1fc8a05190905a613c816907de0fe464280ad140905a6030827903b607540e580ad0be6194c399901502d22f3c5ef83d3140a10845f587a1014505a60ea81d7008a09fc03a85b902d205ca13fcbb708420f4c63f41a183421fca02ac1d703b2015443141eb975616e45d241cb84f2072c13f8ba9015a2e842f9873303d509fe13c81cb015a28140568653202a0004339827f186e3214117821f109e020c3f9427f815a17cc399827f188207ae1e983d5084213140f5801d04a60b9c83c427f809a226c1f0842d18e908ce3338bd483972e0c05681cb16e101560ed81d9110e01543e641cb8be61ccc1ea8a05098a2e4c00e822f1219068e1128a048343076c0ea81d70342231402a87f88343076c0ea81d700be01643ea4061883a2e14399827903aa075c0568a0500c2420c0d08c3718822fdc1f7823112ba0f520d0d083170a1ccc0ea81d703420fbc34684d312ba08ac60141a183ae07646428c0113922e043f44061815a075c03081a1175232140bf83f9045e239a0d0cb850e6605141b883690d1a04a6262887080c302b42f080010ce62e1439981d50396075c0ec8af7186e2e8462083ef02fe272447388c500c2218c23e847f07a609fc11981a30342113c094441d83b6075c20e80ad116e01fc5a48653202a088c12985f30e66076c0eb807f04f2075445c8b250146108456b88e1940a2d5245cc5e111d6134c5a7441d85ce107400e48b783b6075c4048b3c908b13448254843808e2eda3f9c1db03aa075c4ac88b900ae1fca411c1db03ae210c50d8055124d20760eb81d910b6015c443481ba0b61d4a40ac19f141120465e7825b17dd203e5518c528fcb01d450347d78b6e16e464d428183b6075c140427984f215043eb8c6f0b6a31a23ebc075154515062a08c4c8f3f08bc351476785ea1aca39cc4210ecd1c3e17a821a8e0b076c0eb82ab0cc11be600780b08bc300942f08bb88ccf16e439c46058b7231a22f0c5b917790dfe012854b06fd16ae5be80288a8301d4629441d8a96154c0a284ea879710bc5784025804a0f2c20e44ed8012262a274c9d913e202244a94025804a00740ea81d706e20da418188071035110e37c82be86b3076c0ea870e85a31f9440a805f108907ae0ed81d503ae110c33381eb1406015447941eb8106021c4cf4171802e17ca0a3c81d20ed) (ReplayFast.packedGroup 6 0x18e40da85e108ae13f42af835b0c6d212e425852110be040c19d81b50d6a1a4c33787bf0c0a27dc1608a5890bf24240c68a84909723240c689b88c7318f427d8638904b0c0c1b3813e900f15342aa841a88d70a4c2ba43c18782119423547cf8b7235a23e4c5b91d891f161928245056918e631c91010c2904be251812e8a5f187c14980c91732015225fc61f0c1203ac283852f02d613aa1e0c4bf07811ab62dc8dce88cf0d0423389a701062922233c085010e259a1a0c84b0682209218fc6ad0f9e1f1404487c8849f36ac6d88da31b5213646d24101849e217c081810110b10c0e502880701d6141c470861f0b1a119c02c8ab309ca182418f83028bc324c44a588d311fe243c19e85e091d316e473e48078c3e201a473cfa11e263f7c72687db1e9523962e786088a3b036407f444b92f225dc4c0851d089618f428148e18c3e17b42e147d185921f42467c4fd09f624f2181c3030ae9231631980ea86070d9c18148b9877e0e6c25e80368e8b34741178dc88353101456381a903230e741cc845f003903c60c8841716ee091405983bd077e1d14018807f064e03c40cb48b784ba1f0a44fc5b9166d0d4e02183530009221e1d8842b144d22062dc8e6e8f5339bc2dc8e688d871b0c3d48ee890ff012c0ea839c90e300fc05e81c490db0ebc3ca44e389c6062a433c78720161df2431c70910b7402c82940db80121442016c43301b610141d4802d1699214630f8399140a014c2c5484384c210b42d387c30dc6171a417c5b51add17ee36b806b0bf6168a415c135006d209e12e877d104e43421dbc3ab076e3f7a07fc0ff020225ea414cf0b0b6a3c42411c5b91f9d207e7d4881d8b6a3e8219fc33f0bc110fe40e843f07760ec478a481d99b63c341048ee88fa318ec4a443858a3a147c4f942a988a212ac27c8385055211021a0c8510ff61f44414834101fa178240ac205040e33d2408cef90b723c2a097c0d9025d09960fb8264901f147c4f7480985362472403c5cf0b851ff61fe80588e1729b45ad905d08be1c2a012c025008e075421c8ac68f330acc84184f10f32172203cc079159a01ea209c245082628123fcc45f08da027a3fbc43907c9046e09a811a8fe70fc43f2c3a9155505460e781cd02a11f5e6628cbb1972263465f47d3857a0bd480f47cd8b7233623e5c2f520d51f1e2dc8cf28f8710cc08745bf8b7e07d205fc03f017d0c2e1858017001a16e466347a18f42005c009800d19611e863d08cc9000e34c23d0c00f001232d23c6c30b1a120024725430b802e003466542cb8e4a40f43724123833a1254091423786160a6411b866905f904be1658101025d0ca602a81a1065207d20ecc31f03b11d86295845d00b11d761ca8ad48e1707541ca84e107cd0c8e1f7875c82f705ec0b9832303351b763be84330db91c1e06b8a370a56103406d8117073a12e486d80588307060c2e546718ce200aa0e4c173039205e2382c3ed14d11c0e21583ed1469018e10380628d7f0fac19646678e4a41bc1d18abf071d19361d7864c8cc3056c1c7864d8776342a060c0c100f106560ca80f48c5f429c6fe46058a3e18b2160c2c903ee0b021aac1d109fa03641aa45e18a4e02242cd8a128ae711342b945bb867614940dc459d8b6a16e4768459385c6015218ac31d0629140e0e785030c5e061a1c2c4ab070a42f2168c2d11a823aa41178eb2894f149425341c986920722234c469009d160e2c185931102040c43f459381fa03fc4ee458392a221b4080894c886f147421b45638c821c0a2afc52102062e5205cc45b017115762af855d1ef608c46b1455f9e2e35441178ef28abb08b41158d808ab3375c2ce8f2e8aa70c7c1a380548a97169c1ab45418b4e1e542bf86570ed914ce5638bf9012e036a105c20b0d7e1c2a26cc42b04b641aa250ccd90b723382243ccf9075e33ea227c20719d20ebc675443f99ba160c66d441d99f233ec1d78d0087c32c8417bc3b507763e42177c97f1c99044e177852705ea0bdc0da81130c590f6e1158011140102de12c825b016d07b600c878d03d90f664b88f9e870313741f3437f8b7238d21bdc6db0d1e054a190c32106060d9c12343778456357a1b9cd5d06e316e46ac43698b7235c21acc5b91e7d0c5e77683058b723b9a17fc5b91ded0b662dc8f6885a30b44118822b1d850b466a6822d1a890b1677b82838b723bba140c5b91a9d09fe2dc8d6081730a1c05c411d8376047213cc0cb026a0472120c2590f1d028600180a083d7419c0fc41db801a136200ec01d090d076600e82d883af007414141d5803a30120dbc01d0481068600e8b5682d300740db40c9803a0bfa056c01d0b25025e00e899680bf00742994059803a157a02ac01d0701014e1498b26809f01cc0644035847a0a5c0f8402d81de4054219825d181a087c2d28abc804b011c0d4401d805a075c0ed805307b617840128499003a013c2dc8c5116e60b145ba4025804a0fac1ed801d009e17cc3998c7f144a325a00ec1eb006a0b9c00e84e704f100d60168025080a013c32d86db006a015401a83db005a0094202804f0bc217cc393865b0db607ac02c831b08420e8202cc5b518921fbc654405599261fbc61d402584fe1c1c02785e1004a2d1c5a7849900aa2dcc5a4405583d60cb45ae402584fe07ac01680250ab2152c0ed81d503ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8942ba854f0a8e18d42ea860901d60b9c07187c5056a00e401e80ad0f4204840ff803d0146089407e831f010a022410480271cda399c36e8e7281133334667898b19a9021618f8089031a035406282ef075e021207ec0f504121f5c65e40f58d5a375a071c3250566091c51b84ea815b028c0ff803d024202b40b580c5063e37cc70b8dd91bce26346de40c5804e0352056ccd31b5e3a3c73d8ea71d2e0ec436e4089864a04042a48737180d00e601c8142810f0a142d640738c1a14b4304405f88ba1d8402f80ea809f07340e987f08047187c2c58ab306060c942e182df0bda02b404380550c6a182407583010a0e13ac559861f0b860b7c181858b0bda02b404390f9064a015431a8609060213bc07585070ec20d242a981d9065e15c42f885150a52008c062807301ea013c04480fb01c5022625185e1039e13f407e80ff139e299c57780890c82113425340ff8c7618b43dd87bf0cea1a4c3b1849d084e11340dc89ca81fb29fc56e8a510c5a143c160404f894613ec3d387b508ae1bcc3a6862d01fa013c0e68103037218e424e82c1084e294a027c63d11aa273402789b081fb18f45408911009e2a2a07ac32505be015419780f501f603f427d87a70f6a115c3168ad31382297404481b881fb296c4df8ae9067e2b4207ac32501c7061415980e32222091a039c32505be015419780f500e626cc5708adf150624cc0e6863d062a0a14164831d143d03d607a82c901fa18b449b8a5915ca2b8c18e82c10cde073c2b140fd8f721eec880866f058223dc0c38a5681eb2a1c4bd8a31067e29f2039c32505be015419780fb030a034c1598247009a01cc07a890903622a1207ac10305921fec46489b9136e0a1c35440c5818a27d44ed894f0206020a062c0c50c5a1ee43df91010d2613ec4fc89df12a613a44f881030b7503164fd89ff13e627f446f84a30c7a013e226850280472acc30f85c306060c9416f858b0bda02b404380550c6a03ac30483010a5214542a390f909de141c3b083490aa6076419785710be2013c0118083015618b44fd888513fe27cc4fe84a903a203f2055c7b90f7644040f384fb13f21784441812f13bd020e4fb894f13ae0cfc4f640238be2020c0e880ab0036009c01183c908d220f441d8841107e04fc1a040ab85a6031407a81310d2a1ed43168983015625ba07ac4a9095e26ca062c2d3018a03d452787bb03ce04c425484af159d03d61698ad314a62a0425480aa818b0b4c06280f5011206e435a81e70cde04c416084a9095e2a0a07ac90114ce2964532863d095e11341aa40c5949e0cfc3dd81e7026212a42578a548107020c42c885d10ca0cfc435408381fe020c44588ad067e21d2041c1cf09fa020c07a80c5094622c419f888c81ff073c45388a911122244452831d0b2e09dc3e840f5889a22cc19f888e818b18e412888b4810706d443b404f9566187c2e18303064a0b7c2c585ed015a021c02a863501d6182418085290a2a151c2a984ef0a0e1d841a481d9065e15c42f88101039e020c0278073018a006c859841b0102160c1c1808501ea04cc07f81b590fa21ec439813f889a0592099c8b1115e225444688a304f6166413240ff8206128c4488899112e03f6226863881eb224c455810310e90216169813301fe26cc07e8a8281070c0c55983250c3e170c16f80550c120c04277834903b2040407585070ec2154c17380a301060c7c07a86310166160c20d839b07060f2400d808481eb091c10984170b060f0401e80d5087e009c227816a81072acc30f85c305be18242a98303064a01541a480a3060213bc07584c503b20b9c1f5822501060acc1238213082e160c1e080f5007a03643448dc1102a373206ccdfb00ea382a041c0a302420b9c11287c50106366c3448d96815b0ffc204805909c22312043c30306ce187c2e185ed0b1602b420a840f00b218cc30480eb09ca04fa042c31f08ce0b4c0994083814606d4127831f08ce020c06c8087010906d60518101036a063418c873d02fe34b46938d2509b2347a0dac1b51146433c43941b58a3a03645674083863e119c06c88c70fc2020c47a4085917602143ec418d863e03642334087863e119c044808701b21f520b5cd0d19ea346466b86b3198502b630f85c3015a23920b2c4a30c7102b60b580ad06060a3c144823d047e187c2e185ed0b162acc19282df0ae217c42e785d70baa03ac1e0882509be05943b0814508360ad422480d3031a2b8455a8ae9119e12ac128418d839a063446d8923125a242c499893b11f224fc16484ab0a4a0cec2cc82d682d702b4181823f0c3e170c2f6858b0ae217c42e785d501d60f0441284df02d605943b0841b137a26a446589c1133226fc4d984490c82148c2558502815b187c2e188250b9e2acc18183250c3e170c16f823d056a034c0a28291051e0a2413985ed0b1615c42f880eb097e137c272816500b21d8405684490bae212c25181b5073e0d6c225833d0c0a1ee43de91010cfe13ec4ce896d135e200c043859b086d0e7e25181cd0a42040c31c8a7713be29fc5198a89105a2a3c1cf859b010615942b941b5894606d422581cd0a4218e453f8a33067e2a3a225c44b117d06d60da835b067a181428f84a30f721eec8808675093a13ec4ce839f135d13ee27d861486b7273c0c688d4836b128c0e685210676) (ReplayFast.packedGroup 6 0x8767ef820703723f2400c840d1fc20fac7f185a7083e0d5a06bc0d702ea2b2c7bb8d7d1c06096417a822b0022087206bc0d71afa004416b80471c063ddc32d825905ea08ac36d821a85af035c6be80110b0615cc7ef8207147a3a542b18fe101d6008c7ef83e91fc625ac701843b05ae176c2ee82dc8ac7004411885628b0700445fc8fe10462158c7ef457381ae35f400883eb1f923f7c1038a3d12ea05be15286ab02de1b1423c8677004640941188fe081af035c0dc8fe11f9200647ef841f0ac7081c2afc1e90d8240542ec8f76883f08b47bb405f80be107a2abc3f91665154e0058205123d143e008822b1229135e09b84a7894e3b7c2dc8ece894f135c2a9850f0aae16e42158ecd094e3b140c684651c3d105621584148aaf135c2a9812f0a1f3ac475d8edb0a1e3b4c1038ecb0aae0a34710455789222aac01183a90a623b722a9ced70a9f16e476345178922008a27dc41710a1129e767850f1d8d08e61d8851704721c72232c42b002a105683d84750131065611290528327105c1bc4137826e129a0c6c49115560e741d483eb212d04de2dc84fa80db2aac24880cb000a03dc1ce84650792153409b818d032a064c036429987da1052027c29917ae2f4c02745498736121427f4547876a14c621585568a5f126421587c08a5b17cc40645298032149e12d89048a4b16e475f4523875e066228fc207065d147600c832e8a2b169c1168356865f196c81586d1065d143e21587168a0f216c18644dd802628d201dc4dd02360bc4298803a8a07402c3c944fd840a02ba1e3c25b085613f42fe86010b460f1c1eb44fd8856096c26c85fb044513ee77085b71d9513ce1f786a083470fac0d144ef87520c4207cc3ef02ed02be057870880670acc8418aab006603e2275c4910f3103de09a81a7019612441ce86ef01ee0c9c03640f9892203e41ce44e9886609840f544dd90561d7c14a82db0425135e76c85b91d91050e5318022824f0024093814281274024215809289a309843e144c1875e1c1225fc4e109ba0e6c21fc3bf087d116600b8344871b10ac12d849c833306641d2847108ea11641c641998e3a1c8438886d9071a11cc1ea4149829200da036c51300da0662257c22b0022285a255c22d045635ca254c4d109ae3b2a253c59d1d95128e20b86b0893b0ed483e88cc891b38d400a8ef6890f16cc1cc4439890a417203cc04300f10ad621c82b488df0b4c811446d813a14d421e42e98ab209841744469808614ca224c5a70891119e2d3825b05c9115e0ce878e889f113c6c4822b1e45113e117835b1aa5113614786f0889708b48434449919a290419f443f877a0162108c25b042110de20187fc884f011c3fb441b881e0ef41cc44158e661c6c1ea847320411026512903320110ffe24c8868878316e42da8f9c87731b44466439f8026005c6994385803225021bdcffd0b6e3eda1adc231045a35921acc22f0ba50d5620483ff00b10d3e0bf80130f020e3a1a4c5b91b650d0e00c800d19c10d067af8deb04b23cd219fc2090ad904066788cbf04b2339a07fc1011a3e03fc6e0433d86b23d5a072c00b01c90cd615287e886631014012839c85bb12f408f41598c461712079c28f0b2502463ff8efc807704d4415803b052a0244109836505ba0564079432f853607ea192c22d0f26402c110415f8866057c46e431f89e61eba18cc26111b20c5684d8a3e81cb08ac072430384560882180c3eb09810b3e2e5859108f20b3a0e2c36703890bde15e8ab685df096459d42e5845e1bd216fc3f302fe003c3fa42d797e20f9c204805885a7000c82e8b5b14da0b0617284b9056b10ec02c42a184121c220e2c29503890a4e2dc8f7685230054482428d840e00544b042878b723dc2142c5b91fa509ee1e390d084ef08ac4104273819a3b4a132c22d104d093e217882684970c348058a9481bb1e6c32c80dc81f303dc07c80cd09dd091e104878681ab091c06a8dd0848f179412c825d1e8d08de23c802283cf34a41158dc683b30a2414683de83a71bec01141cf89121aba0dcc0430e1506d6006834283630bdc243418d819612320c5c527149d0476067811c830f0cf43024185802e0ee20b2c417048a05945bb416b85ea0a82063c24b051e1eda018c46d0062031a0b3c259085a07e485083d282cb0e742e0859082870ed410486710ea104fe2dc8f5e8267059c0c541318b723cd2097c5b91d5504861f9884482070bd41bd822282031d1407f822d1a5503fe11582311bd103f617a907881db08c41158f8e81ab035470040e3857a051a06ac25b1bc103162dc8f24815b0d3413440ab8046107a051cd67045a364a044c5b91fd902162168a268107081c02bc22b10c5014e2dc8d12809f0cc411b40398b72384a013c0ed18320db44d640238606008c149846115660c0c01182930c3e170c16f832500aa02240ec83490072009c237857480730c0c0298022804f187c5598303064a170c16f8023052601540428027014602241a580eb065e14bc2c382250ae217c42ba854f0892151c87c804f0baa038c3e283350072160c0908083015602b402b80c50c5618b42cd880e818b27ec4ff838502c9015e4e988d700ae2012056cd3f1a6e346c4338d348113187c5cc4085869e0d1c304402783fe0c0c0118587072e2acc192861f0b860b7c14980550a5e)) (q (ReplayFast.packedGroup 6 0x75a0d4c04308760ad40eb838081c7018c012801d0936109c021814501c60064005807905ea06a46fe8cc1034e009a0d4c043028e0af426384b70352081c225839680f33dc403c8cf301f6009a071c0e301ff147c70740e38be6109c07180ff0a5201e2071c04302563e1407184b6884f109c00c80150ac6392a213c43f02ea010c32d86db084e0bbc2ec82071fea11a47e7443f9c6a0a347c244278be6109c09582f5126a3fda0bacd9d051a383a02cc0151c81009e021840714da06a40ba83810a36138421f805908c6009a294c043098e06a425b80c7072d131e38f8e8c896f1c7c74f449b80c6009400e849b0ac63e5207fc65b0da203fc2f48259084229145368fce8937010c00c85f302563ed220ecd13083a332a213ce351f0a10760b8812a872f1c7c75040ff9bca1d047c440a38176126c33a868480f31c7c73c401d8b7200942b18063003a1264012804300f2028c0d3814501fe107400c800b1f2e33e41038397084207ac12d8f9a883b126421a809907c210841cb841c81ff02dc7af401d804a01e405180ff080e29b4213843b003a0e7207fc02500f2010c0d380b71cf9028e01281b9014502a6522892b1f79028e01280630152126405180191f2e37ac10384e91f35028e05180b780ea071a054c02500f202a400c80b6815301e401280630152010c2f9812b0e3e3a1205bc71f1cf901e601281b9004a01e405b80150a9603fa1cbc4c720450aae24c8015013212dc14840ff9ebe16c43658f9b061a3e5a05bce3b00f2152c01240a39bd61d0406a89051fad01e601280a3002a01e4054cdeb0cb61b447af8259148a3e5a03cc01508f6010c0a287ad07d605d41f284e1088a118c03c40a39c76006405185b10d9602a46cf85291b4102a612c8a451c85028e6cb8e3712d638e204ac775209900960548047016e02540128d65014606a40d38d871ade362469e82f5057a0c92051c095004a34cc6b7828d1b0d009604a80b70152011c031827f004a03fc0d485b9095635c42838d74804b09fc0238015014610145638421144e0ea4012839681ff02542dc8d2e8147196c36286d10db603fc103830d014607a207fcd91152a363a04ac09501fe02a405b8095055638d47c2828d1ec90aae00882ab1f090d6e72b82d384b60f6a155c04703523e1c1ad8820812b02dc05480950022196c36d822b20a61b140d785b91f7d0256008865b0d8a0cc45e08207012a0b6205bc2ab016e35e415580b71aca006432d86d11b0e0c346c540b785561f3c13680a8805315b405b8028855702a415580110cb61b6c36282d3045606bc2e98fb485a7011c008865b0da23d947c2828d000a0b3e3058816855702a402380110cb61b6c36886c504da0aac11581af20a63f5a155cf731ebe182c1468e77034e38ca136c04700ea001207fc22b0022196c36286db035e414c7fb40a981fe02a413682ab0b0634a2155c2ab0022196c11586c50db606bc8298e168557377c68f8de70022081c32d828d0d8a365c04a85171bd109b66ff8de11a4603b60d78011205102a605480ed04b20b5c6c38a450d9a405410e82f520ed03b66b2801104d902a607f806301da02a412c82d706d229143669015125616e46b9802d1ae902a603180ff01da02a413f40ed827e1f3c12c80110a1e08ac32d8f970db61c3a054c0110b6219240768815059e0b4c0548cf681db16c4831819101da3e342198261123e289c04681ff0d1506462028850815302a41da802881ff03fc1558019043a196c36286db0ae6238c0c88ff68ae7383c0d78d28855703fc00c826d9bca3e140c8c96b032103fe1368573040e03fa136c0190cb61b6c368826d219a081c12c82ab045636444718d7084db09b400c80ed178109b603180190be61c6c011847904da0ebc5e045939ac21e2c7b44587846e1eb22c1c5b91a4105be103816e8ae716e46f942d392d60b3e67a8de70aa63e32076c20712d6196c6b380ed0f2103fe00c865b0be640ac362871b054607a411280ff0c3e0b3a155c77d04360bd47df40c7845a245201ec407084e0b4a013c407072e010c155807b004e031c01e40e385ea038a2afc5b91ec1035e7b0861d1bd9018e06b855f00c600442ab40638abe018c7be8d8304ee3f9a20fc43f0731018e031841f0abe15cc2ae84b310423de22b9c5731ede009401145578b7235aa031c55f00c6157432d85730eee358c7bd85571ef1018e32d85f30ae61b1438d8f7900c6081c30f82a303d20894167441f883e035a2b9c25b0cb60f6c368830d1afd157e06b855f00320d5c2b1c2c107f9157e25f82c10b723e442a5c075204512fe2dc8fa31bda3d84230c20705dd107e2dc8fa312d637b21fecb5b080e29b404b81748583010c5ad905d14da012c16043dd8b723e9a1abc5b91f210b5e0088568847f00647ca421d9f6a35bc6f8850f1ec906466c58f890a1e384a0b7c0110462152a06bcfa101ae138410e823f1afa3f7c16b83e502de3f240c8828d1c990b5e0238e030a1e3dda0b7c011043a3f7c1038a3d1d2a0f940b783f914463f8211fc21d00860f947ef823f05ae3f8216ec20705de3dda16bc20703723f2400c841f0abd08fe30f8a050b1608fc230421d81ae13841f583dd043a35f40088fdf040e28f474a816f1f9210141fe81d51fc208c455484bf1a1505be103816f034e39320b7c01102dd) (ReplayFast.packedGroup 6 0x2ac021804d003202dc07480e30032096405882ef02be194c5138099040242641d683ab0a42028c04640e98c4a3f8205bc019065a0fac18d84211eee28d47c2405f9d82017c05b40e380320ec410286670da24332055cdf1015602dc19684071f2902de1fe8ed281573d9400c8ecb123618947db405f9dae00640718ede809f0094027821d0156017c0f38d290022196c14e87e880bf009402f804f01560cb412c80b71af210146c4892b0dae1b2c5228d86816f009402782d7015708740248de51aca00441fd8e79057a2aec7c4405f804a0064055804f06360cb421083eb00be087405b8a351c1e096405885691a7902de01280ab0032017c70180190ad235f202fcf651cf20af432d86d10f263e12027c01d004a017c6a5804f1b7502ae00c8025016e02ac18d832d009210841f58a351f0a08746c38335034e394a05bc0251c0600947bb8d7d0a1e3f7a055c01d004a017c6dd80190ad2352a02fc025003a3b02012c05f004a0c6c1968421080e03a405b80ab022a152c7788ef91e1e090473140ab816e03a402f8025065a101c18d842101563bc46e28ef904b2072434c8e62815716e4074802500be02ac14180b7063610846e18e61074201c43908017202a389411a907681d3017c012832d080e0c6c210891b016e03a42a5813f0b723e647cd825b016a3e5a074c32d080e0fac18d842112361a64074813f0b7239f41a08f990742050449540e981d216e426d8df3003201c43128e8681d3136c5e040b780be00941968407016e0d5a055c05f0d320096012812f00be06e40554097812e2d6a055c02500be02ac2a587c88157009405580190f9102ae05580250a9e03a46da80e31da903a6055802500be153c1a4804304b217cc32d812b0db624ac5c88ee281c71874219822d01af096c30e815f0be60bbc2d8896b157608a419d87850406418c60680e90119017e02f817b02de011c07180d706360cb42108247080a16e46a78f0504b6086a123c05f02f6035c196831b084216e41f58d4f1df2004c51a8f0082df017c140805f0a7605bc06b832d080a0c6c210804901c605ec02f82590b72086e781818907f61b5c2fb8e6082f7017c29b416f80be0a04071805f01ae0c6c27385b9084201246e18ef9002601d412c907905aa057a071c05f0505035e012812f00bf017c06b80e306360cb4202817b022a05bc10d80cd14e5086e10d85b91a5e12ac6b88d75002a1ec210dc421002208ac04c865b09321b1436d81af20a63a9a0b7c27f01ae038c196840507d60b642dc8f6702de3daa0bdc0e3065a035c202855d0abe155c008882109663f9a071c0d700be0094055833105a2434c00880010cb61af436d81af20a63b9206bc05f01ae075c06b80e3063610840bd813f14e6033c10d8d7b1ad234ec120c25b0391086e008822b0cb6026436d849920a63a420bdc0e301ae0cb41f5831b0842139c02f8047003201d451a817b03762f041b4801904561eb432d809908f61b6c24c90531c39038e2ab805f01ae038c0ebc0cd0f11038e00880e31ede2d4c7e540e38022035c19683eb0abe08ac3d6865308f640548298e4e81af017c012826d0f9102ae012852480bf02ac06b832d00be101413f85b91a4235cc22582071ae1017e06b832d07d60c6c21080ab00be16e407141c9857a126403440e39ad2136c6b840d7804a434c055c5b90022017c055831b0092108406b865b01321b1424c81af07f63a1206bc31b0842004404c84991cea01241fd40ab804a02ac008822b0cb61b6c8298dbf009f004432d86db0da208ac2f8825905de1da410d8201009e1fa202fc5b900be075c19684051ad6157400880d68157009475f405f8b72038c0eb8f91003201d419683eb0636117402484e70f5a11e402f81c90a2602aa02fc45d0a86151402f41d7804a3b1a071c5b901c5057e12c85cc81c7038c00c80111ad1038e01280e300923b1a071c025034e075c071815f065a0fac0d385d11c79057e6d985691a8d038e012815f01c63afa0ebcf5f1ad20d041ed415f9c6211ec2c940e3865a0fac11b84c2804b16e401240278866057c0918240804b00740138eff004a06a42a584391df1009600e8eff004a009c0238d4f01c63be43c483311e063bbc11781d720a63c120ebc6d70db6405c3ac8e250fe617d209dc42104a62be2071c01300c63c0203ccd55001e38a2031c3af08021a82028c3b10ccd009e013801d1dfe02dc1fe8ef8804f009c012801d1e02370c6a78ef91dde018c78282590866014436d878303121df46068f03044a1694202858e80c7007432d86d11e0a16c4831843304c2247c1238a27011a07fc3458cd880a310cc12c8725035a0e8c046805110c6414c2b286d700d63032013c025003a3c046e18d4f075e004c51384331e09009677d801d8936009407181a9003a010c03181450276006400a800b070201e40d3802715423342013c0250086038c031801d0352126c09d8145003200541c081a7001601e48118027109a26347e9413b827610e4213413b808609bc09d81d7072d04ee02181a70a8a0514811813b0e72120a137c0430582109c13781d7083909be2a6814520462b5406883eb04de2b0a231c25b0169109e7b88fcf040e2cec12d8fd2872f102c68943818582392a09dc13b11dd075e27a842107ca0fac0da41a9808606a41f283e909c2))) (q (q (ReplayFast.packedGroup 6 0x544189825f04aa1664163856b0ada18fc258815c81b3007401380ab0cb61b4406c89550b72021e043828d059d021e2f880871fed0366013801d015602ec7d1820705de3daa05dc5f30e660f2c0b740ab87b202ec00a812b1c1603647068def1b36081c0658dab057a1264055412b825606947f6412b802a05ec21983190b7220ca05dc059017616e470540bb8256196c36d896b11c63e0202cc0591bdd021e32990990be61ccc32d878304c210bc2a9891f033a023c04685a10b4608040c584530f7a19942f580bb0d76021a0d9c42b15e1069600a85b902f73ec47d588bd086605ea0cec42f07a5051e12984210c25046e12c82f5203a291206bc42f063101662d886cb024500ee21780d6804f00740138019002a00ec02c8e0b1bfa367470180e9831a10ac70940598b720162055c7e50599016601d8027001632fc01d8027002a006400e8059028a37ac6cc8def09a603dc555849107520e746d383eb1185016601d8027003237ac0088d251c0a378c27d8e070496382201dc03b004e002c02c80ab19e6096417a82230dae1b2c5228d128157016401d8027002a006400e80ab0236051c074825905ea04fc11184cf09961b5c36d86cb033a291472940e9803a009c00a803b00b20064055811b028e10b42468f8904c20c6473c80e91f09051e01d80591eee096417a82230dae1b2c5228fde823705147288f7f05ea051c15e80f71d3502ae7e68f710f46392c17a87d3028e088c74682b70dae046c831862f0acd016601d8027001633fc00e8027007602ac7d581a504b204fc26784cb00b206740bbc6d10db605dc866419d885a1c940d6903d0d722e7c51f808f0466125422884a5033a07343218279177d069601d8f6482ef078410f40ab9f4200ee2dc8027015605dc269813f0146002c00a803b19ed04fe2168259027d00ee26983ff1c8e3a24216800500760ea45cf87210db22bc20bdc261147e428c1d041778b72007401380ab001633f400e8f6302ee3ec421984e9074e078439090150ef905de00e8fb10932125412c8015003a10cc71f8e8104f20bc40ce82b7036504fe30983d703c21cac36590cc8157009c00e891307ba028e2dc84d3001600441e58261085e19ec395819f034a418c365806b011a1e1c82885a108b6080c10080bb18861a02013c01d0146009c0558e0b1be2384c2d886cb0be61c9c5c38b8b085614b48048a2720f6129422884cf0996190c3058e0e8157028c00e8027015610b4097813e82df25ac7da413f8be202145b984a50b62418c2f98785085a3e24460881304c204fa0a0c03b034d04fe04785a308a2132c128412f84b241ec0af814d20f103a61038a45093a07ac3688cf3092a06b42b38278804f028c00e80e9004e16e420a8df681d3028c44e801d01d216e47d840e98b62418c21982610e8225ac55d8099011e03a474e412b9f0611847f941239f5a245c7b140e9856e048a051c0a3097e380a054c2590da21b6c05440b78a3e3e12051c4bf014502ae7f484611efd028e16e8fde81373f6c4b58fdc80c7008c708405f80463e1a013c5b91bdd00961f7847b02ed007600e80250146009c02f80ab1e42018c758831b1236108408a8f251e4639942d3809a80c7009c02f81a90aaa0074012806308de3c2a031c01d004a028c02f80ab004e408c792825b131a03f400b883080bf009c00e80251b8e3c840318eb112363c8c789805f1e49018e012801d0146371c12c80ab004e0bd480f82bd20f2071c418801707fa3c2a013c0270156028c012801d1aa6018c7588f2504b602da031c025003a3c8401380ab008e028c6a982f51e26018c78587890662113c11086db0eb22b0441840638026018a05bc78910ae1be440c4027815602dc051801d004a371c12c8d53004e3ac418d832d009210841f58f2109ba3c2c1fd84051cca113c3634027815602dc00e80251b8e028c6a982f5028e0adc15e8e65004e3c92071c01306bd009e49a8027001e20c205bc01d004a3c4a055c01d004a3bfa051c01d004a3bda02fc4d107520ebc5ad8f0a809f001c288401d804a0074027805f01460c6c196842107d602ac05b8407123604540718fd31fa2118c7e740e38032038c26d8ff71d3e3fd4811825b057a20dc0fe90750c2d038e7ef8fe31fc2081c28a40b78156028c273831b009e10840238025016e03a45fc80e31b16361c2318d8881c70094051804f0156017c0eb80e281d335e47e980831f9d038e19a835a816f02ac051831b065a0fac027842100be011c00e8025016e136c6c38005066a20da05bcd7d1fbe020c7f140ab81460c6c19683eb084200947bb80b7080e02ac7b840b7809e028c273802500be011c6b28011016e3dc45fc8f87022a08c473c82bd01ce3e1205bc0a306360cb40128f7707d61084055c4db1f09028e027801d004a028c7698ec1016e02ac6a540b785a63b7a055c4390351028e0278047003a009400c8ed708163b6a02fc02500be0cb47dc8f6504b602ac7ca8407014502ae18d832d1f420fac21084db1f69028e1ed8d6e80bf00740128eca809f013c00e802500be36ec18d832d08420fac2038dfd0032380c51a8e0e80bf009400e804f0156010c02f831b065a246c2738421080e028c7e88f71045a096410f86d70daa418c35e808f0c2e067472582730bf1028e012801d009e017c18d84211236) (ReplayFast.packedGroup 6 0x3efa057c0a5013200ec01b849909a640e40a280fb00ea3e6c068849115560e741d483eb071102967d3803700763e8c01380a511da00542938f60814b3e9c03a8f910256002c0088f610a0e092c11280ae813316e401d8037004e007404c8107014a129c2ef80cf08ca3a22052c207000602042698109002a196c095902b16761b1436882a7014a07a43c9827506720afc131867d0ded042653c816f0b29041e03a859f1f2e00542f987270e66054c7df4099806e009c7d1810701310296103865b061241ec36286d10cba10840f48a4504a6086483880a4820f0f3c00a8f611f4e141c12584fd044a08ac057ccfb1ad6064c7d2409980ea3e4201dc5b90076081c01b8075004e007404c8011002a04fc45e88611ec63e7c24c8fb104b60c3428381eb0da21b341138229084a10c439286870e8640541f8900707520ecc1798f93073611e423b84c9029a042408382b9024a07444778b4b0881026601d8207003a3d8c0578fb0807700747d640378b720574013801d0132004401d803702be12640b98207025e05e20afd023002235aa04cc15d004e007404c815f0a4e09dc0bc415f82be009a0b9d0231ae1057e8118d71045612cc7df40999ec63d8424c809908563daa0aec02721da05dc0b9815f02ea057400e84a702de009c0bcd0231ae905de0af80ed02e9057e0ba8173004e007473a90231ac200440af812b1ed505d60138f67204635c41ed825b1f7d05ce013801d1ec63eb481180ed1ad905be18690a1036505760138f611f46408c0ae8d6a82bf0454253415d8456141c7d341558e4a40f40a9c42b144a1b8c1d1413f801633f2020c0411f7104be12d842b03d501a6215825b00d1048e2858492820b0fbc2f987ad0e6611cc34640ff898a03aa06cd0231af902ee27c847d106902de5128ab108121cac1d484950d960362055c03f034d02a60ff84ee8147196c37686db01fa0cbc2e981f703be05aa04dc65b0db6074c01182e708f208840d187ac80b3008c30f84790f2e162a020c47b1c8d00ee8118d6c806f408c6b04027803a009c253803b019e0334020803700b2383c6ce87db1b59016606685b9006f36646f98015006d010600e8027094e00ec06680cf00b2006400a80411c96386c04d810511cd026e00e8027094e00ec02c8041019a1232020c09b0b72005400c80cd008238fc05d8e3c813700542dc891880b3007401384a70076033c02c809b04b2196c3688a451d3e0bdc7da409b81363d9202cc01d0b72016412c865b0da202a452280ab0245026e066843e80b3028c7b340419c763e5c1a082908077007401384a7168a010401d801100b216e469440418076007401384a7008203fc04d8b45016d041600a80bb1ca102de0088d650176361204dc0ff0076007401384a7168a00446be40418076005400c801d004e129c07f80b70082026a05bc0ff016e00ea05dc259059605da020c0bb1c9601047e640bb802200646bc40b780323dc204dc0ff007600647e4403b80b202ec02c801d004e17c401d809b025e16e412c8104813703fc7c2896b1f1100ee00e80b704b2196c3688a4501363f9c32d86db0c3200ea05bc05901fe02da097c259085a16e4058811b956e0aec83d815f063e1c62082cb3b040e3fa207fc5b900b103a612c9079053e2ada06cc75f134a0bc2063c5b91efd02d62dc8e5280b3007401384a700b2004405a8b451a4102d600e8027094e0164063801101b203a45a280fe8083063c0208259085a04fc26280b50da503fe12c80111ae2291436882cb1ad503a65a28d6c81b33d8c06c8f67040e1a6473a8f61085a3d9424c856f03d503660088d60818f005400880191bd63e4c6b48e3b0082063c7c8842d1ebe0d0409f84c502f202d60b982e708ad016605a8ddf00b202d46fa8df3049637da05ac059003a0364063820705de3da42b78f6b085e02d2063cfaf018e3d8a06cc0591ece196c054405980b200dc6f940d7940a0e2c1f585a50b8d016605180591ece02ae2b8803b1f7d028e2b7890480b3007402c408b8b4a3032043c25b03f900de6ef85271bed009e013801d015603640518087003200dc2dc817501d237f201bc0870016005400c80a3085a16e407f820702360af40cf80d70c161b4439281ad0d0e2e7c04581050752029c09280371a29046e42689ab0f0e0b2c36840ff9072035c7fb40878146021c05dc51f0b72383a043c65b0da2028c4aa889d010d028e05d8019002a028c6f884d301fe126481c8df681ff23442ca842b031a3662051c01502a6005426980a307fe165205dc0bb1be2194c34f865b0da21b142f9873300ea06cc0a88e17040e1e4c522902b03d20b1c19c827502aa10d424c80710752111c21482e108f20aa41cd8b7a817710b405d812f1f1202141d480bb085a17cc399807509a60f441f583991f35036606c8e030aa2036606c8015003a009c05580ff0b72046c06b8fe2823720e408d881681ff036400a801d004e02ac07f81539f6a1fb41038fb9085e098418a878681ff036400e80270156028c7d340d9803a009c05580d902a603fc2dc81539c06381410384d30006196c2f986530d8a1b44399869f03d229141128de3035e0f5410c83eb02a605f403e8d2082ab0ce4329869f09a6377c83d821902aa110c2dd412b840e134c32d8653205641ec36286d10ede1a7c0f48a4503f6)) (q (ReplayFast.packedGroup 6 0x10cc0af82f511ba1b5c80b9063003d086e32990150b723aac773801d05d63c1a048ca73012102366708dc7068602320f5ceed003a1a5a0c3c5b903d5054e18d832d08420fac2c240ab80422042046c3b103ed008606280211dde0234010821b1dfe02ac26b81b309a61cac39787330d9601ac32e865f02a203be2158bfd1dce096c26c80870e120bac82990390b460bb417982c904fa42e40c340ab88563b9c12d80ab1cc216d424c83a11e0e40e40498721098a189c80a86d901de03ac82985771e0502ae34c842b1a9e02ac007841481570634712408d804207aa00fc3a3003e023202ec5f30e4e1ccc0a94021843616e478c8eed1dee10ac12d80211cca0af4043810d0da20ea481e86e107a500862dc8ef704363c642158eed004202ac34c81151aa6371c21582cb046a1b6c00787531c4e017405b40ab84b63c640178246804303ec2dc8ef71dda086c78c8ce10156371c12d842b059608d436886db0f06433446e85a30042044c3a540ab84b602ac07e811509ad02ae00480071c4e02ac6a9424789aa1f2c26b424188560b2c3c18c0c847f0fcc0078718846b289c3718718818b031478242338fde001c8364231808e0ad41f4406d822a01b2114c4850916075415a84e107d1089e0038500844316dc110421b862e0f340f5801d043608862dc8f26843b0ed4224421b879a16dc0f542198876138a101c25b031108062198c0c83fb000c198853283d707ac77e41f78866289a0f5cee7003a288477f41898eb21b6c0c441e7800e079a09dc3b50412289c2d5813b167507a602382b506aa0f920f3c209076a17cc5138b3b0ee2166419f41d183a23d920bbc4ff017a0ea40bb803a83cb3d7c0efc0751ec907662da8fc083af16d472441d18b6a3bbc0058f6c839b03a470741c9853e41e20e2c5b71b1906fe2db85b91fa906be2db8f5a835b13fc05e83a90f2a05de0ff8176834b16e47a241a3802e046a0cfcef511c63c720cec19d207a04ba017c02f00163c820cac2eb1f81064e2d382e4831f09ec578418b878219aa0bdc013001e38ea0bac01302e905e6009875a82ef215409e417587de4104346416f94220b7a0b5c5b71d25057e17a893482bb3c3c0068ce4829b0534004800f1965053666380071a5d05061858cf9001238ea09fcd21001e3662097c6d10db626ea093c1f30ed607d208dc61d0e9e0bba087c1f30e6a07d2084c3ed1271041e14581c481b30dbc0ec4033806613aa057c50507c500ce01984f0814b10142c8400b83ba002a051c00d110d02662f9871b08e20e4203cc3af07de0662014c2090776251c01488cc805f002c789802f1e160ebc792842b15620e8c1f583ed0e423c8c80a8a05032a3bda017c00b1e263bfc7928ef70856002c1c68ce100f200bc6e382cb0da21b6c828829f20ed00be013800b003a001481180451aa6129c007898d11c6389c73286d7005e050203cc25b0856002c00e85f1131203f473284a7022a046c6e34027804e00740058f190b72002c013801d1df9009e03c85b900f2002c01380d31062007406689a3094d009e03c85b900f2009c0058e271e26005c785809910ae3c940aa86db11c6123204cc00b004e389c00b8f0b1e2601e415e8f2502aa1b440fe825b091901e6005807901a626d42fa8efb1dfe134c24c90391e0901e6005809900ea028c03c85811df23c140d9842b02aa1cac3688783202e0e8c4f18eee80f3009c04c80a300ea000c005801d093201e425389b50012003c77c8cd91a9e029421584090ca20fac1cc83a9077a075427d8f0309a2043c6e18253017a06fc04e40a580163c1203cc499004e002c2699039015e029424c903900f20ffc6e580751e1e126407d854907520fc439087230db241541ea876508ed02be00580091c5102960058ce48147002c77d403b8e1229043ca4027801600740138f190b72009c00e800b1df9009e01385b900163c4c01d8f0b068a10ac792403b8be61c9c399803a804f002c04c80a31df616042f98733004d028e04c800b1df6002c038842b1e0902660058efe8077002c0a98f24806f3bfc03a8ef8804f06cc782400b803a00dc0058fe90016028c01b80151ca600647e7849115563f7c1ce83a907d62ac47fb400b814600540088019007600dc013801d001639447e680a51066182c36484911556191c3b98023073a0ea47f583eb0e7e3fb2005c0a3002a006401d8037004e002c0228005028a1f74066860b1c961b44392903d1c9a054c72b400b803a129c10380a3001600540088019007600dc0138109015e026408380d9024e3424746813f025e0adc3c986e902d504be1788495025e3f4a09fc1e50536140c2e94127a04601b469e4109802a00640848f71102e182c3688725207a3ddc0a98f888213005400c8107109a26ac4ba81550db6238a083c2bd0c161b3436790150dd6174c0f2816a8147028c08380371f09028e00e803b0146129c0138037020e045474f89891fed041e28f803b807600dc01381070022002c11f8fb51ade33fc7dc824b0a0e3edc1128192820f00dc7da80370a4e3ee2057d0231a6502968118d848133408c6b2403b9eca00de2dc8099014a126401d8037004e02bc0838109002a049c09f8f6b1a0a09dc1558d74827f026401b803b014a02bc083852f021104ae08b846c8213081c24c8919025e29aa083cadb08ca) (ReplayFast.packedGroup 6 0xec414e41818842425a03cc079021a01a40c581810252073c84180790b6a16e45c68fc1075e06641f783ed1aee0914148418180f20acc08681cb00d2062c0c081cf938a1a920c0c26d0a79056621981da81db0ebc55840a381463e8203cc079030203b415984f1210601a47cd8f6b1f72072c03a8df7039e0562076c2b309e2420c0c0807900d203b47c88f611f4201d40e581cf02b237b2076c07909e2420c1598181138a07fc0348f5f1eca3d9c03a80ed039e377c0acc1a9033e05620c0c0790b72060415984f121063e240e58e13033e05640d484890bda17220c0c07903020acc27890830b723ddc0e58e03008e067c0d381591d2a06a44c68943039d06062dc82a909e207fc841822500f206041a98043138a3e1c7c285a7075e2b9c55f8540830301e42dc82a909e207fc159908302b2067c30f82e90b8a07e42e786d10d9a182480a82e714de088c6b24159851e09340c0844d11ca0562154c069055101e615a82ab00f23e9a15ac079055627147b042ab855616e403c8fe2855701e44e28292855327147b8407980f2420c278824503fe0aa415a82bb05563ee47e18fbf057b0fb429142ab89e207fc4e28f6905563d9a15dcfad1ec63ebc1d7803b1f610aa627881ff00f2420c12282b30b720aa415d82bd057e072c4e182530b723fec7fb8e1307da0ebc84b8421208a24e468a42bf8b723e2215ec4f103fe27147c382ab1f090aee7bf8feb1fd23fb41d7803a857304bc2158bc285570ebc2984079a10613c411281ff05560ae415d88631f623ee47df80791ae90aee7b18f651ac2004c20a8f6a85730aac15ac4f103fe420c11280691ebe218c7cd42ab8b720aa415589c5055b3fb47fb84f31b150aae2dc8f851efe35941d783ef15623e22154c4f103fe420c11280691ee2218c7e94173885604bc0308725207a0fbc1d383d708ea35ba030c061025d00a60b98df2801b003401441cb83e6072c0fa42a7836e07c2076c0ed16dd0a765c283328537003402842798026262a036d0690cbe26ea034c06d001600cc13c8068852f096c562427980da002c019801e830f15140c340c1807e10440604275852e08520fdcebf025e3b3a0c1c1fb03f20adc1298350827b16d450e85b9052214f45c684d11f8104a609e827481db1cb43c340839d1212647d3406d830604340368279012201b404184a3025216dc7dc80ed04e904a67dd87e71b1903b61e38fa08107024403684a3143a16d42dc8d7701063f02036c033021a04a40368091045a0a6c331849115561ac4103905d07520fac2a080ed1b150a6e048822d0b7216d455586b11f823f1c1d483eb040e1502036c10d012201b4094c29106f501b6116829b0d620fac3318207089601b42db8fab1be204a409b84a9152101b63318fbb1c2a01b40498129057a04dc17a832485372aac35883a907d62e342dc85b504ea29a429e806d1d1604a41f8830f0b390a462da85b91f890a0e0aa812e8307124484186b10566060a114cfa319f60a847d341cb844a072a04bc047045100f601e809685032aac2a4427d802e09f213fc1d71c8107162dc81c484cb10cc132427d885a41ec23a8b7284f710547cd4279880a1ac213bca1d1f71095612a8cfe84eb291c7d542738b720c1a089c5b91f09023e7e285b51f6d01c62d890630be61e14219825d126a01c42d18113011d09be2dc8ff684c716e468a425f8b6e2e347f242558b6a341a0b0cdf90b6a37c206bc5b902c1022e217825d01ae08943be82ad0dae0fac035808b16bd026e00c809a814b106c30f80a48497101419642479be201d46f54097800629b4203809707cd08c62dc8e50843716e46654217924a380a105c5b71d3107ae245875c80e7008c30f807303a907a65998a9b1449067e0118489091e07a40c3c4e104610296052846b042d057e00a805c826708645ad905d0972000c24581d5056a04cc3fc415d87de06d20a8c01f1e2504f62dc8aa4821b202c4c940ef817a04f2062c5b90d4902de5c680ab9f4216dc7f240a39f6a3e547db84971add02661da820a81271f7c7414091803e01a677d85b91e2500de104854680430fe41a7401f803e00840498021003e00dc010801f00d202440558075014602dc78c80991d622634776409980ea033404c40b7803a3bb2051c07510ae20c400b89951dd9024e78780751e49024600f809100ea1a6a048c021105101a677880751ded007e0628021003e01a477b8f0b012210ac7328eff1dda096c15e8989010e0434368838700c1024678c81eb1dfd01a6141801f004201a40c385b91cc23b9c24c85b504b60242034ce631df23ba424c82bd0b6e01a4788801d1e110246204903901263c1c1f684c50c4e03ac781401f804202447858ef7003e3bfc0518eb101de3c642158eed0132096c47180b701fa1b5c1c38a7a81df0bd40e38385130a3bb2051c02101223c2c00f8a731e323bb404c80b707de04646a940998856389c22c8f2081230a0c0c383cd0122135c0d984d30e561cbc39986cb00d6197432f81510b7203ba048c021003e061c40885b91dce024405b83ef0d32353a048c6fd0829007e010801f1e1e3c940ae8ce5011b0ec404c86de803f0b1400f80ab0146128200fc0910042007c7848cdf09ae003432d86db1dd6067c77e401f8f12007c046801f0f9a003410d401f99b637147568ef904ba)))) (q (q (q (ReplayFast.packedGroup 6 0x116022810d05062872022cf6505063ee2012c2cb0171006e015801b008a35ac7cf8f91103a3ea40038125004a008c23c8179098a03ac5f6834b00ab06844c78054804b006c7b08fa3008a3e447cf8d6b07de3e942338fa6803700ac053802b004a01e400d847b011a05cc07c8d748037009403c804500a2006c05183ef0b0e009403c804500a2028c1f78f6500c21a92051cd61131635d2032c1670e9e1dfa012c079008a014413d8f94803700ac051804500363e640128d728037001c00d8079008a01444f580c30242226c0328f5e818721bc6b440a3808a01e402885f30e36028a022c0450056029e7b18d6d001e1622022c02b008a06147b0807393163e9a022c16f000e00ac09280450836029c007805d0be6196c39387330dca37dc50e814d004601cc42881fb072a030c06440a78056029c6b04045805601147b482831f8505be0158fa102de003c0cdc05d1f7105be6b080a71ad5017e3ac826100bd04961078854808b00ac003801b008a16d4092816f03363d847d18f9f04223e9a0cdc125033616247b1419b87e601740328f6a82df35ac6b6805d1ae9049600781851ac235b4053c2831ae901160158f651f4235bc7d58125001e05bc1f98df10312194c7658045046a094c32780a6830f003c50a4185801e35aa0bfc1d91f6905ee00b80e881531b2c80b83a3015207e20b6c55b149901de01f8076829f0ebc15c412d9bda2cfc0ce882714321db43a440b98db61dbc3a4875280cb08bc30e85f302de00040c48a170ef219cc12b86e70afe0194353831d01720bf43348682824b10b43a3411f80f21e344c54037806e3e2208bc4ed1fc5043e0fa81f3024e0b8c0964103822e10f207fc10f064e2cbc0cd839c8163096c2d040a58ede21b202ac05503421cea043c055036e1cea028c17b1a5e005c6b4404f9f4201d408d87891bd900ae01585b900f2013c71a800f1ac9013e0038051009e00ac2dc8f771f0a3e2402e8f7f014202941748de51f0e196c02fc43312890146027802b0b7201e47b88e351aca3ddc7c283af00a1013e086802b8b6e16e400380790056013c02f80b101fe021c03680a50f0a040c0078d871b1202842d382011a51040e7298e550142169c1008d9c816301e46c6800f1cb1017e0278007005616e4074805f024a384c050c047009605a404b8403030e05b2027c02b0b72013c03c80870142003c6c282831b15028603c8e51050603fa043cd7d001e3932027c5b9009e017c6c5404f800e00ac08f807901d2013c2dc80e900f2017c3298fed1cae384c32782350842021c76f82df1ff6106c0a64087828a43b44b48a3d016207fc12981f1163e215405080870a71013e2dc8e4d1c063f8c12d89891d2a04540f38ed70836008c0bf81d5009e040a08fc5b70b72047a015c5b900f2072c114802b01d2017c2dc8e131fa63fdc02383f4805716dc2dc80791f9235f4726811b1fc6380c12d89891fbe1e24023802b05ea05fc47181030dae1b6c262806b0d1e41bc56583e9029e06141f5842107260e3c2d1847f076e0942108c22f07e60842119c23701f1072e2dc8079039608a61cf8e4b001e35e20f3cfd91fc235f47268ed7045e0b7c38085d2839716e40e5805f055a0a120e7c3ed02b5072e2dc8fc91afa09e47f1416d873a0e6c1df8436829b01cc01182e703aa013c83940ff9b16003c72b4087883608f40648072809f18cc07f402b80ea25ca003c007005633c403c814d0cb604bc682402b800e16e467985b900f2332c65b800f0cb604bc68a4007800e00ac6b08f611ed6079c7b3402b80f2001c0a6811b0002196c33686d1025e3ee47d38df71aea3efc10483b5044e013c0b688cd0b5600ac24a80830842021a0e4c65b025e09da07ecf5f0cb604bc7cd4049875228b2003c5b9000e35947c48f7703ce3e12003c0490b7201e407e8009000e34ca07ec11b01fa05720ccc209076a00ea07ec5b90cb6017c3688d8b1c260cc47fb8ffb01fa05b20aec5b9023601e4000865b0cda1b440978fe31fda384c72b823508423fdc10483b50a021334466816d0b5600ac24a80871d4504962db85b900be3ffa08fcfe51ffe0a0c7f740498b7201247b880790f4201242dc805f1fa503f614f8232814f2bf4427408784a60adc05381250142047a024c049010e33ec2dc8d0a810f012407e80791ec235ac0438e3c81fb16e40248f7700f20c2c2dc865b1fc63f7c36882a081c720bc6bb4087866e1b2c1144063900e048a02fc65b0da2096c0e48086809301e4185804900be018c0718cb71a1e0fbc3508d1281c70ec40718d331b0a06d453083ed08f2008c6c440e387622e140da871b07de0fe41c882371fd5018e03c804900be0c2c0ae806319fe2c5c58d8cb7199617cc68987270e36345432683a3030a19840718989084a10c41fb864280c7054c0318d6f1a9603f412d8d8a80c70ec45c28561036a1c6c21083eb07f20e441f28479008e046c031415d8616359471a8cf307620142046ce311ac200947b1405f8b720c2c1c1808d1966331c5c2847b0e3634040d8839080a329843ce847907f2017a024c079061604340cc81cb1ade33fc024815d1f5501267dd8049026e266c7dc404980923ee412d805107723ed20e5c199061609cc2db8d8d0ac206d4074842107d60fbc1958a2b0251066618585b50b7239246838d7708f6) (ReplayFast.packedGroup 6 0x39146978e430072391a012c0790089006e03c8007005638c47228d2f1c76391c721822f10c603fc12d85a703fe064c0f88b1f13160fac870805b090e23f2003c02b00f2001c028801b004a35ac7d28f611f463e9c01cc3f908cd009600280251eca3d9c6b08f691ed601d402f87891bbd001e0038005007235ac7d08f61001e046c6f680a1171900e6003800500723d9c6b08f691ed6017c6ef80a1021900e6003800500ca028401c800f0236262c6fb40399ae235cc6ba8d210b4e10cc01c406581c6003c0e440258be6196c38d812f1f863efc24b8d7480373d7c7cc8d6904063e6a002c079000a0194012801b00f20014030804500f2001400d802500c209fa00dc02b00f2001471e8d2f1c86006c2798e3a804b01e4002802500cb08c471f4025804a16e403c800500ca392c7268e531c6a053c72b40458b720112032c025000a01e42dc8e4d1c6a0a0c72b40458b6e3962012c00500f2391400d8079000a38ec71e8e4100f20af4721401b80f2001471e80791c620a0c7234005803600940028061025100960028025008a031c0128045000a02242dc800500823f32022c0051f623d8c0208f92804b00141ec801b004a001403280c7003600140128065008a09ac039803706ce156c4008271000a022412d85b91fd6382c2d38433149901ce00280731fe638347f48d11001201c2039c0830111011600d8005004a01940428073008a00da042c005100101ce00280730107096c2dc8feb043a343a039c005011101967d78fad1f623d8c2d3825b043a33f401b8367008a156c138826b167e2932022c635007e02f40618347069a027c081852b0c1d00de09281b7131e021a012c005025100362dc8fc90346380a002c005003601140068061052600940068005003601e401b85b91f923f7c7f18fe1002e0fb412d85a71312046c37a85c71d2a380c1128421017a01dc0fa837906fa0ac41e14039807202c201bc5b91f923f7c7f081091a15009600680050526006c002800d004a16e40b28fdf1fc63f8412d85a7006e171c868877b0f0a191c32f8749043d00de03c81651fc23f8c2108217208a00fc03980bd1d2a0df404f80d9015900962dc81171a150036002801b008a0034012803700c3187c5bb80b3048a02142c682af04e900de0898287002e16e47c387031f11009600680050036009408981650b723e1c7c488431bc9009600d8005001a00940618253022605942dc8f871f1210ac86881550f05009600d800d000a044c0b285b91f0e00dc679400d800a011400d800d004a01840428083002e046c32d812f00ca385a041c82301aa020a042c61f01660914209858d041a15d2041c5b90c5e37f47e9808b00da12d47e8406180f202340418061002e17cc032900105323fda032c5af0b723fea030c08d0509010600b898a807301b43c24025801a001400d81650506010401c82590b7201847fd802504dd00e614180388083049401f80bd0186094c0428421013e0d340db873b04d10036002801b0082019432d812f04c609bc2d886490cb61b442f987710e360134466800d01aa00fc09d406580f216e43c64041800a0104004815c80830a0c1314005808200147c880171f46006c0228f6100f2046c6f6806519f63e8444d8fa50107187c01182450b221d540914065927212b41f6847900463e92002c0411f46006c0b28fa51ec2019467d8005025a3e9a002c07902ca3e947b0803f000a02f47d3825b1f42030c0398e7f141e04540c780d9084209a40e0809e80e702f445c807901f605da032cf61001201ca020c08300823d9c7af8017075e14647b24041810601140208065167e11641a08f9b1bd6022c7cc80a380da12d2032cfb51be609f47cb404180360194041808d00823efa046c42b04b60212020c0411f35021605486d70e56087c42983d280cb020c03c814100ca02347b38ddf03620212046c06500f2020c0a0811b011a37aa032c08300ca33c47af8f651ed611ec21581da80cb006c01f8079010605040328f97027633e2041c01b02ca020c0518f691ece377c4218f6a814705941418df71f863efc2b780b88107006c02281650146020c01f80051ed23d9c7b5842b0b4e3d940618253031e044424c8878818702f401f812b2089020e03c80bd1172049401f808303ea0de415883eb010e0f7c0de814b013e0ea40c04083850601e47dc803f000a02f40928225047606dc31a80c3050203440778083075206f406481ff074a1cb40c140c381f607042d4809f013a134c0a340a3803605940518f691ece33c410483b50a623daa051c01b007e0a0c0518d0502763efa051c28300123412022c0a304be0112051c10d0186028c02280df8316068c06b40c38146011400d810d02ca16e42db866301ae3ff412c80b9804a0182051c10d0036028c02280b90b7216dc0c58663193a326400b83af08b21b7c53084210852108c23f847d208a1bfc32140b9808a0a0c06240a78236035a051c045021a09cc004865b025e0312022c81f008a043400b865b025e05fc020c0170be61c6c03c83af00820e42046cdf11be6058c65f4065807e005c02680650be60c245bb80b3048a1c6c32c82a312420a5405f807b02fa0fac06f815b08f63ed2032c0010cda196c36885f30ee21c6c03283b1001a1c347de40659a06073c6804045808a062a030c42d00c9)) (q (ReplayFast.packedGroup 6 0x3d2a00dce7107423d52006c5b9035d001e003801b001900960098104801b001477d4007801a009401480070032002c01d802b05de081c0bf403b8086002c00c803b026e196c36d840b032a09da01dc00b00760894116808f146e10342108a8d06f21c5c721823904a900ee005801904ee096c3d9902300ea3ed2003c0250016003400c8129000e09da014c029004900ae29e832a8053002c01580e2804b001400f400d801a00140128090801b0014048800d0037002c40f400d803609640028091001600341ed80e30e0e00ec047400d80360014048800b005204a2003c00d000d00a621682cb0da21b6c014401b80360014048800b02c100ee034822d089618740f1800b045a112c40d8207002a00ea014c235219a07843a9401b8052002c020818b0016006c015c2d304ed006e034800b003600ac07140418052009402080290016240c03480410052002c006801503ad01060148fa11f2a3eac0348e41002a066a014c005003e3bea012c00b0315006e012800b04ee095412d87a5045a006c3838290804b3ee467f820500ae1c246b786c90e0e1af4494401b8016095407280e2801b04a420a8276800f0f1c7dd400580f200340298079000a001c1a9800d003600a40208025009a16e472a8e4d1cae392c17486b71b39009600680250051010603c8005000e06e40224029801a0014003835300f239147238e3d1c8200a471d8075075e408c2688d988053006c003800500f206e40158082801b003401481131ecd00a600680050036001c03c8041037200a402685b900ca005c7e7404d824a408c0d485ed0eaa1724158808706ce18d403680d10586127c2f14029800e01347da8f97002e01d40144041801a00b6016817e8053046c014400d800a001c1a9804f00aa003402081b90b7237947bb8f711f0e3e2417486b680830434006c055009e00140038073037201ec00280070372003402085b904b6001400383531bfa017c7e8407b8b72384c0bd8fd280e7015402780df018a00140038b5b0752001400383530b7216dc12f80d709a23ff202ac005000e006c092804300f2408c05e805500e6043202ac007003602f40029023024a010c03c805500e706a42f687550b920ac404383670c6a01b406883df027207bc2ff406d89ce032430740558036015403c8005000e00ac020818a80ab0314027c01b000a001c1a9804f1ed23d847b580551bbe13441d483af16b63d7a02ac005000e01e4811802b03c9013e00280070036013c0dc805500e6005c08d8247038d0156002800703720d4c0409023035217b43aa85c30c22015403d806d00b501ee7cc80751f6d016e2d3805a80db01b43bc405b8afa214c2bd405580b63e6a027c00500aa09dc0418073002e013c1d7807a8107001413b800716b60ea403dc005000e0d4c09e832b015613447db4073800a001c1a98deb1f2203547cc8f9b00bf10cc0514055800a006c0408055002e017a02ac079000a001c0c5802b880e41745ad848b083e08640f5401b80f2006c0158053816a390a01dc9911c8500ae00d807900560dfc0028007003600ac03c80530372086c10485b900f2001400383531caa392c72b864d0075014e00d802500570014003835300f239147188e471c7a0664663401b803600ac02a80530012044c032c5b9039901560028007005601940dc801b00860d4c02a87c7041216e40418f7080ab001400381b900aa002410482ef000a001c1a985b9001a0a5c708821d1c2501960868065001200ac053801a80cb09cc00d402b803600ac0328113000a001c0dc85b9023e09ba032c0050056001c00d804306a60194104807300f616e4041cf771f0e3e2414d80a480f700242dc83bb04120014003835300f63f8c01d8fe080f700140038043027501ce002800703720a1c2dc8005000e06e41a98fd11fa606647e440658056006c3e380558b72001400381b9023e3452016c5b90cc500ae00280070ac6006c0df810d000e16dc8118075023e3ffa00dc005000e010c03c802b005a06e400d807300aa3ed47d18d011f7e37cc23d815880ab0abc1588005000e06e400d83c506a6010c03c81b100aa082403281f1042a0a541ef81531f4a3d8401d8fa680cb001400383530476156c0324073824e07cc2f782db0c4217242e2854d0aaa15141f184450bc6180c1f4406584d6001c15781ef036e18d44f389d113d215bc2cb8df680ab33ec6828cbf1a0604043e1402d805600140038353021e0abc016821503e2089412a806507c20152032c005005609540038353021e0abc016821503e208945ad83a900ab04f402a82091f690156002800706a6043409e90871be100b6002800700860d9c11d82a703fe0a5403d83eb080e006c01685bd1f6900b600d807902820014003835303620e3c38986cb03f2043409e829680570014003802d0372006c00390230056077a016c007000a158c00d810d0057001c8118075023e3ee200dc005000e0d4c7cc8cf91f223d7c7cd81991f2d001e0158079003638f47188e4700f234bc003800504f204bc71d865b066200b409f405181d60d2c5f64039824a015200dc005000e006c0c88039004611e403c805100ca3d847b28f6b1ece01d41d7878905f210cc6ef4065800a046c02fc98b00b73ee41368df6807301e402880fc8037019408640078036001c03c802b1c62) (ReplayFast.packedGroup 6 0xb9c17d8f43030e0fac02b887e805700ac2dc804114be010400f802903fa3cfc0678eb9019638ac001870b1ab201440b4402b80aa010400f80cb019e022402c85b91d7238ac0158ce7001200e62868f408057007c0678055008216e475c80290112134c0658e2b0b6a3d0c7a0842b03661cac397806b0cba3cf40308f3f0072169c0c78d59040200aa030ceb902ca074c5b28d5880b3010418240558abe16e404f401f80ca007c02c8054803f007c0028062803f0194030801f00aa01d473288810016082a00fc05500ca007c7318e6b001605aa031c0751cdd007e03a8e6f003e018c02ac05500cb1ea403480d1028a019400280630b72215a031c00b00c501c600580b680cf029c28b80d080cb39a40038e7480c716e404940619cfa01662dc8e8c80ab3a0c03a88e880a30fac1178186805700ac07a403989a60b7c1f98678805f00bc0098370805f01d4000802f1d7a00e40008eb71d7a000475c80710f1203d201cc0011a860e0c0e9808909ae0b9c1f7842b00c6089481f8eb6805f008c23c8371005e02242698178805f008c23c802f0be61c6c5818f5c805f008c23c8383005e0c5c2dc80391e5238ac1338f3d05460ebc54e81f7011d00e62dc819f01ea196c21980590f0616946068f28805f00bc0cf908301ea089447885e6805f008c23c838301520ebc0fb839101ea1c6c2dc80470d220254715400180020264002800b0a6e0072000c0a700da00bc02881a500da00bc0288001065a0fac48d84e700aa06d401c8cee80ab0cb41f5831b084213740554051814e3cd479e805106360cb448d842107d613746ac4051814e3cd479e83af1e7602240308d59002605d426284750a0200e4673402f80da029c00f802f1e763cd479e8019075e014404480551ab2046428c8e2a80ab0ebc191842b1e8101460538f35003e0c6c29f832c805f16e40368001065a0fac18d8421003e015426d8f54803b001400e802f00c900a679d80751e6900060448051015a16e40338bed05ce04640148f2f1c5e005c50b8001044a1c4450283eb02b63d52033c119014e08dc26f84c50052008c30f80af092612ec25e85c5054616e4717801700ce39bc08e88c101e9019e06e907b19da10b43aa80f480a302c405380670c3e018c028824303420abc2e280f303e502c60558089098a08dc0bc80ad814e0692033c067015716e46ae4067811202ac05381a5004611e401483ef00ce05e438a84c5202a1b645f68a2505ce0c0c79940ab8112029c1198ee880c7008c502908300c502a62dc8f3c814f029c011861f03aa13943198606814f103c428407f800a16e4715407387e601ca03ec05d1e8100d679780331c5e003403e8d5d0eb21b6c17a86a306b241cc1128f57098a2cac1c58051006a0ca203ecf59028a06e401880890e3210ac7a5403f8b6e3cea018cf2f1eb20fac35881651eae0e74245839909723cec01881f1163e08940cb800d037202247aa824f01ea2b5406083c880630fac75d8f3b1eb21ac40b28f5707320ea41ce81ff014e08940fa82b1032e01f403f803f0061029e2e986d70c961e547aa405ba02a174c11281f103fe0bd4111865701a6306c60f80a919da3d540068f5900c215647ab80a70af2016a054c017076205c42d885ab0e4e1c6c324838f0722289c1d2848108aa02ea053ce2f002e0e0c03b8f55071e1c4c38a864b0cae28b47ac40a588163d52051ceed095e357204fc0071e6d02760628276813300a479b408f808e03d2046c757045a0dda024c7770ede0e741cd83eb009101e603c8f4e811738ac44d8f3e811328e47a74087810e3d242178f4c810f10cc2168f52810b003479d408382623d12040c00703a101ee005810c80f30fb47ab40779e8a3d2c1d78f548073014401c4073845e07a2036c00500160242032cf4f000a002c78c405f9e5e01d4795405584963d12029c00505fd013e0058207051a16e42db851d009b39640348fd4808316e4003403b807616e47a585b91e5e16e47ab8f5919da02647aa403b807601042dc804d1c5e3cbc3148f56809b1a6407b4041807607740208053009a0154061404183ba01042dc8119009d014e2dc8e2f0ab23cbc7ab861720b224aa01dc1dd00a61b0c01d805f1b2a376c1ae8dcc80bf014c0ee86c30b7223ec797405383ba00ec029871f0b723d3c7a58f571e8a3d542608dd680a7046402940578c661384307405383ba00ec2dc804f9e5e3d647a58e6f1d761d9c6eb403b807e02f40268065009e00ec398809d208a070c27b843d08ba2b5201dc04f017a00fc01d805700be06ec1be837906221fe427b8418809f02f401f804f208a027429a843d0aaa117c0a4404f809e014a032c0bd007e010409a85ff11de017c04e904508be070c21e405f8516014a02bc28900a702f401f826906c60d34124809f00a60de2020c1190081014e27b836080830104811404d817a00fc3c4804d00a61a6401d809d021617fc02b836f051e0f7a02bc21306da1422029c04d0f1203440268789017a00fc02a809d02ae01dc0298375051e03ba029c24906da014a02ac04f04d20d94029c21301dd013e1ba828b01dd01363c4803f034e0464020c04d10e20d8c1b2836700810136026826906c60d94020c2490426010403b404d807e0a2408380bf008303842ff403b81b209a41b185088057094c06140298b72))) (q (q (ReplayFast.packedGroup 6 0x52007c091000a00040208003003e05946ae80131c5e003c0284013812200cc00040038002024400280130006008c0c8801a8007005404880050076005c001822f0679000e00a8091000a009407a800311e215642dc8006804b00040488033000a0114007807e802f024400283728027024400280010372008c00d400394020052000c0010122001404140018122008c0018001003e004c0208015000a16e479f80071e7a0ebc45b804e8027001400d801f00060d4c0178040800302440118003000a006c0098001046e16e475c84d302f235641228af500fe281400b806e802702440118003002600142dc808a8027024401180030026001408c85b9004a3562009c0150122008c0018005210608942dc8eb91e7e22841f687290ee63cf459980068007001400d8003000a022400983eb00f20fbc50282451ab9004e020800501123d640768f548007001401d80f500063574009800500ee01040fb8f588047024400285b5007d00560138023002a0b12013c0151dee00147974023800a179a00ac07b001b19540208015001a16e4011804103ba01240258f3d004e03d42d8901716de3d02013c0150112011c01180490082191479e4023808200540068089004e07742da801b0372008c0038f3f1e7a09940274027808200542dc800c80471014196802706422812006c0891e76008c01581b9001900ae0ee8f450096010c052402380563cea00ac0391e7600341e681dd002a3574008822b0d4600c426b401580723cec0068015004600c600087e31ead008e79d83cd03ba135c35187e3044a3d5c502802307d6105c23c87ad1e8900561e68041003200547a280311c5d00e62dc803d1d72014c6ac83cd008200e400c80151e6a38ac018c0350062063201ec053008200f400a84151e81014e02080110b721054003404180820262013c191004d010602980711de601047894053800a0262027c03b01e9001e0038f40809700640484049800e3cd2005c03500163854005801500423e2a022c013001e3d140198e2e807b356408c8e2a8007000c0e3403b80061e2201ac003204500c6043873c8053071407140278002074a010c0e9000d007e0028088803700347a14003800616e400d400380060076002808080073cf4001801d0051000e001801d00423ca4773801f0036126400e80fb0066034471580271e7e3d042d3861b01ea00c46ac8133147210ac328815501b612143b781ad19cd00c600e801f003612640138f3f0b6a3d0c7a085a70c3603d40198e2b001e089c02e8ce701420222013c01d0036007c07d806714bd008600e8f368007007479b801d00363ca4014801f01f6000c24c85b51e86019c7a08f3f045a169c30d80f5004202240dc804b1ab2025c00883010739008600d80291e82007c1b5815f1495007600d8005000e009c405401b8036034c00e88471e5e00c47ac80211dda00cc27890831e8a07fc11285d30dae1b6c3258a6f1aba2bd47ab8f5500ee1e52010c01d1e96077400e8031001a3d6400d80d3108e3cbc17a80cd003e03ec35980a301ea00ec033819f01363d1200ec031003603342db803500163b8401a800b0062043400f898d0139006e010801b0039008600d8f4b0016006c05b401d9e2600147a5401b804200f4010801d008a007c010801d00361f6c016401b8036008400e82208043006c00f80fb01a238bc7768f3b00420e0c04280010076357419a805e8037001400f80fb01a2012400d8f568093001479d8001035d006e0028e2f003e03ec06880051e76006c7a280171eaa01dc2d780890cb63d643b78777001a1afc516401b9eb2006c0fe8165009e022200dc0031eae012400d870b035d006e7978f570092007c06980fb01a2357419b81890b6e405c2ac8f5b01420c6c676842101b6006a027cd5d001e0172024cf59011210ac11a823f02aa00246ae878319da3d54868825301861562010c021006300f479d402180423d1400680d3003e03ec06880a700763cbc015c7e71ab9008600f87db001600b200fc049006200ac00f80cf109200a47a28ebb002e008477682a5009e3d5c34e8f2e809f007c0188029005621240108eed054a3d147a58017019e3aec027800d046e008c7ac80771e5e07dc0d581ed04ce03d40ff82251aba0e2c3d58310809f00c4014804f046e0032027c02b00623d147a58ced076229844244021803e00ac01880291e8a21240678ebb00ee3cbc006804f1aba00840a18f56804308bc010404f803e00ac01880291e8a3d2c4248017019e3aec797805b0ca500c6024802b1e7600c4001804f0e160032027c02b003e012479d80cf1d763cbc01881fd1eae21246ae800f0f3d0126027800500560542018c02b00a600c401ac00502a100c601580531dda3cec04481af003e00ac42480cf1d763cec01a800919da003c6ae80f11eae3d2c01880371eb23d5420481e9058618d40aa8495044a01242df85e280a7013c044802b109200547a5805180ba3d62027c0510056007c0658053009e394a029c00b051a00b2028c02b007b001c7b2402b8b7200f40158f28807b00ac03d800500a63bba015c041113e16e402a8041007a0224015801f019638ac00a807d005100f6020807500a200f409840518056010403a801f0196014479a8e2d0fd6356a028c041003e07f404680cb000616e47158d59095e) (ReplayFast.packedGroup 2 0x35640038025082a0102000c041002a00040488165001e000c00f80050b7200cc79e8f3f000e00242d3842b006a00dc07a826b04e20d9c12e816c8013005404880010006007c0028ce71c56002411a842b000d003e00a8001012200147aa800f1eae0104001801f1eb2169c0098d5d006a090407a401380e6)) (q (ReplayFast.packedGroup 1 0x132006c0150002000c0028007005208ac008880901ce00b2004c5b90009001e0368002800b0074001c00d00030054000800f0122000c00f80050b72) (ReplayFast.packedGroup 0 0x1200340028015000e000c00080350b6e035c00580210032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29662 : (runProg 6 (evenMask 217) (s29662,get4 s29662 0) p29662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h85 h89 h105 h114 h115 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u123 (R u115 (R u113 Z2603 113) 115) 123)
  have u119 := (R u123 (R u115 (R u113 Z2612 113) 115) 123)
  have u99 := (R u123 (R u115 (R u113 Z2615 113) 115) 123)
  have u83 := (R u123 (R u115 (R u113 Z2616 113) 115) 123)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s29662 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4780,(R (R Z7833 u116 116) u119 119),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z990,Z5420,Z990,Z990⟩,⟨Z1954,Z6370,Z1954,Z1954⟩,⟨(R u57 Z3124 57),(R Z7133 u119 119),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z300,Z4946,Z300,Z300⟩,⟨(R u32 Z1216 32),Z5686,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2159 u58 58),(R Z6606 u116 116),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3392,(R Z7345 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z522,Z5114,Z522,Z522⟩,⟨Z1508,Z5962,Z1508,Z1508⟩,⟨(R u48 Z2363 48),(R (R Z6833 u89 89) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3613,(R (R Z7516 u89 89) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z677,Z5256,Z677,Z677⟩,⟨(R u96 Z1658 96),(R Z6136 u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7004 u99 99),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3823,(R (R Z7661 u85 85) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z157,Z4817,Z157,Z157⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5479,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1977,(R (R Z6428 u83 83) u116 116),Z1977,Z1977⟩,⟨(R u122 Z3190 122),(R Z7195 u105 105),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R Z349 u67 67),Z5028,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5743,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2237 u99 99) u105 105),(R (R Z6660 u116 116) u119 119),(R (R Z2237 u99 99) u105 105),(R (R Z2237 u99 99) u105 105)⟩,⟨Z3446,(R Z7378 u105 105),Z3446,Z3446⟩⟩,⟨⟨(R Z563 u67 67),Z5147,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1547 96),Z6012,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),(R Z6890 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3645,(R (R Z7546 u105 105) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z736,Z5279,Z736,Z736⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6186 u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7049 u119 119),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3864,(R (R (R Z7698 u89 89) u99 99) u105 105),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1138,Z5541,Z1138,Z1138⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z6474 u85 85),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7241 u89 89) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z383,Z5062,Z383,Z383⟩,⟨(R Z1385 u59 59),Z5794,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u112 Z2286 112),(R Z6741 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3491,(R (R Z7427 u85 85) u105 105),Z3491,Z3491⟩⟩,⟨⟨Z616,Z5183,Z616,Z616⟩,⟨(R u32 Z1581 32),(R Z6058 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2471 48),Z6932,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3703,(R (R (R Z7584 u83 83) u89 89) u119 119),Z3703,Z3703⟩⟩,⟨⟨Z767,Z5302,Z767,Z767⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6270 u116 116),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u122 Z2991 122),(R Z7083 u85 85),(R u122 Z2991 122),(R u122 Z2991 122)⟩,⟨Z3886,(R (R Z7722 u89 89) u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4910,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1167,Z5580,Z1167,Z1167⟩,⟨(R u112 Z2064 112),(R Z6530 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3331,(R Z7309 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z486,Z5088,Z486,Z486⟩,⟨(R u96 Z1456 96),Z5841,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2335,(R Z6799 u105 105),Z2335,Z2335⟩,⟨Z3528,(R Z7473 u105 105),Z3528,Z3528⟩⟩,⟨⟨Z651,Z5224,Z651,Z651⟩,⟨(R u32 Z1642 32),Z6102,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2645,(R (R Z6971 u85 85) u89 89),Z2645,Z2645⟩,⟨Z3761,(R (R (R Z7634 u85 85) u89 89) u99 99),Z3761,Z3761⟩⟩,⟨⟨Z895,Z5362,Z895,Z895⟩,⟨(R (R Z1918 u97 97) u117 117),Z6320,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u123 (R u115 Z3045 115) 123),(R Z7108 u85 85),(R u123 (R u115 Z3045 115) 123),(R u123 (R u115 Z3045 115) 123)⟩,⟨Z4760,(R (R Z7777 u99 99) u105 105),Z4760,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,Z5429,Z999,Z999⟩,⟨Z1958,(R Z6386 u119 119),Z1958,Z1958⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7141 u99 99) u119 119),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z320,Z4971,Z320,Z320⟩,⟨(R u96 Z1229 96),Z5703,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u122 Z2178 122),(R Z6614 u119 119),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3397,(R (R Z7349 u89 89) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5131,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1516 u85 85),(R Z5982 u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2378 112),(R Z6841 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3617,Z7523,Z3617,Z3617⟩⟩,⟨⟨Z694,Z5261,Z694,Z694⟩,⟨Z1727,(R Z6142 u105 105),Z1727,Z1727⟩,⟨Z2780,(R Z7017 u105 105),Z2780,Z2780⟩,⟨Z3827,(R (R (R Z7669 u85 85) u105 105) u119 119),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4842,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1100,Z5501,Z1100,Z1100⟩,⟨Z1988,(R Z6448 u83 83),Z1988,Z1988⟩,⟨(R Z3232 u59 59),(R Z7211 u119 119),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨Z354,Z5035,Z354,Z354⟩,⟨Z1324,Z5749,Z1324,Z1324⟩,⟨(R u48 Z2249 48),Z6686,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3454,(R Z7399 u85 85),Z3454,Z3454⟩⟩,⟨⟨Z568,Z5160,Z568,Z568⟩,⟨(R u96 Z1558 96),Z6034,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2428 112),(R Z6894 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3661,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3661,Z3661⟩⟩,⟨⟨Z740,Z5286,Z740,Z740⟩,⟨Z1818,Z6202,Z1818,Z1818⟩,⟨Z2864,(R Z7059 u99 99),Z2864,Z2864⟩,⟨Z3874,(R (R Z7704 u89 89) u99 99),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1143 u85 85),Z5559,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2030,(R Z6490 u85 85),Z2030,Z2030⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7247 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z405,Z5066,Z405,Z405⟩,⟨(R u32 Z1418 32),Z5813,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2302,Z6754,Z2302,Z2302⟩,⟨Z3498,(R Z7436 u89 89),Z3498,Z3498⟩⟩,⟨⟨Z622,Z5189,Z622,Z622⟩,⟨(R u96 Z1601 96),Z6070,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),Z6938,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3710,(R (R Z7597 u83 83) u99 99),Z3710,Z3710⟩⟩,⟨⟨Z775,Z5306,Z775,Z775⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6278 u119 119),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z7090,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,⟨Z4737,(R (R Z7734 u99 99) u105 105),Z4737,Z4737⟩⟩⟩,⟨⟨⟨Z277,Z4916,Z277,Z277⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5597,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2071 112),(R Z6542 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3339,(R (R Z7321 u83 83) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z495,Z5094,Z495,Z495⟩,⟨Z1471,Z5862,Z1471,Z1471⟩,⟨(R Z2342 u105 105),(R Z6808 u83 83),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3555,(R Z7491 u83 83),Z3555,Z3555⟩⟩,⟨⟨Z659,Z5230,Z659,Z659⟩,⟨(R u96 Z1646 96),Z6112,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6982 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3793,(R (R Z7638 u85 85) u89 89),Z3793,Z3793⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5381,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6328 u116 116),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z3077 u59 59),(R Z7113 u85 85),(R Z3077 u59 59),(R Z3077 u59 59)⟩,⟨Z4764,(R (R Z7797 u105 105) u116 116),Z4764,Z4764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4805,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u83 83),Z5456,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1963,(R (R Z6408 u83 83) u89 89),Z1963,Z1963⟩,⟨Z3158,(R Z7153 u105 105),Z3158,Z3158⟩⟩,⟨⟨Z328,Z4994,Z328,Z328⟩,⟨(R u96 Z1241 96),Z5712,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u122 Z2182 122),(R (R Z6632 u105 105) u116 116),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3420,(R Z7358 u119 119),Z3420,Z3420⟩⟩,⟨⟨Z544,Z5137,Z544,Z544⟩,⟨(R u32 Z1523 32),(R Z5994 u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2388 112),(R Z6857 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3632,Z7530,Z3632,Z3632⟩⟩,⟨⟨Z706,Z5265,Z706,Z706⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6148 u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7023 u116 116) u119 119),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3831,(R (R Z7688 u89 89) u99 99),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z186,Z4850,Z186,Z186⟩,⟨Z1114,Z5525,Z1114,Z1114⟩,⟨Z1994,(R Z6456 u85 85),Z1994,Z1994⟩,⟨(R Z3236 u59 59),(R (R Z7227 u85 85) u89 89),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z360,Z5046,Z360,Z360⟩,⟨(R u122 Z1351 122),Z5764,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2259 48),Z6714,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3460,(R Z7404 u105 105),Z3460,Z3460⟩⟩,⟨⟨Z590,Z5170,Z590,Z590⟩,⟨(R u32 Z1573 32),Z6042,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),Z6907,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3668,(R (R Z7573 u83 83) u85 85),Z3668,Z3668⟩⟩,⟨⟨Z745,Z5291,Z745,Z745⟩,⟨Z1822,Z6230,Z1822,Z1822⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7064 u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z3878,(R (R Z7708 u89 89) u119 119),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z259,Z4888,Z259,Z259⟩,⟨Z1147,Z5564,Z1147,Z1147⟩,⟨(R u48 Z2041 48),(R Z6502 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3320,(R Z7265 u105 105),Z3320,Z3320⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z5070,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u32 Z1426 32),Z5826,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2312,(R Z6772 u105 105),Z2312,Z2312⟩,⟨Z3505,(R Z7443 u89 89),Z3505,Z3505⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5202,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1624,(R Z6076 u105 105),Z1624,Z1624⟩,⟨(R u112 Z2479 112),(R Z6950 u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3733,(R (R Z7606 u83 83) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5330,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6304 u85 85),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u123 Z3031 123),(R Z7097 u83 83),(R u123 Z3031 123),(R u123 Z3031 123)⟩,⟨Z4744,(R Z7749 u105 105),Z4744,Z4744⟩⟩⟩,⟨⟨⟨Z287,Z4926,Z287,Z287⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5658,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u57 Z2086 57),(R Z6570 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,(R (R Z7326 u83 83) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z504,Z5104,Z504,Z504⟩,⟨Z1479,Z5879,Z1479,Z1479⟩,⟨(R u48 Z2349 48),(R (R Z6818 u85 85) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3566,(R Z7502 u85 85),Z3566,Z3566⟩⟩,⟨⟨Z665,Z5236,Z665,Z665⟩,⟨(R u96 Z1650 96),(R Z6122 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2734,(R (R Z6986 u89 89) u116 116),Z2734,Z2734⟩,⟨Z3800,(R (R Z7645 u85 85) u105 105),Z3800,Z3800⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5395,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1932,(R Z6336 u119 119),Z1932,Z1932⟩,⟨Z3105,(R (R Z7121 u89 89) u105 105),Z3105,Z3105⟩,⟨Z4768,(R Z7803 u116 116),Z4768,Z4768⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,Z5464,Z1044,Z1044⟩,⟨Z1971,(R Z6420 u83 83),Z1971,Z1971⟩,⟨(R Z3181 u58 58),(R Z7177 u89 89),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z341,Z5000,Z341,Z341⟩,⟨Z1255,Z5724,Z1255,Z1255⟩,⟨Z2204,(R Z6649 u105 105),Z2204,Z2204⟩,⟨Z3434,(R Z7369 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z551,Z5143,Z551,Z551⟩,⟨(R u32 Z1533 32),(R Z6002 u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),(R (R Z6870 u116 116) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3639,(R Z7539 u105 105),Z3639,Z3639⟩⟩,⟨⟨Z721,Z5271,Z721,Z721⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6156 u119 119),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2797,(R Z7042 u89 89),Z2797,Z2797⟩,⟨Z3859,(R Z7692 u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4858,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1121,Z5537,Z1121,Z1121⟩,⟨Z2007,(R Z6464 u85 85),Z2007,Z2007⟩,⟨Z3264,(R (R Z7234 u85 85) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z378,Z5058,Z378,Z378⟩,⟨Z1368,Z5787,Z1368,Z1368⟩,⟨(R u112 Z2279 112),Z6732,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3465,(R (R Z7412 u83 83) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z600,Z5178,Z600,Z600⟩,⟨(R u32 Z1577 32),(R Z6050 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2457 48),(R Z6921 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3680,(R (R Z7580 u83 83) u89 89),Z3680,Z3680⟩⟩,⟨⟨Z749,Z5296,Z749,Z749⟩,⟨Z1832,(R Z6250 u89 89),Z1832,Z1832⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7074,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩,⟨Z3882,(R (R (R Z7714 u89 89) u105 105) u119 119),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z263,Z4904,Z263,Z263⟩,⟨Z1160,Z5571,Z1160,Z1160⟩,⟨(R u48 Z2048 48),(R Z6514 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3325,(R Z7277 u105 105),Z3325,Z3325⟩⟩,⟨⟨Z472,Z5077,Z472,Z472⟩,⟨(R u96 Z1440 96),Z5833,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2318,(R Z6795 u89 89),Z2318,Z2318⟩,⟨Z3521,(R Z7461 u105 105),Z3521,Z3521⟩⟩,⟨⟨Z646,Z5213,Z646,Z646⟩,⟨(R u32 Z1633 32),(R Z6086 u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2483 112),(R (R Z6960 u83 83) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3756,(R (R (R Z7614 u83 83) u105 105) u119 119),Z3756,Z3756⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5338,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,(R Z6308 u89 89),Z1899,Z1899⟩,⟨(R u123 Z3035 123),(R (R Z7101 u83 83) u116 116),(R u123 Z3035 123),(R u123 Z3035 123)⟩,⟨Z4754,(R (R Z7769 u99 99) u105 105),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4932,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1209 32),Z5671,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2136,(R (R Z6580 u99 99) u116 116),Z2136,Z2136⟩,⟨Z3380,(R (R Z7336 u85 85) u105 105),Z3380,Z3380⟩⟩,⟨⟨(R Z511 u66 66),Z5109,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1485,Z5934,Z1485,Z1485⟩,⟨(R u48 Z2359 48),(R Z6829 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3578,(R Z7512 u89 89),Z3578,Z3578⟩⟩,⟨⟨Z669,Z5250,Z669,Z669⟩,⟨(R u96 Z1654 96),Z6130,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2754,(R Z6994 u105 105),Z2754,Z2754⟩,⟨Z3817,(R (R (R Z7654 u85 85) u99 99) u116 116),Z3817,Z3817⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5406,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1943,(R Z6356 u85 85),Z1943,Z1943⟩,⟨Z3115,(R Z7127 u89 89),Z3115,Z3115⟩,⟨Z4775,(R (R Z7822 u105 105) u116 116),Z4775,Z4775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4782,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,Z5422,Z991,Z991⟩,⟨Z1955,(R Z6374 u105 105),Z1955,Z1955⟩,⟨Z3134,(R (R Z7138 u99 99) u105 105),Z3134,Z3134⟩⟩,⟨⟨Z308,Z4950,Z308,Z308⟩,⟨(R u32 Z1218 32),Z5687,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2162 u58 58),(R Z6608 u116 116),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3393,(R (R Z7346 u89 89) u105 105),Z3393,Z3393⟩⟩,⟨⟨Z531,Z5116,Z531,Z531⟩,⟨(R (R Z1513 u85 85) u89 89),Z5964,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2364 48),(R Z6834 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3614,(R Z7517 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z678,Z5257,Z678,Z678⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨Z2774,(R (R Z7005 u99 99) u119 119),Z2774,Z2774⟩,⟨Z3824,(R (R Z7663 u85 85) u119 119),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z158,Z4818,Z158,Z158⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5480,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1978,(R Z6432 u83 83),Z1978,Z1978⟩,⟨(R u122 Z3191 122),(R Z7202 u83 83),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R Z351 u67 67),Z5030,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1307,Z5744,Z1307,Z1307⟩,⟨(R u48 Z2243 48),(R Z6670 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3447,(R (R Z7379 u105 105) u119 119),Z3447,Z3447⟩⟩,⟨⟨(R Z564 u67 67),Z5151,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1548 96),(R Z6014 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),Z6891,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3647,(R Z7547 u105 105),Z3647,Z3647⟩⟩,⟨⟨Z737,Z5280,Z737,Z737⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6188 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7055 u83 83),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3866,(R (R (R Z7699 u89 89) u99 99) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,Z5543,Z1139,Z1139⟩,⟨(R Z2027 u119 119),(R Z6476 u85 85),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7242 u89 89) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z385,Z5063,Z385,Z385⟩,⟨(R u123 Z1405 123),Z5807,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u112 Z2287 112),(R Z6742 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3493,(R Z7429 u85 85),Z3493,Z3493⟩⟩,⟨⟨Z617,Z5184,Z617,Z617⟩,⟨(R u32 Z1582 32),Z6062,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),(R Z6933 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3704,(R (R Z7587 u83 83) u89 89),Z3704,Z3704⟩⟩,⟨⟨Z768,Z5303,Z768,Z768⟩,⟨(R Z1866 u99 99),(R Z6272 u116 116),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7084 u89 89),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩,⟨Z4733,(R (R Z7723 u89 89) u119 119),Z4733,Z4733⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4912,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1172,Z5582,Z1172,Z1172⟩,⟨(R u112 Z2065 112),(R Z6532 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3333,Z7310,Z3333,Z3333⟩⟩,⟨⟨Z488,Z5091,Z488,Z488⟩,⟨(R u96 Z1457 96),Z5849,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2336,(R Z6800 u116 116),Z2336,Z2336⟩,⟨Z3531,(R Z7474 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z652,Z5225,Z652,Z652⟩,⟨(R u96 Z1643 96),Z6106,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2646,(R (R Z6973 u85 85) u99 99),Z2646,Z2646⟩,⟨Z3762,(R (R Z7635 u85 85) u89 89),Z3762,Z3762⟩⟩,⟨⟨Z897,Z5368,Z897,Z897⟩,⟨(R Z1919 u97 97),(R Z6322 u105 105),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u123 (R Z3048 u121 121) 123),(R (R Z7109 u85 85) u99 99),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩,⟨Z4761,(R (R (R Z7778 u99 99) u105 105) u119 119),Z4761,Z4761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z5453,Z1005,Z1005⟩,⟨Z1959,(R (R Z6402 u83 83) u85 85),Z1959,Z1959⟩,⟨(R Z3154 u121 121),(R Z7145 u105 105),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4972,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5704,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u122 Z2179 122),(R Z6616 u119 119),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3399,(R Z7352 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z539,Z5132,Z539,Z539⟩,⟨(R u32 Z1520 32),(R Z5986 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2385 112),(R (R Z6849 u99 99) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3618,(R Z7524 u105 105),Z3618,Z3618⟩⟩,⟨⟨Z695,Z5262,Z695,Z695⟩,⟨Z1730,(R Z6143 u105 105),Z1730,Z1730⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7018 u105 105) u119 119),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3828,(R (R Z7672 u85 85) u105 105),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4843,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1101,Z5505,Z1101,Z1101⟩,⟨Z1989,(R (R Z6450 u85 85) u89 89),Z1989,Z1989⟩,⟨(R Z3233 u59 59),(R (R Z7216 u83 83) u89 89),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z356,Z5036,Z356,Z356⟩,⟨(R Z1329 u58 58),Z5757,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u48 Z2253 48),Z6688,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3455,(R Z7400 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z580,Z5164,Z580,Z580⟩,⟨(R u96 Z1559 96),Z6036,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2429 112),Z6896,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3663,(R (R Z7568 u83 83) u85 85),Z3663,Z3663⟩⟩,⟨⟨Z741,Z5287,Z741,Z741⟩,⟨Z1819,(R Z6206 u105 105),Z1819,Z1819⟩,⟨Z2865,Z7060,Z2865,Z2865⟩,⟨Z3875,(R (R Z7705 u89 89) u105 105),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4876,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1144 u85 85),Z5561,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2035 48),(R Z6492 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3317,(R Z7250 u105 105),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z434 65),Z5067,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1419 32),Z5815,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2304,(R Z6757 u105 105),Z2304,Z2304⟩,⟨Z3500,(R (R Z7437 u89 89) u105 105),Z3500,Z3500⟩⟩,⟨⟨Z628,Z5192,Z628,Z628⟩,⟨(R u96 Z1602 96),Z6071,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),(R Z6939 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3715,(R (R (R Z7598 u83 83) u99 99) u105 105),Z3715,Z3715⟩⟩,⟨⟨Z777,Z5308,Z777,Z777⟩,⟨(R Z1870 u116 116),Z6294,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7091 u119 119),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,⟨Z4739,(R (R Z7737 u99 99) u119 119),Z4739,Z4739⟩⟩⟩,⟨⟨⟨Z281,Z4920,Z281,Z281⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5603,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2073 112),(R Z6548 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3341,(R Z7322 u83 83),Z3341,Z3341⟩⟩,⟨⟨Z497,Z5097,Z497,Z497⟩,⟨Z1472,Z5865,Z1472,Z1472⟩,⟨(R Z2343 u105 105),(R (R Z6809 u83 83) u99 99),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3559,(R Z7493 u83 83),Z3559,Z3559⟩⟩,⟨⟨Z660,Z5231,Z660,Z660⟩,⟨(R u96 Z1647 96),Z6114,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6983 u89 89) u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3794,(R (R (R Z7639 u85 85) u89 89) u119 119),Z3794,Z3794⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5389,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1924,Z6330,Z1924,Z1924⟩,⟨(R Z3078 u58 58),(R Z7118 u89 89),(R Z3078 u58 58),(R Z3078 u58 58)⟩,⟨Z4765,(R Z7798 u105 105),Z4765,Z4765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1037 u83 83) u116 116),Z5459,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1966,(R Z6410 u83 83),Z1966,Z1966⟩,⟨Z3168,(R (R Z7154 u105 105) u119 119),Z3168,Z3168⟩⟩,⟨⟨Z329,Z4995,Z329,Z329⟩,⟨(R u96 Z1242 96),Z5720,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2184 u105 105),(R Z6634 u105 105),(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3428,Z7361,Z3428,Z3428⟩⟩,⟨⟨Z545,Z5139,Z545,Z545⟩,⟨(R u32 Z1530 32),(R Z5996 u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2389 112),(R (R Z6863 u105 105) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3633,(R (R Z7532 u99 99) u105 105),Z3633,Z3633⟩⟩,⟨⟨Z714,Z5266,Z714,Z714⟩,⟨(R (R Z1737 u33 33) u50 50),Z6150,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z2786 u114 114),(R Z7027 u119 119),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3832,(R Z7689 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z187,Z4851,Z187,Z187⟩,⟨Z1115,Z5530,Z1115,Z1115⟩,⟨Z1996,(R (R Z6458 u85 85) u99 99),Z1996,Z1996⟩,⟨(R u123 Z3249 123),(R Z7228 u85 85),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨Z366,Z5053,Z366,Z366⟩,⟨(R u122 Z1353 122),Z5767,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2260 48),(R Z6720 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3462,Z7406,Z3462,Z3462⟩⟩,⟨⟨Z591,Z5172,Z591,Z591⟩,⟨(R u32 Z1574 32),Z6044,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),(R Z6910 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3670,(R (R (R Z7574 u83 83) u85 85) u119 119),Z3670,Z3670⟩⟩,⟨⟨Z746,Z5292,Z746,Z746⟩,⟨Z1826,(R Z6244 u83 83),Z1826,Z1826⟩,⟨(R Z2892 u116 116),(R Z7071 u89 89),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3879,(R Z7711 u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z260,Z4894,Z260,Z260⟩,⟨Z1148,Z5565,Z1148,Z1148⟩,⟨(R u48 Z2044 48),(R (R Z6506 u89 89) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3321,(R (R Z7272 u105 105) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z459,Z5071,Z459,Z459⟩,⟨(R u32 Z1430 32),Z5827,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2313,(R Z6773 u116 116),Z2313,Z2313⟩,⟨Z3506,(R Z7446 u105 105),Z3506,Z3506⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5206,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6080 u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2480 112),(R Z6952 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3735,(R (R Z7608 u83 83) u119 119),Z3735,Z3735⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5331,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6305 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u123 Z3032 123),(R (R Z7098 u83 83) u99 99),(R u123 Z3032 123),(R u123 Z3032 123)⟩,⟨Z4745,(R (R Z7750 u105 105) u119 119),Z4745,Z4745⟩⟩⟩,⟨⟨⟨Z289,Z4929,Z289,Z289⟩,⟨Z1201,Z5662,Z1201,Z1201⟩,⟨(R u57 Z2089 57),(R Z6572 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,(R (R Z7328 u83 83) u119 119),Z3372,Z3372⟩⟩,⟨⟨(R Z506 u66 66),Z5106,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1480,Z5887,Z1480,Z1480⟩,⟨(R u48 Z2350 48),(R (R Z6822 u85 85) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3572,(R (R Z7503 u85 85) u99 99),Z3572,Z3572⟩⟩,⟨⟨Z666,Z5242,Z666,Z666⟩,⟨(R u96 Z1651 96),(R Z6124 u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2748,(R Z6987 u89 89),Z2748,Z2748⟩,⟨Z3810,(R (R Z7646 u85 85) u116 116),Z3810,Z3810⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5396,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1934,Z6346,Z1934,Z1934⟩,⟨(R u57 Z3106 57),(R (R Z7122 u89 89) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩,⟨Z4769,(R (R Z7804 u116 116) u119 119),Z4769,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4812,Z141,Z141⟩,⟨(R (R Z1063 u5 5) u17 17),Z5473,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1972,(R (R Z6421 u83 83) u105 105),Z1972,Z1972⟩,⟨Z3182,(R Z7181 u105 105),Z3182,Z3182⟩⟩,⟨⟨Z342,Z5001,Z342,Z342⟩,⟨(R u57 Z1258 57),Z5727,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R Z2212 u59 59),(R Z6650 u105 105),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3437,(R Z7370 u105 105),Z3437,Z3437⟩⟩,⟨⟨(R Z559 u67 67),Z5144,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1534 32),(R Z6003 u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),Z6885,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3641,(R Z7540 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z723,Z5272,Z723,Z723⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6168,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2807,Z7045,Z2807,Z2807⟩,⟨Z3860,(R (R Z7693 u89 89) u119 119),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4860,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1133,Z5538,Z1133,Z1133⟩,⟨Z2018,(R (R Z6466 u85 85) u105 105),Z2018,Z2018⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7238 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z379,Z5059,Z379,Z379⟩,⟨Z1371,Z5788,Z1371,Z1371⟩,⟨(R u112 Z2280 112),Z6733,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3467,(R (R Z7416 u83 83) u105 105),Z3467,Z3467⟩⟩,⟨⟨Z606,Z5179,Z606,Z606⟩,⟨(R u32 Z1578 32),(R Z6052 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2461 48),Z6922,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3684,(R (R (R Z7581 u83 83) u89 89) u105 105),Z3684,Z3684⟩⟩,⟨⟨Z761,Z5298,Z761,Z761⟩,⟨Z1834,Z6262,Z1834,Z1834⟩,⟨(R u122 Z2984 122),(R Z7075 u105 105),(R u122 Z2984 122),(R u122 Z2984 122)⟩,⟨Z3883,(R (R Z7717 u89 89) u105 105),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z265,Z4906,Z265,Z265⟩,⟨Z1161,Z5575,Z1161,Z1161⟩,⟨(R u48 Z2050 48),(R Z6516 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3326,(R Z7282 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z475,Z5082,Z475,Z475⟩,⟨(R u96 Z1444 96),Z5834,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2319,Z6796,Z2319,Z2319⟩,⟨Z3524,(R (R Z7468 u105 105) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z647,Z5214,Z647,Z647⟩,⟨(R u32 Z1635 32),(R Z6088 u119 119),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2484 112),(R Z6961 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3758,(R (R Z7617 u83 83) u105 105),Z3758,Z3758⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5356,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1901,Z6310,Z1901,Z1901⟩,⟨(R u123 (R u115 Z3042 115) 123),(R Z7102 u83 83),(R u123 (R u115 Z3042 115) 123),(R u123 (R u115 Z3042 115) 123)⟩,⟨Z4756,(R (R Z7770 u99 99) u116 116),Z4756,Z4756⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4933,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1210 32),Z5679,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2145,(R (R Z6586 u99 99) u119 119),Z2145,Z2145⟩,⟨Z3384,(R (R Z7337 u85 85) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z512,Z5110,Z512,Z512⟩,⟨Z1486,Z5954,Z1486,Z1486⟩,⟨(R u48 Z2360 48),(R (R Z6830 u89 89) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3579,(R (R Z7513 u89 89) u99 99),Z3579,Z3579⟩⟩,⟨⟨Z670,Z5251,Z670,Z670⟩,⟨(R u96 Z1655 96),Z6131,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6997 u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3818,(R (R Z7655 u85 85) u99 99),Z3818,Z3818⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5407,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1950,(R Z6358 u89 89),Z1950,Z1950⟩,⟨(R u57 Z3117 57),Z7129,(R u57 Z3117 57),(R u57 Z3117 57)⟩,⟨Z4777,(R (R Z7823 u105 105) u119 119),Z4777,Z4777⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z4785,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z992,Z5423,Z992,Z992⟩,⟨Z1956,(R Z6380 u116 116),Z1956,Z1956⟩,⟨Z3141,(R (R Z7139 u99 99) u116 116),Z3141,Z3141⟩⟩,⟨⟨Z309,Z4951,Z309,Z309⟩,⟨(R u32 Z1219 32),Z5691,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u122 Z2176 122),Z6610,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3394,(R (R Z7347 u89 89) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5122,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5966,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2375 112),(R (R Z6835 u89 89) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3615,(R (R Z7518 u89 89) u119 119),Z3615,Z3615⟩⟩,⟨⟨Z679,Z5258,Z679,Z679⟩,⟨Z1723,Z6140,Z1723,Z1723⟩,⟨Z2775,(R Z7009 u105 105),Z2775,Z2775⟩,⟨Z3825,(R (R (R Z7667 u85 85) u105 105) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z159,Z4819,Z159,Z159⟩,⟨Z1095,Z5484,Z1095,Z1095⟩,⟨Z1983,(R (R Z6434 u83 83) u119 119),Z1983,Z1983⟩,⟨Z3208,(R Z7204 u89 89),Z3208,Z3208⟩⟩,⟨⟨(R Z352 u67 67),Z5032,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1315,Z5745,Z1315,Z1315⟩,⟨(R u48 Z2247 48),(R Z6672 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3451,(R Z7382 u105 105),Z3451,Z3451⟩⟩,⟨⟨Z565,Z5152,Z565,Z565⟩,⟨(R u96 Z1556 96),Z6030,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2410 48),(R Z6892 u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3649,(R (R Z7548 u105 105) u119 119),Z3649,Z3649⟩⟩,⟨⟨Z738,Z5284,Z738,Z738⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6190 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2840,(R Z7056 u85 85),Z2840,Z2840⟩,⟨Z3868,(R (R Z7700 u89 89) u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4870,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,Z5557,Z1140,Z1140⟩,⟨(R (R Z2028 u99 99) u119 119),(R (R Z6478 u85 85) u119 119),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7243 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z403,Z5064,Z403,Z403⟩,⟨(R (R Z1407 u83 83) u89 89),Z5809,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2295,(R Z6744 u119 119),Z2295,Z2295⟩,⟨Z3495,(R Z7434 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z618,Z5185,Z618,Z618⟩,⟨(R u96 Z1599 96),Z6064,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),(R Z6934 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3706,(R (R Z7590 u83 83) u105 105),Z3706,Z3706⟩⟩,⟨⟨Z773,Z5304,Z773,Z773⟩,⟨(R (R Z1867 u99 99) u116 116),Z6274,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7085,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩,⟨Z4734,(R Z7726 u89 89),Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4913,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1173,Z5583,Z1173,Z1173⟩,⟨(R u112 Z2067 112),(R Z6536 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3335,(R Z7313 u105 105),Z3335,Z3335⟩⟩,⟨⟨Z489,Z5092,Z489,Z489⟩,⟨(R u96 Z1458 96),Z5852,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2337,(R Z6802 u119 119),Z2337,Z2337⟩,⟨Z3533,(R (R Z7475 u116 116) u119 119),Z3533,Z3533⟩⟩,⟨⟨Z654,Z5227,Z654,Z654⟩,⟨(R u96 Z1644 96),Z6108,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2647,(R (R Z6975 u85 85) u105 105),Z2647,Z2647⟩,⟨Z3763,(R (R (R Z7636 u85 85) u89 89) u105 105),Z3763,Z3763⟩⟩,⟨⟨Z900,Z5374,Z900,Z900⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6324 u105 105),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z3052,(R (R Z7111 u85 85) u105 105),Z3052,Z3052⟩,⟨Z4762,(R (R Z7781 u99 99) u105 105),Z4762,Z4762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4802,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,Z5454,Z1027,Z1027⟩,⟨Z1960,(R (R Z6404 u83 83) u85 85),Z1960,Z1960⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7146 u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4973,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5706,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2180,Z6628,Z2180,Z2180⟩,⟨Z3415,(R Z7355 u105 105),Z3415,Z3415⟩⟩,⟨⟨Z541,Z5133,Z541,Z541⟩,⟨(R u32 Z1521 32),Z5990,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2386 112),(R (R Z6850 u99 99) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3619,(R Z7525 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z697,Z5263,Z697,Z697⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6144 u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7021 u105 105),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3829,(R (R (R Z7674 u85 85) u116 116) u119 119),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z184,Z4847,Z184,Z184⟩,⟨Z1102,Z5508,Z1102,Z1102⟩,⟨Z1990,(R (R Z6452 u85 85) u89 89),Z1990,Z1990⟩,⟨(R Z3234 u59 59),(R Z7217 u83 83),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z357,Z5041,Z357,Z357⟩,⟨(R Z1333 u58 58),Z5759,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2254 48),(R Z6698 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3456,Z7401,Z3456,Z3456⟩⟩,⟨⟨Z581,Z5166,Z581,Z581⟩,⟨(R u96 Z1560 96),Z6038,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2430 112),(R Z6897 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3665,(R (R (R Z7569 u83 83) u85 85) u99 99),Z3665,Z3665⟩⟩,⟨⟨Z743,Z5288,Z743,Z743⟩,⟨Z1820,(R Z6212 u116 116),Z1820,Z1820⟩,⟨Z2866,(R Z7061 u105 105),Z2866,Z2866⟩,⟨Z3876,(R (R Z7706 u89 89) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z247,Z4878,Z247,Z247⟩,⟨(R Z1145 u85 85),Z5562,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2038 48),(R Z6494 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3318,(R (R Z7258 u99 99) u105 105),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z437 65),Z5068,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1420 32),Z5816,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2305,(R Z6766 u83 83),Z2305,Z2305⟩,⟨Z3501,(R (R Z7438 u89 89) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z634,Z5196,Z634,Z634⟩,⟨(R u96 Z1606 96),Z6072,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2477 112),Z6941,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3716,(R (R (R Z7601 u83 83) u99 99) u119 119),Z3716,Z3716⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5309,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,(R Z6298 u83 83),Z1871,Z1871⟩,⟨(R u122 (R Z2998 u114 114) 122),(R (R Z7095 u83 83) u85 85),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩,⟨Z4742,(R Z7741 u105 105),Z4742,Z4742⟩⟩⟩,⟨⟨⟨Z282,Z4921,Z282,Z282⟩,⟨(R (R Z1198 u85 85) u119 119),Z5624,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2074 112),Z6552,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3351,(R (R Z7323 u83 83) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z498,Z5100,Z498,Z498⟩,⟨Z1474,Z5870,Z1474,Z1474⟩,⟨(R Z2344 u105 105),(R (R Z6811 u83 83) u105 105),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3560,(R (R Z7494 u83 83) u105 105),Z3560,Z3560⟩⟩,⟨⟨Z663,Z5233,Z663,Z663⟩,⟨(R u96 Z1648 96),(R Z6118 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6984 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3795,(R (R Z7642 u85 85) u89 89),Z3795,Z3795⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5390,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1930,Z6332,Z1930,Z1930⟩,⟨(R u123 (R u122 Z3081 122) 123),(R (R Z7119 u89 89) u99 99),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩,⟨Z4766,(R (R Z7799 u105 105) u119 119),Z4766,Z4766⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4807,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1040 u83 83) u116 116),Z5462,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1967,(R (R Z6414 u83 83) u99 99),Z1967,Z1967⟩,⟨(R Z3179 u58 58),(R Z7157 u105 105),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z330,Z4996,Z330,Z330⟩,⟨(R u96 Z1244 96),Z5721,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,(R Z6636 u105 105),Z2189,Z2189⟩,⟨Z3432,(R (R Z7363 u99 99) u105 105),Z3432,Z3432⟩⟩,⟨⟨Z548,Z5141,Z548,Z548⟩,⟨(R u32 Z1531 32),Z5998,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2401,(R (R Z6865 u105 105) u119 119),Z2401,Z2401⟩,⟨Z3635,(R (R Z7533 u99 99) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z719,Z5267,Z719,Z719⟩,⟨Z1749,Z6152,Z1749,Z1749⟩,⟨Z2795,(R Z7040 u83 83),Z2795,Z2795⟩,⟨Z3854,(R (R Z7690 u89 89) u105 105),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4854,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1116,Z5533,Z1116,Z1116⟩,⟨Z1997,(R (R Z6460 u85 85) u99 99),Z1997,Z1997⟩,⟨(R u123 Z3250 123),(R (R Z7231 u85 85) u105 105),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨Z374,Z5056,Z374,Z374⟩,⟨(R Z1354 u89 89),Z5777,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2261 48),Z6721,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3463,Z7410,Z3463,Z3463⟩⟩,⟨⟨Z593,Z5173,Z593,Z593⟩,⟨(R u32 Z1575 32),Z6046,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R Z6919 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3672,(R (R Z7578 u83 83) u89 89),Z3672,Z3672⟩⟩,⟨⟨Z747,Z5293,Z747,Z747⟩,⟨Z1828,(R Z6246 u85 85),Z1828,Z1828⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7072,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,⟨Z3880,(R (R (R Z7712 u89 89) u105 105) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z261,Z4900,Z261,Z261⟩,⟨Z1155,Z5566,Z1155,Z1155⟩,⟨(R u48 Z2045 48),(R (R Z6510 u89 89) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3322,(R Z7273 u105 105),Z3322,Z3322⟩⟩,⟨⟨Z470,Z5072,Z470,Z470⟩,⟨(R u32 Z1431 32),Z5828,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2314,(R Z6775 u119 119),Z2314,Z2314⟩,⟨Z3517,(R Z7449 u119 119),Z3517,Z3517⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5211,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),Z6082,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2481 112),(R Z6955 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3739,(R (R (R Z7612 u83 83) u105 105) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5332,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6306 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u123 (R u115 Z3033 115) 123),(R Z7099 u83 83),(R u123 (R u115 Z3033 115) 123),(R u123 (R u115 Z3033 115) 123)⟩,⟨Z4751,(R Z7753 u105 105),Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z293,Z4930,Z293,Z293⟩,⟨(R u32 Z1203 32),Z5666,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u57 Z2095 57),(R (R Z6574 u99 99) u105 105),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R (R Z7332 u85 85) u89 89),Z3375,Z3375⟩⟩,⟨⟨(R Z507 u66 66),Z5107,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1483,Z5895,Z1483,Z1483⟩,⟨(R u48 Z2351 48),(R (R Z6823 u85 85) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3575,(R Z7504 u85 85),Z3575,Z3575⟩⟩,⟨⟨Z667,Z5247,Z667,Z667⟩,⟨(R u96 Z1652 96),(R Z6126 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2749,(R (R Z6988 u89 89) u119 119),Z2749,Z2749⟩,⟨Z3813,(R (R Z7648 u85 85) u119 119),Z3813,Z3813⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5397,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1937,Z6348,Z1937,Z1937⟩,⟨Z3108,(R Z7123 u89 89),Z3108,Z3108⟩,⟨Z4773,(R (R Z7818 u105 105) u116 116),Z4773,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z4814,Z152,Z152⟩,⟨(R (R Z1064 u17 17) u53 53),Z5476,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1974,(R (R Z6422 u83 83) u105 105),Z1974,Z1974⟩,⟨(R Z3184 u58 58),(R Z7184 u119 119),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R Z347 u67 67),Z5007,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u57 Z1261 57),Z5731,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R Z2214 u59 59),(R Z6651 u105 105),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3439,(R Z7371 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R Z560 u67 67),Z5145,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1535 32),(R Z6006 u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2406 48),Z6887,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3642,(R Z7542 u119 119),Z3642,Z3642⟩⟩,⟨⟨Z724,Z5275,Z724,Z724⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6182 u83 83),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7046 u105 105),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3861,(R Z7696 u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4862,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1134,Z5539,Z1134,Z1134⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R Z6468 u85 85) u105 105),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7239 u89 89) u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z380,Z5060,Z380,Z380⟩,⟨Z1374,Z5791,Z1374,Z1374⟩,⟨(R u112 Z2281 112),(R Z6736 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3488,(R (R Z7419 u83 83) u119 119),Z3488,Z3488⟩⟩,⟨⟨Z612,Z5181,Z612,Z612⟩,⟨(R u32 Z1579 32),(R Z6054 u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2462 48),(R Z6925 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3699,(R (R (R Z7582 u83 83) u89 89) u116 116),Z3699,Z3699⟩⟩,⟨⟨Z764,Z5299,Z764,Z764⟩,⟨Z1857,(R Z6266 u105 105),Z1857,Z1857⟩,⟨(R u122 Z2985 122),(R Z7076 u116 116),(R u122 Z2985 122),(R u122 Z2985 122)⟩,⟨Z3884,(R (R Z7718 u89 89) u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z266,Z4907,Z266,Z266⟩,⟨Z1164,Z5576,Z1164,Z1164⟩,⟨(R u112 Z2058 112),(R (R Z6518 u89 89) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3327,(R Z7296 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R Z483 u9 9),Z5083,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1450 96),Z5837,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2329,(R Z6797 u99 99),Z2329,Z2329⟩,⟨Z3525,(R Z7469 u105 105),Z3525,Z3525⟩⟩,⟨⟨Z648,Z5217,Z648,Z648⟩,⟨(R u32 Z1636 32),Z6098,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2485 112),(R (R Z6964 u83 83) u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3759,(R (R (R Z7619 u83 83) u116 116) u119 119),Z3759,Z3759⟩⟩,⟨⟨Z883,Z5357,Z883,Z883⟩,⟨Z1906,(R Z6314 u99 99),Z1906,Z1906⟩,⟨(R u123 (R u115 Z3043 115) 123),(R (R Z7103 u83 83) u119 119),(R u123 (R u115 Z3043 115) 123),(R u123 (R u115 Z3043 115) 123)⟩,⟨Z4757,(R (R Z7772 u99 99) u119 119),Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4935,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1212 32),Z5680,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2151,(R (R Z6588 u99 99) u119 119),Z2151,Z2151⟩,⟨Z3385,(R Z7343 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z518,Z5111,Z518,Z518⟩,⟨Z1489,Z5956,Z1489,Z1489⟩,⟨(R u48 Z2361 48),(R Z6831 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3589,(R Z7514 u89 89),Z3589,Z3589⟩⟩,⟨⟨Z671,Z5252,Z671,Z671⟩,⟨(R u96 Z1656 96),Z6132,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7002 u99 99) u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3820,(R (R (R Z7656 u85 85) u99 99) u119 119),Z3820,Z3820⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5414,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1951,(R Z6359 u89 89),Z1951,Z1951⟩,⟨(R u57 Z3118 57),(R Z7130 u105 105),(R u57 Z3118 57),(R u57 Z3118 57)⟩,⟨Z4778,(R Z7826 u105 105),Z4778,Z4778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,Z5427,Z993,Z993⟩,⟨Z1957,Z6384,Z1957,Z1957⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7140 u99 99),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z310,Z4957,Z310,Z310⟩,⟨(R u32 Z1221 32),Z5692,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2177,Z6612,Z2177,Z2177⟩,⟨Z3395,(R Z7348 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5127,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5970,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2376 112),(R Z6838 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3616,(R Z7521 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z680,Z5259,Z680,Z680⟩,⟨Z1725,(R Z6141 u105 105),Z1725,Z1725⟩,⟨Z2776,(R (R Z7016 u105 105) u116 116),Z2776,Z2776⟩,⟨Z3826,(R (R Z7668 u85 85) u105 105),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z161,Z4822,Z161,Z161⟩,⟨Z1096,Z5487,Z1096,Z1096⟩,⟨Z1984,(R (R Z6436 u83 83) u119 119),Z1984,Z1984⟩,⟨Z3211,(R Z7208 u105 105),Z3211,Z3211⟩⟩,⟨⟨Z353,Z5034,Z353,Z353⟩,⟨Z1321,Z5746,Z1321,Z1321⟩,⟨(R u48 Z2248 48),(R Z6676 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3452,(R (R Z7384 u116 116) u119 119),Z3452,Z3452⟩⟩,⟨⟨Z567,Z5157,Z567,Z567⟩,⟨(R u96 Z1557 96),Z6032,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2411 48),Z6893,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3651,(R Z7551 u105 105),Z3651,Z3651⟩⟩,⟨⟨Z739,Z5285,Z739,Z739⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6198 u99 99),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2841,(R Z7057 u89 89),Z2841,Z2841⟩,⟨Z3873,(R (R (R Z7701 u89 89) u99 99) u119 119),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4871,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u85 85),Z5558,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2029 u99 99) u119 119),(R (R Z6480 u85 85) u119 119),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7244 u89 89) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z404,Z5065,Z404,Z404⟩,⟨(R u32 Z1414 32),Z5810,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2300,(R Z6753 u89 89),Z2300,Z2300⟩,⟨Z3496,(R (R Z7435 u89 89) u99 99),Z3496,Z3496⟩⟩,⟨⟨Z621,Z5186,Z621,Z621⟩,⟨(R u96 Z1600 96),(R Z6066 u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),(R Z6935 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3708,(R (R Z7593 u83 83) u119 119),Z3708,Z3708⟩⟩,⟨⟨Z774,Z5305,Z774,Z774⟩,⟨(R (R Z1868 u99 99) u116 116),Z6276,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7088 u105 105),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩,⟨Z4736,(R (R Z7729 u89 89) u119 119),Z4736,Z4736⟩⟩⟩,⟨⟨⟨Z276,Z4915,Z276,Z276⟩,⟨(R (R Z1195 u83 83) u85 85),Z5586,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2070 112),Z6538,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3337,(R (R Z7320 u83 83) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z491,Z5093,Z491,Z491⟩,⟨Z1466,Z5859,Z1466,Z1466⟩,⟨Z2341,(R (R Z6807 u83 83) u89 89),Z2341,Z2341⟩,⟨Z3540,(R (R Z7490 u83 83) u89 89),Z3540,Z3540⟩⟩,⟨⟨Z657,Z5228,Z657,Z657⟩,⟨(R u96 Z1645 96),Z6110,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2648,(R (R Z6978 u85 85) u119 119),Z2648,Z2648⟩,⟨Z3764,(R (R (R Z7637 u85 85) u89 89) u116 116),Z3764,Z3764⟩⟩,⟨⟨(R Z904 u17 17),Z5378,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6326 u116 116),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z7112 u85 85) u116 116),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩,⟨Z4763,(R (R (R Z7783 u99 99) u116 116) u119 119),Z4763,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4804,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1029,Z5455,Z1029,Z1029⟩,⟨Z1962,(R (R Z6406 u83 83) u89 89),Z1962,Z1962⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7152 u105 105) u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4975,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5707,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u122 Z2181 122),(R (R Z6630 u105 105) u116 116),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3417,(R Z7356 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z542,Z5136,Z542,Z542⟩,⟨(R u32 Z1522 32),Z5992,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2387 112),(R Z6856 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3620,(R Z7527 u119 119),Z3620,Z3620⟩⟩,⟨⟨Z702,Z5264,Z702,Z702⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6146 u116 116),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7022 u116 116),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3830,(R (R Z7678 u85 85) u119 119),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z185,Z4848,Z185,Z185⟩,⟨Z1105,Z5524,Z1105,Z1105⟩,⟨Z1993,(R Z6454 u85 85),Z1993,Z1993⟩,⟨Z3235,(R (R Z7220 u83 83) u105 105),Z3235,Z3235⟩⟩,⟨⟨Z359,Z5043,Z359,Z359⟩,⟨(R u122 Z1348 122),Z5760,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2255 48),(R Z6700 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3458,Z7403,Z3458,Z3458⟩⟩,⟨⟨Z588,Z5167,Z588,Z588⟩,⟨Z1572,Z6040,Z1572,Z1572⟩,⟨(R u112 Z2431 112),(R Z6906 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3666,(R (R (R Z7571 u83 83) u85 85) u105 105),Z3666,Z3666⟩⟩,⟨⟨Z744,Z5290,Z744,Z744⟩,⟨Z1821,Z6216,Z1821,Z1821⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7062 u116 116),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,⟨Z3877,(R Z7707 u89 89),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z258,Z4879,Z258,Z258⟩,⟨(R Z1146 u85 85),Z5563,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2039 48),(R (R Z6498 u89 89) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3319,(R (R Z7261 u99 99) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z443 65),Z5069,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1425 32),Z5817,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2310,(R Z6767 u85 85),Z2310,Z2310⟩,⟨Z3503,(R (R Z7440 u89 89) u119 119),Z3503,Z3503⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5201,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),(R Z6074 u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2478 112),(R Z6948 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3719,(R (R Z7605 u83 83) u105 105),Z3719,Z3719⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5312,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1873,(R Z6302 u85 85),Z1873,Z1873⟩,⟨(R u123 (R u115 Z3030 115) 123),(R (R Z7096 u83 83) u89 89),(R u123 (R u115 Z3030 115) 123),(R u123 (R u115 Z3030 115) 123)⟩,⟨Z4743,(R (R Z7748 u105 105) u116 116),Z4743,Z4743⟩⟩⟩,⟨⟨⟨Z283,Z4923,Z283,Z283⟩,⟨(R (R Z1199 u83 83) u119 119),Z5649,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u112 Z2076 112),Z6566,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3352,(R (R Z7325 u83 83) u105 105),Z3352,Z3352⟩⟩,⟨⟨Z501,Z5101,Z501,Z501⟩,⟨Z1477,Z5871,Z1477,Z1477⟩,⟨Z2345,(R (R Z6812 u83 83) u116 116),Z2345,Z2345⟩,⟨Z3564,(R (R Z7501 u85 85) u89 89),Z3564,Z3564⟩⟩,⟨⟨Z664,Z5234,Z664,Z664⟩,⟨(R u96 Z1649 96),(R Z6120 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6985 u89 89) u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3799,(R (R Z7643 u85 85) u99 99),Z3799,Z3799⟩⟩,⟨⟨Z920,Z5391,Z920,Z920⟩,⟨Z1931,(R Z6334 u119 119),Z1931,Z1931⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z7120 u89 89),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩,⟨Z4767,(R Z7802 u105 105),Z4767,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4808,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1041 u116 116),Z5463,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1969,(R Z6418 u83 83),Z1969,Z1969⟩,⟨(R Z3180 u58 58),(R (R Z7159 u116 116) u119 119),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z340,Z4998,Z340,Z340⟩,⟨(R u96 Z1245 96),Z5723,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2191,(R (R Z6638 u105 105) u119 119),Z2191,Z2191⟩,⟨Z3433,(R (R Z7364 u99 99) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z550,Z5142,Z550,Z550⟩,⟨(R u32 Z1532 32),(R Z6001 u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R Z6868 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3637,(R Z7534 u99 99),Z3637,Z3637⟩⟩,⟨⟨Z720,Z5269,Z720,Z720⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6154 u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2796,(R Z7041 u85 85),Z2796,Z2796⟩,⟨Z3858,(R (R Z7691 u89 89) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4857,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1119,Z5534,Z1119,Z1119⟩,⟨Z2002,(R Z6462 u85 85),Z2002,Z2002⟩,⟨(R Z3261 u119 119),(R (R Z7232 u85 85) u116 116),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z377,Z5057,Z377,Z377⟩,⟨Z1360,Z5785,Z1360,Z1360⟩,⟨(R u112 Z2269 112),(R Z6724 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3464,(R (R Z7411 u83 83) u85 85),Z3464,Z3464⟩⟩,⟨⟨Z595,Z5177,Z595,Z595⟩,⟨(R u32 Z1576 32),Z6048,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2456 48),(R Z6920 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3677,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3677,Z3677⟩⟩,⟨⟨Z748,Z5294,Z748,Z748⟩,⟨Z1830,(R Z6248 u85 85),Z1830,Z1830⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7073 u99 99),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,⟨Z3881,(R (R Z7713 u89 89) u105 105),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z262,Z4903,Z262,Z262⟩,⟨Z1159,Z5570,Z1159,Z1159⟩,⟨(R u48 Z2047 48),(R (R Z6512 u89 89) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3323,(R (R Z7274 u105 105) u119 119),Z3323,Z3323⟩⟩,⟨⟨Z471,Z5074,Z471,Z471⟩,⟨(R u32 Z1432 32),Z5829,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2315,(R Z6787 u116 116),Z2315,Z2315⟩,⟨Z3519,(R (R Z7454 u99 99) u105 105),Z3519,Z3519⟩⟩,⟨⟨Z645,Z5212,Z645,Z645⟩,⟨(R u32 Z1632 32),Z6084,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2482 112),(R (R Z6959 u83 83) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3741,(R (R Z7613 u83 83) u105 105),Z3741,Z3741⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5333,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6307 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u123 (R u115 Z3034 115) 123),(R (R Z7100 u83 83) u105 105),(R u123 (R u115 Z3034 115) 123),(R u123 (R u115 Z3034 115) 123)⟩,⟨Z4753,(R (R Z7755 u116 116) u119 119),Z4753,Z4753⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4931,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1206 32),Z5670,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6578 u99 99) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3378,(R Z7333 u85 85),Z3378,Z3378⟩⟩,⟨⟨(R Z509 u66 66),Z5108,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1484,(R Z5907 u85 85),Z1484,Z1484⟩,⟨(R u48 Z2352 48),(R (R Z6825 u85 85) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3577,(R (R Z7505 u85 85) u105 105),Z3577,Z3577⟩⟩,⟨⟨Z668,Z5248,Z668,Z668⟩,⟨(R u96 Z1653 96),(R Z6128 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2750,(R Z6991 u89 89),Z2750,Z2750⟩,⟨Z3816,(R (R (R Z7653 u85 85) u99 99) u105 105),Z3816,Z3816⟩⟩,⟨⟨Z941,Z5402,Z941,Z941⟩,⟨Z1942,(R Z6354 u85 85),Z1942,Z1942⟩,⟨Z3109,(R (R Z7124 u89 89) u119 119),Z3109,Z3109⟩,⟨Z4774,(R (R (R Z7819 u105 105) u116 116) u119 119),Z4774,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z4816,Z154,Z154⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5477,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1976,(R (R Z6423 u83 83) u105 105),Z1976,Z1976⟩,⟨(R u122 Z3189 122),(R Z7191 u89 89),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨(R Z348 u67 67),Z5023,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u57 Z1267 57),Z5733,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u123 Z2225 123),(R Z6656 u116 116),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3445,(R (R Z7377 u105 105) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z562 u67 67),Z5146,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1546 96),(R Z6008 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),(R Z6889 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3644,Z7545,Z3644,Z3644⟩⟩,⟨⟨Z735,Z5277,Z735,Z735⟩,⟨Z1770,(R Z6184 u83 83),Z1770,Z1770⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7047 u116 116),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3863,(R (R Z7697 u89 89) u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,Z5540,Z1137,Z1137⟩,⟨(R Z2025 u99 99),(R (R Z6472 u85 85) u116 116),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7240 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z382,Z5061,Z382,Z382⟩,⟨(R Z1383 u59 59),Z5792,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u112 Z2285 112),(R Z6737 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3489,(R (R Z7423 u85 85) u89 89),Z3489,Z3489⟩⟩,⟨⟨Z614,Z5182,Z614,Z614⟩,⟨(R u32 Z1580 32),(R Z6056 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2466 48),(R Z6928 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3701,(R (R Z7583 u83 83) u89 89),Z3701,Z3701⟩⟩,⟨⟨Z765,Z5301,Z765,Z765⟩,⟨Z1859,(R Z6267 u105 105),Z1859,Z1859⟩,⟨(R u122 Z2988 122),(R Z7078 u119 119),(R u122 Z2988 122),(R u122 Z2988 122)⟩,⟨Z3885,(R (R (R Z7719 u89 89) u116 116) u119 119),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z267,Z4909,Z267,Z267⟩,⟨Z1166,Z5577,Z1166,Z1166⟩,⟨(R u112 Z2061 112),(R (R Z6520 u89 89) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3328,(R Z7300 u105 105),Z3328,Z3328⟩⟩,⟨⟨(R Z484 u9 9),Z5087,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1452 96),Z5839,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2331,Z6798,Z2331,Z2331⟩,⟨Z3527,(R (R Z7470 u105 105) u119 119),Z3527,Z3527⟩⟩,⟨⟨Z650,Z5223,Z650,Z650⟩,⟨(R u32 Z1638 32),Z6100,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2487 112),(R Z6966 u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3760,(R (R Z7633 u85 85) u89 89),Z3760,Z3760⟩⟩,⟨⟨Z894,Z5361,Z894,Z894⟩,⟨Z1912,Z6318,Z1912,Z1912⟩,⟨(R u123 Z3044 123),(R (R Z7107 u85 85) u89 89),(R u123 Z3044 123),(R u123 Z3044 123)⟩,⟨Z4759,(R (R (R Z7776 u99 99) u105 105) u116 116),Z4759,Z4759⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4940,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1215 32),Z5685,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2154,(R Z6602 u105 105),Z2154,Z2154⟩,⟨Z3388,(R (R Z7344 u89 89) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z519,Z5113,Z519,Z519⟩,⟨Z1502,Z5958,Z1502,Z1502⟩,⟨(R u48 Z2362 48),(R (R Z6832 u89 89) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3591,(R (R Z7515 u89 89) u105 105),Z3591,Z3591⟩⟩,⟨⟨Z676,Z5253,Z676,Z676⟩,⟨(R u96 Z1657 96),(R Z6134 u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7003 u99 99) u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3821,(R (R Z7660 u85 85) u105 105),Z3821,Z3821⟩⟩,⟨⟨Z989,Z5417,Z989,Z989⟩,⟨Z1953,Z6362,Z1953,Z1953⟩,⟨Z3121,(R Z7131 u116 116),Z3121,Z3121⟩,⟨Z4779,(R (R Z7829 u105 105) u119 119),Z4779,Z4779⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29662 ok29662)
