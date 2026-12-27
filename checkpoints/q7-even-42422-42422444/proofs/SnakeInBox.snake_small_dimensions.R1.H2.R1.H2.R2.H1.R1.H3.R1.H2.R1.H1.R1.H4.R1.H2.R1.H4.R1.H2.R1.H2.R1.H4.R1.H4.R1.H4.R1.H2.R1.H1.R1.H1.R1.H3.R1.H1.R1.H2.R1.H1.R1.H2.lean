import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s18592 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 84664945688598) (lf 1204363) (lf 1204363)) (lf 8389107741) (lf 138003407855819) (lf 3326245)) (node (node (lf 11879456911) (lf 1126015363751493654) (lf 11879456911) (lf 11879456911)) (lf 12101460473106039095364) (lf 1925349) (lf 3457393)) (node (node (lf 122608365592719) (lf 1107993268392067110) (lf 122608365592719) (lf 122608365592719)) (lf 131405532717199) (lf 16846315731) (lf 7600869300864496861228)) (node (node (lf 11879702673) (lf 134153707094086) (lf 11879702673) (lf 11879702673)) (lf 134704470204565) (lf 14020102025499227422780) (lf 945833992576614414))) (node (node (node (lf 13423149208) (lf 909817289648668694) (lf 13423149208) (lf 13423149208)) (lf 8523341855) (lf 14832853205) (lf 3522881)) (node (node (lf 954848893111279762) (lf 1071941381091803162) (lf 954848893111279762) (lf 954848893111279762)) (lf 15638077641) (lf 66527500509225) (lf 3187075)) (node (node (lf 160532187643941) (lf 1108000964973576230) (lf 160532187643941) (lf 160532187643941)) (lf 5436448785) (lf 69827109511255) (lf 1318934)) (node (node (lf 64324987297813) (lf 9224471030620763357266) (lf 64324987297813) (lf 64324987297813)) (lf 119311441748167) (lf 9445881521099733975230) (lf 7748542316153569624078))) (node (node (node (lf 1207006484530167821) (lf 111055640870934) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 1564857) (lf 6376054815) (lf 3342667)) (node (node (lf 12416393365) (lf 882795691481907236) (lf 12416393365) (lf 12416393365)) (lf 8634004080183119200394) (lf 8255266891) (lf 963877532842246168)) (node (node (lf 15637881001) (lf 1071965570347876402) (lf 15637881001) (lf 15637881001)) (lf 1522266157846528083) (lf 113643749955258445950943320) (lf 9395650572)) (node (lf 135252682408119) (lf 5973385289) (lf 3514795) (lf 1044916484389912596))) (node (node (node (lf 96217938927759) (lf 13288128534) (lf 96217938927759) (lf 96217938927759)) (lf 117111747322053) (lf 1056863) (lf 3375457)) (node (node (lf 8043618171440365453450) (lf 9002956954059747770404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 990904631520952460) (lf 140203773485231) (lf 6641539521041959993372)) (node (node (lf 1433647) (lf 9002920942854914785348) (lf 1433647) (lf 1433647)) (lf 64327135158293) (lf 13946297033705294348346) (lf 1071934784021905422)) (node (lf 12416524441) (lf 1794139) (lf 3326235) (lf 945837291111497748)))) (node (node (node (node (lf 319503) (lf 909811792090447894) (lf 319503) (lf 319503)) (lf 16980091067) (lf 8191345281055680184474) (lf 3195187)) (node (node (lf 14161240211) (lf 16375513110) (lf 14161240211) (lf 14161240211)) (lf 119310502125765) (lf 1990851) (lf 3277173)) (node (node (lf 8191210140627843104910) (lf 13288128550) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 131406606491791) (lf 1675407238955171892) (lf 8855247897879028072492)) (node (node (lf 16174686381) (lf 9224444002425929318470) (lf 16174686381) (lf 16174686381)) (lf 9002984002601856041108) (lf 139104664395965) (lf 1107963581577871374))) (node (node (node (lf 1155211) (lf 3355754518) (lf 1155211) (lf 1155211)) (lf 17114325179) (lf 16980353237) (lf 3342661)) (node (node (lf 30238650343447) (lf 882790193923768346) (lf 30238650343447) (lf 30238650343447)) (lf 50033081294923) (lf 136904835899593) (lf 3416479)) (node (node (lf 125355869667493) (lf 16375513126) (lf 125355869667493) (lf 125355869667493)) (lf 14027448525) (lf 1684415537855774774) (lf 909811795781828634)) (node (node (lf 134702322458773) (lf 9224471046013926146158) (lf 134702322458773) (lf 134702322458773)) (lf 135804653068499) (lf 1056893) (lf 9224317870850037137422))) (node (node (node (lf 112711552966797) (lf 130849266090006) (lf 112711552966797) (lf 112711552966797)) (lf 1515697) (lf 14967070935) (lf 3162451)) (node (node (lf 32437673631771) (lf 107763145932836) (lf 32437673631771) (lf 32437673631771)) (lf 44535388921925) (lf 16846250187) (lf 878300894926897196)) (node (node (lf 128655344124076) (lf 1071972167417741362) (lf 128655344124076) (lf 128655344124076)) (lf 120410953392339) (lf 136905775554777) (lf 9003056020057410568204)) (node (lf 8120639543) (lf 5973286937) (lf 3457297) (lf 1107966880112623636))) (node (node (node (lf 783713206245908618) (lf 1126008766681628694) (lf 783713206245908618) (lf 783713206245908618)) (lf 1026932878649893058) (lf 1056857) (lf 3490145)) (node (node (lf 85835946946058649289785356) (lf 134151425392676) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 43435743043599) (lf 1080995317913600174) (lf 7527091322972686172188)) (node (node (lf 16040583343) (lf 127556503011396) (lf 16040583343) (lf 16040583343)) (lf 119311307530437) (lf 140204713140443) (lf 693632411296284686)) (node (lf 67623924949019) (lf 50033349713947) (lf 3473693) (lf 1107966880112754708)))) (node (node (node (node (lf 581671) (lf 1071941381091704854) (lf 581671) (lf 581671)) (lf 12684992669) (lf 6241869909) (lf 3326259)) (node (node (lf 46731190542357) (lf 1108016358136594454) (lf 46731190542357) (lf 46731190542357)) (lf 128107668906183) (lf 15638241445) (lf 3277175)) (node (node (lf 270361) (lf 1126008766681628710) (lf 270361) (lf 270361)) (lf 8781650092016033906830) (lf 139104664461525) (lf 8855274919476792344620)) (node (node (lf 32439284441139) (lf 9224416983027188301898) (lf 32439284441139) (lf 32439284441139)) (lf 65426915254355) (lf 2089087) (lf 945833992576712718))) (node (node (node (lf 13624270987) (lf 115454224154646) (lf 13624270987) (lf 13624270987)) (lf 12819226783) (lf 16980353181) (lf 3424585)) (node (node (lf 3691241495) (lf 90163309232164) (lf 3691241495) (lf 3691241495)) (lf 1486246157188956235) (lf 136904835670185) (lf 3359103)) (node (node (lf 3691323431) (lf 1108016358136594470) (lf 3691323431) (lf 3691323431)) (lf 14027432137) (lf 136905775308983) (lf 78074720927756)) (node (lf 1098981675319459988) (lf 1108007568621101266) (lf 2105597) (lf 9224470993237368012814))) (node (node (node (lf 918828892453732493) (lf 1044942872669356054) (lf 918828892453732493) (lf 918828892453732493)) (lf 1663171) (lf 14967038159) (lf 3342675)) (node (node (lf 1270064576834273307) (lf 108862657576996) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 114912724082885) (lf 69826572574799) (lf 963877534855512118)) (node (node (lf 1417261) (lf 16778215474) (lf 1417261) (lf 1417261)) (lf 8929188018558074372242) (lf 136905641238745) (lf 81373390077966)) (node (lf 8120639513) (lf 16711885015) (lf 3326229) (lf 7231862348601457147924))) (node (node (node (lf 1187857) (lf 1071967769371164694) (lf 1187857) (lf 1187857)) (lf 47834058006599) (lf 1827025) (lf 3195235)) (node (node (lf 86322065875085) (lf 108856349179942) (lf 86322065875085) (lf 86322065875085)) (lf 114912858300559) (lf 132507192074417) (lf 6862999530218191224862)) (node (node (lf 3288719377) (lf 111063962566726) (lf 3288719377) (lf 3288719377)) (lf 121510330785941) (lf 140204578857147) (lf 738668407570071566)) (node (lf 16845873339) (lf 104576584825608357357961242) (lf 3408159) (lf 107762072190996)))) (node (node (node (node (lf 13490266265) (lf 90162503909398) (lf 13490266265) (lf 13490266265)) (lf 4228341807) (lf 6241820749) (lf 3375425)) (node (node (lf 99516071190675) (lf 891797393312628762) (lf 99516071190675) (lf 99516071190675)) (lf 14027399365) (lf 1908841) (lf 3424633)) (node (node (lf 1319065) (lf 1126010965704917030) (lf 1319065) (lf 1319065)) (lf 7583965263) (lf 9150688575524852891828) (lf 8043618184630142189620)) (node (node (lf 1482805) (lf 9224480033421971603530) (lf 1482805) (lf 1482805)) (lf 65426781003799) (lf 115457138711704186097745982) (lf 107761669537806))) (node (node (node (lf 1155085) (lf 135247849373718) (lf 1155085) (lf 1155085)) (lf 1056825) (lf 8523604059) (lf 3162443)) (node (node (lf 48932092846101) (lf 11006165028) (lf 48932092846101) (lf 48932092846101)) (lf 129207314784459) (lf 1117020815994978472) (lf 3473791)) (node (node (lf 11879653541) (lf 13153894450) (lf 11879653541) (lf 11879653541)) (lf 14027399313) (lf 1144050661371592886) (lf 9224038646573628030988)) (node (lf 65424633258023) (lf 5973401685) (lf 3252619) (lf 882786895388655636))) (node (node (node (lf 43432789811215) (lf 1126007667169984534) (lf 43432789811215) (lf 43432789811215)) (lf 1459212463857270853) (lf 14966972575) (lf 3391835)) (node (node (lf 120409073901723) (lf 9076707901557701165092) (lf 120409073901723) (lf 120409073901723)) (lf 990906280989769924) (lf 132507192090831) (lf 8043555114444149587984)) (node (node (lf 12684992677) (lf 8781541999571487998020) (lf 12684992677) (lf 12684992677)) (lf 48933972369477) (lf 2056315) (lf 891790796242731022)) (node (lf 16711622839) (lf 14564368537) (lf 3490073) (lf 81367216209940))) (node (node (node (lf 82209907429036952849072140) (lf 1044950569250865174) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 113263121064130) (lf 1777873) (lf 3342691)) (node (node (lf 8117414157133615939724) (lf 137447141163046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 131405532717255) (lf 16846332147) (lf 6715425585324827770924)) (node (node (lf 7583703081) (lf 9002956972751445442630) (lf 7583703081) (lf 7583703081)) (lf 134704738771141) (lf 9372081034554964132026) (lf 9224110705267177717774)) (node (lf 1548349) (lf 138003542139035) (lf 3522847) (lf 9224416953340374351892))))) (node (node (node (node (node (lf 1597587) (lf 84665750994966) (lf 1597587) (lf 1597587)) (lf 12685107381) (lf 120410684874907) (lf 3326247)) (node (node (lf 7674638256168252850316) (lf 15570108438) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12101532535098593321030) (lf 1990885) (lf 3482023)) (node (node (lf 855771900802187406) (lf 1126007667169984550) (lf 855771900802187406) (lf 855771900802187406)) (lf 131406606491847) (lf 1126035163149394130) (lf 7822230229749414133804)) (node (node (lf 16174686383) (lf 135253218738246) (lf 16174686383) (lf 16174686383)) (lf 9003002018649834406084) (lf 14020102025498824769596) (lf 9529769998))) (node (node (node (lf 109962438312080) (lf 945846087204503574) (lf 109962438312080) (lf 109962438312080)) (lf 12819325111) (lf 14832853197) (lf 3547567)) (node (node (lf 954862087250813074) (lf 1098962979258679322) (lf 954862087250813074) (lf 954862087250813074)) (lf 15638143177) (lf 1621357445551554600) (lf 3219847)) (node (node (lf 160532187676709) (lf 1126015363751493670) (lf 160532187676709) (lf 160532187676709)) (lf 7583965257) (lf 69827109511223) (lf 2105366)) (node (node (lf 101716973625493) (lf 9224480037820018114642) (lf 101716973625493) (lf 101716973625493)) (lf 135804250415315) (lf 9445881521099197104318) (lf 111060204470286))) (node (node (node (lf 95117487743115) (lf 115454224252950) (lf 95117487743115) (lf 95117487743115)) (lf 1564849) (lf 8523604047) (lf 3457357)) (node (node (lf 14564139161) (lf 945846087204618276) (lf 14564139161) (lf 14564139161)) (lf 8634058123378647646346) (lf 16846282987) (lf 954870333855924252)) (node (node (lf 1044936280432255140) (lf 1126008766681628722) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 185823237144659) (lf 113643749955258445145505848) (lf 108861046964236)) (node (lf 16510288055) (lf 8120901717) (lf 3547567) (lf 9932292116))) (node (node (node (lf 113810124972175) (lf 1071965570347876374) (lf 113810124972175) (lf 113810124972175)) (lf 125908377215173) (lf 761945) (lf 3408225)) (node (node (lf 8043618172539877081226) (lf 9224317882944665042980) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 990906280989720716) (lf 140203773255855) (lf 6641602571436743295004)) (node (node (lf 11879702671) (lf 9076707919149887209540) (lf 11879702671) (lf 11879702671)) (lf 64327135043605) (lf 13946306040904549089338) (lf 1098956382188781582)) (node (lf 16711622825) (lf 67626341195859) (lf 3375389) (lf 9932423188)))) (node (node (node (node (lf 581647) (lf 945840589646282774) (lf 581647) (lf 581647)) (lf 12685058221) (lf 9224371956933029675162) (lf 3227955)) (node (node (lf 115459056894099) (lf 16509747222) (lf 115459056894099) (lf 115459056894099)) (lf 128106595147973) (lf 133056612303042) (lf 3309941)) (node (node (lf 999903581619609742) (lf 1071965570347876390) (lf 999903581619609742) (lf 999903581619609742)) (lf 8781650092566125297862) (lf 139104933028083) (lf 9150395803058917769260)) (node (node (lf 11879653521) (lf 115462277578826) (lf 11879653521) (lf 11879653521)) (lf 9003002017000365523092) (lf 1153060609606975708) (lf 1125977980355788814))) (node (node (node (lf 13624254603) (lf 107756703236118) (lf 13624254603) (lf 13624254603)) (lf 12819292335) (lf 14832803997) (lf 3211591)) (node (node (lf 47830836387863) (lf 107762474844186) (lf 47830836387863) (lf 47830836387863)) (lf 58829979623499) (lf 136904835899561) (lf 3473789)) (node (node (lf 125356406538405) (lf 16509747238) (lf 125356406538405) (lf 125356406538405)) (lf 14027448521) (lf 140204444672243) (lf 1318950)) (node (lf 846777897163456660) (lf 135804116164807) (lf 1056889) (lf 130851414065166))) (node (node (node (lf 774704907479523466) (lf 137447141163030) (lf 774704907479523466) (lf 774704907479523466)) (lf 9445588753034933305504) (lf 14967070927) (lf 3227987)) (node (node (lf 50029859676187) (lf 9002893903664964468772) (lf 50029859676187) (lf 50029859676187)) (lf 42336231399437) (lf 2056427) (lf 954870335063883822)) (node (node (lf 128654538801290) (lf 1126015363751493682) (lf 128654538801290) (lf 128654538801290)) (lf 118211795902611) (lf 136905775554745) (lf 666610811652964366)) (node (lf 3825639449) (lf 8120901657) (lf 3522833) (lf 1125981278890541076))) (node (node (node (lf 927828394321764490) (lf 945866977925742614) (lf 927828394321764490) (lf 927828394321764490)) (lf 1026937276696404162) (lf 106390194915959185433296928) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 135250937036836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 61028197556239) (lf 1144045712696787118) (lf 6641602572536254922782)) (node (node (lf 16040452239) (lf 130855037943876) (lf 16040452239) (lf 16040452239)) (lf 134704738771155) (lf 139105067229403) (lf 7748326143371455447054)) (node (lf 94905178124558541550665754) (lf 67626072694811) (lf 3490077) (lf 1125981278890672148)))) (node (node (node (node (lf 11342651537) (lf 1098962979258581014) (lf 11342651537) (lf 11342651537)) (lf 16980091053) (lf 6241869901) (lf 3506491)) (node (node (lf 46732801187861) (lf 1126030756914511894) (lf 46732801187861) (lf 46732801187861)) (lf 14564270279) (lf 16443547845) (lf 3309943)) (node (node (lf 270353) (lf 945866977925742630) (lf 270353) (lf 270353)) (lf 1712209) (lf 9298276040563618513108) (lf 8043681230626878980140)) (node (node (lf 168228903354419) (lf 130855440597066) (lf 168228903354419) (lf 168228903354419)) (lf 65426915254295) (lf 69827243729007) (lf 9529868302))) (node (node (node (lf 1269899) (lf 311318) (lf 1269899) (lf 1269899)) (lf 17114325167) (lf 1826911) (lf 3457353)) (node (node (lf 5838725143) (lf 882795691481808932) (lf 5838725143) (lf 5838725143)) (lf 1486246157188972619) (lf 1117024664621449416) (lf 3383707)) (node (node (lf 1324087980348211239) (lf 1126030756914511910) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 16174948557) (lf 140204310192311) (lf 5682263784414951669772)) (node (lf 1499191) (lf 1108004270019068102) (lf 2105593) (lf 693635708220522516))) (node (node (node (lf 1171471) (lf 13153894422) (lf 1171471) (lf 1171471)) (lf 1728707) (lf 17114587351) (lf 3424597)) (node (node (lf 1270064576834289691) (lf 8781541981979301953572) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 121509793849541) (lf 69826572574767) (lf 954875284275494988)) (node (node (lf 1351112876781576204) (lf 1126030756914511922) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 8929206032956583854226) (lf 9445854497302812229816) (lf 693632409685639182)) (node (lf 12416639157) (lf 14564384921) (lf 3408153) (lf 7748371182666264117268))) (node (node (node (lf 26939175854093) (lf 1098989367538040854) (lf 26939175854093) (lf 26939175854093)) (lf 1468220762757857351) (lf 1826977) (lf 3228003)) (node (node (lf 121506572230805) (lf 111055640870950) (lf 121506572230805) (lf 121506572230805)) (lf 131405666967751) (lf 1153054011731607728) (lf 8043591150937750011934)) (node (node (lf 7583703087) (lf 9002920943954426413126) (lf 7583703087) (lf 7583703087)) (lf 134704470319301) (lf 9372081034555501134042) (lf 7231862345302922264590)) (node (lf 16845889723) (lf 104576584825608357357895706) (lf 3440927) (lf 9076680871163843870740)))) (node (node (node (node (lf 11275534480) (lf 90163309215766) (lf 11275534480) (lf 11275534480)) (lf 4228341791) (lf 6241820701) (lf 3440961)) (node (node (lf 117108257235091) (lf 909811792090546202) (lf 117108257235091) (lf 117108257235091)) (lf 128107668906181) (lf 66528037642313) (lf 3449251)) (node (node (lf 1319057) (lf 14093533222) (lf 1319057) (lf 1319057)) (lf 5436465169) (lf 9298262528114529304756) (lf 9371900851529957670964)) (node (node (lf 29140480991253) (lf 137453047332946) (lf 29140480991253) (lf 29140480991253)) (lf 65426780905495) (lf 115457138711701987074490430) (lf 9224254820455253835790))) (node (node (node (lf 42333143965709) (lf 137447141064726) (lf 42333143965709) (lf 42333143965709)) (lf 1056817) (lf 6376087583) (lf 3195211)) (node (node (lf 84628054252200188107210772) (lf 1071946878649942052) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 129207314800843) (lf 1925227) (lf 3506559)) (node (node (lf 12416524453) (lf 1071964470836232242) (lf 12416524453) (lf 12416524453)) (lf 16174948497) (lf 1144050111280234678) (lf 9395421196)) (node (lf 65424633258007) (lf 5973401673) (lf 3350935) (lf 891794094777614356))) (node (node (node (lf 5301854223) (lf 909835981346619414) (lf 5301854223) (lf 5301854223)) (lf 178125984563269) (lf 17114587295) (lf 3490139)) (node (node (lf 6862900449933387776138) (lf 9224281854147646013476) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8117504253868195217548) (lf 140203907735759) (lf 6641602569237720039448)) (node (node (lf 11611185293) (lf 9002902928456405270596) (lf 11611185293) (lf 11611185293)) (lf 51132995625029) (lf 69827377979451) (lf 909805195020648462)) (node (lf 12416622761) (lf 16711885001) (lf 3522841) (lf 882786895388786708))) (node (node (node (lf 10035389090458612408334) (lf 14093533206) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 117661167575234) (lf 1777825) (lf 3178857)) (node (node (lf 86441664369572614550798358) (lf 945863679390810150) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 113813078204559) (lf 16443662547) (lf 6862999537914772619308)) (node (node (lf 7583703057) (lf 9224317901636362715206) (lf 7583703057) (lf 7583703057)) (lf 119311307415701) (lf 9298289549712696230074) (lf 78068681326606)) (node (lf 4094124061) (lf 138003676356819) (lf 3178789) (lf 130851816718356))))) (node (node (node (node (node (lf 13020315786) (lf 882790193923571734) (lf 13020315786) (lf 13020315786)) (lf 12685107373) (lf 138003407790235) (lf 3457325)) (node (node (lf 10403094675) (lf 1071984262045827094) (lf 10403094675) (lf 10403094675)) (lf 12101532535098593321028) (lf 1876163) (lf 3506545)) (node (node (lf 999887088878043278) (lf 909835981346619430) (lf 999887088878043278) (lf 999887088878043278)) (lf 122609439662223) (lf 2007157) (lf 7896017206044386557996)) (node (node (lf 11879686313) (lf 137452242026566) (lf 11879686313) (lf 11879686313)) (lf 8117540287063797563540) (lf 139105067245757) (lf 1071934784022036494))) (node (node (node (lf 9597722763) (lf 11006148630) (lf 9597722763) (lf 9597722763)) (lf 12819325103) (lf 16980353243) (lf 3178821)) (node (node (lf 954862087519248530) (lf 1107970178647638042) (lf 954862087519248530) (lf 954862087519248530)) (lf 8560262142083443769540) (lf 136905372803301) (lf 3244411)) (node (node (lf 125906229502117) (lf 15570108454) (lf 125906229502117) (lf 125906229502117)) (lf 5436416017) (lf 69826975031351) (lf 134149076582422)) (node (node (lf 134702591025317) (lf 134156391448686) (lf 134702591025317) (lf 134702591025317)) (lf 135804250415303) (lf 9445881518900173848766) (lf 8781596013080202592270))) (node (node (node (lf 95118293082253) (lf 127550328553494) (lf 95118293082253) (lf 95118293082253)) (lf 1548473) (lf 6375989279) (lf 3539277)) (node (node (lf 972878685320454292) (lf 11006263332) (lf 972878685320454292) (lf 972878685320454292)) (lf 8634058124478159274122) (lf 16040943819) (lf 963877533244899358)) (node (node (lf 11745468555) (lf 13556596786) (lf 11745468555) (lf 11745468555)) (lf 185823505580115) (lf 113643749955257345633878072) (lf 9002902897670079692812)) (node (lf 16510337207) (lf 5973385241) (lf 3178765) (lf 1071938082556788756))) (node (node (node (lf 113811198713999) (lf 1098987168514752534) (lf 113811198713999) (lf 113811198713999)) (lf 8412670172896167502018) (lf 761937) (lf 3440993)) (node (node (lf 1286173) (lf 127554355527716) (lf 1286173) (lf 1286173)) (lf 1695823) (lf 1144046262788374734) (lf 6862999529118679597084)) (node (node (lf 16040468655) (lf 115461874925636) (lf 16040468655) (lf 16040468655)) (lf 102762089264516544363790356) (lf 140204713140467) (lf 1125977980355657742)) (node (lf 16711622809) (lf 67626341195851) (lf 3391773) (lf 1071938082556919828)))) (node (node (node (node (lf 319511) (lf 1044919782924828694) (lf 319511) (lf 319511)) (lf 12685058205) (lf 9224371956933029609626) (lf 3277107)) (node (node (lf 1220629) (lf 16778215446) (lf 1220629) (lf 1220629)) (lf 13490512069) (lf 16443580645) (lf 3211639)) (node (node (lf 270367) (lf 1098987168514752550) (lf 270367) (lf 270367)) (lf 8191291231262545068174) (lf 139104664576213) (lf 9371756731943835041836)) (node (node (lf 16174686377) (lf 8781596046065551425610) (lf 16174686377) (lf 16174686377)) (lf 9003002018649834291348) (lf 1153060609606779068) (lf 882783596854001678))) (node (node (node (lf 10403045515) (lf 108856349081622) (lf 10403045515) (lf 10403045515)) (lf 12819292319) (lf 16980353229) (lf 3293511)) (node (node (lf 3691192343) (lf 7748524308352129875994) (lf 3691192343) (lf 3691192343)) (lf 1486237360290627659) (lf 136905372803273) (lf 3506557)) (node (node (lf 125356406571173) (lf 16778215462) (lf 125356406571173) (lf 125356406571173)) (lf 16174948559) (lf 136905775538391) (lf 2105382)) (node (lf 1098981675520925844) (lf 135804653068487) (lf 1056881) (lf 134149948997646))) (node (node (node (lf 918828891648401546) (lf 891820483057057814) (lf 918828891648401546) (lf 918828891648401546)) (lf 1614019) (lf 17114587355) (lf 3277139)) (node (node (lf 50031738724379) (lf 7453376408669798318116) (lf 50031738724379) (lf 50031738724379)) (lf 100344237589254090412032012) (lf 1925323) (lf 954870335466537012)) (node (node (lf 128655344107658) (lf 15972810802) (lf 128655344107658) (lf 128655344107658)) (lf 120410819158163) (lf 136905775456473) (lf 6051198666989325418510)) (node (lf 3825541145) (lf 14564384981) (lf 3178773) (lf 738671705299648532))) (node (node (node (lf 927837190414786698) (lf 1044946171204288534) (lf 927837190414786698) (lf 927837190414786698)) (lf 1026937276964839618) (lf 1827037) (lf 3539297)) (node (node (lf 85837127663781805736280076) (lf 137449960325156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 100949364644900102929465414) (lf 111225898279995991730552880) (lf 6862963501421172195358)) (node (node (lf 1071961176731410574) (lf 9003083072441500418116) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 121510330785989) (lf 139105067163867) (lf 84671925010446)) (node (lf 11585104751533025091610) (lf 67626072629275) (lf 3522845) (lf 1044916484390141972)))) (node (node (node (node (lf 13490135185) (lf 1107970178647539734) (lf 13490135185) (lf 13490135185)) (lf 16980091037) (lf 8389369947) (lf 3522875)) (node (node (lf 1243039680132481045) (lf 1126034055449444374) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 15638012103) (lf 16443547813) (lf 3375481)) (node (node (lf 1319071) (lf 13556596774) (lf 1319071) (lf 1319071)) (lf 5436465229) (lf 9298276040563618513076) (lf 8043708252224643252268)) (node (node (lf 168229171789875) (lf 137452510462026) (lf 168229171789875) (lf 168229171789875)) (lf 65426781003847) (lf 115457138711704186634747966) (lf 1125977980355887118))) (node (node (node (lf 13624369291) (lf 130849265991702) (lf 13624369291) (lf 13624369291)) (lf 17114325151) (lf 6376087639) (lf 3490121)) (node (node (lf 47832447049751) (lf 891802890870767652) (lf 47832447049751) (lf 47832447049751)) (lf 120410416455883) (lf 1117024664621449384) (lf 3408255)) (node (node (lf 1384489) (lf 1126034055449444390) (lf 1384489) (lf 1384489)) (lf 14027432081) (lf 1144050661371822294) (lf 7453151215494289850380)) (node (lf 34638307680295) (lf 1108007568553951430) (lf 2105585) (lf 81366410772500))) (node (node (node (lf 5301739535) (lf 1071964470836232214) (lf 5301739535) (lf 5301739535)) (lf 1613893) (lf 14967038111) (lf 3424599)) (node (node (lf 102815008776339) (lf 7748542328248197529636) (lf 102815008776339) (lf 102815008776339)) (lf 112713566560397) (lf 62129856700463) (lf 963886881576763476)) (node (node (lf 11879686309) (lf 7453376426261984362564) (lf 11879686309) (lf 11879686309)) (lf 8929206034056095482002) (lf 9445854497302006923448) (lf 738668406630432782)) (node (lf 12416639145) (lf 14564368585) (lf 3424537) (lf 90169885884436))) (node (node (node (lf 44531361898509) (lf 1107996566926999574) (lf 44531361898509) (lf 44531361898509)) (lf 118211393167559) (lf 1810649) (lf 3260771)) (node (node (lf 6936696433977169445004) (lf 115454224252966) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 114912858267791) (lf 1153054011328954544) (lf 6641602578033813061672)) (node (node (lf 3288703017) (lf 9076707920249398837318) (lf 3288703017) (lf 3288703017)) (lf 117112149942421) (lf 9372081034555501134010) (lf 7748371179367729233934)) (node (lf 16845856923) (lf 138003542139091) (lf 3473695) (lf 8560181044298291658772)))) (node (node (node (node (lf 13423018128) (lf 882795691481792534) (lf 13423018128) (lf 13423018128)) (lf 8523341883) (lf 6241755165) (lf 3473729)) (node (node (lf 117110136316053) (lf 945840589646381082) (lf 117110136316053) (lf 117110136316053)) (lf 14564270277) (lf 66528037642281) (lf 3473785)) (node (node (lf 1351717) (lf 1071972167417741350) (lf 1351717) (lf 1351717)) (lf 5436448841) (lf 9298276040562678857908) (lf 666609719321985036)) (node (node (lf 64324987412517) (lf 9003083080138081812562) (lf 64324987412517) (lf 64324987412517)) (lf 103367511432038939215151174) (lf 140204578889967) (lf 108861181181966))) (node (node (node (lf 1206988891270283277) (lf 107756703334422) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 96718788214909369626001440) (lf 6376054863) (lf 3244363)) (node (node (lf 10330573028833030774806) (lf 1098968476816818212) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 8634058124478226456770) (lf 8255299691) (lf 3539327)) (node (node (lf 128105521160357) (lf 945864778902454322) (lf 128105521160357) (lf 128105521160357)) (lf 1728595) (lf 2039929) (lf 738667307253137420)) (node (lf 65424633159703) (lf 8120901719) (lf 3449251) (lf 909808493555531796))) (node (node (node (lf 87420906365067) (lf 945864778902454294) (lf 87420906365067) (lf 87420906365067)) (lf 178126521434181) (lf 778333) (lf 3539291)) (node (node (lf 8043618172539944263826) (lf 115459727441956) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 936861435992506508) (lf 140203907735727) (lf 7822194189957278826520)) (node (node (lf 12684992653) (lf 7748542345840383574084) (lf 12684992653) (lf 12684992653)) (lf 64327135158341) (lf 68727731871803) (lf 945833992576483342)) (node (lf 12416622745) (lf 14564270233) (lf 3244315) (lf 891794094777745428))) (node (node (node (lf 10035389090458612408332) (lf 1071972167417741334) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 117661570228418) (lf 9445732885817342951584) (lf 3285391)) (node (node (lf 86441664369572614550798350) (lf 13153894438) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 131406606491851) (lf 16846348531) (lf 7379508371979579588652)) (node (node (lf 11879702701) (lf 127556637229126) (lf 11879702701) (lf 11879702701)) (lf 134705007206597) (lf 9372076526007534436538) (lf 882783596853903374)) (node (lf 8389107771) (lf 138003676356811) (lf 3260709) (lf 134150351650836))))) (node (node (node (node (node (lf 188431) (lf 891797393312530454) (lf 188431) (lf 188431)) (lf 12685107357) (lf 9224371956933029675210) (lf 3162419)) (node (node (lf 14161191059) (lf 15972810774) (lf 14161191059) (lf 14161191059)) (lf 114912455614661) (lf 1990891) (lf 3178869)) (node (node (lf 999903581619609754) (lf 945864778902454310) (lf 999903581619609754) (lf 999903581619609754)) (lf 131405532684431) (lf 1675405039931916340) (lf 8043591158634331406380)) (node (node (lf 11879686289) (lf 9003083073541012045894) (lf 11879686289) (lf 11879686289)) (lf 9003002018649834406036) (lf 139105067049149) (lf 1098956382188912654))) (node (node (node (lf 10403029131) (lf 1071946878649925654) (lf 10403029131) (lf 10403029131)) (lf 12819325087) (lf 14832804045) (lf 3293509)) (node (node (lf 954862087519273109) (lf 1125984577425555482) (lf 954862087519273109) (lf 954862087519273109)) (lf 1663051) (lf 132506789388457) (lf 3277179)) (node (node (lf 98967590600869) (lf 15972810790) (lf 98967590600869) (lf 98967590600869)) (lf 7583965201) (lf 1684412239320891446) (lf 891797397272313882)) (node (node (lf 103915996881045) (lf 137454926381166) (lf 103915996881045) (lf 103915996881045)) (lf 122609976631495) (lf 1056895) (lf 9002956941965119864846))) (node (node (node (lf 112711552868493) (lf 409622) (lf 112711552868493) (lf 112711552868493)) (lf 1548465) (lf 8523603999) (lf 3457359)) (node (node (lf 1269787) (lf 7748515306650433257508) (lf 1269787) (lf 1269787)) (lf 1679437) (lf 1958123) (lf 954870334661230632)) (node (node (lf 102266259734666) (lf 14093533234) (lf 102266259734666) (lf 102266259734666)) (lf 185823505596499) (lf 136905775554793) (lf 8560235083095773691916)) (node (lf 3825655849) (lf 8120901705) (lf 3326221) (lf 1098959680723664916))) (node (node (node (lf 113811198828687) (lf 1107994367903711254) (lf 113811198828687) (lf 113811198828687)) (lf 954875284611965122) (lf 1056861) (lf 3473761)) (node (node (lf 15944730714125) (lf 130852890460196) (lf 15944730714125) (lf 15944730714125)) (lf 61028197556295) (lf 1144046262788374702) (lf 8043591149838238384156)) (node (node (lf 12819226767) (lf 8781596042767016542276) (lf 12819226767) (lf 12819226767)) (lf 102762974726248130400518164) (lf 140204713140459) (lf 693632410490978318)) (node (lf 1531963) (lf 67626072694859) (lf 3440925) (lf 1098959680723795988)))) (node (node (node (node (lf 581655) (lf 10334978070) (lf 581655) (lf 581655)) (lf 16980091061) (lf 1810525) (lf 3309875)) (node (node (lf 29139004497941) (lf 1099009158747635734) (lf 29139004497941) (lf 29139004497941)) (lf 128107132035271) (lf 15638241477) (lf 3252619)) (node (node (lf 270365) (lf 1107994367903711270) (lf 270365) (lf 270365)) (lf 8781587041621250719886) (lf 139104933028053) (lf 8043618180232095678508)) (node (node (lf 16174686353) (lf 9224317903835385970762) (lf 16174686353) (lf 16174686353)) (lf 1761367) (lf 1153060609204125884) (lf 891790796242960398))) (node (node (node (lf 1171595) (lf 111055640772630) (lf 1171595) (lf 1171595)) (lf 17114325175) (lf 14832738461) (lf 3408201)) (node (node (lf 47832447000599) (lf 130852219371546) (lf 47832447000599) (lf 47832447000599)) (lf 1486246156383649867) (lf 136905372803241) (lf 3539325)) (node (node (lf 30239724216359) (lf 1099009158747635750) (lf 30239724216359) (lf 30239724216359)) (lf 14027448465) (lf 140204444672215) (lf 6051171644292049518604)) (node (lf 1098979476296204436) (lf 9076798002144061571270) (lf 2105599) (lf 137448483930126))) (node (node (node (lf 918828892453707914) (lf 945863679390810134) (lf 918828892453707914) (lf 918828892453707914)) (lf 1630403) (lf 14967070879) (lf 3293523)) (node (node (lf 50031738740763) (lf 7748524313849688014884) (lf 50031738740763) (lf 50031738740763)) (lf 12249052440094493409292) (lf 1957999) (lf 954870335600754742)) (node (node (lf 128655344124042) (lf 16375513138) (lf 128655344124042) (lf 128655344124042)) (lf 8929206034056162730178) (lf 136905775456441) (lf 666610812726706190)) (node (lf 8120639529) (lf 14564384969) (lf 3293461) (lf 738671706104954900))) (node (node (node (lf 927837191354310794) (lf 13556596758) (lf 927837191354310794) (lf 927837191354310794)) (lf 1630279) (lf 1827033) (lf 3162467)) (node (node (lf 85837127663781805736230924) (lf 107756703334438) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 114912858300615) (lf 132507192074449) (lf 8043555122140730982430)) (node (node (lf 3288719401) (lf 9076870048736472842308) (lf 3288719401) (lf 3288719401)) (lf 134705007206611) (lf 139105067032763) (lf 738668406764765198)) (node (lf 12685107355) (lf 104575551798932480008470554) (lf 3359007) (lf 1107966880112853012)))) (node (node (node (node (lf 13490266257) (lf 1125984577425457174) (lf 13490266257) (lf 13490266257)) (lf 4228341815) (lf 6241869853) (lf 3350935)) (node (node (lf 1243039680132513813) (lf 90170288537626) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 128107132035269) (lf 15369543845) (lf 3408249)) (node (node (lf 1319069) (lf 1107996566926999590) (lf 1319069) (lf 1319069)) (lf 5436465225) (lf 9298276040563618382004) (lf 8855419034664868462636)) (node (node (lf 168229171806259) (lf 9076870052035007725642) (lf 168229171806259) (lf 168229171806259)) (lf 47834326425623) (lf 115457138711704186634616894) (lf 7748515294555805351950))) (node (node (node (lf 1663115) (lf 134148203528214) (lf 1663115) (lf 1663115)) (lf 466993) (lf 6376087631) (lf 3539273)) (node (node (lf 5838921751) (lf 909817289648685092) (lf 5838921751) (lf 5838921751)) (lf 113813212455051) (lf 1080992018976014504) (lf 3441023)) (node (node (lf 57727112241189) (lf 945863679390810162) (lf 57727112241189) (lf 57727112241189)) (lf 16174948553) (lf 1117028513516011702) (lf 7748299120674179547148)) (node (lf 30239992635415) (lf 1777753) (lf 3187075) (lf 81367216078868))) (node (node (node (lf 25840603766799) (lf 1107993268392067094) (lf 25840603766799) (lf 25840603766799)) (lf 46734412161093) (lf 17114587343) (lf 3359067)) (node (node (lf 120407194820747) (lf 111061680865316) (lf 120407194820747) (lf 120407194820747)) (lf 121509793800333) (lf 140203907735787) (lf 6641602564839673528336)) (node (node (lf 11879686285) (lf 108864805060676) (lf 11879686285) (lf 11879686285)) (lf 1744981) (lf 9445854496202495295672) (lf 78067875889166)) (node (lf 12416639129) (lf 16711885013) (lf 3473689) (lf 9002749779680795328532))) (node (node (node (lf 10035389081661512728588) (lf 1126010965704917014) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 963883583378350274) (lf 1810641) (lf 3309923)) (node (node (lf 8117414157133615939732) (lf 409638) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 122609439695047) (lf 16577896691) (lf 6641611587432091074604)) (node (node (lf 3288670225) (lf 115462009143366) (lf 3288670225) (lf 3288670225)) (lf 134704470319253) (lf 9372081034555501002938) (lf 90169483231246)) (node (lf 1126004373065261210) (lf 138003542139083) (lf 3490079) (lf 9224281845351552991252)))) (node (node (node (node (lf 13423149200) (lf 891802890870751254) (lf 13423149200) (lf 13423149200)) (lf 8523341879) (lf 8389369885) (lf 3506497)) (node (node (lf 810733705035423890) (lf 10335076378) (lf 810733705035423890) (lf 810733705035423890)) (lf 15638012101) (lf 62129453998121) (lf 3506553)) (node (node (lf 160531650773029) (lf 1098993765584617510) (lf 160531650773029) (lf 160531650773029)) (lf 7583965261) (lf 2023543) (lf 882782501436162060)) (node (node (lf 64324987412501) (lf 9224444009022999085138) (lf 64324987412501) (lf 64324987412501)) (lf 103367511432038939215052822) (lf 140204310388927) (lf 9002902898769591320590))) (node (node (node (lf 1207006484530069517) (lf 108856349179926) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1564861) (lf 8523604055) (lf 3260747)) (node (node (lf 10330573028833030774804) (lf 1125990074983694372) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 8043708269824413548682) (lf 7449960523) (lf 954870333587488792)) (node (node (lf 15637749925) (lf 13288128562) (lf 15637749925) (lf 15637749925)) (lf 50033618231379) (lf 66528440393833) (lf 9395552268)) (node (lf 12752191671) (lf 5973401625) (lf 3482023) (lf 945837291111366676))) (node (node (node (lf 113809185431691) (lf 1044943972181000214) (lf 113809185431691) (lf 113809185431691)) (lf 178126521466949) (lf 778329) (lf 3318163)) (node (node (lf 8043618172539944263818) (lf 8781596025174830497828) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 990906280989769868) (lf 140203773485263) (lf 6346391615862070296604)) (node (node (lf 846773498580074636) (lf 111063828348996) (lf 846773498580074636) (lf 846773498580074636)) (lf 46734814781461) (lf 69827243499579) (lf 9529638926)) (node (lf 16711622837) (lf 16711884953) (lf 3277083) (lf 909808493555662868))) (node (node (node (lf 9731956877) (lf 1108000964973576214) (lf 9731956877) (lf 9731956877)) (lf 1646665) (lf 2900074) (lf 3441009)) (node (node (lf 86441664369572614550765582) (lf 1098986069003108390) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 122609439694991) (lf 16577880275) (lf 7527082324569524437036)) (node (node (lf 11879702697) (lf 130855172161606) (lf 11879702697) (lf 11879702697)) (lf 121510330671253) (lf 2072701) (lf 891790796242862094)) (node (lf 8389107757) (lf 138003676356763) (lf 3309861) (lf 738675003700232214))))))
set_option maxRecDepth 524288 in
private def p18592 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76c4ff44b18b6612c22a2c5ab0a89150e2d585428a8316ac2a040ed821e03b2075c10f01d503a608780e881df043c07745978b4e165a2cac5a70b31044e2d3859480ef044c03b407d822601f205fc111017d02f608880bc8b0316a42c046158c4618522f6c6230bd918d6335865a8c2f19ac31a45f78cd617da308c6170c21178630b85e08ba3185c2e845c78c2e171a2e7c65f0b9d191e34186468c871a0c32146558d361952329c69b0ca518c634d86308cb31aa432c46578d66195a33bc67d0d11177e33e85de8cdb1a8434346678d4219ea23fc67708fd11ae336846a8ccb199c23546638cca11aa330c66308d5187e330846a847b187c11e40fb821a03ea07ec10d01f901ee089807a942b115452c4a05823629724fdc11b14ad046608c8a4e80f3044c03c41fb882e07ea351c2530d4516d61268a1485b70cc416d45b1849a28122d7c5b113f503de08b80f684d3093413440838236020a07ac11701e903e608b80f885830944160410b822a042a083c115020d13ce2da84f284cf0934133426d849a09b21a8c25306a10d3e129834e893f16b424f4265849a099213dc24f04f509e6127827886a7094c1a9435584a60d5215ec25105790b1612882c4818b046406242bf84a20afa161c2510585163e2d8858e8aaf16cc2ab45a58b5e16922aac5b30aa9154e2d98552820b04540824109822a04222d1c5af0b4516862d785a08b1b16c42c6458b8b62162a340c24d0d010126108804893e700dc4f946998afe15ea310c23d08d61a6431046198c3208f2441c00d110529ce11e86230c4129c6006882486230034411404d804a01fc026427d849e0c1c13e430f862211c41874a6f897e0aba536c02f00dd1a4633e86908d4f19f43534a6b897a164c2dc46a589820fb415945b98ac616e43524a69872a19d633a834694cf06dc4db46798cf211fa532c3ed14c713044d94a61821e02440e680be94bf1434288848a94bb061c0414a5b8662108c23e44ed8b5a13b252cc1190215295e19c8082840308042c04681891e1a0252ac46d08e20b7a2e4c3cf08a20cac23e42cf84ae0c7416740ff88d6172407f41fb821e07ec06680ea81770efc05580ba94a7044c01d841d01dd294627d8253010e0ddc1a94a4f87a6031251ac28b14692936048841b0ba501e60bd832700f10b3620982cc949713dc518c48d0915278624a89e08b07043c100841f0b0628c2524c24f051a09a22f5c66b0bd5291e27b848a948b0a340104a438926122a520c24f091517e613082e28b87170c2fc4a3f851a007a2f2c3c3021e074404885e4947b043c2f2c5e501d528ee01b8004947300bc002426b892e09aa2e9c1110ba5175634d85d4946f02140024a35891e12ca2ecc66b0bb128ce01880049463080407746a3810e0d422e4c5ef0cc116fe2df85c88bdf1acc2f745d3817e174c07746098a521824346c6a30d1928be1a189cf03251ab6356825c8e5b12540954681853e09a231dc63b0e59172e2e185ca8cdf19bc23f45e5817e174e2f286a90ba518ce2df86808087010c002451d8d0618ca28bc51d0906145a516c029000928ae01580048b6f11fc2db866e8d5b17fc313c65f0c4d189627d848a8bb7170c2ed45c188fe1894350866e8b0717ac2e086ad0b05038e01680e2945302240168004944f06840914a258b5e115c23e4a23895e155a30dc23d0a8616f430d4a1d849e09f2355c6ab01dd10462d384110abe11ac50e85969443134450fc46b13de28763588660943708ac0df4a19892204aa06fc3d5070d037606f800101b90c36126832b08962854186847d056a0f5413644f58b6a0cdc27a42db84c2109c16d4a178b6a13d250ac421084609b2186c32b061a11f2509c2b505bd2846126826a861b0a241864a0f849e0012506c0270095282e27e853494130ef435546998b8619b22dec5bd0d311aae23585e50d52198a217c9fd01d1012608b842f009203e2334c5c10cd211aa302c6050d061aaa503c23d13de1864358c6b30d61238e47183e911b51a3e32585dd8d1e1772502c48f04d512c62588556940713f42454a018996122a4ffc20b030a092a081c115020527f62f5823d0b82187a4fdc42d0b1d27e608a8227020527de31e864a93eb131c24549f384a2133416249f18986122a166c2a9059909de12782768b37169c221859a93df169c2cd49ed8d52179230ec5ad09da08f434086830c3927ae34786a493d311ac32b86b30cc1279e126828b04ed2796014815b0095278e24a848a93c306a409646718ce211fa316c65f0c59180e17287228b7716ec301463d8d1e18f24efc35d13a518062dd86008bf7094416a826c8b6f16dc2fd812293bb0d741a289db84be27664d886488b9b1a842e649d781ce03424eac195139e0d12327c65f0c9d19d633a847e93a711fc1a286758cea193633e864c93a30d1c0cb89cf8c9e197c30749cd837226de23f89b7032d1ba607386e89397039c04b49c98372065a4e3c67508fd27160ce89b91387048c4e0c607137f1a842fd49bd937226ee4db847e937306740ca45c58d4217124dbc6750c1b19f430649b5858e26ca391c723056526ce15887238b7218f231dc00d0e4518ae315863a93631a8431249af804a01fc03649ad826a04ca020c0e7008126ae01280048c571a8c31545b98b7219ce339847e893f0c8c0bc849f09d9) (ReplayFast.packedGroup 6 0xb9c508826d04fe0b1c1578a80972f0004264840116320d3c2138b6596d2092a465c17d02bd1f5e13c8a1d04fe0e3c5b247d18fa21f5c1af88ca8fa30d741b087d0972b168454b85a4972711540834b91877610f423542e1899a0b825c7c37906fa092a5c6c4c702d6053a5c5c27b065628725c4c2c306520b125c3ca1507a609040624b8588b616825c1c16702c606c25c0c51303be146a58ec19b153f048c0ca815103ce053254cc3290a022a7c2808a99163a0d4a5bfc35f06892df61d58a1c96f71314162426b849a09aa5a8c16700fe06c4060801a8b1f133411f81f316a2163a5bcc39913a1045608d811505f601aa4e1c9c303292dde0cd81948443111c11080fc96eb12342a384b896e705440914b53865e2d4a582c42108922c125b8c29504f12dbe00d8021067228121dac17b064e13b21d9c3b508de0eca5b6c45b02152dae1f5834496d30f541e6827a96cf0e9c50e4b6586862d8e4ec825c96c300c417d82c084eb093c13a8b4304d2109c1354b5f898a0c041604b5d8ba218a25adc49702552d660148b5782b605325aac4250b192b9e0ad814b029a2b145734b49885a2d225a9c18100ca020a5a8c4cd046608a45764b4f899a08ac1118aec969b08cc566458f8aee15f427c858e9697125c01b84cd166a04b4094814d04062ce25a4cb130b1a08240a64b47806e13345a0cb4105c1060e27284eb0306285a5a2c44904960f3c1e6826a96871664228826b079a092a5a0c4970d0e0b0c13483d508961084195824a967f133417089f3166f09e450e8b2988922ca2573c15b15ce2cc459b812c967b13dc2aa4b3784062cda59dc4c702952ce62668aef0296089459bc17f03612cd609d8128966704ec0954b3182b62b9c0ed812c93cb109c125420b8252082c09542e1806e0b0216ec2e108ee0b72106c15913ca08340964b2f88ae168a566c45715992cb62008a989657053c102814a861f2bbc0a684c7061d2ca61e785c8964f0bac1594b2583e20532591c2d30512092a0c2c14f030a052a590c22d08aa042a577c4cd15dd06160c2820503612c7e1308384963b0f3458dc45104952c6620082c281b3089c22780d9020d2a9601884c9058514c62988aa4962f0f442aa4b15879a0d241d844b183c612c2299c453045e14cc2d04b1384261632588c3df01892c3e1ef8556958b00a40a5822502992a7e211842706a518ee31d8ac494b718ec54f45c98c76296a2ccc63b0b910c3631d830c88fb18ec2cc424b8c7611f20d8c63b049506be0d88245035d09ce1ca8272961b13342454b0b8c9e1a2a584c36113a52c1e0cf8ad48ddf140450046ed89fa280236fc6df0dde03343764b0586921022581c4cb03ea0532580c3990c552bfe0768afd80f22bee2df85e88d3b07441e5854309da18cc34e4af9804e0012301c38f0c06287257bc1b703252b4e2658ad295eb0fa41a24af38b7a198a578c60d032519d61cc8674880700d420182c295df00dc0a64aed806e053a575c02b05aa0b02574c3950c552b9e0ad812895cb058409945278376149a571c6950d62165a570c0fb0b8611aa56fc4fd07612b760d081209557193c313835d04ba2aac1a045c18b82097256bcad70a512b6e1f3834695b30f9c33a4ad78d22271a56ac9bb03252b4e01981f5029d2b460168106959f18cc35c4acd89c6169243cc00d10f12b2e22b830a959309fc13d4ac78376065a514c25314512b16105817d049504ce0dc813295870d742844ac18372064a55fc333142d2af61ae87e695770f640624ab9831213ca55bc00f106927a64f483f0956b00344314ab3801a2132558c42705bd288e1f4867308fe18f43278a228d071a0c33544f5892e13d40c6818902512abe0d2872c91430cd450247e58fca021445048a38fce021445144b7892204fc14a84b6955b0d0c555c27f071e09ea554c00f10612a7e280835306a20e8454f4aa785e615e2552c1d90aa50716146827a8387071412081c2954706ec4db4aa1891e0a2c1344371810e0dc41a94a9b89262a6a54fc3f507f611f254ec49304d12a6e1b9826c953314041aa49b19362096a54bc4c314612a5619684f293ef27dc1a24a93898619c2548c361068528c627c8a30951f066c3068194951b06ec5304a8b853e16c2544c26d06ae0d12543c00d103d2a161468a10950707443104579850e09e22bbc579090e15da540c2e704e529fe008881e94fb16f435b46478c8e199253dc2c706ae09b253cc4b70966078c53bc3d10aa529d6126848f091529860ce819294bb1a242ca4a598a7e141a315c62b08fd295e0cf8192949f125c09641a7834e04b212cc9b104b10b5e16b826c949b234c00788269487066428c4a37826a047a511c66b05661a0e1c7868293ff0fa413c827b05ca0e3c15989f70cd5278e14682668d670c1c13c46ab8426163a33ec35f0cf91aa60ce89c303251a3612680048ce3093427c8a428a4f19c434685268d43242400788328d37130c127867a8d1319a435d4687892e09b2341c2e5143918ae3278342855f18ac157467d93b60d0a33dc4f913c50386013808501e20382320c6110c8119ae1f483468cbf0e04249826c8cb7043c355442f821e10ba208c21d082107560ea8a1a8bcb0f1452645a98836179220cc3c514c102ee08880ba859f106416742018b520802311c027146d16ce2d98a228b33)) (q (ReplayFast.packedGroup 6 0x12fc3414639978a007a0abc63917261f5c1728007179e055c04680850ea20fa41a2800d18751d463eb876d060e2b244574157801a2e4c31c87d7179e001c12e81570ffa1d4418386110ba226943fd80ad12991d4630885d10ea202b43c949a598821f8a3fec4950ffa1eb437983071872269231cc157092a0d7461741579726304c0428007179e30fc0068157097e1e0c113892682af02142408639058e0b2c3c188b90e561cfc02689af02a2055c0ae867916a2180451b46839872193c3418722987f003444f4c3b8c9618f415984bf0f060c1c4934c13972630fc12e87d7000e2f3c61d8c130f260c1c4a68c41897e1702609c0011826003445c4c3f867a022c063835f187b00346154c3b801a1f8a61cc4bf08fd2f3e5c98007179e2fc60068914815b067c04a80ad03252f3e59b8bf08edb1d44042876c97272ab459fc00d12112cde24089b18002045206acb8d02d60c1c06a8a6c8cfb0a544ff463997ea27fc31c827f136102be33e825f0c52174430880ae8d27193c349453f8a7e0e642934115822a2cda3c3c2fb022a2cfa3b7c0070f0d0976328862904b91bce1af86f28b830d7c3b785c093fb097c5e783448edf09fc3b7464793fa294a176c64705d9089e0008307171a09f40b5806f044e2e4a605c0010602302a61bc0d914d92d96240800116c908be29b822f165d30d60dd852885230a44619c3a504f52d965f68b64966f2d8417d8b36983b0d841a241d983b2155a4d7c07f000226bc034814f08b23072401c8430112200a3ffc82301121ffa4b4c1f3029d2396472849112d130c60428800985f00344944c2d810e246a615c89f010a1f8a5b6c3970cd527e608289f916da15f22e0c35f0b811efe1f0834e8f671ecc04387be90d71ef4043886a901b1f04042880c90131ef404288088f871f0c043887a98531f5404388dc981f303c4124c2790f602244074c258b7a2eca5d6cbad03d91ece3d980c701121efa57ac35d15e908c611889ca91d3003c41748ab9156225a405c8c9092623a23dfc7bf010a202a611c459020d22ae24b88aa98431f5424b87f0983f231424b8938983b089c08342078b9a181a07ac0f5040e306e108814c8313062450b496991ca125c4b446af8bb61aba60ccaf71101305e0cd8120982b19e4603c19b180d1a661f086990a11304e2408b1d8c022c72605cc0b0589304603f801a809701fc0254c0f892a2222606c80f010a1f0a603c6010c22301a605cb8d02d6036403748e59192123c4724c0981622742304c1bb0c11301e0008481153d2f0e007886e96bb2f0c00f423196ba097a035c00100fe08c4227806a980b12f44bf4b8987d612f44e94231800208c2556c00f13ef0044419423180fe26bc0358231020d1e9e4688719801e2092379c6270c9e0976556825c8de30b1416084490846102a373caf70f4d046e14a8020822f045c08d804a8dc3079c37081228dcb0fa44fb46e182a22bba111c2230361033e2418b888197032c06786e1019a1bca067c0cf0dcd032e372871901961bc25c4c3a116d20d4258dc2c517122c6a057c193015e0252601c47708f20e32600c59d0ae50416227810497ff08c40854b2580522c925fec12115e32bc42fe4bfb884a162a072c0e5009d2fe60a88bf783ce2bba5fac3e905612c763088b1c97e71eac25e87ae8edf1dbc13d4bf1801a1e0a5f7c38307b2027a564c4bf15912fb6210842705852fae060802097d312140024ac988fe189c3b78ac8966f2cdc1624a9988022c6454c82c497cf1084125476f871e18aa3aac7550edd2f9614a827a8eab00343aa4ac99592097257bc19d15ed0e2e006875e87130e2c23a838893ef27dc1584be3836e2b525f0c7af09821e8a5efc3e70982274a5eec9bf0c1a2a7a5edc53d0a6d158e0cb85630366164429d4b2582ba2c925ecc1e907d627425ebc19d17ad1d5e007875697af07a41f589d497ab00343ac4bd3801a1d725e8c2f904f228741608b2905892f3e1f082c705852f360ab81650295164e0888592855f12fc157461b8222186a208c43908212bce0888af2950300ac5404b91862e2e4213ac49704e92ce601b8b38968b09345a24b43849a2d0a591c28716452efe1948bbe976b05cc5da45b38986280a166c3150599078e0f185b297670f2c5d9409b87b2026a5e5c493070228425e4c1d701892c562248b149633132458c4bc1899a2f02116c22d17252e360178b8c822b00c408a4b85846a2e125b6c23516d912c61ed84b0961f0794587453187a214c2581c03316052c460f28b10962710b45894aed899a2bb25e3c49704d12c361288b0c978b001400e8085178707840624bc1806e0b0a592c4cb16492efe23b8479065609a41338493070d2ef61b98a109777090c12481be97730f1c24d85428b670f5c2d94bb782e613b25dac4d509d92ece0e88542975f157c5d74bb18a02122a5d7c21d0b2d1b9e06486e6959b15ec2bb84fd15992eb630a86ae95070c045bd459387962a0a294c5930a512bee57d807c975704fc0944ba9891a151c25944b5891a151c25a4ba783722b525d2c3e71365186e0e883cb0c352e8e04680ea883f1a7c2a24201883e08025cacb950aa52e8626784f2973f132c2bd4b9d89ba13ca5cdc5d5017d2bce2d581d107962bcc2a14b99895e285a04dc09b01892a0616a8aeb05862d841868268855f) (ReplayFast.packedGroup 6 0x17464ed8b7e846321bc41985c1097e002411845c18b8200342e8452987ce14a434983468b8324542e085d101a2000461583e9125606ec1cc866b17b22744325892d03ce18f42658b5717ea1bce165873e8c0707a45b589cf139117462e080d10cf216ec23f864f009a000460685d110ea20bc4e686f303d2132c4ca45d18cd60fa4301458397f219e2068c0d10b0511ce49684bd124d03462398003009a1ebc56f80d10ba212ec3eb89b105f2264a3d7c58301a2013400185d10976122c27e800d122a0034260892c82af18440ab420781aa1e0a04ac207012917462e0847388e6160e068800d123511ce2c185d10002000c02680c70f5e11cc25d89b1009a000c25d848b09fa03444c9c00717e51ebe2e8804d000612ec24584fd0f5e1f2e3e58895898212fc4d347cb932a12f44c945d18b0617443e548178c2209723e5c04d0006122c27b80d10f9626c42f047cb97e227fc13f800d16c624a23d7c0d101aa17860068a368ba3121c0268b0d0b061ebc06885d1132a07a453389148ba3003449681e915b202dc4db40b1832e02c40694583987a034643d85d1018e013400189df091613dc27e85830002022c0468817112a1f2c06889b108e6223c25e85e0912b205c2e8804d0006277c24584f709fa160c44a89eb18aa21da4f5c19d16a22bd240bc5d1009a000c4ef848b09ee13f42c1883b11121f2e1ae8bd68ba3013400189df091613dc27e858315561f2c2e88c0f03362fe40ab47cb902e02143e545d193d620242e883e706ba06741a28b51953e19423e5c7cb0336055c3008611182e04c40c94aab98621ed44f5c19b153e055a4efc487009a2c343d78c4d0976223443783eb0c062b623d7c487009a000c500472580121eba2c1c87b106601340018c5118a6031c045808d0b06122c27b80d113621c922f0c3eb0bc11c960008003009a031c2398c4107d6178425e88868bc300244ef876281a32aac0f480d109822d4462340d187d619e433989df0bc218f44f588730e4a03445fa4aab90ee22541f48aab187200246034583809a121c58684bb0ce6271c31e864d0b05314e6288c52981f26c46074c5593623102629c001111a1c8460685c1097a1304443871b10dd31460268c4f80061bb2626c4bb0b8230325b1c35d16c62bd2625c3e91231312662488868b07160c4378af51111160e25d882510de27845fa815b0ac30b2c39d40d18ac20b2c2c180d0989312f44464c47988e130425e8870988f21dc25f88928ab70034449425f86be0d142ad825e8f4b1e9448e4a9f800218043088a9e97f31804308812317f20652578caf1182d311617d8a1c988721fc04387c891030eac4404c4180121d92056c787015930fe43984f910ed30ee41c8789800e1e22617c78b000e20ea12dc279143a09fc1c7825a845f08bc29a47eb914e02143f54a438fbe021444d4815902a02143e448a58a7a290a3f4c8a5010a1fa2309c3eb0c25156e1f0855a982b271c34885289827132416241a782b2069a3a8c785000e20d23a7c74f010a1d423a7c0070e9d11ee27b847a8faf0d7c3eb4c0f981e02140048752981f00243a54adf8992280a23dc5470a3111ce17c84c50e36287424586f108e611ec56f48118f8a02144084c078eca0354449475b80121d6a5e8c4cb029d026609f829501322f4408d42b187da0ac204cc13f1432026408d4bd1962212e2183c30716e1082e095820b03592ec617d8b70972f132c33d4b93898e2b9a597c2290b491d76004875c822f2b9c0ad81169587003440147a580121e9252cc0090f2126b628d851303be2c5a3e3c7c710271e0400388308f8f00245e947759046001c3ba475f818e0234045471b898a2f42379c9cd0372079c56a814f033205844d6812a8d1713245d8461383d229aa072c151028d0136556804d01ca21822ecc85d010e1eea092c6070cda2962072c0e5009a211a072c04d01ca049460645d1902602143e34125824a1d7c60381568ab70b1c5e0412580020134072808d0ebe0d7c3eb8c0f0a0a067c379868b15860cf412a838902ae174404a8611032a141c0e88a57042e0f2c0f381fd0902053c0a681250bb207b42ac855b0e3608cc2718b2e8bb3184c2ec80bc824b04940d7475f81ca013461340e581ca2e4c6098683009a2e5c118c88701aa1d7a113c3ab04f503960728b93009a20cc0638009182a1d7c25f8227110d03965c9804d181e0d8c0cf8231104a1cec240800102b62d5c0f381950c1e173c313809701ca097a607c04d181d304e02687c2979f00243af4b9397262cdc0268bc58ebe2e5e00488329727013443749d990fa021c3e2425b868e276412d4b5180121d9e06a875a82af0d7c12e40ad80121d8a026c00d0ece055c043800d0fc6003424a892902ae0034044889f001a2d4447b8363033e08c400387830e7e056c02682c701591fbe10181ac837b06f43f747678ece22e2056c36304be18a42e880ac96a32ab44848ac9922a2cdc51bc0070f0526be0038776815b184405640d581aa089a118c2cb0461269625f8678915f003447b4767801a23dc006876702ae1a840038087018e1f8c3c18b37044e245449384bf1829039616380e482af00340ab47fd860a0bd412547fb875a0c1450e415782ae246a3b3c00d0ecd1db650e8b8b09060bdc5cb4767913e055c044891a8ea3001c3b3468387d2))) (q (q (ReplayFast.packedGroup 6 0x72e1db81110396023c04887070e061bf4384843507ae16b423586630e16176c2de863103a2126c5dc80bd07360a0a0e5c3b702221b6421a81cb08d616b411c8711019a28f20e5c5ed0bb607ec05f81cb0df51b661db846f02221c3c38387130e2e072c2d68a3d017e031c06485d70bb61b7c2df8b9102121c5402980630db2264e0bd807a8e43091c12481ac86eb021c1ba87208863132c26385a283df07bc4c940f78862085407b426384c6274413d4af186522b9e14b826895bf1144134832911f1275e27d83730e41010e12789d7092204fc04c804303b70a5400f40f9848a076c07c4add87ce1c8a48bc4c902291c861a88721122d05a6390816891f31c8447c49e58e4227924e8c72113a12b3e3908b1a8ed71c843b549198e4224620bac72102e91e163908784911f1c8444747fd8e421ff255ec72116c91db6390876c8edf1c843b7471b8e421c6a55cc721171d2a063908a8095571c845c14a9d8e422ca213ac72104e90616390818495331c8459c4a958e422d12541c721168529c63908b4a94cf1c845a34a5b8e422c8a52bc721168118ee390863a94871c8452d45c98e4217222ccc7210b310c36390830c944b1c84512447d8e4211f2125c721049506c639081b0819f1c8450e844b17160d440678be694771c84018827712320b12502c031150506060418a05030128ce17386a4869b0d34136472b87560712390c72b0e4128be0188b5e8e5700343954a27833a2ff2503c4c714e927f626b85a293d7066c57845b1851616c2497c4fd125d27961bd837f0495277e2138386830f11441d84139892e04e40c3802293b703141e983d906a102761ec809c93af12445d549d1879a10a412549cb89862a524d8c4430b4e05ec2688a068a6f14dc2d049ab870a2a741c344138552104c330865907e5238e26884ed159e165246ac2a907e5229e19f83f0808b01145024605898e05b20c0c1810295063e19d818e844700a40ad814683ff055409c8128830f061c09441d386de0d4a0bac1d3044502561b0819f012a295a0a9c36115ba289c4e580970a1205d40ff81530c0a080207cc09f014610ac07c47a1805e0354002476b88421134125409d813a03122bec76b0f420fb43d44197899615f20b4c169032d227647183ed07d6235244dc89b124622741f689129137229c1f583e71135229e62588a6934f108c15a840c932b00dc266814a932700cc60d80da8fb7264c47d88ff06c21f6a4c9c993157a1f824c9c36306be247a499c5b5081501b60c3804502bd01a60348c2300d9063e0c7808286a713ec1a941df8a36144c1ed81df0aa924c627d837306a124be2618c00923310841e684490495245e508826d16520d4a47cca1104d20f344f2478b85aa09a2396c1a90e591db63b68b2c822f00a408b468b84a21a2a3c2c02917251dbe2648a988ddf094c37746ed86322ed2305c493177917760148bcc81e303c406d42f984a228ea059c00f0165096612789aa832f05940d840b384b202cc59f40b780522fa2059cbf1001a001c3c180b303ce2e34341892681670fa405980d30bba182c3258197016e19aa059c0b31811096612c800d167e28dc495839903762f6408a84c91259096659f88f9001a2cfc12880c7099a1e1c58686ed09ee1dbc1ae8259000e0be43c58b890f0923e60068481022a28da451c337157121c61ae8870911f00a45734871899a21c243ac02f029921c601b819d17f218a6328862913f9096619e803713e60b8437883e1058e09dc1a2827f04b2192240bc25114651e2e3c582fb1221201e332851d05051de645f80090ef1045601881148fd7004426a41178996045a26ac807010a1eea251c4d509451fa600888f88fcb003443447d7898a291a3d7c4cd18150d0e1a1800f106600441a1c34310c20d0c59f4789801a20fa3b3c4f713e902c630680b08ec706ec5bc474f898a13ca347c00f1211184e41c800f121d0d0e19e80d084bb00243b8425b97e221ba0abc5e11789034605688f7015f003442340ad81a20034056875f015d02b60568c26815f02bc00680d1815a246a057c7c3015b02bc00680ad015e03443d7819b1116055c5604235846a1692103c5bb026502b610380af06860034606868f0e9e097400480ad0c26096c43887870ec1096e12d8766815b1d3c004804d0006122c61f8787015a1f5c3b2474f899a21ba347c04d00061a0c51182ab09760974004868f01aa223c3eb88928d1f000c3b187d7180d14a625e8998868702bc068800d11150aae2608a22840f02bc1038a70815f081c068852906be20cc45c819b015e1a3c328862916fe0d0c12f83990cf20aac48b468f8c22064c0dd892a8a5320cc10380d1009a000c45c878903760e6434785290ede1f5c3a78bd9000e1e2a3a7c83301a2081c45c878903760e6434785290e9d1f5e27c8a008a531e1c06a87d70a522f644998683123114a652187e50a521faa3ebc0d50f0e01340018a0109f224544518683125d1e263f487890f0e035448b8683126109761ae819d153e09723d7c20710491a4e0dd8399145d1a3e1ae88171519174625e8c1484b7000426282f916f60b041f082c704b5170634789d684630d7c17d8b61058a0b1c1f085d0840f08c40068231040e1e1c51b4231840e20cc3c38bce840f081c5f88230840f08c400685c1046212fc4938007040d) (ReplayFast.packedGroup 6 0x28f4027c0c70192041c3754017841e084c00a86db06420854371820903f2091c125804f13f6014c00b86f5039a098404680df0121098637d86e3020628f407583bf0bc61c142f780ca8207032406686eb089e1c1a06fc213041e091c02780170dea27ec190824b002a1b6c12280df02060e3413086810dfe155c38585ab07960cf421982150426083c371810f04121bec123858b142e15641fd87090e0e0c7c06689e8854b195c1f84103841e0734190824b0866085410986e3021e091c282850f06e61c2c17185ab07961bfc08184990a8a1a7c3348315063e1c04384830909e5040e152830516cd037e0e68321049610cc109820f048e0e1406f82610d02141428786ff142e1c2c38485ab093a0f2c18f8111083d013e190824b041e084c36480150db6085437181f90072005c03f86f5039a1794381810315f2188c0138089163e013a081c213041e07e410a86e30bca1c0c10486fb047e024c07685e30d6217bc32b83e502061baa1f2c4330426082410786fb043603ec07e80ab0e0a114428e8700819710cc37d845508921bac06583e3843603f2190c2150426083c37182090df607e411f846d085a161c21484250dfe1c1c06684570bce17a44f685d50b7e0c8400a86e30e061b6c00b84190de90c8637186ff0bd61bec38380cd0e06043c02886d700760c842f880a70db61ccc39c871d078a157c330870d07c60f942d187370e6a131420145f1803201f40bb86f48bd7024400c80150dea1b5c01d832102ee01f222bc0ed01d600ec04880150dad01ce2318213041e073c05a870104121bec10d82150dc6032408781f90be217dc4f686bb01da03ac22b85eb0dfa17cc125842d08521bfc381803b00e61b5a2f9c3d507ba02422f5c1f908c6084c104820f0df6085437180c90be227b407680390b86073c05a87010b56043c12383c708d60c9418e83230dae1bfc3848083085a13cc18082de88c7084c10781cf016a1c0410486fb0436085437180c9081e118c20d84170e061c1c225891904961c141ec86db0156074407d85f30baa1f4a0e7c2130412083c37d821b042a1b8c064823f08e211e40e7841d082e1bfc38385c9066a0ccc19486fd0dae1c24380849b00b203f42fa8633076a133c268870d0ad2168a0e7c3130426082410786fb042a1b8c06485ab021e09140fc81cf0be217bc4f6861f01d60ef41e5808d06330c6438241cf8df6086c06480fd000e03ea074c6fb019216ac08781f90e060f0c330846b13da170c075808d00ae024205ac2130412083c37d821b042a1b8c06485ab021e07e40748705016a073c2f189ed0d6217bc32b80fd00b21b5c28e8703078616a433086db062e005437e451d8426082410786fb0436085437180c91232274438384530e1a12862af859505d60fca05ac20f042603a438282150dc6106c05a83cd0e05073e107821301d21c1410486fb042a1b8c064824503f203ac04681cf073f046404841cf841e084c07487050b56091448c89d10e0e114c38681cf07960c6608c86da839f084c104820f0df6157c10d82150dc603240fc82470c3217ac2ca40e98426082410786fb0436085437180c90b56043c12281f9048e0ef407485f10bde170c4f6839f01da2e4430f80390dfa0c6418a87090dfe073c21685f8873f091c0fc8245041e084c10a86e304121bec064821b01d217cc32a83bd047e106c20b87030e0e02d423783d907aa1b6c37e80ab04e20e7c28f85210e1a15a42d040b58426083c10a86e3082e1c1c20780b5049503a61de85ab021e03f407d805300b202ac36b86db0106004c01c80150dea1bf4250831704e20a0c317851d13da1994074841b011a2aec3814619821e1ad435d89ed0bee19a407680fd063600e402986dc816b084c104820f0df6086c10a86e3019207e41238449089a1c1438685210c32166c35a86bb13da17dc07e80fb00a6016405a80ab0dae1be436d8083179200e404680e88c33084c10782470bd7133c26884f30e11115e21984570896114438687070e0a157c2908596847b143c2a94093819203343758707089e0422039c1f90be227b407680390b8617bc109820f01260d5c048808d048a01cc06241d58426083c1238313063a0c8c37f8709039f10b455f8a8b05c501ce1ef83dd07a61c2c37e8705002616ac37a8b91039e1c0430c8b5302de1bda02bc6fb04360324086824503f2091c07d80fd00a60314588811908f20edc1ee870b0e0a1bf42d580b50df2015c36b801301061bd401c81cf094203b42f385eb0bda16f411e8b910a8605bc380851f0a421bdc5a6870c80af16ac37d821b019204340fc8057064a1bdc33089ed01da01cc31081cf03aa1bd2509c31d0cc227b4076803900761b7604186d681231b7436d80910e051b76049808f0db9264e02b817100f51f46198824a83cb0f7c0f285528a4b14942cb411182220f2c33440d7923210841a483330816101c06b82c08a5f14bc1e884530fa10c9e193899291c30ca450947d3815602f23e8cb95162d1f2610182250361049e0aa8a99024d1c5e2408a788c0b0b5452b4147848e08fc0a68605028d18263048ac68e2b0f6c195824a8e270eb450e471186620b7a387c1b703721f221cac82d10720e5441846df93ca2842179c2f304951ab635681228db31f4446388e106c61f4a2edc4cf0b2908e621b83150825)) (q (ReplayFast.packedGroup 6 0x14844f786b70b7a150c0e480cb83821be205fc213041e1c0c10486fb042a1b8c0fc83d30db6024405f85230df202ec37580c90b5102fe10e8bb30d2a1a5c35889ed0b3607ec07787010e0e00e447040ab807e01d412580730426083c02a870b002a1bf410a86e303f2091c16380ab088e10fc375870513a20f4c38186db0122029c12b80bb0df2148c3f98265091e285a05dc22d018e16a2055c213041e005437e831d007e01d412582090df6087402a870b078e01ec10a86e3021e07e4235861f0bda1ac405a84cf13de148429187050df227441e980e901221bac07580c70459018e18e810f019a157c11c843914261c0423580530bda170c1f180ed0dd600ec03186d680eb084c104820f0df6087400a86fd00aa1c2c1e3803f00f60854371810f048e10b421286ff09e61c1c18e84cf0abe10e452e40738426083c00a86fd00aa1c2c1e3803f042a1b8c08782090df6147c039824b085a10a421280aa80e7164402a803f041e01cc05a8075091a11ec27b89d10a6902d612384f280eb126423a851f0426082410786fb043a164438584cf0b161564505811307a61adc61286da80ab091c50b824700b200fc03d8213041e005437e86c9095e1bd402a870d016a122c27984cf09b2130c38080bb00ea16242a8824a8177110c1098209041e1bec10e803f042a1b8c28f854d0a8e166c1258bfb0d6a10b438386590dfe03342af88d4816b084c10786c9007e015438684af0dea01ec00a86fd042a1b8c08782090df6142c03a851f0a9a14b41258705085a10a421283bb01571bfc3818707063a104203ac213041e0854371810f048a07e453b855303ca1c141db83d70db6024421f8703039a179405f80390baa07543314055848e016411f807500a901ee10782130d92091c11f85ad0b4e16ac384870d0e16015402c807300eb15342d085650ace122a039c247142d01662528a1680ab091411f824b0b0e16242d185a10aae135c29584a5091500fe109820f002a1bf410a86e304121bec0fc824708da11bc081803f0dfe016402a85ad0b4e1c24386845b144a1134380870701ba0aa4394874f05790166237846d0426083c12283c1078e0eec381870b0e0a143c11e855707521a041c14055863a040c219810f142611ac02985c307c61bac227845b08b21c1c38687010abe104a01fc20f0426082437d82150dc6040c237843308da005437e810f03f2091c16380550dae00fc375821b00b21af4039807508d60c5c19187010e122894225870d0e0e13cc2af85da80eb083c10982090df60854371810308de11b437e85a70e1a289422684530e020374382827104ee1c9a039c46f0866084c104820f0df609141e083c707761c0c3858705047a1124229851f0e0e1c342af859680b307e412385ed0b8603b41f1803900a6020a01fc1030866043c227845b08b21154383870d0e021c142af85a7043a0c5c5c883bb0cd218542f686bb03d603b42928193007e015e2e2860680ab083c10982090df608543718103002a1bf408781f9064a015436d83c900ae1bac227845b08b21154383870d0e021c142af85a7043a2e4430a81ec80af11bc219846d0436015c02c8701144a114438687050b4e02ac570405781fa17d42f785bf0c3e08ec03d405583f20854109820f0dc6082437d8103002a1bf402a80eb011a0c94219810f048e02d4375805700ea17d403985bf0e160c9c03d870902ee2e6437a40b588de10cc227845b08aa2f24383870d0e0a1be42af85a7043a0eec344852480eb0c94237843308da043c02c80570e0217bc51284510e1a1c142d383bb0c3d015619286fb0dc6040c237843308da043c2f185ed01961ac432b80df0dd601643808a2508a21c3438285a7077611aa00ac1f9041e084c10486fb042a1b8c0878321002a1b5c05d824b02060984076803b0dfe0154219824700ea1c3422d8a250dd61c0410d80fd063617d42df832713261c245ce86f680eb07e4107821304121bec10a86e3021e0c8400a86d70176092c081826101da00ec37f80550866169c03a844f08962a7437587010e0a088405a831b0bea17bc385861f0b7e0ee41df83270e061b6c384850f095a2c3a03ac1f9041e084c10486fb042a1b8c0878321002a1b5c05d824b02060984076803b0dfe015401c84330e0e157c03a83f3054e295203ac2130412083c37d821d048e197431a85cb0d760c9c2ca8ba10e11015601c824b00ea03ec375845900aa1c0207dc24b0866086c02c87010b32289422587050e1a1c1c2d3855f0536197432b86350b86187c35d80fb0726165a14dc3f107e60cfc15382db0e05098637d86e30496040c21985e30d6217bc32b80cb01be1bac10d805901f61c042cc8a2508961c1438687070abe165c1cc83f081bf10cc227845b08b21c1c3868701043a1282065c5e30cae17bc35885ed0df61b8c0818433021e032c38283e30dd6113c22d84590e0e1c3438085a7043a157c2cb831b07e20e4423540bb841e084c00a86d70642085437182090df607e4123823f08de0edc1ed83cf07ba17cc38587050db6074405d80530ba602fc01c803b0bae1bfc2df83270e12285c14d82e28177024c07585e70baa02ec08586ea8127031c049404f809e03aa00bc6eb0dee019c3804015842a084c10786e304121bec0fc823f002a1b6c00b846f076e0f6c2f9870b03a2) (ReplayFast.packedGroup 6 0x1dac2b483d507ae0f642d186fd0e161b6c00a8709157e135c05f4015847e084c10782150dc6105c383844d0ad2168c2d0851f099e106c38184650d92126c34e81730dee138452f8bfa80270854109820f0dc6082437d8245047e005437e803f00f601543848017009e1c34031824b0b0e10a42c484250b46155c38384cf0e16126c06f80130e01018e109820f009e1c3400a86fd00aa1c24191803f042a1b8c10481f9047e11d403183d107be1c1436d81cb0ad216842a4858a80c7084c10780630e060edc027870d002e005437e80550e120c8c01f807b042a1b8c087823f0e16126c032866908d6187c34f86850bda195c039870500ea168c2d084cf0a3e13b411b854280eb0854109820f0dc6082437d85590ad21c1c06688a680e70854109820f0dc6082437d81f9047e0f4c36d8091014e07ec03985690e0d0196109820f002a1bf402a87090e16126c031804f0e1a005c01f82150dc608fc03284cf0b4616942b48707086a1c141e983a50122029c55687f480cb084c10780150dfa0154384870b0936018c027870d002e00fc10a86e304121bec0fc823f00ca1c141e986db0122029c0398569016901ce2d087f90a3e2ecc34b87ed13da07a407540658426083c37e870b09360edc23a8323047e10d421e84410e0e1c043758569170a168c28f84e30dee2edc33f85bd01d21502031c213041e013c38680150dfa01543848323007e08fc4e883d701560f64382870b0ad21b6c24d85a30b42133c28f869d15e605cc21e86f709c61c02027c213041e0154384803f002a1bf4031824b009e0f5c385849b01b9013e01f80630496084c10780150dfa0154384832300f6085437182090df607e411f804f0e16126c032404f876e043c1e883df0e0a024421f803988d617b4027401780ea084c10780150dfa01543848323007e01ec10a86e3021e082437d81f9047e00e438580730e1a0874031824b076e15441e883df07ae162c38280910ab210fc334846b0d7617b42ca80eb09a2134c06480170125018e01f807b0426083c00a86fd042a1b8c10486fb03f2091c2168429084a1bfc38187070782018a039c23f0b4616942c3854d049500e603a84990426083c00a86fd00aa1c24191803f00f60854371810f04121bec0fc823f078e019438680730b46169438385870aca159c28f80cd049629d405d82e3007203b42f389ed0b7a19845d984350db60f4c38240bb8df61c1c066823f0b4615642d283c7021e07e412386ff04721c0405d8a13154a0a4456540bb8e0e10d421d87050dd60e940858aa506150196109820f002a1bf41e3803f00f6085437182090df607e41238065049610b421286ff00c61c1a032c213041e037438182090df6087400a86fd078e01543848323007e01ec10a86e3021e07e411f847501de1c141e986db012203ec22184470e021bac05d86f90a46186c5d9817b02e61a5c36b86f713da019404980ea81f707440878b9b0cc503be21f85210cd21aec34f85970a821564074c5050b150376109820f002a1bf402a8709064600fc21489d104961c141ec843f0a422bcc36d40758932084c10780150dfa01543848323007e01ec11f80dd084a092c07486db00e601d4386870313a20f5c382870b087e14845794075841e084c00a803f00f6015406e8425049603a436d83b700ea133c37e870906460854371810f04121bec0fc823f00e61c3410e80ef0aa20f442c587050ab210fc52e40ef8e1a087426784990dfa1c24191810f0e1612cc0e884810c3a139c0bd86d700ca024c2d440e9876e133c109820f0dfa1c2419182150dc6043c10486fb047e0f7c1e9870b0e0a01cc386821d087e148450f40dd80ea1264109820f0e0e037406fc4cf0426083c00a86fd00aa1c24191803f00f6085437182090df607e4123824b085a10a437f870304ae0f04031870d09c61bdc5db86850c2e0a1206ec2130412083c37d82150dc61c1c06680150dfa01543848323007e01ec08781f9047e11d41db80ab0e0602d41ef83d309661c14246833f086a162c30f8559054902d638186fb0dc61c1c06686fd0e120c8c36d81cb0e0a0f442d4870a8157084c10780150dfa01543848323007e0854371820903f208fc4e880aa80eb133c24c8213041e005437e80550e120c8c01f807b042a1b8c10486fb03f208fc38080750e0e004c21489d1049602ae38283d903961b6a03ac4250496109403984e50902130c25985510b1501ce21285690b422ea42c540138e060f04191810f086e19a423586850bda127c1da81fb0dea1b5c009809080ab00fc03d8213041e005437e82150dc6043c10486fb0d920914123823f00aa1c2c1e380730e1a02d426b84db0e020c5c03a8a17093202ac38280bf0e0e10dc23585ed03f602341cf40bf884a15a42d08a4b0b1502ae18b8271087a201a03ac213041e005437e80730e1a00fc05a80550e1601ec123842913a2092c38283d90db6074450b8429042a084c10786e3021e082437d86c903f2135c26e84db14be1bdc380858b04322e442b28a73091605bc25386f480e7084c10780550e1600fc10486fb048e087403a824b142e13cc24c84cf00e627441ec87050db610fc29089ef14fa2eca039c2470426083c05586ff09e6133c50b8499007e01d4125807304121bec10e80150dfa015438583c7048a08fc05f8705087e)))) (q (q (q (ReplayFast.packedGroup 6 0x143c29881e315761be437a808d042e05dc0e38646802f0854109820f0dc6004c00a870906661bfc20e832d0e020cec36b83370dfa11c4189810f03f208fc00b808d14a617a42f685bf007e11ac5c88443086e1114382870d0e0e1bac2b489fd01ad00fe10a8213041e1b8c00980150e120ccc37f833b0dae00ec189823b00f9005e10a8213041e1b8c00980150e120ccc37f841d06761b5c01d832d0e020cdc37e8479062611dc10486fb03f208fc00b8645007e18dc12a8281059a09c43838705069226aa01fc23f03f2083c10982090df60854371801306260054384833b0dae0ccc37f803b083a11e419b86fd002e0cb43808477021e300c1c2850f0e1616ac2358b91086e1c141a48706802f17b42e580ed00ee014c049401580260c4c10a8213041e1b8c08782090df616b400a8707082e005c19883290dfa1c0421b803f0e0a2e441dd82710bda198c0fd8631011a0a0414182550936300c287870a807f084c10780150e0e004c00b83290e0210dc19886fd066a1b5c10486fb042a1b8c06684170b5a11e4238831308ee043c11f804f03f6023402a870b078e126c334861f0d0a195c1da84cf09a21c342d185590b0a00fc1f840558426082410786fb042a1b8c00a8707009e07ec0468013002e0ca43808437066a1b5c20b85ad08f20c4c23b810f0d9209140fc823f0a1e08f429783870a3e14b4386834b043a13444ed89b1143e02e436d404f8426083c00a87070026005c1948701086e0cc437e82150dc6105c2d684790626043c10486fb0d92091411f85e313da1ac433083c70e1608f4297851f175e1c3200bc2130412083c37d82150dc6005438380cd082e004c18981f90dfe005c21b8701065e1b5c01d817b15f603b200bc213041e1bfc10486fb042a1b8c00a8707019a105c2d6801308e20c4c087824503f208fc027870b039e1bac02a80170dae00ec02c80ed14121c1200bc23f048a083c10982090df608543718013062611c423c85ad002a1c1c0e786eb00aa005c38680cd082e11dc08786c906720cbc37e8701078e126c15486690c3e08e434286570ab21bb41f785a30dee0cf42708a5f070d01662d6810f007603b457f89ed00a619845c383cb0db5015620b810f0d9202340fd89ed0cc20ef41e587050db6026c50a8ad10009013e109820f0dfe005c38682090df6085437180150e0e105c2d6801308f20c4c23b810f0d92091411f850f047a14bc2ab852b0e0a013c04681fb13da19841dd83bf0dfa1b6c14b809b06aa0e0a027c47908ee0e342478ae6802f084c104820f0df6085437180150e0e033420b801308f211dc122821d0abe10e400b870b0a1e08f428f85970d6a27b432c81fb07e2023401fc33d070d005e21c82130412083c37d855f043a085437184170b5a004c189810f048a07e411f81cf0dd6005c046803f0d7619a408883bd063100fe2cb85950a42148c26884d30e0a1be438086f700ce2c8200bc4390abe087402a85970a3e148c06540158b5a0d5c009847908ee0854109820f0dc6082437d857f07c2005438580170ab216142b4870d043a013c37f841d007e1c141a48383070e023402c84430e020cbc19586d700a21bf4134803b0936123c3a487470a122c2c1a040598426082410786fb043a004c10a86e303f201542cb851f1629015620e8313021e1ad435d89ed0cd2294c1e386d706721bf2027c313066a0cc419486d70dfa1c040bd849b0886238a00bc01308ee162c1098013002e0cd42388477042a013c203840d06e6283416e404f8426083c00b86c90572297a00bc213041e0054385801308e211dc10a86e30d92091411f86ff083a005c2868511009e0d24203840b006a0154386805907961b6c04d800480b30a9c1a482150426083c37186ff083a16b4009847908e20c4c0878059075e09bc17787010886134417640598426082410786fb043a085437186ff083a16b40098313021e147c02c82bb0e02110c51040598426083c3648a5e80ab168c3eb85a0809f084c107870b0b5a004c23c8471062611dc10a86e3021e082437d86c903f208fc38283bd007e1c342d185370b42291c26284df09c2103438086f7018e10f410c817308d6164c2f686db17462f2201fc3bd0b5a004c1898477042a084c10786e3021e082437d821d0a4210fc0778a1f0936134437e832b0e01005e00984770b1500562d6801308ee143c2c58245002611e411e851f0a1e155c1898477042a084c10786e3021e082437d86c90ab215a42b6856b14061c3453a84a9043a0e0c37e833d06921c141dd843f0b2e1adc35d86550cd20e7420e82710dfe0ca43804013841e084c10a86e304121bec3648245048e004c207845d08ca106c20b87030e0e0054386821d002e1c2c1eb850f049608f42ab844b0a3e1264380803f0e1213444f786b90c6613b40bc8bfb0dea15b42558a02807f016427985b317f5005e1098209041e1bec00a870d043a08543718013082e1c1c20d870312321c1420e86ff08ce117420786c903f2091c11f84630a421bac227824b07aa0f6436d803f0e122afc00b84990ab22b8c5d9403f83a21bf438285210df6087424d8bb90c361a540bd81730d621b5c37b89ef00c21344084870104f600cc187401797f6297c55c874f05b10056109820f042a1b8c00984170e0e107437f841b0e061b24123823f089a) (ReplayFast.packedGroup 6 0x26e449581e703d224b40a68151024617fc2fe864f0cee08dc1ab828d038a099c13c838f01be19ac48a41b3814608d40098217007e02344198c2b155a2424307864f038a0e3c3358ac88027067409b8121042e2ab40068137033a2ff40d981b9044e218460685ff0bfa193c30686771372079c0f4888d046e0d5c00983e104720d1a009c001090205340a88217155a218424984830af6004c2d789e2846f120c24086990689089e0ce848306c2305c2ff85fd0c9e19dc5488507044e222a11ac217091e220c49240a3842e123c0518883046a0674006813717fa1f0c61381b9011a031c0458217155a2184395888a846b085c2498233801a2222051cc2d007f1f8c10b84930902066c11986a11252249c11b891b00fa0d8411a892b047612fc48a8a9f01460bdc55e80df0ca200fc1f08c1c847718ac11cc38f038908de10b8001046e249c24084bf08e624543b6840116320e841698ace846f120454f867884672ab41198908846b0d8434988328467085c419828d0d6628da116c1b9144d085e10b804d045300344294227871e2f6a110c00d107908760dc8137144d086e00687b88433001c3be4217809a23f2053c2c70dc9028e13c8481000228741628a9d0581012605180a7010a012210ac343184d0816124824502be01540a642038846295420641fb85ba0b7c50b8427151507e62ae8bad0b01026e0e2828d00fa026c13c40a582b20292093c249024d07b62608ba483d70bec51d4075851a01d20f1c2510fad0266248809881fb082407e410788b608d2082c4c70bb903660428001099a27cc227810501b2041c0b3814e83ab133457541cf8846112c15a84070112269a0e6c0071051072e19684ea83930f4c00e41c78f461e64165873083830e540e0890f072e24820e0c3990736241a0c6c1bf0a75061e1ff824a82ff114c597417b801e1f720bcc00d10b905de22583f705de092a0bac29d04d60f6400e417394ce0b441698a95150627ca0b8c09b04f500fe000803f058505be1f585c116d5042623884c502110496012807f00d104660a68577085a1aaa089c0010223124c4eb410f84a6042e019800482130bf40c141038e1e1eda07ec56f16a903ee17a828704ed03be168824a81db0dcc1a940eb85de15e2074c24914ee120438b818d0971037e16982d105ee296c619824a81630acc31f85df0161037613d818704f1035e19988f8819f130456e40cd86060bca03ac1c500ea09e2065c4c105d22b72064c44908190316280825313e102fe25f8b268177099c15b827881730eac05ac35506a228745c5844b08422da412540ab840605d2052c155036208a4119814e813b05fc12482430996061204dc45111f1024e2478be5151629245b883cd084e1144578824a81230a2c113407d977e15e203dc19f024a2b0203ac45100e901e65ad8021013a09aa03bcb3502d22cea03ac26914220ca44f24073806e1dba033c99d033a237a032c3ab10b5018e24180cf06a901762ce84c309cd0166146827880ab07dc112814a80a708cc2d04051801a1eea027c00d10c100fe240826c8077094c001824d17de029201cc205002f07cc0d8401589f60ddc35140138426083c10a82450dc6004c23c8015007e084c107801300721b5c19c86fd002a1c0c19a86ff04ae0cec38485ad065e08fc0fc824504121bec10a86e3002e106c238831308ee043c01d846b0cc617b432980eb03f60d9406380c901261c1c19e86eb00ba1024205856d058100ee109820f002600e436b832f0e020ce437e833b0e12085437180150e06106c2388313021e082437d86c9048a07e411f8443087a10dc222870d0e0a1c1c37585690a5e14cc2d185a10e161be4267851f0392126c10b8bb90c3a1a5c0b989ed0dee03ac030809280730054009820f0426085437182090df61b2412281f9047e013c01c846100a21bf4198832b066e1bfc38087090076294c221843d086e05ec2f4870d0e0a1c1c2df85690a5e01e4299870b00a61be40e48093042e10ba028c23f03f2091410a820f0426082437d8013002a013c01c86e30e06106c028809301d6179c2f485bd0c86015438480590e020ca437f803b059d01660098471041e084c3648245047e110c21e8437088a1c3438287070dd615a42978b210b421c2c37c851f03922ee202ac1f9042a084c10786e3002a1c0c20d82090026013c11f86fb00a2024c07585e70ca6091401c8017065a0ccc38086ff088610dc12b870d0e0e0d9c2b4850517f5014611f81f9048a0854107821304121bec0098015009e00e42308471062611dc371810f0d92014c0288701088610f421b870d0e0a1c1c2b4852f0a66168c38586f9099e072410b80550e120ccc26e86ff145e1bdc01d840d02e2031c217405582f6126c30e405186520cb437f870900762bf452940398dc6005c381841b08e20c4c08780510e1216b401c405180e21b8c381841b06260cdc19986fd0dfe014412b803b0cb6099c38f404f848a1b8c23c803f811a031404840178e0611e4364845f07820f0c1e283b90dfa1c2c36d870506620cac19c83370a5e1bfc38086d70e121c3410e84d1002e294c0468118802f178c2f486b10c6627bc1da851f0932155200ac013042a084c10786e3021e082437d824503f20054384833706760ccc37e86d70dfe005c23483c707760f2438587050db6)) (q (ReplayFast.packedGroup 6 0x3a400f806101b6038c08380110996004c01d850114820ca2083c0130006132c5018343020e258c04980110659041e0838093002225cc0ce8a8b06ae1a4c42d4107868625841168135020e00444aa41078026046c14a82f281e706840a98a9081c7024c0e940db803e2512030c0e900060c8201dc32b12b900b656981f5171a2c0c265802d000a018401d84891556059c0f78213020e15d201dcb0315a607d4265802d000a12240308aab0102084c1088b9f07f200ea030c02d02820304135801b05460a8403080db01c603cc0c3426b82822faa0b3c48d02ce151c17a814108fa09ac55542f596ea228c25a424b874e092a0e9c011065101f61838b71052a01f2074c32301d200b4507804f8022013a0e8c00d109d05fe049817881d300440e8407d85ea140403e83ab14860fd40e9842902fe03a438b417f8ae605fc2bd435582d62e3454b814b03ce256c1a9c15113890746191802f141e0c8c01781d102f2094c0024349897e25fa177c01f067507460e8832305c700bc34641d180220d2419b804906460744261802f02d62e340a581e702a20bbc17189c512b60c9612787a085c7003426182e3060e2192177c00d098613e4177886083a30d4c01781d1064a06741aa80e1897e03821aaca0f12b10c964ad832512d9074626582e3016600bc1f4833d06aa12fc33e81d113a50b8e1f4819d15ea0b8c32481e7137e2dcc43a4355941e261a1a9c4f909960bbc4ab84f909960bbc05988608693004400f832306920d444aa4349866e007c1918351069201221a8c24f14710d26059885a868313e4177433f80222aca19dc00d10dd01d654580750d010cde19b8322867300443c44337802200bc507878885532c94017807f00d203041544331859627720a9c6490b9a26fc3368152826312fc4a640e18cf2038456a402783ea009c56940e18c0204c4090402781c2009c1ff8bfe865f004c62742eb85d629ba196c4cb140625d2195c3431315072e261859d03960172194c00d10b50c5e2808316843b21b410e8872864f05a44b481b0864b12fc33e40a7858e2a2203ac357014d017e03a805e864700241c54321899628c2186c00d10350bde008817885270c343c541c9868620720bbc08b102d05c6009817082870bdc077817681870d7c58e862880e7021c039401f802213240278115003e0c8c027401f809e132408a804f05ee0c84192801f02ee03bc140401f809e00dc2648479052606040e4801d003e030c04e814283930a4c0e48be4864b00dc1a18a0e86470c8411e82bf06860a02034c069155607cc5e842f785ee0ff44f94321863e25dc004891717a50c7e345801300e50c760048bd4863700bc0b58b3a83b70d5c0ed427384fe09ca18cc39715b103a607489ca862f0fd41b8431589f60bba147c72306de1efa125c24b051e01f2189cb1d0cf10b9e17380ce861f2ae4289430b8c0226920d9c4ff08ea11bc20681b285c706741ae89d48327066c0c942a98282006a0edc9b504d906a62498381055209b2076c29f179503261b9893101da0af4064418f838a0a3456f827880fb0b8c13d4049913e00344074019835227845e580190091017e146827b00fa0eb447c4049870201243434043827e2dc402184b703b6017c0c7430986c601ea171c2e304f10c0e3fe827680430084179c1e509710bc624a888e817313fc05c42ef891a2902176c1a3166502ee542828d002602ec5074299853a0a62174cb5d003906f61ec83d5003905ee0bd87b482071c3c0de810285c70e843fe41d98a6a076429d42db89ea2f1a16cc24702d90b5e0f48194846f0bc411b4269802609a2167c28916d2099a107cb130b1a083c52742cd86e613ec1a742c5949e2cd43f74185830a052c595824302bd0afe11d823c857b124c27d89ad085a2a6a15dc49306e62a6c15d87d114210aee1b682d685330a6412542b98026284215bca9b0e22182a077c2d301dd0ad609b803e82ef0b840bb8bc085530b1c0f642a5851a2f2a14dc00710b10a5e004883a85231ea40048922850f1e440038842821311340844183806e1c6a029c18300a616842748243157d0a162e386508507002439e428180121e62138c8fb00121e5a137c4bb02290746432835d10b902f60e880bc84d713e42c2851482c728444ef82688103058c0b3863b0f9221d2034c1b1155600bc040806884cb004c5f440638026018a130c013102d095e00983ab00c505760ae8029028d091602388a08473084c46541d5899a0754178823881e312543124027804e03c211ec2511455026e4638075013508ee00982d5149108e600980010bf61e2c5758bed07aa08de17f824a842f2a1c45a41b386d60e8c1a7404d8366004c00082790e26296c12585b5057d004e0098217092e20944d78013009a085c24b82370faa02144558c29155a23440018b3711ae1a0c3d088e6846f085c0098497155a2344026880b046e1ddc59b88d70472307c0cf823b11ce12fc56a81b7117108ee10b8013092e2ab4468823701aa1dda11cc217092e004c4124237842e004c24b8235800e2092119c0090ed107360e6877a844f00343ad41b3851230ca091c00d10f5004e00988f7002602ba06fcbd30f01028e55688608027085c2498013046624a201fc1b913d5004e0518217155a1204000819d046a004c01f8909011a30ac41981b3151a) (ReplayFast.packedGroup 6 0x25aa01fc03f0756055c622825b02ae00fc05c8087075609ec13e825716fa1fec27f86ef045e0f6c04880af00fa12c42a7820a815f055c01f83ab04f61fec5be84ff04fa095c377822f0e2a093c24584bb05ca0a3a048c157007e0eac13d87fb16fa13fc13e82570dde08bc38a83db049e122c25d80b9010e28a41728049015e01f404880b1108e081c0d08858816322bc0ab803f01722df41d584ff049e095c24586ef0ff609f4117827b07b6021c38a80af00fa003405840af89fe152c1b7834f084a146c0d5823f0862063203ec1d90482155a031c00d111900fe031803f015d018e01f88f6808719bc5ee89c6807f00fc445800d125600fe05a8043007e055c192806303722f941c7821280c7055c12785011402004c03e8062816b20cc021c00d007e010c01f8225016a055c192811f922a039625f8926816b06ec56a803f016a055c017822502ce02c413540b582ae093c28084cb14020c54031824b062e054a01fc03f016a0a2c072813302ae0c9408f413382ae00bc13281b9136e2b540cc81e702ae093c51c8a2900262ccc096815b02b22aac576886f026615844468a65101d04ce42c81e9100903961458157064a00fc072811f8976045462340e5816a0a2c0ab8679037200bc4db8ad503ce20940cd80e502ce1f02072c5bb0c0204dc099811f02c20392145c00d016b02d4419426b851622da07ac1bb15aa229429340b5816a055c01f832504d611cc07a426b899a245207ac1bb01e902d601f8157064a22540dd89b701ea121c493892d0ba207a41c7889f011202d207acad5049e055c01780d505e503c6043868c807f055c017824f09960b6417a800d060600fc13580d501e20bba01fc1c305ea0034181803b037220941278157005e035412a803f05b2132c19e8a390432309c3e185610e7603d416e86e88607055c017826510a50bd641982f505b2245217ac2f502ae0c9449342f582ae12fc0dd8ad5099600bc0b382f38fc62c1c0cd892901e222e2132c68d0026055c146868d150a0db41b4834b0605092e125819b04c90b660ab803105f6100460942259762055a02ac037099a2654577822505b20152120c2410b450bbe436887306121ef2162c037141d08d611a8754857b002445942b383360b5a158c00d10b10a5627d8b0c8517066c3ef426b904200ec4174265833e22f2125c7cd033a1f9a116c24f005209945004219822e00a400980048343095410c81a1143a223417282068437068c50c42198982223210ac4c112a1084e44685d1110d084625f87aa841f001c425420787da1a940f4863f0c1a1a9c2b14099892e063a021c099049e010c00241fb892e0b120fcc33303f507be20a81f8805b02140164027810a009a0f0c373057903e60f080f8839307243ff41db885a083a0d0c21510a5049e1238126816f004c05b401980321cb205ec3cb017903c612980f0830f1304158411980260d32036c21100d900ee08e803a821b132c08c40ff821a03fa058c0b11259059e0438a0e8163046c2608a2900920fb40f4830702ce0eac27f8b7d016a0b9404382b301621ed431f8a8f1031059e0f483ed02ce20d4535883882cf07a41f684c101620b945b841538742092a06bc28b091e035c5504135843220aa08dca371065041e3b880071035038e01d83108137038c006809b020e0d0c01d881d021f004c0c74107802200ec40f409b802600ec00888cf015a026a071c03b06190356043800480c3152c28c403f8112043a01dc0d5007e00ec191887904a600bc030800481b700bc5e840d581aa0c8c06d82531471036e006803f10f50356006803f003e0354435800d007e03540018001026e02bc19180110bb21e8419789d9188612fc4e6867903ce16ec5728bd081ab02bc15a800d007e03540248089065e21fa06ac0af0ebe140409b8c170c02004c00186790976122a030c0130ddd00fe006801100c2132c17780c5000200ec19180d5009202140fa8ad3171a058406d813701c60c4c01f832f097e2242071c7c5065e2694103881481b7132c000880d020e221206ac32300760314177806101aa04dc1a1801301b6038c0c781370996004c001800110c605ac5c685b30296079c43381511392270408f40db87d20d0c00984bf1872269406d866f0e46193c2dd866705ca0d1c1c7884d065e09dc42b827f094604ca06ac11b110a035442f411b868621441f4801301d312fc06d406180220c8c01d80c505de211409b80e9009220fc58180d51092054403040e98646031417783e90686004c07480db127103a625f883f01aa2122070c3e901b7076c4e940c580220034191802f141e2182030c30b023d00ee008806101d202bc01d832301b6003400080030026024c06280e110c50316265816b171a031454b814b03ce0d4c4bc40e1812617640cd80130006132c50184bf174e219a06dc06101d202bc01d832301b6066c070811b001a054a08dc4cb002604d44ac811b12cd054e03084cb015e03a4009815310c603140bc4153802602b408dc5011481036e00687c280c3004403080af01d20d0c00980030996280c01d8001064604d406d8049010a2c0c0a8821b023625bc51881b90d5225b206dc00d01b504d62658003000203541aa411b8996041e25f831281b70d0c06d84bf01c7213406a885481b70d0c33e884c80c3003404988608077))) (q (q (ReplayFast.packedGroup 6 0x1d40b040cd8b620dec1bf80cd13ce0eb429680d71469034e06981d883d7004418e418d978625c209fc235027e23b402c88dd11ae20940c688d0827f054c3d34079827e0a7c03c41d9802225ea0e8c0110fc907363d78a38838f29940b041c585a60b4414c86de82d3125c0ff81b1098e1e140b4859f09ce07e416d40d3807e034a06dc03101b5042e27f810a805b00b415441bd83fa07ba057c03f015d037e23780de809b03ac02640d1807e034202fc03f00bd06de1538058827b04f410d40ad807e02b2034c02f00d106861b08bde832f132c193418f904600fc40f418d89820c62084c035104d014e2628b7b058204241688052831705440f389c2830b0934516416782ce08f20b8c2cb12ad05be3c883430f19059e009800115d60b5414982c2821f135408785d882c3024402440c3806e030a0abc2c500b104d638c803511a504ce1a48970821f216c053c01317ea0fa405340fb81c2012206ec3fd01b9034e4c7807b129502c6069898f097a263201ac4cf006902be2388479076203ea01ac0350f4e01642648115046901560de82b8806b00d438c803f042d00d601a87a700b202bc46187cf116200dc2668055118208c412e405580b200dc0a980e302660152057c7a700b200d409a80b102ae00dc071805502661dd4087824f02c20af405680af145a0a0a0b0c24f0ee602b40578a2d0e5d055e3bc80b181621e9a0a9c261031d04d601a88968267016426680eb057e08144658181030a28fa098c493150100d63d380b10eea1e9c47680b100b212f401984cd006a271c23f864d0c4e043c12f8134821f1f34004874c81631e1c02c4035849e00d414680eb000a07ac15c4035806a0944075828d057e001415c8269002602c404d808302c6062c1ec8a4481e7038c079410d873630d2085c4931619041e249829481ff043427c819681e70154465815f15da090c0fb40e587ce298c53d89d281c7133401b823f048e05b459540df892613dc2a4830e81bb00c411b8c1281b70de41be8ab9046e0ff460940b9892613ec1ba40b58022233203dc2a700f5016602c810f0169016602c8049049e042a05ac0b900f6016405a822106862b0a05ac05900f6093c00280db006602e403d8059016a08ca06dc033115102e603d88f681230214019868c80f701ec02c8091009102c60de863881370a34152837905d20cd4041824903162aec5224091849e00cc087800480f700fc04880ad049e0014019805900f6024401f824f015a00240068a390ea50246114807a80fb2aac06d407b91fa01ec127803f015a042a03dc059113d016e01f881280b301644a2807d01260a3402c805b007e093c058807b01320c9451c80130572017c1ab809b007602e40488529132d0246058803f00b2016c03e809300f602641278a390026017c14682b906ae026c01d860301222f2c006821c81372364301809b11b501ee03d80b0817300ec1ab862b13a60e3c1f5827701f62664048830513c902c602c891480fb016403e8944815f0d7c0f4816e80fb016c03e80b300b221ba03ec05912bd01ee02c822680b7016401f898a80b3016c146807b00b22a9c13c8171066e23da02cc07b00b2016c146813113fd01ee02c83e900b60a3412a80c700fa1acc553827904f627fc0c782e508a20e3c13a84c109260d1c325863d055a0b1c1338357160a098c4f280af016223b4497807a816300ec0048be080f7239440588eb00f63082057c929117203cc3f1407d851a01f40c7849713fe12fc3e5803b11cd01f614680e513fd016601f805b051a016403e86b3050d01f602d8059031e124c1468279154e09ec13a82e5007e246c07180af016200fc391807d07da04ca058c0e3016102be26080ae81631c8c03e83ed0372268a02cc0b100b6026402d8059049e043c51c4059807e037c01f87a500b602e414680c7007e19cc31e80ff020e0b1c16781c51492016424982e500fa1a9406e8133836e2202083c6730c7a0bac2be89b281ff1e0444d80be8173156401f80ae80fb271c391860d07da227453089a080b7016c192807c816b00fc12780d1147101f605a805b00fa0d0c1a8407d807e01f44a340b580fa24ec25f803f144624da03ec05b064a016c01f824f017201f405a40df897e034c071891c816b016c05a824f007e02e60568a38816b00fc0e888fa815f246c071899a80b702d4057805b0172093c1f48a23068612ec10a867b129e0cc45168740817302bc49c40b5816202be05783e900b600fc12780b5015a02cc05c80ff14462f8434d80df06621eb207fc211136628b40e340b9801202e206fc24f04321cea05cc3e9049e288c260892d04322e5c05c40d3898212fc4cf40cf807e246a03ec07d1445016e083805b01620aac107879480b7041c09980df02a607a426080b307d2016c0678bdf03da271c2dc89b706b60d6416485df0b4e110c10f80ff01a5016e0f484c107d2016a0a9c133020e037c059876501be02cc14b40df82a607a401f80df07da130402d4153807e0a4202dc9c70e46177c02d80d28267041c0994135857a1dca099c133026a0aac3cd41359446130414d4133807e09c2083c0af026604d408380b3104904d646481338076073409980af007602cc4194133807604d205cc92906621cfa05ac32311f902c601f8946815f00fc3e340918fee0ad44c8407d897e) (ReplayFast.packedGroup 6 0x24441c783e10ba206445354085806e094406a8aa88107242400780c5105501fe18987e080fb04740cd824b020e1f8202dc935021a20da02ac19d0dc226f2003c0071059012e007883a804f1a8447b8027099a045402d402780aa0afc01388fd00fa1f8a013c473106623f402580b3004e227a02ac4cd006e11cc03f891701d6050c0c0828900aa1a3203fc06f11f901f626680c280df02b40ab406183060162018c07d0062018426682f080c3020c027807d011a002403e804f0062125403f87870f310146538815902aa299c16982d100c2076c02880df036201bc077408380fa0ce404180091272034406540838062125403e807f94922a140a9809a80f3125403f406189ee299c168849501b601e40d2806080df00dc11b8101155601ba03cc02f00f2055404e812880ff07fc0288079805e132c03c803982b200e203cc0a70259014609d8aae806302140288083099a060c018815b158a26543c38078806301440418031010a01fc04b87f080ff0144041803f00fd020e02c805180220214018805080f305b43908126806300c403c84cd01a6223a018c0310106013c03c84cd022a0be405682808063020c04a8079009e00fc266803105f200240b74031806224e204ac079009e13340418095012f034417c4095807e002408a87968107013c01f807900ff021404140798676025c04a802901ae004403c80dd00fe0d0c06c84bb000a1214447407f805225dc12780ad000901e606b809500fe01e40528117090a086203fc96502b6021424b8a4f03f62cc40d6820d00fe057204ac33b010a01e405e80d7071200440048095019a03841af834305960b743698a390f5903860db895a819b06dc3a240bd817a021403c801101ae0e2416e80cd06c206dc0f5895702e200bc1a186d3000903661b0819f138e2c24583860d0cee0fa406c40cd836e25da05ec01101d101e600880cd00f2025e008800d036e219204ac1b712f101e6072819f01ae125c008800d01da0d845ef800901c201e40dc8ac1012a183c30385cf0cda025c283850904021abc05e4079836e1e744c18985069200bc03c40e186c2067c33c89c715aa2c2407086110cee03660da80d9032903b60db817881d306dc3a140e5802203760db893e81b306f428440d7807e013a069c0130479032e40b8792809702b412c4025804a012a062c34305f102fe0068c488107125c075828d02a62a140b1817507b204e404140a583420ac2023c047004502661368a11053a03ba043c6c70d9e04bc365404d85f6013440b4031806208c2042c085010e094c51c8011010a00fc18e4085810a004c0ab8098810b02140d382ed15560264017815700b20bec06c806e8133026400c833e810b021404cc12306860312048c1a301f204aa046c0ad05f1021600c828080fb01640274039807201f203ac1a703fe0bb40d84019803201d4042801f00b1021603a80110032020601d88d080eb026400c8011011a07ac03a8085026619cc00689c70c7a0b8c326810e805700ac0404085805e132c24b8a5705a6071423780dc80f3130c0b5807902950206264860480f3130c27e8a7500ef01740e5818880eb00bc24b81a700ee0554176819680cf061c32082d680c70044029c0d712e1006600c8053003200fc0f54053805e03c200cc053003201d40298497034e0bb404c806700f21f2c031812301ca063203cc1690246074c008897d130a260449f88611306130429f407580a604f403c406794ce29c40aa803702e6133424b81a705da071405281b108de2d3c065405380a6019c05f815305ed014e033807500a60e045e5865f092617ec14f84cd006e2d241698817053a021411b820501b229b40408517167a146a029c65f05a62f2c24983810bf600dc54582990122124c17e81e300a501d603380bf00ea07540c24075849a019c05f81cd02a600dc266881704c2021403a8205038a11bc17f89f30de203641f0844d14da286c0658a8b00220d5c4e98c0500c5032e2ab85390a062c3205fc067099a059c033809100ce02c60c181ea81230244079407597820b8417f8932804712e40f2802280cf01d403382a503a5029e040814a80eb01d403380a70cbe0b1c0e380d2814f197c1638493049a023415280b1097e029a058c0b114ca2ad400780cb102228e2058c0111311029e04880fa80cf019c03a813f011a00341268c4710ee2104439875b147226f40f4880880cf04fc03a80a70162023402c8067049a19cc4e3863d0c1a193405f8a39010a01240748a3312f224f457b810e81d3268460c894a817f01d405380b1027e271c30680be80cf252443e806717c502fe3ae8a5900121b9a053c13f00ea016412680e90982271c339864d0c7a02fc0538a38817f18341f380ed017e0484007878f15ee1e7a090c2e70eb103b609080ca81d3016412680ed1472004c042804907d203a44d489531126262457b89cf16d903b62ad84bf138e183407640a7810a029c02441218c1a193456d8397130e2bdc4a040ed988200243ca8af70f61032e3b080cb10c501d603a833a819b01641944075802201d432f82c700b203344bd8a65012222b2066c1a90fc901d609f807500b21f9402c897d130204dc260866f137e0034090819d107d01d6076801102fe281c2818075140e03340e940758022281c28180cd00ea035e260898480eb)) (q (ReplayFast.packedGroup 6 0x3243058a9b004a0b340e7804300d6077c5898b5501fa051a012c0170ab200f454d811309f6124c1b980b9135a078407b858d008a2c4c1048025028d00f601e80418112044201ec0b906e6005c2ac810b0366124c126876709f600fc01e838f07520aec023851b03322a6c1638041026a012400a80110096019c19c404b801a0192020c01709260dcc01f80310102010447880671131011e54d8045885a0ada01ec0170ab2042c0d9860b09260dcc27d80b912620b3413681cf0b6a010c2e4806b089a00f42c680fd02b900f65c0851b0a762eec0df822b015608fc11181aa802f005c01e803f0095005e00b8011007e01fa021c08904060462020c2af156d00f626586708007000c56b403b800603d201cc003154500de0018a22805f000c29f402d80062b52015c0030a4d00a6001862a804f000c4e3402380060c4a010c0031375007600186788037003c483400b8b6e000e0058003122a004400d40038036000c26080111259006e001800b0f960184029400b8016000c239818300a20152005c0310036002c058401b803a006c25e800b0ea1006e0058003185e000c392800b8016000c3e58003064a008401184c10035008e001800b00420c9403188f280430c94005800300c60084192800b004d00861928003098201ec025401b8fd2250a005c0510016006c00ec003017d006e00a88ba802f00fc0e8400b897a000c0058015117d002e00184bd04de0742001c003000e005c00d81f303ea0c7c48d801d092e00ac538807503fe05dc005813b166607745b7401b800e0c7c48d801b003b031447e401b800e12ec5ac831f1236006c3f1873f15de054424b8a67006e0b1c1f083fd080a026444f835700820a141a2401b800e0c7c48d8aef018a23f424b8a67006e0ff40e240178006001c00b801b1066000c0078183000e242200dc01d1175005e0018007099e005445c40078062007a001c003000e00c408d400b83e2005a003c003000e0c6c0b58b8d02a2056c0aa803915a6079c01880790276002c009812b05da06640ee801b00e21cfc3f188f7113e039c0ca80570079002e01780310d1a28e416e88fd090a094c04883890fb61b4c3798914800f00c408f40038016000c01d8235064a0082001c003004623dc48a80070f0600bc18d816b171a010c569807703ce246c024892b07d21d8c41940239172016447b87e31212066c01640038006002a00ec03b0029002e08f803b0e32016409940038976000c503848f15161a0414f8a9309fa109c0058b8d008a0594011814d00520b7c0fc83350966079400e402382ca051412280230282065c59282df03f211e42a984b2808b2e340a781490052091416f801d09de0794259400b8006281c27e8a93053e1a0424784bb03e207cc2b8800b09ce13c40fc81b1005205040238b3a8017000c049816b0015000e25d8003008a08d401d8783000f01640034045805e0c6c0b58b8d16562b4c02e81f309e204940af40038976000c1a080450076008601080b4808b12ec00183410d41002e11a803b00a9000e00189291172016447b800b121100b603e80728007000c25d803b046a00bc18d816b16562b4c0af824900d1008603d88c48007000c244850100b2008401d823502d600b451c8ad30115008645c890911ee24a4005c00b033a01f43c140038976000c18d8b03046a00ec05b822d00522c9408281970dde27d401080c107120212010c1c30766070441989f90da21b0405486c4800700a45928105032e050400180b70041000e05b82a102a208b40148b25020a065c0a086ef13ea000c041806d008a075c042803b046a1b640b58086810b0ecc3ed81c10da901160d78c11003608d4022803b0fb61b3435f86c30496023c3ec406d81820284036801a8107000c151827f09760d5c1c48383005a03042148421085608d45cf8573013e00ec0f3859103321ab40e0883311de18244804081807e009a025c04b122101fe018808080f701ec00884bf006200ec153807f00b2293203fc031007608d41928a8680f701ec26081d080fb2e340c5831a80e7002c3c1405182d62e341808c37140900de576817d13e600dc26482d505a6163c07f8acd09c62d34355823900a205b202ac0070eae1dfa003c00b000d005647b80150d4201540ab806f8026017a02ac6a100aa016202dc03f00f6244a02ac6a1019e015447e887112510156350801509ee2c3400981568087094c06a402791d2241200ac01500b21a8200ac8f7002a009c02a804302a630ea021c03f099a00dc037807f099a00dc08e831300860664125805b0f6901be01f84cd023a054c07186790c2201bc4188aa3151a079c48f8aed15de04c4465406f806e1334021819d00de2c041ab80ba80df0a9441b4055804e005402a806f1201015601f805500de23ea02ac583033a015403788fe80ab066402a805b899a00dc58083990cea2a8c0dd852706ae0f840f38ad70a7a2f042c8851701fe2d2202ac06f1055005600a8ab71215005601380150c26016c02a807d0b05015602d84cd006e11fc189862d00aa1f7202dc0831212271c34884cd006e010c0ce8aa900e6041c02d408388fe18b4484805594d22ba41f0835713e60be41728273057100563098027099a00dc00a8043033605ea00ac083004e19e430084cd006e01540218085120e2434039801514a2) (q (ReplayFast.packedGroup 4 0x145c0a68b1304d9000e00a800b001a0d0c00488b300160064008800d000e00bc49481bb07320d0c009802b0036000c00e802d004e00a429e84f9033219341ab8517025a0d1c589855f04da240a00cc00b0032249200ec007001a0e64008801300520d5c01d401b802200e400340198032024c00ac00b00290066005800d068623f2008c00b11ed0036003800d0021005e01f86a08023004401f80158d1e001a008c0070022002c00a80ad00b623ec0a985e0802b002c00d80068023001c00688f480170034003400980c20052003c8330022218402c80070306028a003c007006220ca003c9f71066002c00c8847000e04240008009004a040a004c00b0032211c00e86110012209c0c987c480130074308800b0032004c01a800903261eec3a5823b0079001e419800b0062001c11a804d14fd001e005801300be002c00c80010672001c26680230116031c3f54007800e002c00b833d184e0074308801f033a0b5c446401f80222192005c853003e0d0c00581c900622004044883080170d0c3d9880303360074005861102a22fdc5bb401f93ee214c1a18041106602b4018801f0bb2063c01088688083210c01f883e80430084159403d80be054c52480af15622a12012c4cd0045005e1b98a8b008200f400b8559022613ec2498373161a) (ReplayFast.packedGroup 2 0x18001009d000e419800f000624540038005009200dc48440059212093c0198004800f005c48d40018002055a002c0010009000e17c8001801a0d0c00588fd0002002c495806f0029000600c800b001a0044003801300020e640dd802f1252000c015801b003a00b4014853d03ce121c27c819906ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18592 : (runProg 6 (evenMask 217) (s18592,get4 s18592 0) p18592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h75 h83 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s18592 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7294 u75 75) u83 83),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1535 32),Z2338,Z3496⟩,⟨⟨(R u68 Z385 68),(R Z7382 u75 75),(R u68 Z385 68),(R u68 Z385 68)⟩,(R Z1840 u4 4),(R u113 Z2507 113),Z3829⟩,⟨⟨Z770,(R Z7595 u83 83),Z770,Z770⟩,Z2019,(R u113 Z2936 113),Z5435⟩,⟨⟨(R u96 Z1235 96),(R (R Z7788 u54 54) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2182,(R Z3182 u54 54),(R Z7100 u83 83)⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R Z7312 u75 75),(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,(R u32 Z1582 32),(R u112 Z2375 112),Z3619⟩,⟨⟨(R Z507 u66 66),(R Z7419 u83 83),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u68 Z1863 68),Z2648,Z3866⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7616 u83 83),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u48 Z2045 48),Z3005,(R (R (R Z6274 u54 54) u75 75) u118 118)⟩,⟨⟨Z1327,Z7831,Z1327,Z1327⟩,Z2217,Z3260,Z7145⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z7345 u75 75) u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1644 96),(R u48 Z2408 48),Z3670⟩,⟨⟨(R u68 Z605 68),(R Z7512 u89 89),(R u68 Z605 68),(R u68 Z605 68)⟩,Z1920,(R u49 Z2698 49),Z4100⟩,⟨⟨(R u68 Z1035 68),(R Z7701 u89 89),(R u68 Z1035 68),(R u68 Z1035 68)⟩,(R (R Z2105 u9 9) u33 33),Z3073,(R (R (R Z6987 u54 54) u89 89) u118 118)⟩,⟨(R (R Z1409 u75 75) u89 89),(R u48 Z2253 48),Z3337,(R Z7182 u75 75)⟩⟩,⟨⟨⟨Z334,(R (R (R Z7365 u54 54) u75 75) u118 118),Z334,Z334⟩,Z1749,(R u48 Z2459 48),Z3758⟩,⟨⟨Z669,Z7549,Z669,Z669⟩,(R Z1975 u118 118),Z2828,Z5060⟩,⟨⟨Z1148,Z7745,Z1148,Z1148⟩,Z2146,(R Z3130 u57 57),(R Z7064 u75 75)⟩,⟨(R u96 Z1456 96),Z2295,Z3449,(R Z7220 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z7299 u75 75),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,(R u96 Z1549 96),Z2343,Z3555⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7389 u54 54) u75 75) u118 118),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1846,(R u113 Z2518 113),Z3847⟩,⟨⟨Z774,(R (R (R Z7600 u54 54) u83 83) u118 118),Z774,Z774⟩,Z2023,(R (R Z2971 u50 50) u57 57),Z5439⟩,⟨⟨(R u96 Z1242 96),Z7793,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2186,Z3203,(R Z7105 u83 83)⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,(R u96 Z1602 96),(R u112 Z2386 112),Z3641⟩,⟨⟨Z518,(R Z7434 u89 89),Z518,Z518⟩,Z1873,Z2668,Z3875⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R (R Z7624 u54 54) u83 83) u118 118),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R u112 Z2058 112),(R (R Z3025 u51 51) u57 57),Z6319⟩,⟨⟨Z1353,Z7850,Z1353,Z1353⟩,Z2227,(R u48 (R u32 Z3280 32) 48),Z7157⟩⟩,⟨⟨⟨Z293,(R (R Z7349 u75 75) u89 89),Z293,Z293⟩,(R u96 Z1652 96),(R u112 Z2428 112),Z3697⟩,⟨⟨Z621,(R (R Z7526 u54 54) u118 118),Z621,Z621⟩,Z1925,(R u113 Z2724 113),Z4320⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),(R Z7714 u89 89),(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,Z2110,Z3081,Z7024⟩,⟨(R u32 Z1420 32),(R u48 Z2260 48),Z3395,(R Z7186 u75 75)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z7369 u75 75),(R Z347 u67 67),(R Z347 u67 67)⟩,(R Z1761 u66 66),(R u48 Z2466 48),Z3762⟩,⟨⟨Z692,(R (R Z7558 u54 54) u118 118),Z692,Z692⟩,Z1990,(R Z2836 u115 115),Z5129⟩,⟨⟨(R u85 Z1189 85),(R (R Z7754 u54 54) u118 118),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2164,Z3134,(R Z7071 u89 89)⟩,⟨Z1485,Z2313,Z3455,(R Z7225 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z7303 u75 75),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,(R u96 Z1559 96),(R u48 Z2349 48),Z3561⟩,⟨⟨Z472,(R Z7393 u75 75),Z472,Z472⟩,Z1852,(R u113 Z2552 113),Z3855⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7604 u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2029,Z2989,Z5460⟩,⟨⟨Z1255,Z7807,Z1255,Z1255⟩,Z2192,Z3211,(R Z7121 u89 89)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7325 u75 75) u83 83),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1606 96),(R u112 Z2390 112),Z3654⟩,⟨⟨(R u3 Z529 3),(R (R Z7490 u83 83) u89 89),(R u3 Z529 3),(R u3 Z529 3)⟩,(R (R Z1896 u5 5) u33 33),Z2674,Z3880⟩,⟨⟨(R u3 Z944 3),(R Z7628 u83 83),(R u3 Z944 3),(R u3 Z944 3)⟩,(R u112 Z2067 112),Z3035,(R (R Z6896 u54 54) u118 118)⟩,⟨(R Z1358 u89 89),(R Z2238 u75 75),(R u112 (R u96 Z3306 96) 112),Z7171⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7356 u75 75),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u113 (R u65 Z1704 65) 113),(R u112 Z2432 112),Z3706⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7534 u54 54) u118 118),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1951,Z2795,Z4492⟩,⟨⟨Z1095,(R (R (R Z7726 u54 54) u89 89) u118 118),Z1095,Z1095⟩,Z2133,Z3092,(R (R Z7048 u54 54) u118 118)⟩,⟨(R u32 Z1432 32),(R u112 Z2274 112),Z3420,Z7205⟩⟩,⟨⟨⟨Z353,(R Z7373 u75 75),Z353,Z353⟩,Z1770,(R u112 Z2474 112),Z3767⟩,⟨⟨Z702,(R (R Z7579 u83 83) u89 89),Z702,Z702⟩,Z2007,Z2873,Z5236⟩,⟨⟨(R u32 Z1209 32),(R (R Z7771 u54 54) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2169,Z3144,(R Z7084 u89 89)⟩,⟨(R u85 Z1501 85),Z2318,Z3462,(R (R Z7252 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R (R Z7307 u75 75) u83 83),(R u68 Z187 68),(R u68 Z187 68)⟩,(R u32 Z1574 32),(R u48 Z2359 48),Z3614⟩,⟨⟨Z488,(R Z7414 u83 83),Z488,Z488⟩,(R u68 Z1857 68),Z2628,Z3860⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7611 u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2038 48),Z2996,Z5603⟩,⟨⟨Z1307,Z7817,Z1307,Z1307⟩,Z2205,Z3235,(R (R Z7132 u54 54) u118 118)⟩⟩,⟨⟨⟨Z247,(R (R Z7330 u75 75) u83 83),Z247,Z247⟩,(R u32 Z1638 32),(R u48 Z2404 48),Z3661⟩,⟨⟨Z581,(R (R (R Z7496 u54 54) u83 83) u118 118),Z581,Z581⟩,Z1905,(R Z2678 u115 115),Z3884⟩,⟨⟨(R u68 Z1027 68),(R (R (R Z7692 u54 54) u89 89) u118 118),(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u112 Z2074 112),(R Z3050 u115 115),Z6916⟩,⟨Z1375,(R u48 Z2243 48),Z3322,(R Z7178 u75 75)⟩⟩,⟨⟨⟨Z309,(R Z7361 u75 75),Z309,Z309⟩,(R (R Z1733 u33 33) u50 50),(R u112 Z2436 112),Z3735⟩,⟨⟨Z660,Z7544,Z660,Z660⟩,(R Z1971 u118 118),Z2816,Z4808⟩,⟨⟨(R u85 Z1126 85),Z7737,(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2138,Z3105,(R Z7059 u75 75)⟩,⟨(R u96 Z1446 96),(R u112 Z2281 112),Z3437,(R (R Z7216 u83 83) u89 89)⟩⟩,⟨⟨⟨Z377,(R Z7377 u75 75),Z377,Z377⟩,(R (R Z1814 u67 67) u115 115),(R u112 Z2481 112),Z3774⟩,⟨⟨Z721,(R (R Z7587 u83 83) u89 89),Z721,Z721⟩,Z2015,(R u113 Z2924 113),Z5431⟩,⟨⟨(R u32 Z1219 32),Z7779,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2176,Z3155,Z7094⟩,⟨Z1519,Z2331,Z3467,Z7282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7296 u75 75) u89 89),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1546 96),Z2339,Z3506⟩,⟨⟨Z403,(R (R (R Z7383 u54 54) u75 75) u118 118),Z403,Z403⟩,(R Z1843 u4 4),(R u113 Z2508 113),Z3830⟩,⟨⟨(R Z771 u75 75),(R Z7596 u83 83),(R Z771 u75 75),(R Z771 u75 75)⟩,Z2020,(R Z2942 u89 89),Z5436⟩,⟨⟨(R u96 Z1236 96),(R (R Z7789 u54 54) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2183,(R Z3184 u54 54),(R (R (R Z7102 u54 54) u83 83) u118 118)⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),(R Z7313 u75 75),(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,(R u96 Z1599 96),(R u112 Z2376 112),Z3620⟩,⟨⟨(R Z509 u66 66),(R Z7420 u83 83),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u68 Z1864 68),(R (R Z2651 u50 50) u51 51),Z3868⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7617 u83 83),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2047 48),Z3006,(R (R (R Z6276 u54 54) u75 75) u118 118)⟩,⟨⟨Z1347,Z7832,Z1347,Z1347⟩,Z2218,Z3261,(R (R Z7147 u54 54) u118 118)⟩⟩,⟨⟨⟨Z276,(R (R Z7346 u75 75) u89 89),Z276,Z276⟩,(R u96 Z1645 96),(R u48 Z2409 48),Z3675⟩,⟨⟨(R u68 Z611 68),(R Z7515 u89 89),(R u68 Z611 68),(R u68 Z611 68)⟩,Z1922,(R u113 Z2718 113),Z4164⟩,⟨⟨(R Z1037 u83 83),(R Z7704 u89 89),(R Z1037 u83 83),(R Z1037 u83 83)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3077,(R (R Z7004 u54 54) u118 118)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R u48 Z2254 48),Z3339,(R (R (R Z7183 u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨Z335,(R Z7366 u75 75),Z335,Z335⟩,Z1752,(R u48 Z2461 48),Z3759⟩,⟨⟨Z670,Z7551,Z670,Z670⟩,(R Z1976 u118 118),Z2833,Z5089⟩,⟨⟨(R u85 Z1177 85),Z7746,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2156,(R Z3131 u57 57),(R Z7065 u75 75)⟩,⟨(R u96 Z1457 96),Z2307,Z3451,(R (R (R Z7222 u54 54) u83 83) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z7300 u75 75),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,(R u96 Z1556 96),Z2344,Z3557⟩,⟨⟨(R (R Z455 u75 75) u89 89),(R (R (R Z7390 u54 54) u75 75) u118 118),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,Z1847,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3848⟩,⟨⟨(R Z775 u75 75),(R Z7601 u83 83),(R Z775 u75 75),(R Z775 u75 75)⟩,Z2024,Z2973,Z5440⟩,⟨⟨(R u96 Z1244 96),(R (R Z7798 u54 54) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2187,(R Z3205 u118 118),(R Z7106 u83 83)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7322 u75 75) u83 83),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1603 96),(R u112 Z2387 112),Z3644⟩,⟨⟨Z519,(R (R Z7448 u54 54) u118 118),Z519,Z519⟩,Z1879,Z2669,Z3877⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R (R Z7625 u54 54) u83 83) u118 118),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R u112 Z2061 112),Z3026,(R (R (R Z6430 u54 54) u83 83) u118 118)⟩,⟨(R Z1354 u89 89),Z2229,(R u48 (R u32 Z3283 32) 48),(R (R Z7163 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z7352 u75 75) u89 89),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1658 96),(R u112 Z2429 112),Z3701⟩,⟨⟨Z622,Z7528,Z622,Z622⟩,Z1931,(R u113 (R u85 Z2725 85) 113),Z4396⟩,⟨⟨(R u85 (R Z1091 u81 81) 85),(R Z7717 u89 89),(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,Z2113,Z3082,(R Z7037 u75 75)⟩,⟨(R u32 Z1425 32),(R u48 Z2261 48),Z3399,(R Z7187 u75 75)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z7370 u75 75),(R Z348 u67 67),(R Z348 u67 67)⟩,(R Z1762 u66 66),(R u48 Z2471 48),Z3763⟩,⟨⟨Z694,(R (R Z7559 u54 54) u118 118),Z694,Z694⟩,Z1993,(R Z2839 u115 115),Z5209⟩,⟨⟨(R u85 Z1190 85),(R (R Z7759 u54 54) u118 118),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2165,Z3137,Z7075⟩,⟨Z1489,Z2314,Z3456,(R Z7226 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),(R Z7304 u75 75),(R u68 Z184 68),(R u68 Z184 68)⟩,(R u96 Z1560 96),(R u48 Z2350 48),Z3595⟩,⟨⟨Z478,(R Z7394 u75 75),Z478,Z478⟩,(R u68 Z1853 68),(R u113 Z2556 113),Z3856⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7605 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2030,Z2993,Z5468⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7808 u54 54) u118 118),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2199,Z3222,(R (R (R Z7123 u54 54) u89 89) u118 118)⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),(R (R (R (R Z7327 u54 54) u75 75) u83 83) u118 118),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,(R u96 Z1607 96),Z2401,Z3656⟩,⟨⟨(R u3 Z530 3),(R Z7491 u83 83),(R u3 Z530 3),(R u3 Z530 3)⟩,(R (R Z1897 u5 5) u33 33),(R Z2675 u115 115),Z3881⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7629 u83 83),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u112 Z2070 112),Z3044,Z6902⟩,⟨Z1360,(R Z2239 u75 75),(R u112 (R u96 Z3309 96) 112),(R Z7173 u75 75)⟩⟩,⟨⟨⟨Z300,(R (R (R Z7357 u54 54) u75 75) u118 118),Z300,Z300⟩,(R u113 (R u65 Z1705 65) 113),(R u112 Z2433 112),Z3710⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7535,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1955,Z2796,Z4596⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R Z7729 u89 89),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,Z2134,Z3101,(R Z7053 u75 75)⟩,⟨(R u96 Z1440 96),(R u112 Z2275 112),Z3433,Z7208⟩⟩,⟨⟨⟨Z356,(R Z7374 u75 75),Z356,Z356⟩,(R (R Z1786 u33 33) u51 51),(R u112 Z2476 112),Z3769⟩,⟨⟨Z704,(R (R Z7580 u83 83) u89 89),Z704,Z704⟩,Z2009,(R Z2890 u118 118),Z5242⟩,⟨⟨(R u32 Z1210 32),Z7773,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2170,Z3152,Z7085⟩,⟨(R u85 Z1507 85),Z2319,Z3463,Z7255⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R (R Z7309 u75 75) u89 89),(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,(R u32 Z1575 32),(R u48 Z2361 48),Z3616⟩,⟨⟨Z489,(R Z7415 u83 83),Z489,Z489⟩,Z1858,Z2645,Z3861⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7613 u54 54) u83 83) u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2039 48),Z2997,Z5637⟩,⟨⟨Z1315,(R (R Z7826 u54 54) u118 118),Z1315,Z1315⟩,Z2209,Z3236,Z7136⟩⟩,⟨⟨⟨Z262,(R (R Z7331 u75 75) u83 83),Z262,Z262⟩,(R u32 Z1640 32),(R u48 Z2405 48),Z3663⟩,⟨⟨Z588,(R Z7497 u83 83),Z588,Z588⟩,Z1911,Z2681,Z3885⟩,⟨⟨(R u68 Z1029 68),(R Z7693 u89 89),(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u112 Z2076 112),(R Z3051 u115 115),(R (R (R Z6927 u54 54) u75 75) u118 118)⟩,⟨Z1376,(R u48 Z2247 48),Z3328,(R Z7179 u75 75)⟩⟩,⟨⟨⟨(R u3 Z318 3),(R Z7362 u75 75),(R u3 Z318 3),(R u3 Z318 3)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u112 Z2437 112),Z3739⟩,⟨⟨Z665,Z7545,Z665,Z665⟩,Z1972,Z2821,Z4953⟩,⟨⟨(R u85 Z1127 85),Z7738,(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2141,Z3109,(R Z7060 u75 75)⟩,⟨(R u96 Z1450 96),(R u112 Z2285 112),Z3439,(R Z7217 u83 83)⟩⟩,⟨⟨⟨(R Z378 u4 4),(R (R (R Z7378 u54 54) u75 75) u118 118),(R Z378 u4 4),(R Z378 u4 4)⟩,(R (R Z1815 u67 67) u115 115),(R u112 Z2483 112),Z3793⟩,⟨⟨Z747,(R Z7590 u83 83),Z747,Z747⟩,Z2016,(R u113 Z2927 113),Z5432⟩,⟨⟨(R u32 Z1221 32),Z7781,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2177,Z3156,(R (R Z7096 u83 83) u89 89)⟩,⟨(R u32 Z1522 32),Z2333,Z3488,(R (R Z7283 u54 54) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R Z7297 u75 75),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,(R u96 Z1547 96),Z2341,Z3531⟩,⟨⟨(R u65 Z437 65),(R Z7384 u75 75),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1844 u4 4),(R u113 Z2509 113),Z3831⟩,⟨⟨(R Z772 u75 75),(R Z7597 u83 83),(R Z772 u75 75),(R Z772 u75 75)⟩,Z2021,Z2946,Z5437⟩,⟨⟨(R u96 Z1238 96),(R (R Z7790 u54 54) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2184,Z3191,(R Z7103 u83 83)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7315 u54 54) u75 75) u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1600 96),(R u112 Z2377 112),Z3632⟩,⟨⟨(R Z510 u66 66),(R Z7421 u83 83),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1865,Z2665,Z3869⟩,⟨⟨Z927,(R (R (R Z7618 u54 54) u83 83) u118 118),Z927,Z927⟩,(R u48 Z2048 48),Z3018,(R Z6283 u75 75)⟩,⟨⟨Z1348,(R (R Z7843 u54 54) u118 118),Z1348,Z1348⟩,Z2223,Z3262,Z7154⟩⟩,⟨⟨⟨Z287,(R (R Z7347 u75 75) u89 89),Z287,Z287⟩,(R u96 Z1648 96),(R u48 Z2410 48),Z3679⟩,⟨⟨(R Z614 u75 75),(R (R (R Z7517 u54 54) u89 89) u118 118),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1923,(R u113 Z2719 113),Z4232⟩,⟨⟨(R u85 Z1071 85),(R (R (R Z7707 u54 54) u89 89) u118 118),(R u85 Z1071 85),(R u85 Z1071 85)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3078,Z7006⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R u48 Z2255 48),Z3372,(R Z7184 u75 75)⟩⟩,⟨⟨⟨Z336,(R Z7367 u75 75),Z336,Z336⟩,Z1759,(R u48 Z2462 48),Z3760⟩,⟨⟨Z671,(R (R Z7552 u54 54) u118 118),Z671,Z671⟩,Z1977,(R Z2834 u115 115),Z5116⟩,⟨⟨(R u85 Z1178 85),(R (R Z7749 u54 54) u118 118),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2158,Z3132,(R Z7067 u75 75)⟩,⟨(R u96 Z1458 96),Z2309,Z3452,(R Z7223 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z7301 u75 75),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,(R u96 Z1557 96),Z2345,Z3559⟩,⟨⟨Z459,(R (R (R Z7391 u54 54) u75 75) u118 118),Z459,Z459⟩,(R u68 Z1848 68),(R u113 Z2550 113),Z3852⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7602 u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2025,Z2978,Z5442⟩,⟨⟨(R u96 Z1245 96),Z7799,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2188,(R Z3208 u118 118),(R Z7118 u89 89)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7323 u75 75) u83 83),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1604 96),(R u112 Z2388 112),Z3649⟩,⟨⟨(R u3 Z520 3),Z7454,(R u3 Z520 3),(R u3 Z520 3)⟩,(R (R Z1893 u5 5) u33 33),Z2671,Z3878⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R (R Z7626 u54 54) u83 83) u118 118),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R u112 Z2064 112),Z3028,(R (R (R Z6432 u54 54) u83 83) u118 118)⟩,⟨(R Z1356 u89 89),Z2232,(R u48 (R u32 Z3284 32) 48),(R (R Z7164 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z7353 u75 75),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u113 (R u65 Z1695 65) 113),(R u112 Z2430 112),Z3703⟩,⟨⟨Z628,Z7531,Z628,Z628⟩,Z1946,(R u113 (R u85 Z2726 85) 113),Z4444⟩,⟨⟨(R u85 (R Z1093 u81 81) 85),(R (R (R Z7723 u54 54) u89 89) u118 118),(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,Z2116,Z3086,Z7039⟩,⟨(R u32 Z1430 32),(R u112 Z2269 112),Z3412,(R Z7202 u83 83)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z7371 u75 75),(R Z349 u67 67),(R Z349 u67 67)⟩,(R Z1763 u66 66),(R u112 Z2472 112),Z3764⟩,⟨⟨Z695,(R (R Z7560 u54 54) u118 118),Z695,Z695⟩,Z1998,Z2865,Z5211⟩,⟨⟨(R Z1199 u83 83),Z7763,(R Z1199 u83 83),(R Z1199 u83 83)⟩,Z2167,Z3139,(R (R Z7077 u54 54) u118 118)⟩,⟨(R Z1490 u21 21),Z2315,Z3458,(R Z7242 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),(R Z7305 u75 75),(R u68 Z185 68),(R u68 Z185 68)⟩,(R u96 Z1561 96),(R u48 Z2351 48),Z3596⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z7396 u75 75),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u68 Z1854 68),(R u113 Z2557 113),Z3858⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7607 u54 54) u83 83) u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2032 48),Z2994,Z5483⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7811 u54 54) u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2203,Z3233,(R Z7127 u89 89)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7328 u75 75) u83 83),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1608 96),(R u48 Z2402 48),Z3658⟩,⟨⟨Z531,(R Z7492 u83 83),Z531,Z531⟩,Z1899,(R Z2676 u115 115),Z3882⟩,⟨⟨Z989,(R Z7631 u83 83),Z989,Z989⟩,(R u112 Z2071 112),(R Z3046 u115 115),Z6909⟩,⟨Z1371,(R Z2241 u75 75),(R u112 (R u96 Z3310 96) 112),(R (R Z7175 u75 75) u83 83)⟩⟩,⟨⟨⟨(R u3 Z307 3),(R Z7358 u75 75),(R u3 Z307 3),(R u3 Z307 3)⟩,Z1712,(R u112 Z2434 112),Z3719⟩,⟨⟨Z656,Z7539,Z656,Z656⟩,Z1957,Z2797,Z4652⟩,⟨⟨(R u85 Z1122 85),Z7733,(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2135,Z3103,(R Z7054 u75 75)⟩,⟨(R u96 Z1444 96),(R u112 Z2279 112),Z3434,(R (R Z7210 u54 54) u118 118)⟩⟩,⟨⟨⟨Z357,(R Z7375 u75 75),Z357,Z357⟩,Z1796,(R u112 Z2477 112),Z3771⟩,⟨⟨Z718,(R (R Z7581 u83 83) u89 89),Z718,Z718⟩,Z2010,(R Z2892 u118 118),Z5314⟩,⟨⟨(R u32 Z1212 32),Z7774,(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2171,Z3153,Z7088⟩,⟨(R u85 Z1512 85),Z2327,Z3464,Z7259⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),(R Z7310 u75 75),(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,(R u32 Z1576 32),(R u48 Z2363 48),Z3617⟩,⟨⟨Z501,(R Z7416 u83 83),Z501,Z501⟩,(R u68 Z1859 68),Z2646,Z3862⟩,⟨⟨Z883,(R Z7614 u83 83),Z883,Z883⟩,(R u48 Z2041 48),Z2998,Z6035⟩,⟨⟨Z1316,Z7827,Z1316,Z1316⟩,Z2210,Z3248,(R (R Z7140 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R Z7343 u75 75) u89 89),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u32 Z1642 32),(R u48 Z2406 48),Z3665⟩,⟨⟨(R Z590 u4 4),(R Z7498 u83 83),(R Z590 u4 4),(R Z590 u4 4)⟩,Z1918,(R u49 Z2692 49),Z3886⟩,⟨⟨Z1030,(R Z7698 u89 89),Z1030,Z1030⟩,Z2083,Z3052,(R Z6946 u83 83)⟩,⟨Z1380,(R u48 Z2248 48),Z3333,(R Z7180 u75 75)⟩⟩,⟨⟨⟨Z328,(R Z7363 u75 75),Z328,Z328⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u48 Z2456 48),Z3741⟩,⟨⟨Z667,(R (R Z7547 u54 54) u118 118),Z667,Z667⟩,(R Z1973 u118 118),Z2822,Z4959⟩,⟨⟨(R u85 Z1129 85),Z7741,(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2144,Z3115,(R Z7061 u75 75)⟩,⟨(R u96 Z1451 96),(R u112 Z2286 112),Z3445,(R Z7218 u83 83)⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z7379 u75 75),(R Z379 u4 4),(R Z379 u4 4)⟩,(R (R Z1817 u67 67) u115 115),(R u112 Z2487 112),Z3823⟩,⟨⟨Z748,(R (R (R Z7592 u54 54) u83 83) u118 118),Z748,Z748⟩,Z2017,(R u113 Z2930 113),Z5433⟩,⟨⟨(R u96 Z1229 96),(R (R Z7782 u54 54) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2179,Z3157,(R Z7097 u83 83)⟩,⟨(R u32 Z1523 32),Z2335,Z3493,(R (R Z7284 u54 54) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z7298 u75 75),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,(R u96 Z1548 96),Z2342,Z3553⟩,⟨⟨(R u65 Z441 65),(R (R (R Z7388 u54 54) u75 75) u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1845,(R u113 Z2515 113),Z3842⟩,⟨⟨(R Z773 u75 75),(R Z7598 u83 83),(R Z773 u75 75),(R Z773 u75 75)⟩,Z2022,(R (R Z2970 u50 50) u57 57),Z5438⟩,⟨⟨(R u96 Z1241 96),Z7791,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2185,Z3194,(R Z7104 u83 83)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7316 u75 75),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1601 96),(R u112 Z2385 112),Z3639⟩,⟨⟨(R Z511 u66 66),(R Z7422 u83 83),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1871,Z2667,Z3870⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R Z7623 u54 54) u83 83) u118 118),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u48 Z2050 48),(R (R Z3023 u51 51) u57 57),Z6315⟩,⟨⟨Z1350,(R (R Z7845 u54 54) u118 118),Z1350,Z1350⟩,Z2226,(R u48 (R u32 Z3274 32) 48),Z7155⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z7348 u54 54) u75 75) u89 89) u118 118),Z289,Z289⟩,(R u96 Z1649 96),(R u48 Z2411 48),Z3684⟩,⟨⟨Z618,Z7524,Z618,Z618⟩,Z1924,(R u113 (R u85 Z2720 85) 113),Z4288⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),(R (R (R Z7713 u54 54) u89 89) u118 118),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3080,Z7016⟩,⟨(R u32 Z1418 32),(R u48 Z2259 48),Z3380,(R Z7185 u75 75)⟩⟩,⟨⟨⟨Z346,(R Z7368 u75 75),Z346,Z346⟩,(R Z1760 u66 66),(R u48 Z2463 48),Z3761⟩,⟨⟨Z676,(R (R Z7557 u54 54) u118 118),Z676,Z676⟩,Z1989,(R Z2835 u115 115),Z5122⟩,⟨⟨(R u85 Z1188 85),Z7750,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2162,Z3133,(R Z7069 u83 83)⟩,⟨Z1466,Z2312,Z3454,(R Z7224 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R (R (R Z7302 u54 54) u75 75) u118 118),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,(R u96 Z1558 96),Z2348,Z3560⟩,⟨⟨Z471,(R Z7392 u75 75),Z471,Z471⟩,Z1850,(R u113 Z2551 113),Z3854⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7603 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2026,Z2984,Z5459⟩,⟨⟨(R u96 Z1247 96),Z7802,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2189,(R Z3210 u118 118),(R Z7119 u89 89)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),(R (R Z7324 u75 75) u83 83),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,(R u96 Z1605 96),(R u112 Z2389 112),Z3653⟩,⟨⟨Z522,(R (R Z7479 u54 54) u118 118),Z522,Z522⟩,(R (R Z1894 u5 5) u33 33),Z2672,Z3879⟩,⟨⟨Z941,(R Z7627 u83 83),Z941,Z941⟩,(R u112 Z2065 112),Z3031,Z6887⟩,⟨(R Z1357 u89 89),Z2236,(R u112 (R u96 Z3300 96) 112),(R (R Z7166 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z7355 u75 75),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u113 (R u65 Z1701 65) 113),(R u112 Z2431 112),Z3704⟩,⟨⟨Z634,Z7532,Z634,Z634⟩,(R Z1950 u54 54),Z2787,Z4488⟩,⟨⟨(R u85 (R Z1094 u81 81) 85),(R (R (R Z7724 u54 54) u89 89) u118 118),(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,Z2130,Z3087,(R Z7040 u83 83)⟩,⟨(R u32 Z1431 32),(R u112 Z2273 112),Z3418,(R Z7204 u89 89)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R (R Z7372 u54 54) u75 75) u118 118),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1765,(R u112 Z2473 112),Z3765⟩,⟨⟨Z697,(R (R Z7578 u83 83) u89 89),Z697,Z697⟩,Z2004,Z2872,Z5217⟩,⟨⟨(R u32 Z1206 32),Z7764,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2168,Z3141,(R Z7082 u83 83)⟩,⟨(R u85 Z1500 85),Z2317,Z3460,(R Z7246 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),(R Z7306 u75 75),(R u68 Z186 68),(R u68 Z186 68)⟩,(R u32 Z1573 32),(R u48 Z2352 48),Z3613⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z7406 u54 54) u118 118),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1856,(R u113 Z2558 113),Z3859⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7610 u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2035 48),Z2995,Z5499⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7813,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2204,Z3234,Z7130⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),(R (R Z7329 u75 75) u83 83),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,(R u32 Z1636 32),(R u48 Z2403 48),Z3660⟩,⟨⟨(R u3 Z532 3),(R Z7493 u83 83),(R u3 Z532 3),(R u3 Z532 3)⟩,Z1901,(R Z2677 u115 115),Z3883⟩,⟨⟨Z993,(R Z7690 u89 89),Z993,Z993⟩,(R u112 Z2073 112),(R Z3049 u115 115),Z6910⟩,⟨Z1374,Z2242,Z3318,(R (R Z7177 u75 75) u89 89)⟩⟩,⟨⟨⟨Z308,(R Z7360 u75 75),Z308,Z308⟩,Z1723,(R u112 Z2435 112),Z3733⟩,⟨⟨Z659,(R (R Z7541 u54 54) u118 118),Z659,Z659⟩,Z1968,Z2815,Z4800⟩,⟨⟨(R u85 Z1124 85),(R (R Z7736 u54 54) u118 118),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2136,Z3104,(R (R Z7055 u75 75) u83 83)⟩,⟨(R u96 Z1445 96),(R u112 Z2280 112),Z3436,Z7212⟩⟩,⟨⟨⟨(R Z375 u4 4),(R Z7376 u75 75),(R Z375 u4 4),(R Z375 u4 4)⟩,(R Z1812 u115 115),(R u112 Z2478 112),Z3773⟩,⟨⟨Z720,(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),Z720,Z720⟩,Z2014,(R u113 Z2921 113),Z5418⟩,⟨⟨(R u32 Z1218 32),(R (R Z7777 u54 54) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2172,Z3154,(R (R Z7090 u54 54) u118 118)⟩,⟨(R Z1515 u89 89),Z2329,Z3465,Z7271⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),(R Z7311 u75 75),(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,(R u32 Z1579 32),(R u48 Z2364 48),Z3618⟩,⟨⟨(R Z506 u66 66),(R (R (R Z7418 u54 54) u83 83) u118 118),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u68 Z1860 68),Z2647,Z3863⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7615 u83 83),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u48 Z2044 48),Z2999,Z6063⟩,⟨⟨Z1317,Z7829,Z1317,Z1317⟩,Z2214,Z3255,Z7142⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z7344 u75 75) u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1643 96),(R u48 Z2407 48),Z3666⟩,⟨⟨(R Z591 u4 4),(R Z7500 u83 83),(R Z591 u4 4),(R Z591 u4 4)⟩,Z1919,(R u49 Z2693 49),Z4096⟩,⟨⟨(R u68 Z1031 68),(R (R (R Z7700 u54 54) u89 89) u118 118),(R u68 Z1031 68),(R u68 Z1031 68)⟩,Z2084,Z3054,(R (R (R Z6966 u54 54) u83 83) u118 118)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R u48 Z2249 48),Z3335,(R Z7181 u75 75)⟩⟩,⟨⟨⟨Z330,(R Z7364 u75 75),Z330,Z330⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u48 Z2457 48),Z3756⟩,⟨⟨Z668,Z7548,Z668,Z668⟩,(R Z1974 u118 118),Z2827,Z5058⟩,⟨⟨(R Z1147 u118 118),(R (R Z7743 u54 54) u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2145,Z3121,(R (R (R Z7063 u54 54) u75 75) u118 118)⟩,⟨(R u96 Z1452 96),(R u112 Z2287 112),Z3446,(R Z7219 u83 83)⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z7381 u75 75),(R u68 Z380 68),(R u68 Z380 68)⟩,Z1818,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3828⟩,⟨⟨Z749,(R Z7594 u83 83),Z749,Z749⟩,Z2018,(R u113 Z2933 113),Z5434⟩,⟨⟨(R u96 Z1232 96),(R (R Z7787 u54 54) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2180,Z3158,(R Z7098 u83 83)⟩,⟨(R u32 Z1534 32),Z2337,Z3495,(R Z7293 u75 75)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18592 ok18592)
