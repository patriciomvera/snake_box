import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s29125 : Store4 := (node (node (node (node (node (node (lf 172041) (lf 5829873768000938803216) (lf 172041) (lf 172041)) (node (lf 64324987297813) (lf 8043600163634562908200) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254830145734) (lf 141303082745882) (lf 135254830145734) (lf 135254830145734)) (node (lf 66528440295481) (lf 91264968343572) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3557007381) (lf 6346436649659320827928) (lf 3557007381) (lf 3557007381)) (node (lf 8389107771) (lf 8043744286519220420662) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 141300800831562) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099733975230) (lf 1098987168514752534) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319065) (lf 8043744270026546003992) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 9372063002007264231514) (lf 2105505) (lf 2105505)) (node (lf 1621357445551554600) (lf 7453223270889304653832) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309863) (lf 891802891676336164) (lf 3309863) (lf 3309863))) (node (node (lf 59927477723179) (lf 9298140883638609985564) (lf 59927477723179) (lf 59927477723179)) (node (lf 52232104534087) (lf 1157560353694859278) (lf 52232104534087) (lf 52232104534087)) (node (lf 16174932143) (lf 1098956382188814350) (lf 16174932143) (lf 16174932143)) (node (lf 3440993) (lf 9002920928561263624234) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92369178460297) (lf 7895981161854204739600) (lf 92369178460297) (lf 92369178460297)) (node (lf 65425170161703) (lf 9298275998224501112872) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368585) (lf 1157560355171254308) (lf 14564368585) (lf 14564368585)) (node (lf 68727732002907) (lf 1044943972181000212) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 84628054252200188107210772) (lf 7600833261072361553944) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 8043744288718243676218) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 1157560359734657128) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 1044925280483049498) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 7379409283991684235292) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570236615) (lf 1157503178686709768) (lf 117661570236615) (lf 117661570236615)) (node (lf 7315742795) (lf 765686708946944008) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 1125990074984054820) (lf 3359023) (lf 3359023))) (node (node (lf 130304812884133) (lf 6862972508620426952734) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965263) (lf 141298653020180) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188794928) (lf 891790797048430606) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3285391) (lf 1098987168514850886) (lf 3285391) (lf 3285391)))) (node (node (node (lf 43432789811215) (lf 8043708236831480463376) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 9298276000423524368428) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694859) (lf 1157559255793827878) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052860663316666) (lf 1108019656671526932) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 33537051025429) (lf 7379508360984463310872) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292335) (lf 9298276015816687157320) (lf 12819292335) (lf 12819292335)) (node (lf 1827025) (lf 8559928836122088685576) (lf 1827025) (lf 1827025)) (node (lf 3490065) (lf 108857154650138) (lf 3490065) (lf 3490065))) (node (node (lf 97318121824421) (lf 9371720694350722990108) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638077641) (lf 1157554855733985288) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930667) (lf 1125974681821265928) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260743) (lf 891803991187963942) (lf 3260743) (lf 3260743))) (node (node (lf 96218744414351) (lf 7527109338470707314718) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 141298250317846) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 93461307113492) (lf 139104933028053) (lf 139104933028053)) (lf 3449251))) (node (node (node (lf 26939175854089) (lf 6198817661073102192664) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638576050203) (lf 9298239972726016966702) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869853) (lf 1157560355573907498) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245757) (lf 1107975676205760534) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 52231030431767) (lf 7896044216647034552344) (lf 52231030431767) (lf 52231030431767)) (node (lf 1056817) (lf 9150548947436481200212) (lf 1056817) (lf 1056817)) (node (lf 1908967) (lf 1044909887320145928) (lf 1908967) (lf 1908967)) (node (lf 3293467) (lf 7305658340891777351716) (lf 3293467) (lf 3293467))) (node (node (lf 8560118009301034107016) (lf 8043618171436002656284) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 765690004797399054) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 1125977980355641358) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162451) (lf 9003074048749571244070) (lf 3162451) (lf 3162451))) (node (node (lf 7583703057) (lf 9298086841542593069086) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 91262015512602) (lf 48934106488855) (lf 48934106488855)) (node (lf 1684415537855774774) (lf 134148203429908) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3506557)))) (node (node (node (node (lf 1677860873) (lf 7600761199080276983824) (lf 1677860873) (lf 1677860873)) (node (lf 93091568025198314593222676) (lf 9371783751342576058408) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901719) (lf 141303753916442) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 1107976775717404692) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30238650343447) (lf 6862945483724127797272) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 8855419040162426601526) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 1157554860163170378) (lf 8523604059) (lf 8523604059)) (node (lf 1056889) (lf 1107996566926999574) (lf 1056889) (lf 1056889))) (node (node (lf 1315079681447624741) (lf 9371927857734559154200) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1736904) (lf 9372081028500401651824) (lf 1736904) (lf 1736904)) (node (lf 128108608430249) (lf 9076536749378697986056) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522857) (lf 9076689887159191650340) (lf 3522857) (lf 3522857))) (node (node (lf 11068532865974057410596) (lf 9372080982320913285148) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 12322848423588720590862) (lf 17247158292) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114652879) (lf 738668409717555214) (lf 17114652879) (lf 17114652879)) (node (lf 3539297) (lf 1062942977796227114) (lf 3539297) (lf 3539297)))) (node (node (node (lf 900812294652559497) (lf 7600842263873569800208) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819292327) (lf 8043618180232095678508) (lf 12819292327) (lf 12819292327)) (node (lf 14564270233) (lf 765703206922960934) (lf 14564270233) (lf 14564270233)) (node (lf 69827243630651) (lf 111056177938452) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 118757994471560) (lf 6715398552731947221016) (lf 118757994471560) (lf 118757994471560)) (node (lf 4228341791) (lf 9150566947541339553850) (lf 4228341791) (lf 4228341791)) (node (lf 17114587295) (lf 1157560360003092588) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 909818389160312858) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531660455) (lf 7895918118056491204636) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1646665) (lf 141296371154952) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 9224137723566407106568) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 9076861023945032040484) (lf 3359035) (lf 3359035))) (node (node (lf 1433647) (lf 8855220868584682405918) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 111059332055060) (lf 7583965257) (lf 7583965257)) (node (lf 16175177905) (lf 9076689875064563744782) (lf 16175177905) (lf 16175177905)) (node (lf 3482023) (lf 9076897071433748742214) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1216014783430656015) (lf 9298140877041540218896) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639129) (lf 9150404811357684154414) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357961290) (lf 891806195512819754) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732084845) (lf 93461307146262) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164998020239958042) (lf 6863008534118911098904) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325167) (lf 8855419052257054507084) (lf 17114325167) (lf 17114325167)) (node (lf 1810641) (lf 747672307484491784) (lf 1810641) (lf 1810641)) (node (lf 3277079) (lf 111056177938458) (lf 3277079) (lf 3277079))) (node (node (lf 97318121824393) (lf 8043564128240474112028) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 1157562552315494408) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 9224470989938833129480) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457353) (lf 9224263840848648126502) (lf 3457353) (lf 3457353))) (node (node (lf 11745452175) (lf 8043618172535514284062) (lf 11745452175) (lf 11745452175)) (node (lf 185823505596499) (lf 141298653020182) (lf 185823505596499) (lf 185823505596499)) (node (lf 138555110105300) (lf 127550328324116) (lf 138555110105300) (lf 138555110105300)) (lf 3187075))) (node (node (node (lf 10035389081661512728584) (lf 6715326495137909162008) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11585104751533025091626) (lf 9371765743541136310324) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8389369933) (lf 108862456348742) (lf 8389369933) (lf 8389369933)) (node (lf 9445872510601273245884) (lf 909818389160312854) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 104464343359630) (lf 9150485864056349065240) (lf 104464343359630) (lf 104464343359630)) (node (lf 1564849) (lf 8855419057754612645974) (lf 1564849) (lf 1564849)) (node (lf 2023655) (lf 747672307484540936) (lf 2023655) (lf 2023655)) (node (lf 3440925) (lf 8707610890496253411364) (lf 3440925) (lf 3440925))) (node (node (lf 10994736881380318609451) (lf 9371783744745506291740) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12249124504285802504266) (lf 1157533965415399438) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1135039063399416012) (lf 765690004797308942) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3293523) (lf 9224471006431507546150) (lf 3293523) (lf 3293523))) (node (node (lf 11879686313) (lf 8855419026968287068190) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003799) (lf 141298653020186) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775440055) (lf 765702099425329172) (lf 136905775440055) (lf 136905775440055)) (lf 3408255)))) (node (node (node (node (lf 22541666230281) (lf 7600770206279531741200) (lf 22541666230281) (lf 22541666230281)) (node (lf 16443220149) (lf 9298059825442386935848) (lf 16443220149) (lf 16443220149)) (node (lf 8120901705) (lf 765702099425329185) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360920) (lf 93463991631892) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1252030385236410391) (lf 7822176175558769311768) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107373) (lf 9372062982216054931510) (lf 12685107373) (lf 12685107373)) (node (lf 8523604047) (lf 1157562556744679498) (lf 8523604047) (lf 8523604047)) (node (lf 2105593) (lf 1108015258624950294) (lf 2105593) (lf 2105593))) (node (node (lf 11544101029) (lf 9372062965723380514840) (lf 11544101029) (lf 11544101029)) (node (lf 1468220762757857351) (lf 10805583898) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136904835670185) (lf 7453232278088559411208) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260715) (lf 8707773020082839044132) (lf 3260715) (lf 3260715))) (node (node (lf 11611234469) (lf 6715371534432717832222) (lf 11611234469) (lf 11611234469)) (node (lf 13893198023) (lf 90170758299668) (lf 13893198023) (lf 13893198023)) (node (lf 1144046262452797646) (lf 7305658328797149446158) (lf 1144046262452797646) (lf 1144046262452797646)) (node (lf 3260771) (lf 9224434979833511772202) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13758734493) (lf 7896026197850478526480) (lf 13758734493) (lf 13758734493)) (node (lf 1107989974287311014) (lf 9371864818334892130348) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 51133398278171) (lf 909818394999078950) (lf 51133398278171) (lf 51133398278171)) (node (lf 13946306041455445884986) (lf 1126010965704917012) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 32437673631771) (lf 7600842268271616311320) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 9298276008120105762874) (lf 8523341879) (lf 8523341879)) (node (lf 1056863) (lf 1157562559697469558) (lf 1056863) (lf 1056863)) (node (lf 3293449) (lf 1098969576328445978) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 9297870667660967264284) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 765686706262515720) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 8707773004689676255240) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 7305676356389798494246) (lf 3408193) (lf 3408193))) (node (node (lf 25841409253391) (lf 8043591150937750011934) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448521) (lf 141303082745876) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 9002920913168100835342) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277173) (lf 1062960569982271562) (lf 3277173) (lf 3277173)))) (node (node (node (lf 113811198713999) (lf 5829873772398985314328) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622837) (lf 9150485876150976970798) (lf 16711622837) (lf 16711622837)) (node (lf 137453853442267) (lf 93463991631905) (lf 137453853442267) (lf 137453853442267)) (node (lf 68727329366109) (lf 134148203429910) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 17044242358287) (lf 7822239225953552613400) (lf 17044242358287) (lf 17044242358287)) (node (lf 516153) (lf 9372062994310682837068) (lf 516153) (lf 516153)) (node (lf 2105561) (lf 1107960283042840584) (lf 2105561) (lf 2105561)) (node (lf 3408153) (lf 1107996566926999578) (lf 3408153) (lf 3408153))) (node (node (lf 128104984289445) (lf 7896026204447548293148) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486237360290627659) (lf 78067540377614) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 110016824881924623630434348) (lf 738668406630416398) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3260747) (lf 9002920926362240368678) (lf 3260747) (lf 3260747))) (node (node (lf 7010555477762724118670) (lf 9371783745845017919518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544200349672429731860) (lf 141302814277654) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1135043461982617780) (lf 90162369609748) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3277179))) (node (node (node (lf 9731956873) (lf 7600770210677578252312) (lf 9731956873) (lf 9731956873)) (node (lf 16845889723) (lf 9372080995515052818484) (lf 16845889723) (lf 16845889723)) (node (lf 14832853197) (lf 1157554859894734918) (lf 14832853197) (lf 14832853197)) (node (lf 14093889002893577273406) (lf 1125991174495322134) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 999903581619609742) (lf 9371864807339775852568) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548465) (lf 9150666042126304673878) (lf 1548465) (lf 1548465)) (node (lf 16577781927) (lf 74772293828616) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 7305676355290286866468) (lf 3408159) (lf 3408159))) (node (node (lf 102816082665643) (lf 9371864809538799108124) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906480331) (lf 88520216166414) (lf 15906480331) (lf 15906480331)) (node (lf 17114734827) (lf 1098956382188781582) (lf 17114734827) (lf 17114734827)) (node (lf 3424599) (lf 8560181056392919564330) (lf 3424599) (lf 3424599))) (node (node (lf 16174686353) (lf 9298239963929923944478) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151126) (lf 141300532297754) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050661371723990) (lf 1044925280483049492) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 3539327)))) (node (node (node (node (lf 92919001391241) (lf 9297870661063897497616) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 9298140890235679752232) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 1157536165915082788) (lf 14564384981) (lf 14564384981)) (node (lf 2056315) (lf 1107978974740693012) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 9150341748868272947224) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 8043708259921224646714) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 141303753916498) (lf 14967070927) (lf 14967070927)) (node (lf 3252619) (lf 765702099425329178) (lf 3252619) (lf 3252619))) (node (node (lf 1324087980348211239) (lf 6420178592157042720796) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167328839) (lf 141303082745889) (lf 179226167328839) (lf 179226167328839)) (node (lf 1117020816129196200) (lf 9002758780282980319240) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440941) (lf 1044925280483426340) (lf 3440941) (lf 3440941))) (node (node (lf 11879686309) (lf 8043537107742221467678) (lf 11879686309) (lf 11879686309)) (node (lf 14966972615) (lf 91270269943828) (lf 14966972615) (lf 14966972615)) (node (lf 1144046262184165550) (lf 7453250295785603809294) (lf 1144046262184165550) (lf 1144046262184165550)) (node (lf 3211625) (lf 9002920943954426413126) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13691617436) (lf 9371783738148436525072) (lf 13691617436) (lf 13691617436)) (node (lf 8120639543) (lf 9371900847131911159852) (lf 8120639543) (lf 8120639543)) (node (lf 67626341195859) (lf 91268122820646) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204713140411) (lf 135247849734164) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1270046982769180699) (lf 9150368770466037219352) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325111) (lf 9371864833728054919240) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 6051171642093026263048) (lf 1056857) (lf 1056857)) (node (lf 3375377) (lf 93463991631898) (lf 3375377) (lf 3375377))) (node (node (lf 57727112241161) (lf 8043537106642709839900) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012103) (lf 909815644542287880) (lf 15638012103) (lf 15638012103)) (node (lf 16846250187) (lf 1044909887320637448) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 9002776811174164250662) (lf 3522881) (lf 3522881))) (node (node (lf 97318524510375) (lf 8043600158137004769310) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948557) (lf 141304022384660) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768852) (lf 1125977980356149262) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3309943) (lf 9224434997425697816650) (lf 3309943) (lf 3309943)))) (node (node (node (lf 113261375783055) (lf 7379400274593406222360) (lf 113261375783055) (lf 113261375783055)) (node (lf 1531963) (lf 9371909855430677545006) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1062942981353209898) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 765702099425329174) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882915343) (lf 9297978751853001097240) (lf 52228882915343) (lf 52228882915343)) (node (lf 499761) (lf 9371909873022863589454) (lf 499761) (lf 499761)) (node (lf 9445732885817342951584) (lf 747672307484508168) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522841) (lf 134148203888666) (lf 3522841) (lf 3522841))) (node (node (lf 8560118009301034123428) (lf 7527109337371195686940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416455883) (lf 738678859104550926) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057873101) (lf 78070828662798) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457357) (lf 1062940778772971558) (lf 3457357) (lf 3457357))) (node (node (lf 3288702993) (lf 8043699237328807100446) (lf 3288702993) (lf 3288702993)) (node (lf 16443482325) (lf 141303753916438) (lf 16443482325) (lf 16443482325)) (node (lf 66528440148023) (lf 111055640674324) (lf 66528440148023) (lf 66528440148023)) (lf 3391869))) (node (node (node (lf 29139004497941) (lf 8855148807692109463576) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 9371846809433940754486) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 1126008769299300422) (lf 16980353237) (lf 16980353237)) (node (lf 17114816735) (lf 1098971775351734294) (lf 17114816735) (lf 17114816735))) (node (node (lf 270361) (lf 9150512885654113337368) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 9150666044325327929434) (lf 1515681) (lf 1515681)) (node (lf 66528037642281) (lf 1125974681820807176) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 8707628904894762926116) (lf 3162407) (lf 3162407))) (node (node (lf 128655344107691) (lf 9371900838335818137628) (lf 128655344107691) (lf 128655344107691)) (node (lf 1810637) (lf 1157552657113350158) (lf 1810637) (lf 1810637)) (node (lf 16175128783) (lf 891790796242763790) (lf 16175128783) (lf 16175128783)) (node (lf 3391835) (lf 9224263843047671382058) (lf 3391835) (lf 3391835))) (node (node (lf 1532087) (lf 9150359772062875484200) (lf 1532087) (lf 1532087)) (node (lf 122060287959238) (lf 17247649818) (lf 122060287959238) (lf 122060287959238)) (node (lf 1144050110474928310) (lf 1125990074983677972) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 7600743184681767469072))))) (node (node (node (node (node (lf 303113) (lf 6346382602065745772560) (lf 303113) (lf 303113)) (node (lf 11363464596172608667668) (lf 9371765736944066543656) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1777753) (lf 134151224066074) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 1044926379994693652) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5704491029) (lf 6420223625954293252120) (lf 5704491029) (lf 5704491029)) (node (lf 4094074925) (lf 8855401025763917086774) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1044946175029739594) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 111056177938454) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 9150548914451132366872) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 9372081016405773746266) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361843598065704) (lf 738665111182671880) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326247) (lf 8560181053094384680996) (lf 3326247) (lf 3326247))) (node (node (lf 11068316686594672508964) (lf 9371927859933582409756) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 43435743043599) (lf 1125988427059118094) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114685647) (lf 6272631653468280750094) (lf 17114685647) (lf 17114685647)) (node (lf 3473761) (lf 9076707904856236048426) (lf 3473761) (lf 3473761)))) (node (node (node (lf 109961364504713) (lf 8043555114444149587984) (lf 109961364504713) (lf 109961364504713)) (node (lf 65425170161687) (lf 9372080988917983051816) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885013) (lf 1125990077601628196) (lf 16711885013) (lf 16711885013)) (node (lf 68727732002875) (lf 1062958370958917652) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 84628054252200188107210760) (lf 7895981166252251250712) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 9298122885732774887482) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1126027460996972648) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 1107975676205760538) (lf 3449251) (lf 3449251))) (node (node (lf 127005338443943) (lf 7526983236581629083676) (lf 127005338443943) (lf 127005338443943)) (node (lf 126457663258823) (lf 88519813005320) (lf 126457663258823) (lf 126457663258823)) (node (lf 7315742763) (lf 8707628889501600137224) (lf 7315742763) (lf 7315742763)) (node (lf 3391797) (lf 8707908128071660404772) (lf 3391797) (lf 3391797))) (node (node (lf 15906218149) (lf 7379481342685233922078) (lf 15906218149) (lf 15906218149)) (node (lf 5436465169) (lf 108862456250388) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161131920359472) (lf 8560181040999756775438) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3375473) (lf 1126008766681727046) (lf 3375473) (lf 3375473)))) (node (node (node (lf 43433863553039) (lf 8043735258429244735504) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 9372062976718496792620) (lf 8120639513) (lf 8120639513)) (node (lf 50033349713947) (lf 1157560355305472038) (lf 50033349713947) (lf 50033349713947)) (node (lf 1135045110511911098) (lf 1126035154961088532) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 51129237069845) (lf 7600869289869380583448) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292319) (lf 9372081006510169096264) (lf 12819292319) (lf 12819292319)) (node (lf 2105567) (lf 9076437670186895654920) (lf 2105567) (lf 2105567)) (node (lf 3522833) (lf 1044943972181000218) (lf 3522833) (lf 3522833))) (node (node (lf 101716168335525) (lf 6715398554930970476572) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270217) (lf 1098966828892192776) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930637) (lf 9003056017858387312648) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 8707755006783841157158) (lf 3293511) (lf 3293511))) (node (node (lf 11745452199) (lf 7600896314765679738910) (lf 11745452199) (lf 11745452199)) (node (lf 1522266157846528083) (lf 141298384551958) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028021) (lf 108856348950548) (lf 139104933028021) (lf 139104933028021)) (lf 3473785))) (node (node (node (lf 44531361898505) (lf 6346391613663047041048) (lf 44531361898505) (lf 44531361898505)) (node (lf 67624193450027) (lf 9372026949020989390894) (lf 67624193450027) (lf 67624193450027)) (node (lf 6241820749) (lf 1125993376136511530) (lf 6241820749) (lf 6241820749)) (node (lf 139105067180253) (lf 1125990074983677974) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86441664369572614550798358) (lf 8043618169236979400728) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788214909369626001440) (lf 9371927890719907987540) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577798375) (lf 1107960283042856968) (lf 16577798375) (lf 16577798375)) (node (lf 3326235) (lf 7453232293481722200100) (lf 3326235) (lf 3326235))) (node (node (lf 1400875) (lf 8855274910680699322396) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 765700456868823054) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091565) (lf 78067070582798) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195219) (lf 9076861025044543668262) (lf 3195219) (lf 3195219))) (node (node (lf 11879702701) (lf 8043735266125826129950) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 91270269943834) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672231) (lf 135247849275412) (lf 140204444672231) (lf 140204444672231)) (lf 3539325)))) (node (node (node (node (lf 2751602697) (lf 8043483056850111528976) (lf 2751602697) (lf 2751602697)) (node (lf 12416622757) (lf 7822320299542938452008) (lf 12416622757) (lf 12416622757)) (node (lf 5973401625) (lf 137449758998554) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445145505848) (lf 1125991174495322132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47830836387863) (lf 7379454317788934766616) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 9150566945342316298294) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 1157559258209747018) (lf 6376087583) (lf 6376087583)) (node (lf 1056881) (lf 1126010965704917014) (lf 1056881) (lf 1056881))) (node (node (lf 99517413531813) (lf 9150666008041444212760) (lf 99517413531813) (lf 99517413531813)) (node (lf 1736908) (lf 9372081032898448162936) (lf 1736908) (lf 1736908)) (node (lf 136905372803273) (lf 9224110701968642834440) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162411) (lf 9224263839749136498724) (lf 3162411) (lf 3162411))) (node (node (lf 97318390292645) (lf 6346436652957855711262) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 10804740116) (lf 14027448523) (lf 14027448523)) (node (lf 17114652847) (lf 8707601871202370748430) (lf 17114652847) (lf 17114652847)) (node (lf 3162467) (lf 1098971775352061994) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11611119761) (lf 7895990169053459496976) (lf 11611119761) (lf 11611119761)) (node (lf 16577454263) (lf 9150485875051465343020) (lf 16577454263) (lf 16577454263)) (node (lf 16711884953) (lf 1157518573862993958) (lf 16711884953) (lf 16711884953)) (node (lf 69827243499579) (lf 1044946171204288532) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118759605141657) (lf 6862972505321892069400) (lf 118759605141657) (lf 118759605141657)) (node (lf 8523341883) (lf 9298140900131284402234) (lf 8523341883) (lf 8523341883)) (node (lf 778333) (lf 1126029660020228204) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 91264968343578) (lf 3383707) (lf 3383707))) (node (node (lf 126455515512999) (lf 8043492070646436053020) (lf 126455515512999) (lf 126455515512999)) (node (lf 57729796874311) (lf 738678858701897736) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941739) (lf 7453376393276635529224) (lf 1941739) (lf 1941739)) (node (lf 3440955) (lf 9224434976534976888868) (lf 3440955) (lf 3440955))) (node (node (lf 26941189349415) (lf 9297942726354516951070) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436416017) (lf 17247649812) (lf 5436416017) (lf 5436416017)) (node (lf 16175145137) (lf 9224263827654508593166) (lf 16175145137) (lf 16175145137)) (node (lf 3506545) (lf 9224471024023693590598) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9961593105864873607183) (lf 9371927853336512643088) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 16711622839) (lf 8043618181331607306286) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356811) (lf 1157533967294447658) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727732084797) (lf 108856348983318) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10478164998020239958036) (lf 7379517368183718068248) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 17114325151) (lf 9150566957436944203852) (lf 17114325151) (lf 17114325151)) (node (lf 2105565) (lf 765686706262409224) (lf 2105565) (lf 2105565)) (node (lf 3293463) (lf 1044946171204288538) (lf 3293463) (lf 3293463))) (node (node (lf 101716168335497) (lf 6862999529118679597084) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033081294923) (lf 88520215658510) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 9224479997138087886856) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3539273) (lf 909818389697478694) (lf 3539273) (lf 3539273))) (node (node (lf 12819226791) (lf 8855274911780210950174) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 141300532297750) (lf 1744981) (lf 1744981)) (node (lf 138555110105268) (lf 129749620015124) (lf 138555110105268) (lf 138555110105268)) (lf 3195259))) (node (node (node (lf 10035389090458612408334) (lf 6862900447727854010392) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 11585104751533025091610) (lf 8043618184630142189620) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241755165) (lf 141300532396102) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 91264968343574) (lf 2089087) (lf 2089087))) (node (node (lf 122056529404046) (lf 9298059816646293913624) (lf 122056529404046) (lf 122056529404046)) (node (lf 1564833) (lf 9150566962934502342742) (lf 1564833) (lf 1564833)) (node (lf 1892551) (lf 765686706262458376) (lf 1892551) (lf 1892551)) (node (lf 3473693) (lf 9002758795676143108132) (lf 3473693) (lf 3473693))) (node (node (lf 1342130966160048171) (lf 8043681221830785957916) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1495254456089575501) (lf 909815644944941070) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 1135039063399415980) (lf 909805195020648462) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3391829) (lf 9224480013630762303526) (lf 3391829) (lf 3391829))) (node (node (lf 16174686381) (lf 9150566932148176764958) (lf 16174686381) (lf 16174686381)) (node (lf 65427317907479) (lf 108856349040666) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775308983) (lf 891802890870751252) (lf 136905775308983) (lf 136905775308983)) (lf 3441023)))) (node (node (node (node (lf 40133852274697) (lf 7895918111459421437968) (lf 40133852274697) (lf 40133852274697)) (node (lf 16443154597) (lf 9371864816135868874792) (lf 16443154597) (lf 16443154597)) (node (lf 5973286937) (lf 1157518573728776228) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812229816) (lf 1044928579017981972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1252047977422454807) (lf 7895963151853741735960) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107357) (lf 9372080996614564446262) (lf 12685107357) (lf 12685107357)) (node (lf 6375989279) (lf 141302814277714) (lf 6375989279) (lf 6375989279)) (node (lf 2105585) (lf 1108019656671526934) (lf 2105585) (lf 2105585))) (node (node (lf 12080971941) (lf 9372080980121890029592) (lf 12080971941) (lf 12080971941)) (node (lf 1468220762757857351) (lf 91270270689318) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1117024664621465800) (lf 747672310437429256) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309867) (lf 9002920925262728740900) (lf 3309867) (lf 3309867))) (node (node (lf 130303739125925) (lf 6862945487022662680606) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813078204559) (lf 90168610816020) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262452797614) (lf 7453232281387094294542) (lf 1144046262452797614) (lf 1144046262452797614)) (node (lf 3309923) (lf 9076897056040585953322) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11544002704) (lf 9371765723749927010320) (lf 11544002704) (lf 11544002704)) (node (lf 1515577) (lf 8855364991469339918380) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 1157536166049300518) (lf 51133398212635) (lf 51133398212635)) (node (lf 13946297033705294348346) (lf 127550328815636) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 50029859676187) (lf 7822203197156533583896) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 9372062984415078187066) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 639585915219591176) (lf 761945) (lf 761945)) (node (lf 3211535) (lf 1107976775717404698) (lf 3211535) (lf 3211535))) (node (node (lf 22542605918217) (lf 9371657643955939688476) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098593320968) (lf 765700456466169864) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2056427) (lf 9002920909869565952008) (lf 2056427) (lf 2056427)) (node (lf 3440961) (lf 7453250308979743342630) (lf 3440961) (lf 3440961))) (node (node (lf 34637770711055) (lf 8855247890182446678046) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948559) (lf 141303619682324) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 1044913185855520782) (lf 68727597867061) (lf 68727597867061)) (node (lf 3211639) (lf 1098989367538106442) (lf 3211639) (lf 3211639)))) (node (node (node (lf 113811198828687) (lf 6198808653873847435288) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524441) (lf 8043708253324154880046) (lf 12416524441) (lf 12416524441)) (node (lf 1126021967399051466) (lf 141298653347882) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 68727329366077) (lf 135247849275414) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 34636696870935) (lf 7896026202248525037592) (lf 34636696870935) (lf 34636696870935)) (node (lf 516145) (lf 9372081008709192351820) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 1125974681820758024) (lf 1777825) (lf 1777825)) (node (lf 3424537) (lf 1126010965704917018) (lf 3424537) (lf 3424537))) (node (node (lf 101716168319113) (lf 8043600157037493141532) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486246156383649867) (lf 88520215707662) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 13429788191944845393964) (lf 765690004797292558) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3293515) (lf 9076707902657212792870) (lf 3293515) (lf 3293515))) (node (node (lf 3288719401) (lf 8043681222930297585694) (lf 3288719401) (lf 3288719401)) (node (lf 12544308438262509879316) (lf 129753177489430) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 91262015455252) (lf 2023543) (lf 2023543)) (lf 3309947))) (node (node (node (lf 11879456911) (lf 7822131139562495524888) (lf 11879456911) (lf 11879456911)) (node (lf 138001528610987) (lf 7896044233139708969014) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353243) (lf 1157559257941311558) (lf 16980353243) (lf 16980353243)) (node (lf 14093889002893308837950) (lf 891806189405683734) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1318945) (lf 7822347312344609701912) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 9372026971011221946454) (lf 1548449) (lf 1548449)) (node (lf 15503777959) (lf 1044909887320178696) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 7453250307880231714852) (lf 3473695) (lf 3473695))) (node (node (lf 102266259734699) (lf 7896134290838605381660) (lf 102266259734699) (lf 102266259734699)) (node (lf 1679563) (lf 78073983287310) (lf 1679563) (lf 1679563)) (node (lf 16175161551) (lf 1107963581577740302) (lf 16175161551) (lf 16175161551)) (node (lf 3539287) (lf 8707755008982864412714) (lf 3539287) (lf 3539287))) (node (node (lf 12550856885) (lf 9372026940224896368670) (lf 12550856885) (lf 12550856885)) (node (lf 135804250415303) (lf 111061479538714) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371723958) (lf 1062939679260966932) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 5829855753602429288464)))) (node (node (node (node (lf 110511187435657) (lf 9371657637358869921808) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339772698647) (lf 9371927866530652176424) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 141298250694692) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979499) (lf 1125993373518610452) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 13745439023113) (lf 9297915701458217795608) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091061) (lf 9298086856935755857978) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 141304022384722) (lf 17114587355) (lf 17114587355)) (node (lf 3285391) (lf 891802890870751258) (lf 3285391) (lf 3285391))) (node (node (lf 161631296618535) (lf 6641539521041959993372) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393167559) (lf 134151224172660) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621220008) (lf 9076545756577952743432) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3457325) (lf 1062939679261343780) (lf 3457325) (lf 3457325))) (node (node (lf 130304007577765) (lf 6862963501421172195358) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893165199) (lf 141298384551956) (lf 13893165199) (lf 13893165199)) (node (lf 1144042963649282222) (lf 765690007481827342) (lf 1144042963649282222) (lf 1144042963649282222)) (node (lf 3309929) (lf 9224281872839343685702) (lf 3309929) (lf 3309929)))) (node (node (node (lf 112161730035856) (lf 9150485859658302554128) (lf 112161730035856) (lf 112161730035856)) (node (lf 3825639449) (lf 9371909854331165917228) (lf 3825639449) (lf 3825639449)) (node (lf 52232909905947) (lf 141298384912422) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578791611) (lf 137447141425172) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1270064576834273307) (lf 9297942723055982067736) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325103) (lf 9150666034429723279432) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 7305550239107557474312) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408145) (lf 1098971775351734298) (lf 3408145) (lf 3408145))) (node (node (lf 57727649128485) (lf 6862963500321660567580) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512009) (lf 1157536164036034568) (lf 13490512009) (lf 13490512009)) (node (lf 16846250155) (lf 1062924286098554888) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 9076563787469136674854) (lf 3547567) (lf 3547567))) (node (node (lf 11879702699) (lf 9297978755151535980574) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 10804740118) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768820) (lf 1745010708) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3375481) (lf 1126035154961088594) (lf 3375481) (lf 3375481)))) (node (node (node (lf 927837191354318991) (lf 7600761203478323494936) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 33539064422427) (lf 8855419035764380090414) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869909) (lf 1157554858015686698) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 891802890870751254) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52231030431771) (lf 9371765728147973521432) (lf 52231030431771) (lf 52231030431771)) (node (lf 1056829) (lf 9298140911126400680014) (lf 1056829) (lf 1056829)) (node (lf 2900074) (lf 765686706262425608) (lf 2900074) (lf 2900074)) (node (lf 3195163) (lf 135247849734170) (lf 3195163) (lf 3195163))) (node (node (lf 8560081976655523119240) (lf 7600896313666168111132) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128656686547147) (lf 1157515273717448718) (lf 128656686547147) (lf 128656686547147)) (node (lf 132507057873069) (lf 1044913185855012878) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490125) (lf 1107976775717765158) (lf 3490125) (lf 3490125))) (node (node (lf 7583703085) (lf 9371864810638310735902) (lf 7583703085) (lf 7583703085)) (node (lf 134155184308437) (lf 137449758998550) (lf 134155184308437) (lf 134155184308437)) (node (lf 69826975031351) (lf 5503139860) (lf 69826975031351) (lf 69826975031351)) (lf 3416479))) (node (node (node (lf 46731190542357) (lf 9150296712871999160344) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 9371864823832450269238) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 1157562556476244038) (lf 14832803997) (lf 14832803997)) (node (lf 17114816703) (lf 1107978974740693014) (lf 17114816703) (lf 17114816703))) (node (node (lf 270353) (lf 9298086838244058185752) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 9298239996915272777818) (lf 2105529) (lf 2105529)) (node (lf 62129453998121) (lf 6125057697579801018376) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211559) (lf 9076563786369625047076) (lf 3211559) (lf 3211559))) (node (node (lf 128655344124075) (lf 8043744272225569259548) (lf 128655344124075) (lf 128655344124075)) (node (lf 1941709) (lf 1157554856136638478) (lf 1941709) (lf 1941709)) (node (lf 16175128751) (lf 909805195020681230) (lf 16175128751) (lf 16175128751)) (node (lf 3318163) (lf 909820588720734250) (lf 3318163) (lf 3318163))) (node (node (lf 12483739828) (lf 7379508369780556333096) (lf 12483739828) (lf 12483739828)) (node (lf 135254830153943) (lf 127554154201114) (lf 135254830153943) (lf 135254830153943)) (node (lf 2039929) (lf 765703198936973332) (lf 2039929) (lf 2039929)) (lf 7895891089861657165840))))) (node (node (node (node (node (lf 303125) (lf 6420169578360718196752) (lf 303125) (lf 303125)) (node (lf 11363716799950966136868) (lf 8043618178033072422952) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973401685) (lf 141303619682330) (lf 5973401685) (lf 5973401685)) (node (lf 66528305946681) (lf 1062940778772611092) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 46732801187861) (lf 6641584554839210524696) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 9150548930943806783542) (lf 4094074909) (lf 4094074909)) (node (lf 6376087639) (lf 1157552661139882058) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 1044946171204288534) (lf 1056895) (lf 1056895))) (node (node (lf 1351717) (lf 9371909843336049639448) (lf 1351717) (lf 1351717)) (node (lf 14295867593) (lf 9298276037806919712880) (lf 14295867593) (lf 14295867593)) (node (lf 132506789404873) (lf 8707601867903835865096) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424553) (lf 8707755005684329529380) (lf 3424553) (lf 3424553))) (node (node (lf 11068532865974057410602) (lf 9372026939125384740892) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 52232104534031) (lf 1157562552718147598) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114685615) (lf 7305649321597894688782) (lf 17114685615) (lf 17114685615)) (node (lf 3490145) (lf 9224281857446180896810) (lf 3490145) (lf 3490145)))) (node (node (node (lf 109962438246537) (lf 9297933711458680799248) (lf 109962438246537) (lf 109962438246537)) (node (lf 65424633159703) (lf 7896026213243641315372) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 1157562554194542628) (lf 14564368537) (lf 14564368537)) (node (lf 68727731871803) (lf 1107994367903711252) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107194376) (lf 9371720692151699734552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 9371909862027747311674) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 1157562558757945448) (lf 17114587343) (lf 17114587343)) (node (lf 3482023) (lf 1125990074983677978) (lf 3482023) (lf 3482023))) (node (node (lf 127005875314855) (lf 7600770212876601507868) (lf 127005875314855) (lf 127005875314855)) (node (lf 126458200129735) (lf 141296371138568) (lf 126458200129735) (lf 126458200129735)) (node (lf 8255266891) (lf 9002776794681489833992) (lf 8255266891) (lf 8255266891)) (node (lf 3424565) (lf 9076843009546522525732) (lf 3424565) (lf 3424565))) (node (node (lf 15906349229) (lf 7895990176750040891422) (lf 15906349229) (lf 15906349229)) (node (lf 7583965261) (lf 141300532297748) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279994892218925104) (lf 8707754993589701623822) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3408241) (lf 9076843028238220197958) (lf 3408241) (lf 3408241)))) (node (node (node (lf 43433863667727) (lf 8043744265628499492880) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639157) (lf 9372080991117006307372) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 1157562554328760358) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052309766652090) (lf 90162369609750) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 10478020867438799962132) (lf 7896017195049270280216) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 17114325175) (lf 9371900864724097204300) (lf 17114325175) (lf 17114325175)) (node (lf 1826977) (lf 74768535683080) (lf 1826977) (lf 1826977)) (node (lf 3211543) (lf 1107994367903711258) (lf 3211543) (lf 3211543))) (node (node (lf 92919941079177) (lf 6862972507520915324956) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012041) (lf 1157559253780561928) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930605) (lf 9076861008551869251592) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 9002902911963730853926) (lf 3342663) (lf 3342663))) (node (node (lf 105015105904783) (lf 7822257243650597011486) (lf 105015105904783) (lf 105015105904783)) (node (lf 185823237144659) (lf 93461307203606) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641074869) (lf 111055640641556) (lf 136905641074869) (lf 136905641074869)) (lf 3506553))) (node (node (node (lf 44533509398537) (lf 6420178589958019465240) (lf 44533509398537) (lf 44533509398537)) (node (lf 67624193450011) (lf 9372062977818008420398) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369941) (lf 1157562554597195818) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 765703198936973334) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798350) (lf 7600959361861928157208) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 9372026969911710318676) (lf 1564861) (lf 1564861)) (node (lf 15638257863) (lf 1125974681820774408) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 747687703600218148) (lf 3375389) (lf 3375389))) (node (node (lf 58827831894059) (lf 9150422815860589019164) (lf 58827831894059) (lf 58827831894059)) (node (lf 59929625469003) (lf 1157518572252381198) (lf 59929625469003) (lf 59929625469003)) (node (lf 132507057627309) (lf 738668406630432782) (lf 132507057627309) (lf 132507057627309)) (node (lf 3227987) (lf 9224434977634488516646) (lf 3227987) (lf 3227987))) (node (node (lf 11879702697) (lf 9371900839435329765406) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003847) (lf 141298384551962) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 137447140966420) (lf 140204444672215) (lf 140204444672215)) (lf 3359103)))) (node (node (node (node (lf 4899086345) (lf 9371648630159615164432) (lf 4899086345) (lf 4899086345)) (node (lf 16443187381) (lf 7896107275837910876200) (lf 16443187381) (lf 16443187381)) (node (lf 8120901717) (lf 141304022384666) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 891806189405683732) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47832447000599) (lf 7527028270378879615000) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 9298140897932261146678) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 1157560357721391178) (lf 8523604055) (lf 8523604055)) (node (lf 2105599) (lf 127550328815638) (lf 2105599) (lf 2105599))) (node (node (lf 98967590600869) (lf 9372026936926361485336) (lf 98967590600869) (lf 98967590600869)) (node (lf 1630279) (lf 88520216551438) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 6272640657369000624136) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195179) (lf 909817290185850916) (lf 3195179) (lf 3195179))) (node (node (lf 130304007577771) (lf 6420223629252828135454) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 8657256468) (lf 14027448519) (lf 14027448519)) (node (lf 15503843503) (lf 9076536752677232869390) (lf 15503843503) (lf 15503843503)) (node (lf 3195235) (lf 1107978974741020714) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13758603409) (lf 8043564121643404345360) (lf 13758603409) (lf 13758603409)) (node (lf 16577388711) (lf 9371846803936382615596) (lf 16577388711) (lf 16577388711)) (node (lf 1794139) (lf 891803996489564198) (lf 1794139) (lf 1794139)) (node (lf 67627146502203) (lf 1062960569982205972) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 972878685320454280) (lf 7379481339386699038744) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309039) (lf 9371927876426256826426) (lf 4228309039) (lf 4228309039)) (node (lf 778329) (lf 1157562559026380908) (lf 778329) (lf 778329)) (node (lf 3227913) (lf 1044926379994693658) (lf 3227913) (lf 3227913))) (node (node (lf 126456052383911) (lf 8855148809891132719132) (lf 126456052383911) (lf 126456052383911)) (node (lf 57730333745223) (lf 747686057956655112) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846266603) (lf 891787498513547272) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 9076897052742051069988) (lf 3350935) (lf 3350935))) (node (node (lf 26941189349391) (lf 6862999530218191224862) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965201) (lf 141302814277652) (lf 7583965201) (lf 7583965201)) (node (lf 9445818463007429755056) (lf 909805195557945358) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3539313) (lf 9224480031222948347974) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1216014783430770703) (lf 9372026932528314974224) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622761) (lf 9297996778346138517550) (lf 12416622761) (lf 12416622761)) (node (lf 1126021967399051466) (lf 909820594022334506) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 68727732019293) (lf 111055640674326) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120958896832669) (lf 7527091320773662916632) (lf 120958896832669) (lf 120958896832669)) (node (lf 9371806279240076607646) (lf 9298140910026889052236) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810593) (lf 909801896485748744) (lf 1810593) (lf 1810593)) (node (lf 3326231) (lf 1062960569982205978) (lf 3326231) (lf 3326231))) (node (node (lf 128104447402121) (lf 8043591149838238384156) (lf 128104447402121) (lf 128104447402121)) (node (lf 58829979623499) (lf 141296773791758) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788193594314407980) (lf 78066802130958) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195211) (lf 8560199068592405823526) (lf 3195211) (lf 3195211))) (node (node (lf 11745419407) (lf 9150422816960100646942) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158293) (lf 141300800765974) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885252788) (lf 135247849242644) (lf 136355885252788) (lf 136355885252788)) (lf 3219847))) (node (node (node (lf 82209907429036952849072136) (lf 7379409281792660979736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107371) (lf 9371864822732938641460) (lf 12685107371) (lf 12685107371)) (node (lf 8389369885) (lf 1157552660871446598) (lf 8389369885) (lf 8389369885)) (node (lf 14093889002893577470014) (lf 1062940778772611094) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 122058542678175) (lf 9371846792941266337816) (lf 122058542678175) (lf 122058542678175)) (node (lf 2105535) (lf 9298140915524447191126) (lf 2105535) (lf 2105535)) (node (lf 1892519) (lf 891787497707880456) (lf 1892519) (lf 1892519)) (node (lf 3490077) (lf 9076545771971115532324) (lf 3490077) (lf 3490077))) (node (node (lf 1342130966965354539) (lf 9371846795140289593372) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14027432139) (lf 1157536164438687758) (lf 14027432139) (lf 14027432139)) (node (lf 1080994218401956012) (lf 78070828679182) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3424597) (lf 7453376411968333201450) (lf 3424597) (lf 3424597))) (node (node (lf 11879653521) (lf 9298140884738121613342) (lf 11879653521) (lf 11879653521)) (node (lf 65426780905495) (lf 108862456250394) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 909817289648668692) (lf 140204310192311) (lf 140204310192311)) (lf 3473791)))) (node (node (node (node (lf 40134926082057) (lf 8043492064049366286352) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702591025317) (lf 7896134297435675148328) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901657) (lf 1157533966891794468) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302006923448) (lf 1062942977795899412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1252047979033067543) (lf 8043537104443686584344) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091067) (lf 8043681238323460374586) (lf 16980091067) (lf 16980091067)) (node (lf 8523603999) (lf 141303082745938) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 1126035154961088534) (lf 3187075) (lf 3187075))) (node (node (lf 12081004709) (lf 6198817663272125448220) (lf 12081004709) (lf 12081004709)) (node (lf 179225630408775) (lf 141300800765985) (lf 179225630408775) (lf 179225630408775)) (node (lf 1117024664621465768) (lf 8560036922513145774088) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326251) (lf 9076707901557701165092) (lf 3326251) (lf 3326251))) (node (node (lf 12684992683) (lf 7379454321087469649950) (lf 12684992683) (lf 12684992683)) (node (lf 122609439694991) (lf 141298250317844) (lf 122609439694991) (lf 122609439694991)) (node (lf 1080992568866095278) (lf 747675608972312590) (lf 1080992568866095278) (lf 1080992568866095278)) (node (lf 3342691) (lf 9224471008630530801706) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13691486352) (lf 8043618164838932889616) (lf 13691486352) (lf 13691486352)) (node (lf 3825655861) (lf 9298086849239174463532) (lf 3825655861) (lf 3825655861)) (node (lf 67626206978075) (lf 91264968343585) (lf 67626206978075) (lf 67626206978075)) (node (lf 13946306040904549089338) (lf 129749620506644) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 50031738724379) (lf 7895990173451506008088) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 9372080998813587701818) (lf 8523341871) (lf 8523341871)) (node (lf 761937) (lf 639585915353808904) (lf 761937) (lf 761937)) (node (lf 3244303) (lf 1125991174495322138) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241189) (lf 6862945485923151052828) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399367) (lf 891801246032773128) (lf 14027399367) (lf 14027399367)) (node (lf 1925323) (lf 9076707886164538376200) (lf 1925323) (lf 1925323)) (node (lf 3473729) (lf 765703201621360678) (lf 3473729) (lf 3473729))) (node (node (lf 11142112670088899674126) (lf 6863008537417445982238) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14027448465) (lf 141303753916436) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 1098956382189273102) (lf 66528305913909) (lf 66528305913909)) (node (lf 3252619) (lf 1107996566927065162) (lf 3252619) (lf 3252619)))) (node (node (node (lf 95668115996815) (lf 6420169582758764707864) (lf 95668115996815) (lf 95668115996815)) (node (lf 16711622825) (lf 8855401021365870575662) (lf 16711622825) (lf 16711622825)) (node (lf 137453719216330) (lf 1044928579017981985) (lf 137453719216330) (lf 137453719216330)) (node (lf 114852675792889672658419804) (lf 137447140966422) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52228882915351) (lf 8043600154838469885976) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056831) (lf 8043744299713359953998) (lf 1056831) (lf 1056831)) (node (lf 2105553) (lf 74768535699464) (lf 2105553) (lf 2105553)) (node (lf 3473689) (lf 127550328815642) (lf 3473689) (lf 3473689))) (node (node (lf 128104447385737) (lf 9371765730346996776988) (lf 128104447385737) (lf 128104447385737)) (node (lf 1486246157188956235) (lf 78073982828558) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13429788193594314162220) (lf 891790796242714638) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3342667) (lf 9224281855247157641254) (lf 3342667) (lf 3342667))) (node (node (lf 3288719377) (lf 9150485867354883948574) (lf 3288719377) (lf 3288719377)) (node (lf 12544308438262711230484) (lf 141303082745878) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827109511255) (lf 93461307146260) (lf 69827109511255) (lf 69827109511255)) (lf 3342715))) (node (node (node (lf 7674638256168252850312) (lf 7895918115857467949080) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845856939) (lf 8043618185729653817398) (lf 16845856939) (lf 16845856939)) (node (lf 14832853149) (lf 1107994370789785670) (lf 14832853149) (lf 14832853149)) (node (lf 17114816759) (lf 909820588183601174) (lf 17114816759) (lf 17114816759))) (node (node (lf 270367) (lf 7896134288639582126104) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 9372062999808240975958) (lf 2105533) (lf 2105533)) (node (lf 1908841) (lf 1098953083653931016) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 765702102109732900) (lf 3490079) (lf 3490079))) (node (node (lf 1053944579064430763) (lf 8043708243428550230044) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15906480331) (lf 141296774299662) (lf 15906480331) (lf 15906480331)) (node (lf 16175161519) (lf 1125977980355657742) (lf 16175161519) (lf 16175161519)) (node (lf 3211609) (lf 9002902914162754109482) (lf 3211609) (lf 3211609))) (node (node (lf 1499317) (lf 9298275992726942973982) (lf 1499317) (lf 1499317)) (node (lf 135804653068487) (lf 141300800765978) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371592886) (lf 1098968476816801812) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 6346364587667236257808)))) (node (node (node (node (lf 110512261177481) (lf 7895963147455695224848) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424767508519) (lf 9298239969427482083368) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885015) (lf 1157552658589745188) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979483) (lf 909835981346619412) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 48929945346069) (lf 9371702677753190219800) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684992669) (lf 9371873833230728282170) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 1157554862176436328) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 909817289648668698) (lf 3318163) (lf 3318163))) (node (node (lf 161631833489447) (lf 6715326497336932417564) (lf 161631833489447) (lf 161631833489447)) (node (lf 127007486189767) (lf 137449759055994) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 9224119709167897591816) (lf 1925227) (lf 1925227)) (node (lf 3506477) (lf 1098968476817178660) (lf 3506477) (lf 3506477))) (node (node (lf 15906250925) (lf 8043555122140730982430) (lf 15906250925) (lf 15906250925)) (node (lf 14966972559) (lf 93461307203604) (lf 14966972559) (lf 14966972559)) (node (lf 62129722695761) (lf 8707628892800135020558) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178861) (lf 1044943972181098566) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1171471) (lf 9371864802941729341456) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 9150566939844758159404) (lf 8120639541) (lf 8120639541)) (node (lf 52232909840411) (lf 1157552658723962918) (lf 52232909840411) (lf 52232909840411)) (node (lf 1144052860663447770) (lf 1108013059601661972) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1270064576834289691) (lf 9371729699350954491928) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325087) (lf 9298239987019668127816) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 7453124191697502322696) (lf 1827037) (lf 1827037)) (node (lf 3440913) (lf 1107978974740693018) (lf 3440913) (lf 3440913))) (node (node (lf 57727112224777) (lf 8043555121041219354652) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 88519813513224) (lf 128107668906183) (lf 128107668906183)) (node (lf 15772246187) (lf 1098953083654389768) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 9224137740059081523238) (lf 3211591) (lf 3211591))) (node (node (lf 11879702695) (lf 9371765731446508404766) (lf 11879702695) (lf 11879702695)) (node (lf 16174948553) (lf 17247191062) (lf 16174948553) (lf 16174948553)) (node (lf 1675405039931916340) (lf 90162369576980) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3408249))) (node (node (node (lf 113261375897743) (lf 8043483061248158040088) (lf 113261375897743) (lf 113261375897743)) (node (lf 67624059232299) (lf 9150566940944269787182) (lf 67624059232299) (lf 67624059232299)) (node (lf 6241869901) (lf 1157559256062263338) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792886373586534460) (lf 909817289648668694) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696838159) (lf 7379535382582227583000) (lf 34636696838159) (lf 34636696838159)) (node (lf 466993) (lf 9371927887421373104206) (lf 466993) (lf 466993)) (node (lf 1925351) (lf 909801896485765128) (lf 1925351) (lf 1925351)) (node (lf 3244315) (lf 1099005860212703258) (lf 3244315) (lf 3244315))) (node (node (lf 8560118005452542083208) (lf 7822257242551085383708) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128657491853515) (lf 747686058359308302) (lf 128657491853515) (lf 128657491853515)) (node (lf 139104127639757) (lf 1062927584632930318) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359055) (lf 1125991174495682598) (lf 3359055) (lf 3359055))) (node (node (lf 3288670225) (lf 8043708244528061857822) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 141304022384662) (lf 1761367) (lf 1761367)) (node (lf 1684415537923154006) (lf 127550328356884) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3441021))) (node (node (node (lf 3556974613) (lf 9297870665461944008728) (lf 3556974613) (lf 3556974613)) (node (lf 4094124077) (lf 9371873831031705026614) (lf 4094124077) (lf 4094124077)) (node (lf 16980353229) (lf 111056177938465) (lf 16980353229) (lf 16980353229)) (node (lf 17114783935) (lf 1125993373518610454) (lf 17114783935) (lf 17114783935))) (node (node (lf 1319071) (lf 9371873814539030609944) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 9372026973210245202010) (lf 1450145) (lf 1450145)) (node (lf 66527500509225) (lf 6272631650169745866760) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227943) (lf 9224137738959569895460) (lf 3227943) (lf 3227943))) (node (node (lf 1417261) (lf 8855419025868775440412) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1157559254183215118) (lf 1695823) (lf 1695823)) (node (lf 17114734799) (lf 78070828711950) (lf 17114734799) (lf 17114734799)) (node (lf 3375457) (lf 8560199070791429079082) (lf 3375457) (lf 3375457))) (node (node (lf 1482805) (lf 7379517376979811090472) (lf 1482805) (lf 1482805)) (node (lf 135254427492550) (lf 141302814277658) (lf 135254427492550) (lf 135254427492550)) (node (lf 66528440393833) (lf 891803990382395412) (lf 66528440393833) (lf 66528440393833)) (lf 8043465042451602014224))))) (node (node (node (node (node (lf 1122313) (lf 6862891436130552741904) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966136852) (lf 9297996775047603634216) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5973401673) (lf 135250735710234) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950943288) (lf 1098969576328445972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5704687637) (lf 6715371531134182948888) (lf 5704687637) (lf 5704687637)) (node (lf 8389107765) (lf 9298122883533751631926) (lf 8389107765) (lf 8389107765)) (node (lf 6376087631) (lf 1062960573539254346) (lf 6376087631) (lf 6376087631)) (node (lf 1056893) (lf 1098989367538040854) (lf 1056893) (lf 1056893))) (node (node (lf 3020234789) (lf 9298140881439586730008) (lf 3020234789) (lf 3020234789)) (node (lf 1671368) (lf 9372063014101892137072) (lf 1671368) (lf 1671368)) (node (lf 136904835915977) (lf 9002749773083725561864) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506473) (lf 9002902910864219226148) (lf 3506473) (lf 3506473))) (node (node (lf 11068532865973856059428) (lf 9372062967922403770396) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12322848423588720623686) (lf 10804707348) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 15772278959) (lf 7453223274187839537166) (lf 15772278959) (lf 15772278959)) (node (lf 3514795) (lf 1044928579018309674) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109962438312073) (lf 9371720687753653223440) (lf 109962438312073) (lf 109962438312073)) (node (lf 11437512784544570728470) (lf 9371765739143089799212) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16711885001) (lf 765703198936973345) (lf 16711885001) (lf 16711885001)) (node (lf 69827243630683) (lf 1126008766681628692) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 101165808427144) (lf 6641611576436974796824) (lf 101165808427144) (lf 101165808427144)) (node (lf 4228341807) (lf 8855419042361449857082) (lf 4228341807) (lf 4228341807)) (node (lf 14966972575) (lf 1157559260491448428) (lf 14966972575) (lf 14966972575)) (node (lf 3514795) (lf 891803990382395418) (lf 3514795) (lf 3514795))) (node (node (lf 100067236446375) (lf 7822131141761518780444) (lf 100067236446375) (lf 100067236446375)) (node (lf 126458200178887) (lf 88519813021704) (lf 126458200178887) (lf 126458200178887)) (node (lf 8255266859) (lf 9076563770976462258184) (lf 8255266859) (lf 8255266859)) (node (lf 3359031) (lf 9224416962136467374116) (lf 3359031) (lf 3359031))) (node (node (lf 8707709976289488486564) (lf 8043564129339985739806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448785) (lf 111061479538708) (lf 5436448785) (lf 5436448785)) (node (lf 16175177961) (lf 9002902898769591320590) (lf 16175177961) (lf 16175177961)) (node (lf 3457393) (lf 9076861042636729712710) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1216014782356914191) (lf 9371909838938003128336) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639145) (lf 7896026214343152943150) (lf 12416639145) (lf 12416639145)) (node (lf 67626072629275) (lf 891806189405683745) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072701) (lf 91262015455254) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875818004) (lf 8043591147639215128600) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819226783) (lf 9371909871923351961676) (lf 12819226783) (lf 12819226783)) (node (lf 1810649) (lf 738665108095533064) (lf 1810649) (lf 1810649)) (node (lf 3227927) (lf 1126008766681628698) (lf 3227927) (lf 3227927))) (node (node (lf 128104447402149) (lf 7600842270470639566876) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 1125988426656464904) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722466349) (lf 9076897037348888281096) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424585) (lf 9076689888258703278118) (lf 3424585) (lf 3424585))) (node (node (lf 12819226795) (lf 7896044219945569435678) (lf 12819226795) (lf 12819226795)) (node (lf 185823505580115) (lf 93469293232150) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 5503107092) (lf 139104664330421) (lf 139104664330421)) (lf 3539321))) (node (node (node (lf 10035244966473436872712) (lf 6641539518842936737816) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 67623924883483) (lf 9372080992216517935150) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241820701) (lf 1157536168196784198) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513899808129212) (lf 891803990382395414) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614550765582) (lf 7822320290746845429784) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564857) (lf 9372081013107238862932) (lf 1564857) (lf 1564857)) (node (lf 15638257831) (lf 738665108095582216) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773))) (node (node (lf 1342104577880981547) (lf 9297996768450533867548) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1495245659191222346) (lf 891801246435426318) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 139104127393965) (lf 747675606019391502) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277139) (lf 9076897053841562697766) (lf 3277139) (lf 3277139))) (node (node (lf 11879702673) (lf 8043744273325080887326) (lf 11879702673) (lf 11879702673)) (node (lf 47834326425623) (lf 93469293232154) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672183) (lf 747687700647411732) (lf 140204444672183) (lf 140204444672183)) (lf 3383707)))) (node (node (node (node (lf 2751668233) (lf 6862900443329807499280) (lf 2751668233) (lf 2751668233)) (node (lf 12685058213) (lf 9150485872852442087464) (lf 12685058213) (lf 12685058213)) (node (lf 5973385241) (lf 1157516374705487908) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554793) (lf 909820588183601172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 47832447049751) (lf 7600815246673852039192) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 9372026953419035902006) (lf 12685107381) (lf 12685107381)) (node (lf 6376054815) (lf 1126010968322555978) (lf 6376054815) (lf 6376054815)) (node (lf 2105597) (lf 137447141425174) (lf 2105597) (lf 2105597))) (node (node (lf 98967590600869) (lf 9298275989428408090648) (lf 98967590600869) (lf 98967590600869)) (node (lf 47834058006599) (lf 10805583892) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789159081) (lf 7305658325498614562824) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244331) (lf 8560199067492894195748) (lf 3244331) (lf 3244331))) (node (node (lf 103915460059301) (lf 6641584558137745408030) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439695047) (lf 17247191060) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114456239) (lf 9224110705267177717774) (lf 17114456239) (lf 17114456239)) (node (lf 3228003) (lf 1125993373518938154) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13758734481) (lf 8043591143241168617488) (lf 13758734481) (lf 13758734481)) (node (lf 135802505322663) (lf 8043699245025388494892) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398278219) (lf 1157533967026012198) (lf 51133398278219) (lf 51133398278219)) (node (lf 13946306041455445885018) (lf 1107996566926999572) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 972878685320454280) (lf 7527055291976643887128) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 9298239979323086733370) (lf 4228309023) (lf 4228309023)) (node (lf 778321) (lf 1157562559563251828) (lf 778321) (lf 778321)) (node (lf 3260681) (lf 1062940778772611098) (lf 3260681) (lf 3260681))) (node (node (lf 126456052433063) (lf 9150296715071022415900) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259986953) (lf 1157516372826439688) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 909801897023062024) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 9224480012531250675748) (lf 3375425) (lf 3375425))) (node (node (lf 34637770743847) (lf 7600869293167915466782) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448525) (lf 129751030005780) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 8707773007988211138574) (lf 2007157) (lf 2007157)) (node (lf 3178869) (lf 1044946171204354122) (lf 3178869) (lf 3178869)))) (node (node (node (lf 96217938927759) (lf 9372080975723843518480) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622745) (lf 9371783754641110941742) (lf 12416622745) (lf 12416622745)) (node (lf 122060556427466) (lf 1157536166317735978) (lf 122060556427466) (lf 122060556427466)) (node (lf 68727732019261) (lf 127550328356886) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1302559) (lf 7600878297068635340824) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 9372026965513663807564) (lf 516157) (lf 516157)) (node (lf 1777873) (lf 74772293779464) (lf 1777873) (lf 1777873)) (node (lf 3375385) (lf 1098989367538040858) (lf 3375385) (lf 3375385))) (node (node (lf 97318121808009) (lf 6863008536317934354460) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829979639883) (lf 141296773808142) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749316948012) (lf 78067070566414) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3244363) (lf 8707773021182350671910) (lf 3244363) (lf 3244363))) (node (node (lf 12819226767) (lf 9297996769550045495326) (lf 12819226767) (lf 12819226767)) (node (lf 64327403610133) (lf 17247649814) (lf 64327403610133) (lf 64327403610133)) (node (lf 138554908508340) (lf 137447140933652) (lf 138554908508340) (lf 138554908508340)) (lf 3244411))) (node (node (node (lf 10035389090458612408328) (lf 7526983234382605828120) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12819325099) (lf 9372026952319524274228) (lf 12819325099) (lf 12819325099)) (node (lf 14832853205) (lf 1062958374515998790) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186634616894) (lf 1107976775717404694) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581619609742) (lf 7600977376260437671960) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548473) (lf 9371927891819419615318) (lf 1548473) (lf 1548473)) (node (lf 16577781959) (lf 909801896485797896) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 9224119724561060380708) (lf 3359007) (lf 3359007))) (node (node (lf 1342130966965370923) (lf 8043699236229295472668) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14832738507) (lf 78070828769294) (lf 14832738507) (lf 14832738507)) (node (lf 1135037413930401964) (lf 1044913185855029262) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3359063) (lf 891806190211219498) (lf 3359063) (lf 3359063))) (node (node (lf 16174686377) (lf 9371927861033094037534) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151174) (lf 108860308766746) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805189939383) (lf 90165456699412) (lf 135805189939383) (lf 135805189939383)) (lf 3506559)))) (node (node (node (node (lf 9740205152083657228297) (lf 8855148803294062952464) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 1098981675520925860) (lf 9371909852132142661672) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103972048106303450790821912) (lf 909817295487451172) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9445854496202495295672) (lf 1098971775351734292) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1252047979033116695) (lf 8855193843688383250456) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058221) (lf 8043699252721969889338) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 135250735710290) (lf 14967070935) (lf 14967070935)) (node (lf 3219847) (lf 747687700647411738) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 6346391615862070296604) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 141302814277665) (lf 179226167279687) (lf 179226167279687)) (node (lf 1080992019110232232) (lf 8707610875103090622472) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3391789) (lf 9224281854147646013476) (lf 3391789) (lf 3391789))) (node (node (lf 15906218155) (lf 7895963155152276619294) (lf 15906218155) (lf 15906218155)) (node (lf 13893197967) (lf 91262015512596) (lf 13893197967) (lf 13893197967)) (node (lf 1144046262452601006) (lf 9224119712466432475150) (lf 1144046262452601006) (lf 1144046262452601006)) (node (lf 3178857) (lf 909835981883523142) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13691617424) (lf 9297996761853464100880) (lf 13691617424) (lf 13691617424)) (node (lf 3825655833) (lf 9371873825534146887724) (lf 3825655833) (lf 3825655833)) (node (lf 52232909905995) (lf 91270270304294) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204713140459) (lf 134148203888660) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 50031738740763) (lf 8043564126041450856472) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 9150503904843137646664) (lf 8523341855) (lf 8523341855)) (node (lf 1056861) (lf 639585915622244360) (lf 1056861) (lf 1056861)) (node (lf 3293455) (lf 909820588183601178) (lf 3293455) (lf 3293455))) (node (node (lf 57727649128487) (lf 7379454319987958022172) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564270279) (lf 1157533965012746248) (lf 14564270279) (lf 14564270279)) (node (lf 1925291) (lf 9224281838754483224584) (lf 1925291) (lf 1925291)) (node (lf 3506497) (lf 8707628905994274553894) (lf 3506497) (lf 3506497))) (node (node (lf 11142112670088899641358) (lf 7896026205547059920926) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432137) (lf 137449758998548) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 1107963581578231822) (lf 68727329169461) (lf 68727329169461)) (node (lf 3277175) (lf 1126010965704982602) (lf 3277175) (lf 3277175)))) (node (node (node (lf 113260302041231) (lf 6862891440528599253016) (lf 113260302041231) (lf 113260302041231)) (node (lf 16711622809) (lf 9150548926545760272430) (lf 16711622809) (lf 16711622809)) (node (lf 137453853434058) (lf 1157552658992398378) (lf 137453853434058) (lf 137453853434058)) (node (lf 114852675792889672658419772) (lf 747687700647411734) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 34636696870927) (lf 9150404799263056248856) (lf 34636696870927) (lf 34636696870927)) (node (lf 499769) (lf 9298122896727891165262) (lf 499769) (lf 499769)) (node (lf 1712289) (lf 738665108095549448) (lf 1712289) (lf 1712289)) (node (lf 3490073) (lf 129749620506650) (lf 3490073) (lf 3490073))) (node (node (lf 6789194545579406164104) (lf 7379535384781250838556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246157188972619) (lf 141296773840910) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139104396091627) (lf 909805195020632078) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391821) (lf 1044926379995054118) (lf 3391821) (lf 3391821))) (node (node (lf 7583703087) (lf 9371846796239801221150) (lf 7583703087) (lf 7583703087)) (node (lf 16443449557) (lf 134151224066070) (lf 16443449557) (lf 16443449557)) (node (lf 69827109511223) (lf 108856348983316) (lf 69827109511223) (lf 69827109511223)) (lf 3375485))) (node (node (node (lf 1946361877) (lf 8043492068447412797464) (lf 1946361877) (lf 1946361877)) (node (lf 1126004373065261226) (lf 9297996782744185028662) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832804045) (lf 1157560357452955718) (lf 14832804045) (lf 14832804045)) (node (lf 140204578889919) (lf 93463991631894) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270365) (lf 8043708241229526974488) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 9372081014206750490710) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 1107960283042889736) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 8560054952304818077732) (lf 3178789) (lf 3178789))) (node (node (lf 128654538801323) (lf 8043735265026314502172) (lf 128654538801323) (lf 128654538801323)) (node (lf 1712333) (lf 1044923633766301710) (lf 1712333) (lf 1712333)) (node (lf 17114734823) (lf 738668406630465550) (lf 17114734823) (lf 17114734823)) (node (lf 3359067) (lf 9076689890457726533674) (lf 3359067) (lf 3359067))) (node (node (lf 1532085) (lf 9372080983420424912926) (lf 1532085) (lf 1532085)) (node (lf 1108007568621101254) (lf 10805198874) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1117028512710705334) (lf 1107975676205760532) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 6420151563962208682000)))) (node (node (node (node (lf 110512261243017) (lf 6862963493724590800912) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638307581975) (lf 9372026945722454507560) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 1157554857613033508) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979451) (lf 108857154650132) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84626873552489231146975240) (lf 6420241640352802766872) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091053) (lf 8043735281518988918842) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 1157559260223012968) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 90165456699418) (lf 3350935) (lf 3350935))) (node (node (lf 161631833538599) (lf 6862900449926877265948) (lf 161631833538599) (lf 161631833538599)) (node (lf 1035945575865450695) (lf 725157614459142152) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8255283307) (lf 7453250292487068925960) (lf 8255283307) (lf 8255283307)) (node (lf 3522861) (lf 1107975676206137380) (lf 3522861) (lf 3522861))) (node (node (lf 12684992677) (lf 9371720695450234617886) (lf 12684992677) (lf 12684992677)) (node (lf 8191291231262545068174) (lf 93469293232148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722499121) (lf 7453376396575170412558) (lf 62129722499121) (lf 62129722499121)) (node (lf 3244397) (lf 1062958370959016006) (lf 3244397) (lf 3244397)))) (node (node (node (lf 25840603766799) (lf 7896134284241535614992) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 9372026947921477763116) (lf 3825541145) (lf 3825541145)) (node (lf 67626341195803) (lf 1157554857747251238) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144052860663447738) (lf 1126027458379579412) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1286173) (lf 6715425574329711493144) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 9372026963314640552008) (lf 17114325179) (lf 17114325179)) (node (lf 1827033) (lf 639585919380340744) (lf 1827033) (lf 1827033)) (node (lf 3457297) (lf 909835981346619418) (lf 3457297) (lf 3457297))) (node (node (lf 89464347826477860678565896) (lf 9297933718055750565916) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147913) (lf 1157552656710696968) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1107960283043348488) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 7453376409769309945894) (lf 3227975) (lf 3227975))) (node (node (lf 105015105904807) (lf 7379535385880762466334) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027399313) (lf 90170758299670) (lf 14027399313) (lf 14027399313)) (node (lf 1675407238955171892) (lf 91262015422484) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3424633))) (node (node (node (lf 1187857) (lf 9371648634557661675544) (lf 1187857) (lf 1187857)) (node (lf 67624059232283) (lf 9371927869829187059758) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369947) (lf 1107978974740693025) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 90165456699414) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 52228882882575) (lf 7600896311467144855576) (lf 52228882882575) (lf 52228882882575)) (node (lf 1056825) (lf 9372081009808703979598) (lf 1056825) (lf 1056825)) (node (lf 1917158) (lf 74772293795848) (lf 1917158) (lf 1917158)) (node (lf 3277083) (lf 6272640672762163413028) (lf 3277083) (lf 3277083))) (node (node (lf 8560118009301034123400) (lf 7896044218846057807900) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128657491869899) (lf 1157516373229092878) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104127639725) (lf 1107963581577723918) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408207) (lf 9003056034351061729318) (lf 3408207) (lf 3408207))) (node (node (lf 7583703081) (lf 8855364983772758523934) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587159) (lf 90170758299674) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684412239320891446) (lf 129749620047892) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3473789))) (node (node (node (lf 46732801155093) (lf 9371657641756916432920) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124061) (lf 9371900852629469298742) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 111059332120650) (lf 14832738461) (lf 14832738461)) (node (lf 17114587327) (lf 1044943972181000214) (lf 17114587327) (lf 17114587327))) (node (node (lf 1319069) (lf 7896161310237346398232) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 9298276025712291807322) (lf 2105521) (lf 2105521)) (node (lf 1621361844068098088) (lf 7305649318299359805448) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260711) (lf 7453376408669798318116) (lf 3260711) (lf 3260711))) (node (node (lf 59926403964965) (lf 9150566931048665137180) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523139655) (lf 1107974028549603342) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114734767) (lf 1044913185855062030) (lf 17114734767) (lf 17114734767)) (node (lf 3408225) (lf 8707773023381373927466) (lf 3408225) (lf 3408225))) (node (node (lf 33538661720085) (lf 7896026211044618059816) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568621101254) (lf 129753177489434) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 66528440295513) (lf 909818389160312852) (lf 66528440295513) (lf 66528440295513)) (lf 9371630615761105649680))))))
set_option maxRecDepth 524288 in
private def p29125 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8438586c9062a1cf434b874d06a614842a8476f8cea13a42fc470b832237ba364c0011c360d3c2758e0c870f02fc0008003006600d41c381910d911be629a84de8d930dcc6f64695817a024413f8269096e12c63f3872887df08943bc438786e6383a1b3c53704ea05ea1a7c53309bd0b6e12d80bf01a20024005806301f6017c00187cb08c20d9c16d83ef02361bf437f86990d361ad4364804d0126121c1a783871fd90fbe00580d120ee1f2c005800901a22ad4112821904b602fc02f800100060fbc7f68383088e046c37f869b0d92024c1ee84b08aab13ac19344b1806600d42a88191032e3c147948f2b09de12c22a8c37b1c290fbe00583ef0f3a1a5483743ef86ce0a3412d80d107dd12c633a85f887df000c00080fb00c2002c0048ab520f202fc02f906486cf1f2c2308003000203ec030825b001600240688ab520f2087c10d80bf00c6017c84084b701961aac37386eb0ede1a8435287310eb21c2c34583ef02361be437e86950d321e7435a804d06ce0d3c2aa8fec87df002c06890770d1612e4258800b0012034455a822500c6017c001836720de1a543ce85511fda0fbc82d809287df0e0c22183eea0df1be408d436786960d9a3e5c0fb00c2096c005800901a22ad402f906f0f9641de02686b50d321bf408d506f843e02fc000800302361bec34b86db017a09fc25b86ab0e5209a428f85251fdb00cc01a90770322065c1b98f108f97002c06887cb04fe41ba3e5c25b00160344837800101f601840058009156a12dc35587e50e52086c10f908104d22ad410f8225210a18bc7f687caa10b1a142488672a0df41bc05e50838d0a19ca25bc6e50e5e12da840c68708da0b8c065873120ff1f6c373507d8d16168c83dc2e30f4e1ea439a50798512060c38b871b0d421a9439886eb096f12dc3855077a0ee068c1ba8ef2a0ef0dcc7bf50758d0e1a2c2a65073817a1b7c34d875106ad1de604886c90d361bfc08e475f8fb61e923aec76508931ed43e743878a3e1ddc1c3875d0ebe1aac350877d0ef212ec1ef84488eef0f9c1f0844909761ddc3f3877ca0cb419401a507186720c7a837cfed0db541961b08552a0c70644019470b8436087c171425b801606c4831870b04b64192834c7e70edd419e3f3875c8e17418c0689067016a1c2a5d7c4e909bd1c2e005800903622ad410f821b017e018407d805f000200d4834836101961b9c350873105c61a1c385837b175d41b63e4879ca0d7084c0fd5069801606c400084671fde14a408d86fb0d2e1d8c1e383731c513fbe0d88fef02d5419e831800b036241967f781668e17148c0b5870b0d2a1e742a95063817e05f402f8032a0c31a543ce854aa0bf403c08d505d8f1a136a82dc6c90d361bfc08d50598e461c9435086a30e621ba417184b7896e032a55ac119012218b637f86298f421b22313c4cb09861142311c44520611886347868d0c42188c314862d16051886347868d0c4e2ab43108ab48c4f189c30d8aaaa067045c349868f0d1a132c26182ff05da14cc31e863f04ea40cc2c8859303a20e5c22750578ef61d0a7ecc78f0d323f6282ac1b102dd40ce299868f0d1a18f426584c32066113a827c5d909fa0c5a826c6930d1e0d5c1a8852106c215a462d504b86f615a281ec37d1fed40ce82584e109d613a4299868f0d1a18fc13a863d085a134426183f7209a413c81e83e507921d8c34b86fb0e7a047c08d8317044a40cc5e85051819e02f2819c6930d2240ca81ec42d209e09646308ca1207a414418b905387ce2f62828c6910d1e13442658329061207dc2e583daa07b1cf43a186970d3a1c343808167023605f481e469f8d3e1c52827c6930d1a06a42cb837d072e40c463081b117014136299868f0d1a18fc13a82590d26314c82681a90362165c1cb8b74a09b314c349868f209a148c8068c94a09b3f5c629504b8a661a3c346863f04ea13ac62582590c7a10b4349904b1fae14a42918c67201a31c2825c4eb0d261a340d481b10b2e2da41be839718ce14a47fb50498a52411e1ab8ff502dd41167f28314a0871a7c38150418e060c6481fc69f0e8940f6098813502223082813c383204d40ee34986910a2614541948131062a40e608d87430ef61c0281bc4e10a2540d61948306a06713ec27e8af0a0630f94817c319205b0f24815c73d20531f343b150278a423fda812c7b50e9d408e1b9830aa0431a4c34782ff05ea0dcc2b481a70071405e349868f202d407e1ee83c8a03b1dec3b447918f22136a80dc4db078e1e463c890198f421d9a80bc1930ad540561ed8308a0270ce428950118352047a807c4db0df61f343c6500d86e215a2805c3dd0be1402609a811ca00f3fec2b4500580fe2eca801c79109b51bde3e486f6a00314847f84fc79f8e1d3a7ffcfcb02d93ff62948ffb86c23fc2532c5db14c93fe6348868f0426172a7fbcfe906ad3fd63898ff38ef61d4a7f8cfe906a93fbe3868fed8d2e1bec08d4feb80e20d1a7f4cfd30e9d3f9e18c8fe59fb61d327f1c07100b13f86112811c9fbf136c18c8fdd8f1a3f6e3e6873c9fb31c3c0b64fd789b63f240b74fd58f6a1c3a7e9c6991fa31e3c26d4fcf87f217c27e6c5470a922bea7e5c4db1f931c3c7e3c7b50f1d3f163868fc38f9a1bea7e0c6930d1a070c2c94c1398ae04d46094fbf8ad630fa7dec4f10be5) (q (ReplayFast.packedGroup 6 0x12ea85ac2bb216a21aa85bc4bb0efa1aac3f29082a16b0a8c16082c910d221fc3b6c685040516de0688009000e000c0318061032a4234074885101fe16dc14c80cd08f611fc24090a910de21f4431828b21611c6634786910d2621f443d887908ca0a2c2d8840d0a8a0f540c4876d0f821c62854c031061516de0038003000203ec03180610016002400680d1032a4234074886d10c2214443390a9216e09e4178829d0542218c43e90b110de0c1443985b7022a058485a8df4a16f03fc066830308fe12040f4886f10fa218c14390b0a16b14442e850b38806106c213842110ea21ec439823d0b6a119421d50b188d215240c4836b0e3a1d6e3c3875aa15f0b8c84190ad8e5e42ae3f387e4a153000400186830d1a1a3c348887f10fa21ec14385b3047a082439186a10e620b8c15582b10172024484bc6db20f31f3436250598d061a34347869110fe21f443d82b51fdb0a1c11e87258b661c92074c00700120654846803d01fa03a407582c705ca12f425380cd10b52e7e456804311c92e4e2eb85db12051c6e79084431e2d080e13d823505c61c6c10149918fb61c8a4c7c8bd008623f24c6c8a90086233a4c5c8a70086230a42dc8550086216a392c20905c61c6e39187db0e6110ee34483d50ed61a843bf87bd09760fac304419581a20024005806101f600f40008003087618640ca823305ce0bbc844871b10c20934123886710d20a1484a905b04ee058c101872520b21a8c156871910ca060c0b888628e370bbc1738233049e094c1249097132626444c78277050a058c101872520b21a8c1568719131a060c0b8898a8dbb109c30a43e3841e04521e9c0bd0eca06ce3da86dc832b001c004907901a20034001800101f6018c005843b211a21b443081b300c2065415182e505d20f4c38d815702c22e4c10b84f50a2216bc114887b10d208e45cf83e310e6171c43e471b80be03ec0689079211a218443682ed05d20b9405f810b0076218c182828910e6119c06586e70dd61a8435287a50e36060c0c4826710d60afc109887f1fda1a1427a850f0b4621e21e9c0070006000407d80610012002c430800d10da0bb417482e505461864433828507a60584288887b047a0f8c82c820910fa16bc2da866508f221ca1e9c00910ce0bb4172811500120034436861901f60004854830b20460f4c1bc844508aa21da854c05f017e0024006886d060a00d25cfc40d08ce0f543b5876d0d421a8c3de86e90c1a0b5c0654195800e002483c800b10c2186405f805f0002000c0ca8b9f21520a5c0194b9f90c202fc831820f21590656004800b10c2186402f800100062e7c8548033032a0a448558de8a1532e445ca830303d207bc01d886310f20de41bd8df30cce42a25cfd063022a07a40cf8b9ea15b186413b8b9f10d605041338dfa973f18645cf82772157099c4354fed8a7e0edc7f685ad10f242a62a2887ca14f09c4852c22903f5428e2888616a14314b42b65095850a425284fc37b034d0f4e14281a3060a21cc23380cb0dd21a8c3b683d30b5e16dc7f6887c9847308c6128302a13b032c10486e921371f04392509984a641ba845c53b09bd41e601e80fd01d241e405a908aa12f09fc119824f04a609244c78991212b0a94849d0590405424627384dea11f0a5c0f48302a11b0404053508b85d600f407582c7097e127425387cb116e010c47b508981fa03a2843c52d09bd41e6175803d01d60af416384bf094e1f2c83bc8df008622aa837c99520cb10a4054505b9326094c43550018dda0b8c353873697332e645cd83029fdb11f43344a11913602b45084c29985230ac18149a38a66154234dc9a3015a219221dc1b3017e017c0008003087600cc0c88df91bce070c1b3443b836602fc068800900be10ec019803502fa1a6c1b08001000637bc6f48de706e60dec6f68ba106aa1d343a986970d3a1b143898093012205ac1f38219035237ac70ac4f3025d1a6e1b0817d01a200240058001000e067c0d181991fda2e841aa874d0ea21d4c34b869b0d3a1b1436f8713012202f410c825903f6084c105810b1c2a05ac0d481271c162e645cd8379014e0c0c334853310c20b2c31f4e15a00238527f6c0011fd940a681486c4a05b1b7c3d087109feb14a40b5443b836602fc02f8001016a10ec0218033006a05f41b08fed08862ad47084fed86e637fc3bb8e30974314a42908e14973f2e7c5d08302975314a40b64ab58a520d4c3e9cff502d91de6291816c8877118405a81b3017e017c0008033006a05f421d84431c0238ec3bbc5330d6713b426f443b81a2002403180fb00020dcc7148dff1752383c21d81670e1a1a5c35986c5009a024c1be83dd0eee1de470e40ad820210a405647cb820202b23cec5231e211de627983268e1740a437d46c9a04a1d9234ac0bd0c661b843bd87d28ce70f9c81683168aa313ac26f44b78a7a137a1f7c53709bd0f8e1469080870f14dc5d743518f6a1ad216dc535175d096e29e835e8367002c00480d107de096c05f806101f6017c16d81b300860e1c2a8835100021494839835704fe1d343a886970d361b143e880930122086c25b90810d5618bc3f28685091a19ca1a8c009017e03ec02f869506a20d8401a43df87c60f7c25d469580021d343a886970d361b1436f86948aa3110c223800d00be00040018033006a) (ReplayFast.packedGroup 6 0x175435a88ab0db607a40ca889e8d6b08f434488528d370ec424f831b07fe03141a3839f09c61a3434990c8881300fc06f80dd01fe03ec01e86910a22428c06286150b5e22d42e9808f045e22a445b85e7117a1a141e088b30b82226c45d421f800e000c000806300c2002400680eb015a029c07d803d10ce087c0d481e5216a2654434840908b221ea204c0ad01fe03ac004806101f600040018689047a080c34d886b009a0a4c35a83030d321a3c363887d01260a1c2d98409044526560f2812103a2057c49bc4e107dd1a6e11e868901fe080c435829306061a34347887f10fa0ac42eb82870e52421222cc0ff0d2214441818161053a045210fc86701fe03ec01e83990d36087c26390b310fa0a84066421f90ce41641d880ff018a21d422c893710f61a2410f49378a22428c30a85af0ba6179c117887f10ee1a1424482b5078221cc2e0887d11370a1c22f861d10ab19bc32c87e50fce1f5a22cc0c510ea219c434885510f61a24101886b08b22226149885981fe033242ac3b10a220d1c18e90c7025e07a408a815c890700c4437421f843e116426c421f847a1a242418499094a21dc43f85d5056a087c36d886b10a709ec315889a8db703fc14982b90605087e15a823d0d1207a44318195850642ba062c3b101fe127c85e84d8814f03fc05340ad81d602e400680090016018407d8001015a08cc06281951116265449b824f04ae03744fd821f141d0656119824d04a60954460886d10b21b6c47440c5815a0bdc173823301d602e4004800b00c203ec01e8001000e031442a886110a600fc06e80411106223c432819504fe0a141448889110a2204122817103a22276276812c90cb1a142c7889c90ab0be483240c5815a03ac05c800900c2000400180c48db7037410fc2850d120652063c04300822192062c253048e093417b82e7046603ec02f803d1ba2050c8318dd31baa07440d888a910aa229c10f8285212502b607580b9001a0024005806301f6000400380c5015a222c4ca89370f96037c20184250856282c50784670d121b6a056c0c501d602e4004800b01f600f400380ad10c200fc06e80df0082031c441498b85760c0a063c0030002001c056886110a6223c5c58dd1171e2e340898111045e078c14b88950606118416482bb0582031c44e8889110e1b94315808f0d56224c3f2841b093e0c6c1ff85d30cdd23b624c84d8916310841ed439987320462117c3b1093208bc85684d906b2108418545ad892e13621dec693077a16b219ec49907620bb4175847106b213641cf833d1751216e34985ac8733010c020869a845f11bc238830a818b41dc07580b9001a002403080fb00be000400180c510da00fc456822f03ca00cc84482e985920aec16088ec818b02e402f800100060314117cb9f1ba10466438803f1161031684782ed05d641dc07580b9001a0024005806100be00f40008003000e00cc0be8dd1171a418c0d180351baa377c1b083b706e60de42918dd9045e03141be90ad07320d4c25f84a5068e1d3417481470d2e08646e986fb03620462117c00900c203ec0008003035205ac389869d0ea60d4c02090b510cd031615180fb10b6262c1178285018a109c37390990d4208f484ac73105c53f2626d8fc902d542265c58dd1171e42225d4c1cb02bd0ba61be8001000e0ba416690c704b20ce45d48dd70e2a40fc18a498d811e233a117c2ed05d20a8c07d885b13160a1406286e70d421cc41718235047a263484c85110c2a08bc0af508f8172017c0008003212a2e2c5c7908f006543160d8811aa15b0ec486684d8915321a401f88a8a12b2e2c6e88b8f022a07a4844c19f060541de003908c973f042c019498f82ae0584273812e81d700f407582e72111226e3378729a15a0b8a2dbc10b02c103ae2db90c505ca03f407584bd019903ae07e803d01d516de86282cb058e0b0c15e82ed054616dc07e80b9001a0024005806101f600044c7888b10a62274444888711061a1413f8043018a223c37286e7094e0ec435586a10e521cc41718239113209ac213862b0c3e136444a84731135263e86285b701fa02e4006800900c200f40008007212a263c25380ea931f0b2c16382c3057a0bb417482a301f626345cf898f20ee216c342827f018a1b9c350873105c608e484c851102c2109c10990a2a13323e402188b8a12b431416382c3057a16dc0048061007a00040019095094e433a476d09911d9433e07e80eaa19b0cdc1cf50cb873e432629a8592a18f0ec41a3831d025e057a84ac0fb131a41dc42d898b046a4252862c03d2111430e28883470c2a430627785f892231a143448910a17f1aa43c450998d0a237646588c1040623722dbc0fd007a001c2db82e701e212fc05450018d461efa36dc0c70d8b12ec37387db0efd16de07e80a68783116c1e04195a0020312074c7db0e2d02e600680090016018403180fb007a000400180d1032a03a417382ef05f242242db885110c20934123825510ce21a443d8689040602e436d86970d8a024c066845988b211d423d887710e60f0624283c084070a9410145b785f2001c84c42238d12082439186a10e621ef417182230c1103a60ca80d10012001c84680e910a203fc2db82e5019a42f623d847f06150f461b9839e878310141e084bb07a242ee3bf90b98fb61daa3c2c6a70f0a))) (q (q (ReplayFast.packedGroup 6 0x185a062c1e90216263a05cc1e90216055a056c0ad050209f449f40ad92760a2c4b340a9a0021cca053c6c50195018e261868d2195018617684c301dd003600680090016018403180fb007a00040018007017203ac05680ff014e08cc17d80a9018a2184445803f0082220c4478865021a224410f8403097e131c20d84271126226404783c1110e225412288850b6a10ec231840911190316054823301f609341238255018a0654020820311962304474810d11ce10342da8223050e23ac24082ef10b1080e12a8247049a08cc0868203047209e41cc88d3118a240c20685b504460a0c85488a284f3106c429423984aa091c12682331186233c47c88f3081a16d4111828321522282101c3dd011e0e6446788bf11ae10342da843b08c623342c780310bea236c08a85d51d45065612a8247049a08cc07d886710d221ec0868873081a16d411182831155043617786c6818b091c054803d018e22a408c80c5007e023c45688b508361a6a062c0a9018e046412388a904aa093417d823301f621b4433887b0d12080c82d810d10e610342da82230506218c062841b10ea10ec2318482818b0ec4062845910ea0f0443b410d88f62222054c0ff04a609240ca810d13fa023c506841f0151065612980ff20dd043607f9064814f02b407580b9001a0024005806100c603ec01e80010006001c0ca80a710c2222c01f80dd01be0104441888f021a08e4341868f0d22284444c827908ea224213cc693112e2e541828111111a068c2a18bb08473219445382a3043d0436442810d0d061a3c3488a111fda2262086c88511160ec4432810d1122087c20184bf0836109c4498899078208f42da88950876118c4468359073e0c74392421f91220ec422c821f112a0f04449410d91161084086421f876203fc24f821e821b222c1d880ff08f6136424f8893011e221c16082390606078c0868dd08473222c13c829d0542220450890b1060a22320cac0ad01d60034004806101f600f40008003000e029c0ca886d007e037402088ad11ca08e445383088473079407f88c105d208e418186830d1e1a444758fed11d108e617481e505260a7415088eb0d0e237409081d10b0e05e20cac0070006000403180610012003407580ad014e02e40ca82390546010406f80dd01f600f419e8b8f053111d620685ac8733234404788fe8533079414c80ff06060b2415d82c107322444355885311fa237c46788f90bae229c479840d131623dc23a849709b20edc46488ee8d570a6407f81e506060b2415d82c10732244435a83b108b2229c35588d31206241447088ff120210345c9898a8d57023c46883c111a90e6628890a30b8a227c30a85af0b86214c2e988fb11fa237c479868710a90cf606f803f01f600f41cc869b116a229c4598405067a1a0c3478691117622e42d6c5b108ca12ec85d83d4867b0ec422c88b707821a1c34488bb1172170c851423981f600f438c82390547131c4574239913621a411c887110a621d419e887b0bb21db436d88748473226c43481e505461a0c346868f0d221a4c43f887d10f621e424882b10472175c84187e50d561cbc3d182e30b460a2c27a85b710c50a8e44d886903ca0a6407f830305460b2415d887f10d6124446c88ed10f6175c4538873081a21bc4c5887708ea16b24c5c68508b618ac45ec4bb117a19ba476c6850a22428c2e286150b5e170c43985d310fa2156140861f08ca215246cc29901fe079418182c910fe1a1443a88a710e60f0443b8475115d21be2488685076e21bc464c463216d22f6855877c913f0794288861502be048c2fc471981f600f41cc871909a2106c213842110ea21ec43986890782227c43b48af8532216244fc0ff045d1c661d8869b10ea227c43d8689114e21cc1e0887708b21c64455d0a910c5229e14c86c781fe1b1a44fc3b10d22428c2e284590b8621cc43b887d0d0e0f023b6c68d0bea2ed236dc87b0d120ec414c80ff08b221dc1e088730d8f11ec066445981fe1db219ec3b101fe1a4485190c30b8a129410fc30b08fe13620cac0070006000403180610012003407580ad014e03ec01e821f01ba037c020819508b2100c268841b084e108444f86b51136079407f833d11a6240c47f82350d1216d4101822311c209e44c5433d83ca03fc04788d711a21a2411e86db0b6a0f04181843b11aa118c19e88cc8d6b23d444d898c88b30794453845907621b1c429889b01fe1ad446989030d12080c470829305760c0c34685f5120a175c5da46b5811e235c36d86b50d1a236c2fa85d517691ad607f830305920aec46d88c90baa1ad446a876d88ea23b236dc23d0d1209e415082e311b21cc42d986a10e46082222cc1e501fe226c46782350eda116447c86890406237c14983030d1e1b6c47d476d85920aec47e876d11bd229e4618853113f231404788bf11370b044ca48538762127c18d83ff068e138c392c58709bd1b1e1d881e50d22144422c80c50c2a0d1c16482c12181065601f80ff01f600f41cc88a7032a100c25f84c709a2106c2138421116a22e44598689047a16d41e0843b116e118c457840986b242b20cac3b1007e037c06e80fb007a102445c8689047a1a6c45a808f11521b1c0ca868f11761b6e1438724832b03fc0ca84d88d8f11d423d88b7078222ca0cac23d0d12126425288b7117a) (ReplayFast.packedGroup 6 0x442188c31108eb3f7426d42059ff206440be86910d1a2b443498acf03b6284c27c82790d1e2b4c102847518ae32742918649194a0d3c347868d09ba18fc391c4db04b23f6223ac6910d26076c38142058d221a345688693159e076c50984f90e06327a0edc1050d1a1a44568868f15a61a4c567868308ea2ae420883a909ee076c518810b14da16cc143823d0c1a08143de41db83b6151414581890b4a1d7c38b4475820a1a343478ad30d262b3c23a8007003a20f407d81e1075a01bc35d86a10e2e1c8c536810b1462151414581888e471a3423a801f11e2007441e869115a21a3c56985b30e4511d6346869115a21a3c56984cb06020bd423a85b314da042c066803888eb0414348868d15a21a3c56984d106020bec3988971007211b4146810b14da08f43a4807908e91d2607b909c8e630c0426582f501991c8e34684cb06020bd43988079019a25c2102c6a10e460812398c6910d1a2b4420a823d0d1e2b4c1438693159e0eb40f080fb020a1a0c261830105da082439186a10d761b44398806b01420b8c01e80dd01e2276a38cc5371f811c0e27085148db31a4c34884e7028e1452363c78b09b5174626d8fc706a516b637387db0da1166635287a688eb02bc478446382fa00ea042c60d009f0ccc3e187a90e9100ae3468693151e013c53c83a90d222a4427b868f152600ac51385450d06076c2d287a50d421c5c042841f194e16cc534828b05f60bd40c4843b820a085a015c68d010a1a4c54786911522013c53c84f7083e1a3c54982fb05ea00ac2d98a69087629ec2a18c9d042e1a4c348810b0a3510ee346869115220cf446d824301f2013c53c84110d262a3c1d4843b006200bc4aa883303c21c6435e86bf0d461a9436987350f061b6405144598d521c22015c68d067a236c0428693151e107c3478a93194e150c53d802b08771a3419e88db009e29e40098458814f055408840858d1a1a4c54786911522013c53c84f707521a3c549868309960c0417a85af010a289c0ed8545051616943d286a10fb21974236876c810b0214348868f0d26013c28985cb09ce146c2d7868d05f602e4003802b067a236a015c68d0d262a3c3488a91009e29e427b841107521a0c121860d0f7e1a8c05380f90d7a2554015883303c201ba053c68d0d262a3c3488a91009e29e427b84110d1e2a4c3418599014e150c419802f14f50cf6268830105f602aa042c68d0d262a3c3478a93083e1a44548804f14f213dc64e854314f6151451385af0822134418082fb005e00c44198955014e090c05588da809f1354363800709a2013c1a384f50d1a1a4c547808514f60e943478a930a8611a43488a910d060bec17a836b0eae1d6435086a50f4a1f7c2d282d903b6077c32e8a27140616bc2d9843a809f107c3468693151e1a3c549808514f6150c58c83a508d21b1c003869115221a0c17f82fb0672327427c8a0302be13cc097836b08c61d5c350877f0f4a12ec027883303c21682027c68d09aa0c0417f807500a2013c19e4085860a1a343498a8f010a280c36380070d1e2a4c268830105f616b42a28475144d16b6347868d15261a445488a7f0b62107c2e88ca6810b021420f85ad194e1b6e18285d18d221a3c2e445ad8d1a1a44548868f152616c41828a7e88c71b1c003868d0d222a44268830105f6105423140a78d1e1a34549828d08da1a4c54783ad03c203ec3488a910d060c0430687bd0f7e1a8435186e70d7a1e04064806b0976036401e8061137902163468693151e1a3c5498545144e1d3c36380070d222a4434184d106020bec1828a7f0b621034232808509ea18343de86a10ed60f5405788db00f616b2042c68f0d1a2a4c1828a7f08ca1a44548840d0b621a4c54786c7000e1514513802f10660eb407d868309aa134418082ff05f60d1c0b0815f021613cc0978a690ba20a1c0e68b7d006225540428c0500c2029c06c89bc8d8f107c346869115221a4c547868f15260bfc17d86c709ea13e450186db168205842a28543144e29ec085830514d217442d98b448db71a343498a8f0d222a4436384f914060074419801f11b61c0c36d868d0d262a3c1d686911522105407c84cb06020bd403786bd0d7e1a8c35286d30e6a1e0c05186d90edb03344aa46d98d1e1a34549868309860c04176846d051a12ec17180e101da26f2363c74f0db21b1a3a7c68d0d222a44268830105f6090c38184628d8f1a343488a9114fe10343478a930b621a4c54786c70a8629ec2a28a270d0618343df86a30d7a00bc41981e10e3300bc41986b581f61ad2363c41f0d8d1c0e12082431406007c46d46db83be0784501801d10651b6620f868d0d262a3c3478a93060a29ec2a186c796820d1464e46c583c21ad61d6806e8d57111c640469b83c20eb42d245f5850e19722d6c03112a91666146846d0c1a19742cbc7bd09071f6c3ec4475805e20cc0088463815e236a22cc02f106510ee2018a68883f1a4c29584098d1e412a201c10b042d0f0635486d887332ed42fe8bac867b29f424989bc85d3166426e8596854704d450f42998a421c3c3a7816b0a920d52141c6930d222b2c2a18af884f31a4c347852b0ad108e6347868d0a6618fa119c6910d1a13a42f842239faa1d9210fd00f023d080e381903f062d06560b5870f0d321e3c29484da821b05f47e440eb8a1a)) (q (ReplayFast.packedGroup 6 0x1a4458580150d060f7c56183a909ee104436d8007010a0ccc16e824104861d1c51189130f82006435e806f109d1b6e00a868f0d1a1a4458584f7175a0c0426882fb015e2cfc303c60712250f7e346868f0e6629c44c486911616005418084d105f60f7c05789130db600e441e8a2309f22eb459f860781362f421f5c3050b910f7e347868d0d222c2c1ef82410486288c00f891287bf0cec00385af0d1e1a343488b0b002a1a0c26884c30c0e244c20a83df09f2288c00e884f03c20eb43b686090ba60fdc57b83eb15a60c14573807b17561d245d243eb81ee11ac03786c30d7e1cec3d487890daa12ec1f580a28edb00541d681e101ee1db21efc68f0d1a1a4458586071226105419d800701ee16bc00a868309a2130c5d68c930c1a01ec3df87c515ce1f043c383050f021b5c56980a3074a11ac1ef87bd87f22bda303c33b000e03dc2d7868f0d1a1a4458580150d06006c00f884f144607841d684f9192631b43a486070edb1efc3e086bd00dd1d26347868d09a2130c2e983e50e870fdc57b4085875213dc20880848e671a4434781fd0b951c5e27184de8dfb142426f46ed82fe3072369c46d10a61b4c32e46e786760c1a351c68f0d1a1d243518af68da71f84353c7870dd91a8e0468bd88d2f1a5c4c18969016e24ca34bc69713a202cc55646a183520ba234ed07b0b491a6600a86910d1a2acc27c8a088d2f02d405889ee8b2f099c0b64183816a3032033c28d08da19642cb8608802b1a3c346869316121a44583833d121a03e420a824300ce29bc00a873103050a6607c846d00f2214a00ac6930d1a0cf4486818713e6022c579801509a2130c2d683fa80cf1a343498015067a24342d681f500ce0a64015439987322eca2d6c6910d1a13c411685f2865703e43de42a38d221a342f942998d1a1a443498b0709a2130c5ec83fb0ed90a2e17180a30e66076e3e086d2830f130c18082ed01d9060e4c2846d00f2214c2d680a0826f1ccc17140158d1a1a4c19e890d002a1a3c5848691160e132c18082f500ce29bc2d98137176601e40668984826f0cf400a868d0d26243403386910d1e172a033c6930d1a130c18082ed03ea00ac076808913e5005600a8067026713ac1f740a987360ba2033cbc31792019c5a7868d0d260bfc17d839b09d60c8c19c833b17a2057c5948139143d019e349868d05fe0bb401e81b103a2298a00acbc30d261a3417f82ed00ce2d3c00a81d110d22f2200ac68d0d221a4c583833d121a090c20a80f90d1e2c2434184d10996005400380a30dae1a9c3e280a909ea18342d785b107b62b92054c68d0d221a4c583833d121a090c20a80f9002a001c05186d30d461e0436886a10e2e1b9c26182ed0602019c07889f3169e2f2c5e182ff05f62f44054815905462f02054c1630d1a1a443498b07067a243420a80f90d1e2c243418105032228fc1458183030e076409b81db109a287c062801d005a2afc4c2832b08da032406c84ba802b1a3434984c305da0c0403380f113e62d3c5e58bc3067a135417f8075002a04cc42681a90082138481d406797862f2c19e806703520a640e480a8853300f434686910d262c1c19e890d0486105407c800700e2028c426802100461b4c09883290d46046c35e870100d21a741d18743062902a65e481a917862f2c349868d0d1e2c24348801509c2145481d813106fa046c2c886fb0dfa147429585350a661a5c34c8bd5179a2f7438682990c4a05ba033cbc30d1a1a443498b07067a2434121841501f21a3c584868314c6019c00a813309ea2f240d781ab09c2164c295853317aa2f74324864f0c1a02a41714067807a1a343488693160e0cf44868243082a03e400380710146213436981d50d461af403341338266064408a81f702e504ce5948bc30d261a3417f82fb02ae2f040998a1e90d306c453140638d261a3426a806305d1219e3498691206d219607c80a500de218e36987c10d79005626a84d105fe0bec0af834700291c9e3f3872690c31e1c36b48558d261a3427681cd0b25214e14680ca8beb16cc2fa483d85fe0bec2db474f89f21d3a419c4bb0da61f043c046a58d4a1afa3d1c7a30ddf1f9c37747d98e7a0c523dec0a50b5a032a3d9c7cd0f651e2e0a2811284f331c464a83e51951076e349868f0d1a076c13c8b088edb176457947498d221a3c3468b0b0bb22bda13cc5471489076e349868d03b5005634986910a361a34583890d143e2afc27e8015167d076e2a18549147d03163a4878b0d1a1a4c347869115a21344261830105da031428a84e509c6172c0fa833d005623c407683f913b62b1c04485d917b103160ed82790d1a1a4c567868f15a61db42a28a310e921e2c17a82ff034e1a4426a84cb06020bec2e580cd03ea00d4183834500ea055c0e080c48f17076c346868f15a61a4456884d109960bec17a8217067a0f6c53688f1158a16cc802476d84f2076c60f800517611dae1a283068ebf1a4c34884e7029a1452354c6a90d851d3e0088b3e8e931a443468ad10d262b3c3a48a1309f20bd426584c306020bb419e8bad019a2ff45e880ed11e200d404d89db0e9e2cfa3a4c1db05fe1a343488ad10d262b3c261830105f60bb40b08749157213dc5fe833d17a203b401189db0e9f01c40688b788e930bd42658301003a033401a4205803a00da0edc1db040a) (ReplayFast.packedGroup 6 0xa0e348868f09b61e343c987cd0ef61cf437d8753023e046c1aa904f06c20a0c57f46db8996130c22982f505da09dc36d8c9117ea18841338fd68db716d436d852909d213b47eb826717ca302426d878d0f9a1bec08f822517791b6e2758c0d0a5213843848fe90db61cce2218c9a8db714a436d836106a91c26294810c82cb132c261845305ea0bb413b81a902ca31946278be90c42111c26e86930d1a0ba41be8fe920991026347868d15322a7430e8a9a82cb10240d486930d1a0ba41be84eb09d205946488bf5191a319c3118c808d9f14a42e8416589c213ac0d486930d1a0ba41be85b502ca1b6c29486ce8db7135426883071fd600da0b2c1a90d261a34174837d0996130c22982f505da09dc0be816506c21ccc0d486930d1a1c24174416585ea05f40d486930d1a0ba41be84eb0996130c22982ed04ee059436d8c9118f614a40b6870d060e1f3419487d882cb0bd417f81a703521a4c34682e906fa13ac0b28ff909b61e343c987cd0ef61cf43a9874304ce2fd46008c0506ae192431580188e8731ec81a83148e672ad436d8c908e130df40b284db0f261dec3a983531922099c5fa46db8c423ffa36bc1b11f911b3e1b085d08d8b1b0c40a804510591b0e0208043134d1b0622385251fe11afe5668ac90a8a28ba303c4db1fba0c52204c4dd0d2610222dac4dd09aa130c2d184eb073d168e349868d05fe0bb417485910a3713b40e844718d0a1b3c3f387e50ce1104607b807b047e02921efc01303b221921e8ca4914ca295a0b4cfc502d10ede1508666874b0edc23884d887331a2c2d142038b8e11e433241df8d1e09442e18612815f0a3432d40858836127c1d884d8809f03dc14480ca803f080c08e4019809e007c00c868f0d1a1a44585830109a20bec1cc8bb3068a02bc48983a515ce16d453881f5030e2a4c5c4808913ed013e00f868f0d1a0c0426884cb05f60bd41cc8345015e244c1d283df15cd007e027803d0d1e1a343488b0b002a0c0426a84d109960bd40ef83a515ce10341e884f709f22b0c5118347003a007c0038085109e244c07d83ad00da090c35f87a90daa02941efc07b019a26221e8cbad0d1a1a3c1d28ae70032327c1e68c92874b006426884cb07b5077e0ef8399803213442659014866307040bd41df8d1a1a3c3488b0b002a0cc427c8a230676006418084d109960bd419e83db03be03344898ae700f62622198c33b167e1a3c346830109a20bec5d680af0c0d0906349869109ca404a02fc241027d013e02780190d1e1a3418084d509a2132c17f805f109e01d419d901480bf017c0038015075a078407d804f061a1a3c3468691161601bc361873b0e960e6456184f708220cc21ccc33b009d017e027868f0d1a0c0426882fb015e244c1d28ac300be2c940088a230672077e00c868f0d1a1a4458582ff05f60e642d6815e80bf1a3c34683a515860c0417d84d1015e244c02f804f0d222c2c00a87310672077c1ef43a58d1a1a3c18082fb09a202bc48986911616080400a404f8d1e1a3418084c305da013c07889f687430dcc01a404f8d1e1a3439884d505fe0c040278075109e1a44585801509a2130c17d80af12260804561834707420044511850903be2d345d2803f0082299c56f903b073e161c5cd87190db240821d0c04f0d1a1a3c26a82ff060201d4427873109a200543488b0b05f602bc489820115860d1c3498b21164a00fc02081df14ce2b7c2c68514840310541d681e101f613dc009806f06661b0c39d874a809f1a3c34686911616005418084d109860bb4003804f09ee13e45618a23010a007c00e8913109e03e41218415075a01bc35f87a90daa028c07889f701161ef20efc0190d1e1a3417d82f5131201ec03c8ae714e20c1410b810b0075013e0278345009e021400a868f0d1a1a0c26a84c303be168c1d083a515be0f4456941df809e006464f8085000e1a3c346869116160bec17a87a70f5a1ea439d870903be244c00f8a23048204fc0828bad042e080453841df8daa1f0c58b8c6d0d1e1a343488b0b0d0613442618243082a182c05185d307da1d0a042c0150d1e1a340ef81e114460074427404f8d1e1a3456180070602130c17680f113ee0cf44898085009e2f42042c68d0d1e0cf44898ac3000e1a4c348851b02aa1b14347868d0d222c2c1218019002a1a0c17d82f5042e29c436080848d8b1a34347833d1226130c176830101e227dc5618007009e2f02360c68f0d1a130c176830101e227dc1008b89009f1a3c34686911616104400a84f707521a0c26884c30486022c57b83ff0ba6013c30546a386e60c1a19fc7870d81006e0f083ad00d5006600c86a30db6001c27a868f0d1a0054341833f1226006c42780fb03c20eb403786c10f0e1eac2d1433f8d46001c00c84f50b5e1a3c34686911616005434180f90486105430687bf0f821af419f86c5109d0cfe347868d0d222c2c20a82430d46001c07c85af003213d4341860d0f8a1e1c36b80a30db60cfc349830109a2130c1768071003a03c428a89f709c6022c3a146db90ce0062351c6db00320ce4347868d0d220c0417d84d1015e244c00c84c307f2172c39986a303ea2a4a399c6910d1a138c2f846db8d220bec00c869305fe146c28984e71ff2055a00cc2f509960c04066801887bf1d3c51140198d1a1a3c4c480f70b5e)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec00d469b8d161a6a031c02b00c502e612680b880eb040c03a40ed81fa03b2440c52906a902ae08080aa8cd31a3c33446178d22185a30ac6910c29184e34886128c231a4430840ef81fa03ba340c68d0d01199e34786668ccb1a3c332487b8bb6312a38cc4ed0e311c163e0870490df191c321486d86ca0d8c5cb873985c612ec85f873890d317841e4866b085a1f52429c44306ad1cbe39782e2908b0b8c39d8738906304d43c647e789d60e6c19347e580e200da3eac5330c891f4603880568f6f1494293851f1efd1d9e1f287668e431f9c390478f991a0f946404767888240ba3a7c3e71fbd1d0e01586910d1a13442618fce8b6b14ec2da470f8a62065c0bc46fb9fca0d5a35bc1351845102620482830d1e1a3437d46278ef61ada2edc02b07dd175e1f683188b6b1a3c346887a8b4711141e44451936e010441843018bfa177a11cc7a10f6d060e3d087d0805713ac276802a819b033463041678262417a078cc7b0bb632c2015c4e90055018617a82ed206609da015c4d109860fdc0158c7700c203c20b2cfcb20a903c60b28c4318c206c417f82ed007a074426e84e10b4632841be81670d261a4452a8a57063213e481c4061805631dc0b3802b18ee134426183f700c22204658816509ba03c42c6818307061f9464641838996130c228886e81e32f640b2803d09860c0417680f1134a03446044061910232c464c84d109860fdc0b2803d09ba1a4c346830109aa132c0d4817705d20e7c228806118120d74222802f13ce00fc42240cd98a60f94625402b82ca00f401584dd0b460df426884c307ee1a3c34682fb05da08c4066863d085a40cc6179031187503363b38165007a13742d1837d0602132c17a82390c4e03343a18a810e7a25440c18a7284730bfc1768165007a07441e8876709c21a4412c82391ff216d40d885d718ae21b462e45b589a2132c1ed869105fe0bec17a82ed187a30ec620878f173108e617f82ed02ca00f40e883d109ba168c1be85b509c21a4c348868f05f6056411c856b0e1e28945418a87150a27fc2a284f919391c3e0b2870f0e9e0c647ed870c8e9f22242eb8c2b181e30fc293817f02d9175e0d88225179108e626e86930d1e0bfc17a900d034d00ae3a7858d09c2220411c84d109860fdc17d82ed04621d9c26e90170bae05e40fd810b0055175e349868f0996130c0b8845104b6175c5128a83150e2a042a286ab1959175e26184cb08a21a3444485d70d562bba3a7c4dd047206440bb474391121c3c4348225179e188c5de470f985e08945e542398986137426582fb05da221c0d4858d047205e413a845104b608c426182ff05f613840ac84d107ee1d9c0b2870f187a2f44642822518da0e0c3a1470f8d221f54429874f0baf130c26584510d2222242eb86ab15d508e617f82fb05da221c27081590b1a134426183f702e208e4118802a8bb70f9464d402b8c4e096c2ed802b194a326c6068c91088622122edc8890d561cf438785db110631b2444cc45044a2f72443c36709ba05dc2618165007a1a4c34684d505d20e7c26e84c3099611441ae8031005e0e820b2c4ed09d60592355c8870d562fe2443c44508822fd2442c6930d222a2c54484f91401220e348868d002a2c0427c8a1a8c43132c261845280571884141868f0056188430f8a8c8f4f1a4c347801515f6187c553416582ca1e9c440c68d09ba1a3c43dc2750c7d21b62fe8a848f4f059443687a690e710b41e448719692000c611486f8d1e1a3456b8ad90c3a2b5239ec68f0d1a1cf41418aa50c3a2a8a436c18709ba07240bb817b00aa07dc26884cb0d1e1a442e583db005e0c2a434cc3b0c462f92433cbfd190a2136292844706ad1e9e2748b69109a2e045ba83e516be2e1434986910d1a132c26184e116f22d5c228844515de2ba457585d70f4d1cf6347868d0e7a2a82426c4d109860ffa3e7cfd30f9d1d4e0b3875318ed059e387884c82cb05940b384ed05fe0bb417d82f5206630a20b3c4e909da059a429c6930d222bc42eb8a828f1f0f342fe8ae08ecf1c3c3a9cc6b07d22f2a387c3e507da2f3a0b3c16510a61a3426e868f0c7a10b431f82590d2613ac8198c43185e1c3c1cb8c3b05d20f940d483c90ece1e84388816f02ce148c0be8fbe8e1f1a3426e868f0c7e40cc31e842d04b230cc29484db0a521a4c34687930f1e1dec3da87530e1e0d5c0b786a186fa1a82429c16520662d7a36dc6930d221a3c36d484da0a6326231ac6350eba0f2241ec4f909f62942416cb2f00022e623b4c70107ce1da23eac6910d1a005457a84f9142d1e5622283e707911c5638a86350e5a1f520b2c16509ba1e541cb87e58c4e0d7a3ecc3e50f7f1e441e447698ef61da41e447bd8a4e3f5a3d3c4f909ee007a3cac4dd0b460df42758b69170a13a45c08b570c462dd23c6d00f02391db610c821e8e9f27fc27c8a848bb3187c30e904687a31a4434683d10bb2175c2ea8a468bb31a3434883d10056176452c474b86fa0d5a3a4c5d70baa1d0e820811e8e7b2bb430f8aee8e131e5426d46db960a287427e8abc8c431a3c0158a750c3a29da141c62b0c4a00620b2c4cb09860bd4176827708a6059436d8c65189e2fa4310844705051bee2048add0c3e2b6a141c4dd0d261a3c17f82fb05ea0bb427084ed09d213ac62b8c2918c2312c141900718b5) (ReplayFast.packedGroup 6 0x874437889312020ba433c867b01da0172437c3e51fc633b40008dd6886f0f94456442f87d2237210ecfd11faa40943c9905d1f86042426d85ff20ae14cc4a8830706c20d4c440842d086e10bc437817d030204440988d7916aa35fc5a883e5062e0dfc196821d023925461948d79127f0f9418b49118a660df42c4835306ae0d84216830b0c8a18f412c829508f205b4334817d0b8e0452486c3b306451ca63948670920b09340af43219fa2136c812901d06a60f141be83dd06411f362218fd109b6409480e87cc92030ef40f781eb0221085610a811291b7236c3aa48ff997600046aa48fd800a387a46ac1a902dd0e361c688d491f7053401348f78496184a084c77702110ab61c1813b855a0c52084c10911f6268c09d8f0111fa0ca482e8fc31fa240941a784e1060e3c641b0832f06a6340c47b8e5f06fa08948088fe291fb136c82b813b062e0fb472f48fb821204ec77248f987ba0c5a47bcd8911a2397a479cd07000237d237bccfb0002379a084c8cd0211175e0028cb28213268c0bf813b1fa23f540b581a90d8e1bdc82e8fc309b6415c47880030362042469c8db31f3a01c402c837d0bae3a32478c0051c0123be19c830691db41b436348d39fa2409446948eb8d920f1a474c3cd07891f0622187c091cf1b241ab48e5868a0c2209dc77702752386221901a91bf0f2c1e348dd844a025a2a7c54f0a96060432c48db8d3e05aa46cc33b0611235e121873891ab0cd419148d3846a0d4a468c1b1119f089408f47b98dea0b8a09dc8cd02751b4e11c86d2844315343dc421d8442087439c48cd89c20d3a465c47510da232618488c58796227a461c475062d230619c8308917f0c24183841908ee13623d4c7a91dc104ee29f813b03a522ee09c905e916b0ca43edc3cb061104ee3ed905d1f863f447ea86c70dee14cc26d901d0f123f6c30c88b50f3e137c27588ad027522d682e8fc31fa23f5436386f70212268c4344109826a05fc804810902da08640fe825903f504ee74d8bef17d604d40bf9009021205ac09d816c8fb722d43ed84db203a22ea456c8ad062d22d626d8ff31fa23f5480e88b511771e7c45ccea1116f00146ee48b587ba15541be839b06ae110c7508d7f02fe177e0d8816a8bbb177c2ee868505621d2c33848b3865e0c5a437c16d0aa6096443748ad8652224e44983088bff40747f984430bfe2202455c17d114e04c408848a9820600ca453c3610a8e0c1c1948500914717f42de48a18002378244fc54d09b5226e1c18fe706a52266183830b0652225e1e58317112b40ac1e2489387960f12448c4431fe1223e29986450c8619ec3308302911b08540a1811291170df42e843bb877601d2444c3ad20f9221e1bc830a90db0ca418b486987ca0fa472d47db87ca0fa473f47cd8f3e0d5c1ee837d064d1f262218323064a0df41ee87c186ae1b243cf47b588861e7c36488808f63073409541d7835204ba0e9c1d303ad1ebe2fe905d0f431ecc2ef41d383a6136c80e8ff320ba3f6c29987af0f620f1426d901d0f3e3f443c983cb0f42084c2e786470e56154a3d8c79f06c20c2c26f83cb09d60f0c753834b09fd1ebe26d901d1fe60f944d18ea70c03110c30047a19d620f346e9474b8f0a1fba395c17d022918061aa85ff878e15461b083cb0615074e26d901d03a63a5c3cf83e91cad153680e83c489ff0c4c156c35304d70ca411ac361060d074e0e981d789b640740eb879f1d5d075e29983e50aa23d0a0e9c61902fe1e8482e84db1fa21b1c7ed87890f663fcc80e8fd50f261bdc0b5816d20ea0ab42ff879f1d5a2f840e9813b02120f247538319062e0d2c27d854e82770ab411a827b0e5609ac2fe84b10e5e04ec0eb84fe83a709640d486190e96074c33585dc83a71e7c2fe86010e561804084800503a60f2421b854c8e5709ec135872b2136001410345ff87ca0fa43d483dd0bfd1e860bf905d09b63f443d9901d1faa05b412c87a110d11d2e29984eb0faa166c216874a8f430f943d087a9800a37f23d0c3e907ba136c7f985ff89d61e822a6c5ff09f20a042a647a1864e391c1be88528f3f110c1e4479987060c623c3c0051c091dee2d0873b8b321dfa369c5e1079219ac21686448bff41d427c85ff10da153a1efc3ab07bd019e343806681ef03dc369411981ee4202063c0c7023103362ed80cc8823103c20840af8d0e02ba2fac6890be903ae34880ea8e5b1a44851460d8d121832305c6890c15032607b80c8819703dc065466f8d0a19ba338c6850ce119b6342866c80d303ec03446098d12182232bc6870cad01be07d806e80d703ec03545a58d161692052c0f90149028607c80a0813f03e404f40a381f2028a32cc6870cb11976343865c8cab1a1c32a465b8d0e196a2d0c68b0b411c7e39d871e8deb1e1c37a46e38e5a1b8a366c72d0d991b863bd86e08d971dec36546b18ef61ac23acc7a90eb11dc63e087708e8f1f043a347578fb61d5a3cbc7a10f611b7e3d086de8f271ed43cf44178f9a105a3c4c7cd0f311e0e3e487ae8f031f243cb44db8f26136a25dc78909751dfe3c184ba8efb1e0425d47758efe12ea39bc77d0975105e3ba841685c71cdc17147358e6a0b8a442c69300561a342c840e381ea038a072c0f501c901b607d806c81cf03d407342038d1e080a36ec6910db90ede34783b68037)) (q (ReplayFast.packedGroup 6 0x3c429080cd04f213d426a84d1046a0d1c50b80cd01e214841b085db18ba31cc347868d1fa241747ea90251fb60ab45be8071006e05f44c3816d0d4226146574235819a285c0788521046a09e62ed8c5d00561a4c3468fd10ba23f54812837d11aa16442998cae81e3285c18782790bb6107c62d8529118631c2066c41f019a31c407883eb04f3107c01586910d1a0f742f8827887d7107c64a86910d1e0fac44c40f1883e033450b85db18b614a418483cb083e32543a184db04f21532066c30f01e221ec2ed86910d1e314c3a185c9019a225a078c743142e03c4348868f0b920f2c0bf85211ff230546108c1b0f4f0f9444f43138a8e1e9a078c68f142e148418786930d1a3f4482e89951faa40947ed816b02da1a840d48259085a0ba4320837d18f60c4c3a180f0942f0c3c50b841f1912176c627852320ba3f6c633878f062d285e633830f142e23e601586910d1a23e42f84a178bb6313c20f8c890a4611d2188c5d50621237e46f887a854700ac1514a1383220442508c02b069d237e294868f0d1a1c2426d869f1fe605bc4c2835691a70d843734725856e19c21d4c41f05fe0bec17a82ed195a308c0bf8c64861f0c3c194802b06461c94015830f06520c8c1be83a90d261a342c9851d0a66234c64844fb8ba619ba187c4fb085a1a3c3468a1107520ca420f8cad1922237c18483cb060e0d8463d8c9b2006174480c830f07892846299863c941f051401344fb883e13ec644841f0bb6316c7fe903489f70ea446f8329046a13ea503c70909b61a7c7f986a091bf00ac29085231922422c62744fb9fe20ca446f43a9865218641d4801509f6147c503861d04d6283c1848a11200640641e58a1307ba0f0c7f88c809427005401586930d221a3457485d50be20f1c64c4a118c321882507c6930d22188457c4a0d819225f2505c7ef2105281e1d484fb0a3e0ca4183836120c21b1a27dc41f1912149438484db0d3e3fcc2ed8c5b206a0d8446a43a987520ca427d85db083e281c62d82350a4a282626d8ff30e121a7c46a4a0789ee15143248a070c3a261c30c841f0d22132c26182ff05ea3fe40d3844d1479281e20f86910d1a0bfc17a8a43034e3fe44c3c99518b913ee1d4852509ee1864194802b0d221a3c26584c309f6261c5038547089a2bfc22087091fa21a7c81288d507de314a46ac5250d261a341a9888106fa0a0c46a82e8940f13dc50483a8930f1a4434784f51482281c4c34a098c32107c348868f0996130c64a844d08822bfa4c3c41f130e265462d4a078a4a08d4476c8ed0aa5265629287091fa21a7c81289950d41261e17f82fb03222822350c6930d1a05ac350835688730df417444078f061b1a1d4c41f1912147c58a84f70752186419486910d1a1a0c26584c314161514326864f0a86281c52180c520060c24640844d20320f2c0188b01130e111421c80c9078a41fc20387749417107c644851f09ee0ca427a84fb20061b1c3cb906d06120f2c2dc8c8b060e0d842a98ff9083e322417f82fb183205640bf8719189d281e20f8c890a3e187446fcc812006406446f830891b704d408d46db967e00045d644fb86521a4434786db09f613dc51048838a52236c1a94699940e1a64141888294131c640ac4a078d261a443478a09050618745578ab109f2281a504c68f0f4e282427c8a190c3e2812504c6910d1e280e57f861f1551280626884c307f527fe17a82ed04ed27f629584de8f1f1e3c633498b931616824fdc89506311c5638a816e8e23060c38849f38a62065c0bb4969955a25a455549db89061dd211cc2390bc126f60008bb8936f11041e449a588821efa11cc23920052656141816c931f41743c48502931b41141a9498b8b321fb24c2c42d04b219024b8c145025525a630e8ff692ab14bc1ba835a8497092c30a431f8842106418f49518652145a488c4832129237671980011a71232e6e4800119c1229e0d8810c8b7f0c2c1e585be9127138426f472b8e5605b20e9c145022106562758322827704240ca813b0219065608481d3027606547e88fd502d605f4088814702aa21b668980011c010656084853303a604ec29f819502fa044408a8131049a3f4426d905d1faa409482b878902de09644d1886d055a0d3c01584ed12223d5c61b8d95114e220421686430c8a0a6c2c5867b00b201cc181486d8a661acc7a045dd97f22fdc1814195827606522ddc5fd0a05059e2fe85ba821b059c08641d383a604ec2ee43b9920207bc18383b910b517760b38109021b043408841d3919a14fc3bb81d28a9f109405544ff9fa2136c8129057055910ce0aa811286ff08e437f421d87ca232a09dc8cd134608740d486191fa2136c81290570d96224c1568777027613fc1be838106fe21b418b8329060e0d8421985dd065e153c7f18cde8bbb3a342a7c22500ba033c04b44339fa24094440905d0f661e4c6d98d7d16e62dbc19684330bba1e142fe84f70fc2153a436c86d062d04ee7e8902509b6415c15681a907da04ec1be8d6d1fc6337c0008dc6915b05f40b648939fa23f548128533021206a429f87771e8206c46d084df1c3e24440008fe31a5921be0be811090db3d5c6ca832f1fc6344a10ec53f0eee08740e946798f6a1e7c1b08763060e3f6c436421d821206ac0d881a90a7e3f4426d8fd5204a40742ff834f1222) (ReplayFast.packedGroup 6 0x32400d86a50dd500c620a824301f20f4406280150032018c29086830112022c018802f081207841d6801b0d7a1a9480080e104721822070c6530ca21cd4070877e8813105412183d10032018c290868d108e2034146846d0192280437485d32002182420485b1113d00c626583d1002a00642a280a90d1a13444a0828d08da032435387e10cb216bc2d883db147100b61e880c5002a00642a280610d221a3c3468031005a267c45288270116080451d8a2d06360c142e48a3700ae28e402085b116f9019e26582f510b2006426584c3089e145403385b10812018c1e880c50a420184015868d0f92110c1828ae28a2b018c1e8852100c200ac26884c30ba60fec193837d081214061f487c080cf132c261844f003202a4031868d00ce110c204406793062424121841500cd10260548a1119350f4620f80a9142232b2062c6b701890c4e0be86930d1e3f3435f40a9815209040304283835205fe09c811a815302a4031852502fe314c220831282ff018c29286ab00c600ac349868d0a6e40f42c840a98152018c0bf8163085a0a0c223830f0a4a18647e8905d1faa40943c4816d13fe1a64098850107a2151c46a43d1883e30020bfc6190996130c22980630a4a3fc40318525083e05fc64a831380c601840158fd109b6409480e835706fa407c193417f8a4a05fc5038259062505fe7e880cd88923f540b685490c6502a6054837d00c200ac191833b0db502a6433902500c614947e8406180c6176c066806118ae14a47f48693015206a434680cd00c20ba41be817f10ce3292054c0cd00c2018c2ed8c570a523f2c03180cd0bb6018462b852902fe3294204816e80c302a401586930d221a3428a813107a206a4030837d0b22147482f444d84ce05ba1e8c6930d1a10e4030c06100c605fc349802b0d22144c19483d10a5231ec60683150e7e4094399835680c3018c054817f0d2600ac348851306520f4426584c308a6113439f85290bb60184347868d0b5a099c22389688b5b0c545f8444d80c605fc349802b0d22144c19483d10a524094355835687a3176c20f887b18b631945f483150a42111c37d417fa06602a20abc003184902a63488693005605fc28a82ff05f60bd4176815702fe135426180a9073e0bfc17d82f505da1d7c36c88550a6621c42ed84d5098602a41cf88550a6627fc31084d109860fe43a187530e7905fe05480cd187a05fc06684d509860e7c42a8533194a018c2ed8c57039a0df42048ab506c20f42204c26717f90f46015812b09aa13441838347003a061c02a40a9819a02a461e83d1081214cc4424409819a176c652862113fe10221e8c0cd18da018c349868d07060ba40e68b78854706a4441417f819a05f42ed8c570dda074c36d40a981521a44349802b0a2a0bb417d82f505fe055e0ab81551059055e349802b0d22144c28a82ff05f60d140ab40a98d2600ac3488513065214542ed80630d1a1d7c36c82e9110a14cc0d481cd024214742f980a910f609e45b240a98bb6107c03183d1075202a4151817f18e22dec1c188b118010a8e0318c1505461d9c60d43d18bb60bd417f841f034e018c22683d116420e0c59b444d883e1a4c347868d110628cc51b8a350a8617621e8c06300060a8e60a838316b5007e1f68225003d087e4cb8a1500822072054c41f112d018e03180a9019a32143af8b3b0db2000c60c40a98152090464240a9805602a41878063025604c420f8c890e32313c29186c70f02140c10f85ad1919087e64086910d1e17f464585c90796227c1f48bcc815300ac26f85870aaa28042d680638152087c031839b14021552054c21f0152018c1cd88850a3a06a4619802b0d221a343b685f2843f02a40d48c3300561a4c3488c67019a321428a851302620ca408d870120ae0c5c47c878e8153107c644802b0d261a4434680a90bb6319c0668c4f190a148c289832905d20df430340a980c61a4c34680a880c726145b685db189e30cc0d882ff05da0744349868d00c60ba4648841f1912148c01586930d22132c261844d130e087c10c82a3191a0f4418d8513190a20f482f49878d261a3c00a8a610c3a296a10fc523043d261629985db05fe0bb40e8802b0d261a342c948df955602c44c047cf8c921f3c31948b1888e099c82446bf8d261a3c35f45d98bb232b2455d0010ef91bb620f86ed1939225e654817f1841222e067886f8352017235bc0150a860062350c0d1017a425c04b43eb938e26d4046886a846b18744e8410d86e60d6a078c1a7006503361878a17019a03c411a83eb111604341b086a084f30e0c303410d8d1a00ac34985910a660ba40d485210bb604342a98b6504f22e122a9c38313190436346802b0d26164429982e9035214842ed84f5039a154c13c8c4505fe0bec17a82ed021a1adc82f455385fe0bec17a82ed18ca30a43248fd120be1e4c0988c1310de154a445c3eb142e03c429080cd061e0df4350836113191a8626585d1861622c418343eb81e2285c27a84d509a2130c43d85d106c20c1c1a386a106fa0e7c1f5807118f600dc0be89948d4321ec290802b0d261a342c8853318f641744ca878902fe22ac60a45d190f6285c078852100561a4c34685d10b2214cc5048c7a8ba3285c078852111150fae01586930d1a14cc2c981a911bd09e67e88ff11faa0a0c0b74235942e))) (q (q (ReplayFast.packedGroup 6 0x1a1407984d705fa101417188450fe21f1c84185d3107a2a9c42d84f50c362aa42858a950756104c39c461b81fe258426682f30c32199c555846d0c3603f44e484950202238c08188350d0a03cc2ea841515421e1430683ab0746192454a831115320c6c637483d81e621143d6810111c6040c41a84d305f20eb438c873909ea105430a8aa8880b03f44e48495056e04044718103106a1a1426982f901e608fc11b82430476281453a8aa914d620ec55383ad107a18543ff85d30bd62a7c8418aa1080a1d2a41ec4f50a220e6454a87ab08261e1241dc4d705fa143442d47b980da1a9439a40e7811208dc3dc80e6905b03f407f862b0c3e061a415c0fd01fe1874015c02b139d0e4e1b9810d06ba0e4c1178306904f0f9447440f185fa0bcc07f810301e120761368178881b10342d88608903723343404813894603b2406c53d06b51ffe12885c50c2d1fee1eb83d904651f4e1b8835c8f1f14dc3c747c98a5a19123dac5a3088a0f4a398c52d0cbe190a280c1a30e620dec2b685010add1ec619d83248f1f07240bd47818a6a0d7a3aec3c70eba18ca3b6c10301fe00d23afc21302251d5608180fd00ad1d4e32488ec8e8b220429487d28e87076c09b473d851a196228cc60f0a311cce1be8056848b0934122812c8e63068c08a472d848a044a38cc1e1075a0e62200c243082a028c431806c87fb100425f83fc8ddb00fc15980e68db7091c0f2812102bd1b6612186088d9b11141e343f38bf217cc1f986168d9306840cd8200833306640cf820087270e4c1ad46c786360214183847706111656193859505d214cc1d443bd877a243442d46bf89da1ec235bc535072e0d6a355c3e707891a661df80748d27139c0964691832205da2cfc42708460c22252c53d0d0604540888179051e167a162c4a5058a1a02042c085093e0c2420c8232892f0c2c1ae83070842126423783b1046508e624b82388d1b276c32c417782f205dc08881150d060a3c346468f8a6e05da2cfc53d0b3e05dc346c2bb03ca0802341c115049a0442310c1530225181e0c88a13049a0452302c6e30ea9176e0a285da8bd313b40e6812e8bb7044414b811289b317cc2fc841d0c2d13462fe84d90a050cc628881608383070429b84ed09a20cc22ecc29f0401106e0dc81ef025508e620d82388b6b1b241e4436f86de0cdc11944d1825605dc15c82470b2103be29b81c309da16b426882bd01dd134629b84d08b5b129c254859a8b3f14f40bc459183d20a441004547977e2c9c28ac103020205140104451820603f410fc1c100a901161f3902e801f040c41f80fd1026011441585050112114417c82eb04620484007821e8a0b040c07e810111ea1fec02088748a030a6c2b082030615136682b879a89ab13cc19144d1838605ea265c09706321b343a2437989ba0cec3738309064a0c8c1bc83af0832127c11944c389d219d42f8449d857a127407644a180e21f9401a829d853a2162215c8f70bd2421a20fc41d0c29102612a872c87a311b4241907f01d2196c0648267030908f611e85b30c110ea625082c50bda1a021d2c52302d50cf614f85670ccd0c4e10881fa861f10ac055430390b6199c282834e85ff0a6c17dc4df0a66199a17ac1c313e50bb61bd83068547169c2b64015802a223a120c015117d08e600a83a4810b0054042422f802a08ba119c01509b1080600a8302830f237c4f6402b8166259a00ac01500561be2070ca4d149e187452540a9828a04b200ac0a9002a28445ee40df86fa0a8a031c3cd2035018624a82b711790056031801507a202a403086930d221a3c26882fb1422234c3e58b491772026c4858543121d018e50880df002a0f44054806100c600ac34986910d1e130c1768241194a0c3c0708323156e2b0455d837d0a8a28ac0c8802f0736319441d80ef170a220c01f89d481c3018419d80a9169202a44de40df802a02a4030841f0d220bfc17d82f50482176c0d38a11194a0ea41878a2b067605844fc8ca5169204f46124015802a061c39880df142202a46328c0d0152326c310802b0d221a34070900b00c6110c1e8852100c2135417f83c90f821ed43b2837d06c2234c7ea8035062601d4437816a81c302a464d806307a21484030802b09a2130c1fd8cb1064e17541be87c081bf00ac84580df0e6202a40708c9a82af42ac33840e18152018c606844301c2407c11940e180c2018c1e8852101521d94812835506c2234c01c8b490322055a06fc06100c60f4429080a90056134426183fb064e0df42da8c0d1936140465840dd92de27640588a96818b148409d4067922e267405a899a8063010401f8882805b01c4011401987d2227a00ac4c305da0cf407683d1018a005400c854501521a343418067005a00c443f885f114a03d4146846d019200bc37586a720fe1ffc35287e103c20eb400d865901ba037c17186050ee900c6016806707a2031400a80190a8a02a4346868301f2090c20a803101c2037406f820104720a3423680c90d4e41fc171859f0ee908e64a0802f1019080606f841501f20f440628019002a1a3434181e1075a080411c877f0d4a0034037423988da11944b6830512f103864cf8933005e0a34236881b0192080435389d70fc20c1432c85b113c900c6016806707a2031400a80190a8a1a34018899f126600bc146846d1036) (ReplayFast.packedGroup 6 0x9a433485c7080a278a091c0f300d202c40da827f026e076c30d807902460292202c07b00120292134c06904fe02c403280fd01fe0bcc17e883d13da02bc32c85b30a8a26c4033810b034e058c134433189ae0bf4287885a8413004c1d5806e836b03f4345868913d220ec4f5412380d203f4058861b0206002440a40698c360be408180fd01e603fc17984cd05fa24ac40582a900d2260433485af0246170c2e0894d12ee09ec11d807f081e2c3c0da8939107625f40f0813703b6426c0528209000e004c082833112d506d600881dd0e860292091c4cd05e603fc03489810cce19a42d780fd12560aa4081880b0c36135c17e897f048610541f8885b12fa07841d684050c6e06d413e827b127a253426f81231272004427c860d0f8606de352806e82470be417982fd0216069c0ac812302f506d607f810310160eb40f0841504861a242d780fd125603cc422872f05c61f1c3d686ef0e420cfc30686d909ee13e44b585a1091e06dc0da803f008225242c78974836b03fc0da840d1291123e07f8103101603f449584d309ae124c24780d912ea25ec036831b0c13001c1a341b78a4606dc384440d8b16137a0dbc0ff0206202c0f080fd1256410c0db89490b1e25d4020801a836f1bb401f8fe1036d101607f80691302133417987d50ccd0fc626682f3119a199a070c4c505d618dc38b881a80d303f407f892b0552186c140806912fe090c20a80e107d7191c04640e18d0e03fc081880b01fa24ac03284c501e6135c17e82eb195603843408697092a0fac27a885b12fa078439443eb81fa03fc49584950d0e040c40580f307d625f40f083ad108a1ce43e386510c190fae07e80ff125612543438103101603cc33887eb0fde1fc480088450c1a075432889490f0a16041d1897481c31a1c07f81031016019407e80f30ba6038427a860b0f761f1c855884503aa07844a4897d0afe19b434b40e18ba60194655868701fe040c40580fd01e6135c17e885b194625f40f084f70a8621144b580dd0f8e1034182897680d30a04343864701fa03fc49582a90206202c30d806509a60be407984d705fa01a4320869701c2216c30a861712fa174c2d781e10cda1fa43f88483108a196411d8465129a089e2e2897681c3019407f8103101603845a38013002225ac288893881c3040c08080e10a220082070c1030202008a047c02900222d1a034c647098a0bac0348681011b14cc321406981fa03fc495861b00ca179c4a980890cea2f6a032c4c501fe0bac30c80690d0213a407085e70bca019411382670c360234058897b12a6023c1f5408d81fa26e44f3808d07d70fbc5e3422781fa040426682f30c32199c08180f301fe135c17e89c9106a2aac4b088e3154229d4343846d051a023c205848f046e0abc5e9864917ae183c42d8aa703c20eb439c40658c32131417586810ba61334179866701fa03cc0808435088a10fc11382d500561a1c03280b30c9a0fac4e3840b0efa1dc41f840658d0e03f408180f301fe247c403894f12be022411b82af08160fc45e9877320d2193c1e0872f0e6e0194051422781fa03fc20240e180d2133417986190cce03f407f80e1044e101605b80b50c4a24c2113c619098a0bac34085d3020603fc4238227080a19340598807075a0e8c4b1857d12b5101616a84150486133417986190cce00ac343843f086a040c07980ff09ae0bf4202878509ea1f1442d86090c961ce441f80b3100e07844b1483f820603f440781e11395089e26682f30c32199c01582d5098a0bac34085d3107e089a423c0fd01fe27340598964805703f407f802a907f040c07f864d01660acc4038945075a15fc4b1464d820603f440783ad0746272c2be89c285ab03f407f810110ae02cc435422785a60b4416a843f086a03f407980ff09ae0bf420a84050f0a13d43e287ab10b6182432485a1139602cc4b140e18c32131417580690d02174c26682f30cce040c07e80f309ae0bf408080e110b620fc32689c9106a2aac4718aa9154e1a1c1468243082a07841d682270d52211406b801a8c9b040c07e80f304be099430d80b113d627b440a864d13d120fe08180f301fe04044b0898112fe202c42e897d04be0994326c687048610540f083ad108a089e3e387ad0c1219242d040e18c32131417580690d02174c26682f30cce03f407f84f501c2097c132864d044e1c9e4bf80b113d5089e30d85d3020603cc07f86890486105430587bb0f861f1c3938599108a20fc20288470162124c24780d5101625d44bd822703aa163c2f68942908f040c07e88150e3207544f4857f134d20fe08180fd107e02c440a8719074627a42be89dc907f040c07f880b0e320e8c4be857d12e9193613384cd05e6186433380fd01fe20f44c0864d18b214dc38b483d816211b44f6461b81fa03fc080887701622172202c68904861054455860a81c3040c07e80f301fe04044e48835155625844718aa90d0e11b412184150c161f0c3e285990e322a9c2be8a9909260e8c3c24069899a0bcc30c8667020603f407980ff09ae0bf408086970d0a20b441589c9106a2aac4b088e3092a11b420281e103ba07545538a0501c2216c286850f0b022aa454a8a99082a004c1d580410efe1a94034440581fe258426682f30c32199c555846d051a03f44e48495056e04044718103106a)) (q (ReplayFast.packedGroup 6 0xac143807904760ac408c440584d220fc07e89cb0782040c40784f50a22264c008806f067e1eac1cc426989ae0bf413443c181fa040c40784d705fa0eb41d589cb137e09a6285885a8173018407e80ff011e247c2308103101e0b5407984d705fa1e143ba84bb0fc241fc35483c10172272c42d883b0a16264c4df81dd041102e603080fd01fe023c48f84610206203c16a806505e613340f080b90b5e19a401580af0a8a019c1348299135909a607e8103101e0be4179806f0022085c0858992817303f4081880f01fe247c17984cd0e7a273c33485c10b8627144d6823b0809023e08180ff00c202cc403808f12c60eb40f080fd04d21a5c34280b909160b5403284d305f203cc17984cd0ce21fb43f78599073213d43ea86670056117c3c28415108e185c2d787e909061fbc07980ff08be19643c28287081e252c2e2895c811f03f407f82690d2e1a1405c810300c202cc403848b05aa019426b82fd0202216c27a83f10ce200ac32087eb0fde1fc422f8cab200210c4423883b0a16023c49a4431820603fc40380f30486105430687850ca60e8c422895b03aa16044a24269820603fc03080b3100e019407e84d705fa09a44b1885b0afe15f44a2805b007e23345c1426981fe018405982d500ca134c26282f905d6179c21888470922253c0448bdb0cea09a2218c10301fe02cc4038945007e0eb40f0868b09160b540798415086212ec354800900d910c607f810301fa0bcc266845f0862259c333863709be162402d8b708bcf161420640b9820603fc03080b3100e0b5407e82d3056e035c06982b3055e1a5c4a2894f0afe12444b18847075a01a6004840080c303f407f8069139202e4553806101b70adc15986970afe292a030c0ff00d2258407e89c909ae0bf405c8aa710b60fc446f828d08da040447180611552105412185e7020620d403280f301b61a5c24a86710fde1fc43c28845074607542a0ca990b02292a06dc103106a03f44e480f30afe15f45258a9903aa124c1d187388187125439240b9820201a447180611552105412185e701fe2584081883501fa272417c80f305e6133417e81e1075a048c46f86670186006c1428289018229ac5148865000e0044502810b017205840d384e72115030e08088e3020620d407e89c901fe0adc06b80d305660abc34b8401149629d4070800700221b6c502401b81b60eb40f0873905c6030c19f88610036034405040db83c2036a091c1e104860a3409180db81b60364171833f0035048e146846d075a078420a82430e7212ec06b86a9003501862f380690202238c07f8961020620d407e89c900ca134c17c80f305e613342a08123047e08dc11d8a0514ea29ac41d8491154e1a5c1d684950c9619a4309840911be174c54a846d08260182325c10111c603fc4b080fd139203cc2d785c50b862a7c46f8467081e1a322f3c06901fa272403280ff0d161a143438b1d154e1a5c46f86370aee137a091c0690c9e1504091810111c603fc4b08103106a03f44e4806509a60be407982e3212a0cfc430860b09062a543258a050022104454f85e70c2e142c35a8aa68c9701a432785410246040c41a80651076192c1d68aa68c9f03f44e480ff056e0abc34b849114e9150607f806912c203f44e482f3099a0a141468a6b0a82237a325c10111c603fc4b08103106a03f44e484d301e60b8c84a88610906182c54a84090bce2a7c233840f00f61ce406a80a08c170cfc10445e78b5e170446f846d0cb1048e081883503ba0784502883b154d01a6032810301fa03cc07f861b00d202c413f8815024612b425c84b3081e102c209841513c6279c4e989eb036a150c34b848f0bca21140ee81e113320cc44f445e589a603f411f823b133226c42e28408891f134c17c80fd0fe21f8c33785d30c2616bc2e0848e8a87134c26282f905d6179413441b581fa03fc15282ab1372124434b412381fa01a40588103102a09fc30d806505f203cc07f82f30246266400881dd047e06d434b854313d21a2c1d685e7054a26e424889eb09f2219403780790d7a26c480087050c1a017c2d7843a8bcf08fc0ee801105c615d619f806e8a87040c07e881501e615f42bf89dd00b6269c1d186c3054e2c343dc41b58c3608fc08180fd016220540ee801104fe03cc34282ab108a0b8c3f8833f00de12bc338412381fa01a40588103102a186c03280f301fe0bcc26681b502460b4411b8243047626e44f589b1107627a41d684910d2e12c42e985eb13ce123433787ef0f0a20f42a0c5c30cd112c607e80b10206205413f84d305f2077c30a88f7107a27b427a85af0cb21f7c2cc87188923134c26282f905d6179c134c81b0c29048e03480b101fa019407f8123054e0aac13089a70d2e15fc4f4826913da163c2c28491098a0bac3218680892319d46558c630a82150c12d8ff1191d09a617984cd0cce18dc206412380d202c40da810301fa205403280f301fe0bcc266812303aa07844d389e90aea0cc42c0857f13a6277434b8645075612443338671107a1d2a091c069016206d408180fd102a09fc30d806509a603cc42282e30fc60cfc10489d3024626c413489eb081216bc2e1883d091f19644f6426980d202c407e81231362186c081881501e606d413f813703b60b8c19f820913a60cc44f4872f096221143f182f3099a) (ReplayFast.packedGroup 6 0x37c5ff8103106a212430f86491096300c109906b0922172a064c7d5019214e41af8539050d03263ea82b100be2ffc5f3852317e619d409d8c0680c3037c02f80ff00c2134c262810302021fd440f882310060aa4245823508c209fc06486e50dde038c04588210faa19d41fd423582060bcc26686671816189441240df85f603fc081823500be03f41588be700c2040c18d8bf300622d4c3aa80df00a90c6e07f810307410c0e07f810308c50ac607f810300be418c5ef80051715096e2da8354817311047f8408d8a3e1d4a030c0610172023412d863709be16243c0425b80be018405c808d04b62f9c17d8637056205f420681748563017c0468bff17e6148432388ec84b72fcc12d82b105f70d843b642b193462fb431b84df020603f4276858b0b122f8c02d8b53070606c4441425b820603fc11ac17d00650236046806081731f54030406980d2189430f89ee80d308d44e4406181fa017c605806100d202e44e489a10c3a179c4e840b981fa189430f89a70bce27ba034c0fd00be302c03081030172189430f881513de01a415889dc817303f402f8c0b00c2040c4e4880f0c3a01a41c889d0811f160c26f406181fa017c60584cd05e6199c047806116220be417e82eb13da273c230862b04fe27dc05c82fb054e098c4d58be70b1e096c17fc5dd08822fca17dc0fd020620640f080f305c6038635380c88173040407e887d046e090c4dd849113e901a60d4810301fa0df4034408f80be03f408182f3099a023c3338c0b01720bec4f689cf103218ac4fb857f0afa038403489aa85f70bf426b80fd099a0bcc047866700be302c05c885b098a0bac17f89c90c3a0bec4e842ff898a03f417586250c3e27bc17dc6810ae21c5a05cc9cb13d218944f8408f8faa02e4030805f01fa133408083eb01c221e44ef89f10b12023a11ec07b1715038607e84d705fa216c2be83f113c102e6030805f07d61f5426b82fd0172233442d40b986fa040c07e8817017226a4034c05b00d102e626680fd13e2040443c858b011f0bfc4d9806580f22e2a030c0ff020603f4400805f05e6133403089310cce1f54032858b0b12246402d892500d3010c5a94065899a0bcc17d406181fa03fc495891f00be191c312808d1815017e26982f9020603f407980ff05e61334080806500c2023c05b80b510a2200402f892d0d1607841d680b900d21a5c3ea82ab0cce19c449887e90fda42ac22f82810906166439b8659073210542d784f50c2e24ba034c0b901fe018404780b7020603f405a880100be24b41d6868b01e60bcc26680e100d208f438c87ab0f0a117c49886670c6e137a11ec061011e02dc05a80e1017203fc08180fd1002017c49683ad03c21a2c080885100ca134c17c80f305e6133417e84f50606174c33a8667195624c422f82810a8a1dd43be878500ce120c80086590b5e185c497824309f208f4171891512360a94085891d045a0562181c069098a0bac1a7868084d306dc3bf406981fe040c07e8801075a0784080885109a60be427084eb09da13a42c585890c2a246402d8925125e010c5bf8b6716ee2d7427b84f9003e01a2070c0ff01fa0404428840b082a24a42a1892e817303fc030808f016a02dc07e8487124a122434b84cd0b1202e4140827b12620bfc48d40b9811e018405b80b501fa03fc2448697090e24942c78919054e040442884851252150c49782430206200402f892d075a078434584d301e6135c83e82e309ea13dc19f892106360d1c003806e80bf018404780b5016e03f407f805f0912121c34b857d1249017e030808f016e02d407080b901fa03fc26b82fd10b60fc4498828108be1a1c27a810310020404428806501e61e143be87e10e0e1d1c32c805f1242004c199405f8b5e03f407f84d705fa216c1f8893109ea040c400810110a20be41798269066224bc48a85b30022077402f843b1235038607e810101fe21442098415124209a449740b9811e03f403080b7016a03fc26b82fd10b60fc449882810d0e040c400810110a2019407984af07460eac49289210afa16041348697123224bc15581d504861ca2047c06100ca040c07e80f301fe0bcc26b84cd05fa0b54047891f101e038405c884704860f0425783ad07460eac4e589c3137e15f42c083030d2e268401582b503aa0a3439443c180c20b5405c8847082a038407e80ff011e247c2308103101e019407983c10d2e12243c284bb0fde1aa4218867105a6082420289bf00220cc44c9443180c20b5405c8847082a03cc07e80ff011e247c23080e107821a5c24484308783038403082d50172211c20a80fd01fe023c48f846101e60f0425d86a90206203c30689c30c8215fc4d081d5008601aa320c0fd011e038403082d50172211c20a80ff123e118407983c1086312ec0818431101d1836070806105aa02e4423841501fa03fc047891f08c203cc1e084bb0206203c2be8431907e0024202c6a900dd0f0603080fd011e121c1c8c9c30563160c143c58909bd046607e831b072226fc27b8c828173038407e808f00c203fc1e081190172121424489c70a861a5a070c0fd011e019407f84d705fa1a2c3428687163a272c34b89cf01c2216a08cc0fd011e03fc48f806105aa134c17c840f0816104c4e289c7137e150c34b8269107e101430a86170ffe17ac2e089ad136a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404471805f09a60bcc26685af01922aac332804f046e090c071842b0479013e26685af0202238c269804f00f60f6c54f404f820620d417f8a2903b2030408088e300c203cc05084b909661054027823d0d4e193c17140a1820620d417f8a290202238c03080fd01fe0f7c54a80a108d6119c06e8305153d028608188350202238c17f8a2907be2a540ec85af018203f44e4806109a603cc027832b0dd21a9c00881db140a028420480d3047a1a2417140c9872208f42d88a9f0b6629ac08088e30192040c41a82ff145207642d780c100be14fc17c82f3042e04141828189152a182c38e43918b5e040c41a82ff145207641428aa70d0e030408088e300c2134c17c80f30c2e193c075850b140a2a5411f860b05c5032608180c905ff16bc081883509a60be417980cb030e0a640ee81e1140a2a9c075823d0b66100c53542998196061c081883501fa272402f8285154e159454b83a705321a94035803f0082150214cc05f0196061c08088e305f20bcc375829914d6068c10b428588da1a1c0608103106a040447180fd1392018402f853f09a60be407980ff02460eb411e86170c9e13d434d87ab0f5a166419f8845072208dc50280e30812124454a8697082612543bf40cb81820404471805f0ac6159c5538a9708d60a1437580cb00f62a7c26684d307b50a160818835075a078402f853f05fd0306030805f05ae0b64144828501820a345148a6b1556158c5538545020620d41d6810111c6017c29f84d300de219419f840f082a1eac54f823d0b4a13d43ff4545820620d4080800911c514be32e83a713b5146e0f083ad0d39118e07f810310162584030805f03b2078449e8563078110ee26282eb01c910c62b0882a87e30eb439d869a84c70e9c3ba875706d1055e07e806100be1cc41f5807f01660b542e089c500f60fc203fc06107d60b5402f87310b5e14fc07e80ff04c61a5c0ab85c10b8625744a5807f07e32edc2238065174d055e07e80ff123e0adc245802b1056117c0ab865487d7017c39885af00c214fc07e80ff016a02dc13186970c56122415583eb12620a0432b815782ae1f5a1f5c0fd020203fc42885c10b86249c48d807f176d081e07e80ff00c2017c39882630d2e24ac154861b0b5e03cc12f882d0b82170c4bb894d047601fc84a8991040d0f0607e80ff12fa02c44f4439986360cc21c8c01100dd0cc626982f90c2a169c02f4263898a0bac34085e313f908f6030823d1551061e03080fd01fe061a12ec19302e908f607e80ff0e4d038e03080fd01fe29d44da80b3129d018602f806101c60be402f80610e62301c3878be70a5a1f4c5f9852918060bcc17e82eb0bba2eec1f4889f079a2e2a071c6750f91018602f80610e1e2f9a070c10301fa2774420803f14a5018602f84c505d614ac030823d01c1018603080e31816017c26984c505f20bcc26682eb0cca300c1988c070d02184c12e8bfb0bfa280c580425d8a56169c2708592847b2ebc34040e586361a02030c2f3099a179c0708665047a302c03083910c56187c02f84d305f214ac0728aff1126185a072c2f3099a179c0708665047a302c03083910c56040430f890704ba098c588805f0a7e03cc12180e515f607841d6907b0469039607e82f3099a179c0708665047a302c03083910c56187c4f68c0300be16042d38adb17f601042fe80e5180d0e4612e82631806017c26982f901e604041988c070c260e443128909160217f41218bfb0b4e2bf40f08888872303f407f8c071622017c07981011606244c4c489f71616118424585fd082a2fec29f85a702762c22198c05f063714ac5d743038a56224a11ec23d18150a1e1cb8780847b06a43de40e58ba603f460582f3099a19ac0708665047a098c30f80e513d908f607e85d313920adc072c49501ca1bd450540e181c60184605823d01c203f414386c309a60be427684eb09d213845f18bed180e18540d88a5f0e922972143c0fd0a4e040c5a9805b06fa0e5c7fb8bf281c3302c0b180610b5e038c11e80e104ba098c181831b007a0a1c24a84930b1a2b7218dc2fd05d6146a181c0fd09a6131417c82f305fa0bac2ee84eb09d22fb460383f707ca279a143c57b01fe0394378907f050e12d41d68a0c850f0394379859900be14fc143823515f90a1e37a87ef0de6166402f853f09a6131417c908309d613a42708615046a2be42ea83f715d108d60f085a081c3017c29f80fd13922ab424a82b701c22a9c0f083ad050e08d407242ff8b321682143c0fd1392010401f8a990b1a292a070c0ff12c2017c29f82871452158c555846d051a0382143c0ff12c2017c29f8303051215841438aaa8563155c26f428788da038632e80e10fc108f64fe805e846b1e8c2d042038af2137a0d3c57b09bd04ee0f083ad0ef5038e60582f905e60bf417585dd08820c6c5f940df882a235a064c0ff007501861798c0b00c2017c17c82fd05d617742208bf300cb14bc3e9406181fe302c08182f30202202c3fe88351096187c4248061040608f442140618202040c3fe80ff10160194417405f81fe017c0be88a880bf0ac417982fd00c2069c06f805f0206133406486671816038c09d82350c4a187441c4235906e18ac427413b81c6017c60584c505d61a04274805f05f20bcc17e82eb09be14d417f40e380be302c26682f30cce) (ReplayFast.packedGroup 6 0x258403080fd12560aa4080885d0206202c02f80f305e61334065861904be199421d86970d0a081c06440cb81fe006c080885d0206202c00480b100d603fc00d896101fa24ac15481031016017c26982f901e601b419f80cb01aa08f430980c103be1cc44a68b1d04f60b8a06ac0ff0206006c405806b01fa24ac080885d09a61314200808b07f625ea065c0ff0206006c405806b00da1ae4855833f12c203f449582a90202217403085d3019608f42008089011603544a9897b0cde17b434b40cb816203fc00d896101fa24ac154805f01e6030406d82e304fa09ec49e894d0abe032c05040db81fe018402f80fd0d0a2c7434b852d0197178c26f40c1820203fc00d885d046e08ec4a9894d09220282058c06b01fe006c4b0806101fa24ac1548103101602c425580c101961a5c06d80df00da1ae406e90ab09f5037e08080ff10ba040c004880a81bb030407f801b12c2061c140868701fa24ac154810110ba017c29f84d305f203cc35d833f09060b8c32b82430b5e184c11e40db803603fc07e892b0206202c0208975007e252403080cb0d2e0304035896100be14fc2c080c313160f02065c0ff01fa006c49581031016032c4ba80db007e163c4a440db803603fc0c380b108ca25dc07e806108d20374255896105021a1c035892b0552040442e8103101603cc0738953092208f412187350d4a01b4009830512d5032e07f801b030e02c407e84ab12c20a04343806b12560aa4080885d0206202c079804101ce254c24880c9847a090c06d40c1830e03f407f801b12c2018402f84c505d6186430f80e50d2d02c607f801b12c2061c140868700d603f449582a902022174081880b00c203cc058861f0d2e023c4ba80410926039c06f8953092208f2047c619098a0bac07e80ff00c2061c00d89610c3e1a5c34084e9011d02c607f801b12c20a04343806b01fa24ac154810110ba018402f853f09a60be4079865b0fae1f843f190ab108a08dc121823b12a608f44a684910d2e125433787850ba6103c113861280d703fc00d896101fa040c405806100be0e9c1d683a301ba0f044ba85590405013e2be86968037018402f853f01fa006c30d80b10182032402782d104ca06d411e841500d6061c41e80af0fba076c06580770149032e030801b016203f408188150c360304064804f00be14fc132806b107a061c05787e10c16274c3ef8599054e269c15289b9000e00444cc86db09ea143c34d83c080d7018400d861b01620304064804f036a08f420a80fd01fe0aac34b82a7134e0a944dc82610206205413f805f0a7e03cc2bf83c1075a032c033856713b211ac07187ab067e1d6c3c2806b06d20e142c789dc81c7040c07e8815075a08d2065c3ad030a1c74074833f0f4a01bc2d28007002213d436d89988193040c07e8061003602c402f80ff0d161a1c1e089ed0ac2158c01d40c1820603f4030801b016220540f083c100be03fc0ec80670ab607540d389a6809f03f4030801b016209fc30d80f301fe0bcc266804f095a12cc205840f082a104c4f389e3047a274c2a185e50d2e21142478619105a1704332404f81fa018400d80b10c36017c29f80ff009e08dc121823b137208f44d884910d2e02840c3883d105a02bc3f087d72156030424689e70bd60cc425883c08183040c07e8061003602c440a80f30f0a0eb433783c10ba60cc2050c05f05e613342e180698f921992027c10301fa018400d80b1102a09fc30d80f301fe1cd4422909505c61d642cc87e30c16274c02780a100d21ce4235846701ba0c144f1406980c2006c05880fd0206205413f805f0a7e12ac2d083c10182061c32d80690afa15fc36189dc818303f4030801b0162017c29f856106d62762050c0f3003609fc84a804f0e6a1a9408180fd00c202c40358814809f040c07e8061003602c440a827f00be14fc07f83a7075a03741e085610aca061c1e880668037018402f810301fa03cc07f81011392238c41a80c10142032411e8689082a032c398843b0d2e0adc00d8aa70a56013c1018a98809f03cc03080fd1392040c41a810111c6032411e8689082a028406080ff00be032c398843b0d2e0adc00d8aa7092a013c29f83a30082036c0ec8a290ac6061c23687850fc2197206dc7350d4a01aa065c10111c6032411e84150d1202840608103106a03f44e4806100be03cc17984cd01962a9c09181e1075a006c55580d701a60acc15786650802292c071852d000e00440098a05152a1bf436d40cb81fa272403080ff01b6032411e86890142013c060810300be14fc07980ff0196211414c87e3007615840c3846d0cb9032e08088e3019208f420a8689009e0304081883501fa2724030805f0a7e03cc07f81d903aa28a452580cb0aca15fc0c38a970d2e11b432e83a7092a276a064c0a1009e030408188350202238c030805f0a7e134c17c80f30c9e032458d861709ea146c55380eb0a162814014801116850326030864f0142013c0608103106a040447180fd1392017c29f80f301fe1cc421d86970d0a032455381e100362114259840f0fc62a7c32e85c1155503261cc805e8143013c060810111c6017c29f82df048608ec11e8a6b0142170c2e28187153e01ec07b40a18202238c121823d046e038c11f8a0505ba017c26982f905e61334075842b154e19941428186809f)) (q (ReplayFast.packedGroup 6 0x24d4027877f0f0a1d643f08089127607641b589590ac201e401580ad0c3a1ce434b82b30afe2512044c08f01fe14fc17c82f30ac600ac2fa8403129501e6047853f01fe15942b080ad0cb600aa027c01b00c2001c05980ff0206201c03582d504861a2402f80fd074e0e8c4ac895b0aca24ec2be81d90d2e0adc03c80688023017c030801b0166023c08180ff100e122c03582d50486105434480fd01e602241d383a312b2256c2b0802b002218740274011816603fc081880701e60b54245808f01120e9c4ac856100561594056801103ba14fc034865b01a61f740ed80a2811f03fc22f845d005615844ac40898022077403fc0b109761aa40364069820603fc403853f01e612d41d389590aca1584056802b108a1f8c32d400780be040c07e880f000e01a41d3837b1381001e07e8007132601ac00d806100be193416a80fd0206203c00881dd01fe247c23084150d1214fc07984050f5a12ec24389c300fe15f44e5407f89f21a6a003c0fd0206203c030805f01fe001c41f81d903aa019c4d0856513820e9c2bf8068800f006c07e80ff123e1184081880f00d6018416a82430d12017c29f80f3000e1a5c03c8069074e0eb41d189c11396270c2b285610b02019c01589a10512196c15a891080d3018400d80fd01fe1a5c03c8489123e118403582d5082a1a2402f853f01e60bcc26687850fc202bc034802a80f30bcc26686190cca20aa021c013075609a2003c01b01fa03fc48f84610206203c035806105aa1054344805f0a7e03cc03c800709ea169c1f889ca800f03f4081880f09a603cc26b807f139615f4326857f13861cdc25d89a120ce1aa4202804307120824003830d068e26fa03fc53f01e604ea03cc0fd00c2006c16a806b00be14fc257843d090e12144e189c700f215f44e580fd0206203c26984d7023208d43d587ad0c16101430489be80f303f4257853f09ea01e42d285a7139501e607e843f01fe247c2308103101e0b5429f82f3099a1eac3d2860b090626fc05785090056421c332406b8036018402f853f09a60be408180fd020201ac05980b5101e21ac4e6807900fe102430b80eb137e13d44e5883f018101fe00d806100d602cc07e80b5139a118402f853f01fe16bc398843b02ae1a5c015848910560a3432e87d7215601fc169867080ff16bc0358061003602d405980fd139a055c015828d08c2017c29f865d0fc201e407e810110d6040c40784d305f2182c4df8511011d01e600d806100d602cc07e80b5139a04044358103101e118402f853f01fe264c008807f0b5e1cc421d81570d2e00ac415828d0cba1f740ed8411138a17144d68079176d01fe030801b00d602d408080fd016621ac081880f002207744e6805f0a7e134c17c861700fe01bc07e8103101e0be4269861700fe13d4080886b0022077435e833f0e8e1eac2d289cb0a1603244df407f875a0eac4e5850b137d01ae00d806100be14fc26982f9020603fc044807f0c2e01ac05082d5100e027c06583ad0756258c28589568197040c07f8807126a00440ee80cb00d9027e08180ff100e24d400881dd047e03f448f82f909a6185c27a853f01e60bcc06880d70b4e258c345869b0a361eac3d6886108b2027c09f810503fe085c4a540cb820603fc40389350022077417c84d30c2e13d435e833f0e8e1eac2d289630a16255c064c4130665028617c84d3003601fc30b84f500c2017c07e80ff016e245405085a71259028607e810101fe018400d80b710a2040c400801103ba017c29f83ad01421a6a035c0610036022417c84d300fe185c27a805f0a7e01ac20480cb020603fc16a880712c603244ab40cb85f2134c00d807f0c2e13d4030805f0a7e040c07e80ff020202dc4008851125a2484064c1e101830eb434d8013014315d43d5408981fa03fc42380b7125d01ae00d84d305f203fc035896500fe03aa035c01b00c2134c17c80fd01fe02dc49783eb01d5006e030805f09a60be408180ff00362584405806b03ba078449c83c1011208f4286808f86361852044c05f003601ac03080ff12c2040c40581e1078202840ec893d0ab6077449c81d512920b7407e892b0202217417c82eb082a023c05180890116254c4bd8121046217bc26f408f803601ac231818701fe040c40581d9127a017c030896103c20f042b2896f08d20e9c16c82e101fa24ac29f80f30da2076c241877d0cb6124c04789748163034406c88330145028607f81031016077449c81d9127a040442e82f905fa001c009896b0a1e068c0b0406b81fa03fc00d892b02022174081880b12c2018402f82f905fa02c403580d1007e01044a489750b1e030416b827d04f624f44a6855f014208f420a80c90146001c0088013127225ac08586fd02c1032607f801b00d603f44958103101600fc4a4804112ea163c4b080610d2e032406c82a908e1030607e80ff00c2006c058806b1256040c405803f129201044ba858f0d2e1a1406480d901a22584154810110ba134c17c80f30196035411e80c10e5e04dc85581db0cde028c2e9840f0c2617044bb40d5882a090c14540cb81fe006c081880b0202002442e40c981fe040c00d880b01fa24ac035806101a202c44b082a90202217402f80f305e6133430c825f0cca10ec34b8685040e08f420a8243026e076c00480a280d702c403580ff0036) (ReplayFast.packedGroup 6 0x1471542858d5212ea140c3830df61e62139c27302f509f61b087e484f707240bd805d04b24142134c3e70f3d098e1c187c083bf3be468281df1b15098625380ec84bf19d4322425d83b640ac35542578a3e1f3a016c421084a00b2124c15f021d090e29185271e5508fe2fd8502847b147c26d423183da08c211bc62d085d08d60388020815308b40544231825604bc12381608413000c1044227800a000c6664217800236f2033c07100cd08260028cce82f309d40bc42078002340a033c02d004b019c01240ab81560082101c22d0bed07fe1f3831883c30b1c07640e986e60df4074835c83bf07247f141dd879a227a0edc3e7062d07660e1812e8157423405584290049074625e84c707f10706019803708fe21620dbc8eb110106d601983bb0071069e1288616825303fc4544109845a04a207bc0f70a4204220d2c6490c65067615c82bb1c29062615d812e830f19d431e4185829604b20aecda90bfa368a0adc1e700e9055e0d2819d040104fe12c870e8277110c1aa413784aa185a091c2750e1d038e4f98fc301c50486237847706b903ae09a80ea8233108c30841098a52367207bcdaf0a463662075c225023a0dfc18040e9885a40ba073c31906fa21cc1af40e58e160f12071c1a911b5037e22085252035037605f817d0071036e29488a6819b148c06640d989de0fca06bc5270e290356275859481a70cd41b740cb892e0d6a00ac00700290326290810880bf0ebc02f40c1848e1cb205bc533175d02d6298825c8167057417b815a8163092405540af838217a2056c52906a5029629e835c81470b0c40940a189e60c9204fc4270811023e12b830e811311f419e407f89020eda03cc93f00db0f9444a406b842641ac12c872a80d3064c08a406784a602aa030c29f08f2199a02fc3b1060d013e22b84bd08a9010e0de812e80570fb418b401b83c60742008c1a30221002626e836d060e0ec41ad400781fa03fc03080110d2e006c00380b7016a017c0158009090e24942c49087087500ae30c843a801303f407f806100221a5c035801b000e02d408080b710a2105408188010d12017c29f80f300560b3c153891900860024498865b0fc21e141d6857f1259002602f806b0d12018400d8007016a02dc07e810101fe214420a802b059e004434b82a71232010c004871f04c20b4c08188010a7e03cc0c2804f00cd010e07e80ff08be117449889230aba1032015c0fd01fe0184035801b000e02d408080b710a2105408188010d12017c29f802b0f5a010c033827d03b2002425a845f08ba24c449185610b4224b2004c7e30a7e03f407980ff0976196c0048930808703fc08180fd100203cc02184bb074e0eb449185651259010e07e80ff00d100ae03580610036001c05a80fd020203fc05b88510486040c400868900be03cc0218067005601a622f845d1262159c491402b80c203fc07e801b000e02dc079806b0d1202d4081880102022144121804300ce105402f853f005624c4027c563027624b2021c27d03b22112015c06b00c2006c00380b501fa040407f80b710a2090c20a810310021a2402f853f01e60a0432d88450fc207840ec8785125a019c1d385651245004603580610036001c05a80fd020203fc05b88510486105408188010d12017c29f80f30c56122415580111262117c140865b0fc21f8c3c28845074e0eb40ec8923125a15940334011800e0aac00d84890c5601ac03080b501fa040407f80b710a2090c08188010d12017c079801108ba248c2b08567125a019c0f0827d0e51004602f80610036001c05a80b700120aac244862b00d603f408080ff10a2105434480f30e6e42ac33785d30baa24a426984c507f5002607f810301fa20041d383ad12461584496400780d61a2400d806100be14fc08180fd01e603fc16a8415000e16bc398801101661184407843b0d2e122400480130756010c034878505b207643f0865d00ce158c0154009803603f407f806100be001c3988011016610ec34b84890206203c23085af00d60b5420a86890a7e03cc4df800906c20e9c1318785088e0d2c1a687c50fc2270c36c865500760c44015855f09be0c7463c40098036018400880b301fa26fc16a89c10012013a034c0fd0206203c07989cb107e0eb4134404f81fa0184003801b002202cc23085af00d60b541218415009e0c144e2404f80f602941ea90b90da1002607e81030012203a008c06100360b5408180ff100e002407e80ff00c2017c003873108761a5c00d891f0916040c40385af00d60b5412184150d1214fc0798011009e258c03482d903b224ec2b2856312b214bc015406981fe03cc16a8103100e03f448f848b009e258c15b807f074e01a42188958809f07841d6807e802303fc030805f000e1cc400d82d508be116c21a802b12ba171c4a5807d176d001e00d8061000e02cc16a807900be018400d804f000e02cc07f845d12b2116c4ae8103100e00444b183ad03c201ac16a8243082a14fc03680d1014606dc36a407981fe040c004880680db040c07f8807075a0784036833f0f561a6c27b830512ad013e08180ff0036018400380b3100e00444b183ad03c2122c03582d50486105434480f309761aa400480b100d9004608180ff0036018400380b3100e122c03582d504861054344805f0a7e03f4079808f0022))) (q (q (ReplayFast.packedGroup 6 0x8be20c83f6843f11047fb420185fe1edc18785211f09001e00383a683df001c20d41ad800e10420cdc007070905de00381768333001c11c4171800e0a920abc00702ad056600387fa829b001c0cc413b800e1b22094c0070d8d042e00385908207001c1bc4085800e0212080c0070949034e00380d28197001c06540ff800e090207ec007045d03ce003823281e3001c10040e1866a0db418340b18a4a110412d407b885e222c4674041829a02c447d4021833607bc088400d89ca41c2003c02101fe040c1d084c501fa135c070800700f6087c13a8129008205c40788e15073e0032078c0e103f2001a070c02101fe040c1d084c5099a1ddc229403f8a762eba010c021007d0036070800d01fe040c1d082f905e60bf417580f1000a305c5ef8447184503c65d38b8b088e2eda03dc00d0eda0dec0784021801a0be408182fd0202008403d8158807f003401f40418082003607f81030742418c0068128818f0f2c12e409b82623fba045c441008901ee0818101068a008a037c1930221015e0e4836680832d2c0028b58807f00fc5918005165500fe0018001172100c61b88306802709640d2400d801a02dc226400d801a10f4009400d802600342798030801b004c22a8105007e115400984d3098a0ffc26b839f0a2a03fc0208057001a2ce458f8b3d16460e0c282897300f627ea006c057000200345a5405787ce0fb464b4041966a2d9c63a8ba318d2026c1f48504801f13b44fe400d801a003a01fc54700022e1a018c34f0899006e1b087448027004c08180fd00aa015c2c3858d09bd004e0098b6b011630c40d8845502fa006c1d281a3190d006e0098b6b011630c40d8870d1f86046c098845102060404010401385f6115422b82eb0036131426b839f0116004c266844f0a5205f4003825902da1c4c7f98b5302762dc2009c10301fe04040098383185a06c401f880500621fda01fc1b1070603f407f8101018e010448c803180ee2e8a009c17d08b200fc17d8ab5110602b4018827f054e06c40d6874d185a3f6c07e8101018e0c54589810301fa03cc080832900260eac596806f00520cfc08582e3047626ba01fc0fd01fe251c01f892488b3040c07f810110521fe440481b105f20bcc17e82eb00ee2e62045c457098a135c1cf82eb0036115408180fd01fe04046268c4916c60e0c22c88110ff2068c01a8c5906c2148444d808b178d116607e8101018e040c07f8101034600d462c83610a42154c194801300462cca22bc9a3089911462288b3888ab040c07f84550069038608180fd0d8a0382226c4c5099a114c226445585fa0bcc84f445180022e9a226c00705e60bac13b443d820603f40e68054887707a40af42bf857e09da21ac33b0672057a218d01d0d5510ae23b83da8853050c10581128837044c08a81410bb108861e68220882b167c30a441384261732208c1130b220452084c4f10211010e278822d008503560de812b03de0352058c4250161069e7de83d1083a069a206c31b10b50a7623d829c86b7102c75f835b1f2d102e2048fa3088e3b02204c44308823b1a202c57309bd100e0c881728803053c08843fb800a2e721f9c139065e007a1f8c65f0a5a1cc431f849b08de113a1f5cd7d1b5a111c6dc43a7838e0e9a1f1c53709da106c2c943df87be3a9474f84411d390f7e38d8447088a3c321e9c229024d0b7e16f8f5d1d56111c7a542df85be11142208ea885bf0b7c75a43d1845a13c42fc43c78b360ba4270885a84c3063c1f1405980aa098402c43c1828e044a14fc5a70ada15a414f84790cc9061e2998186846313ac11843bd8a6e1aca167c4e7059d02a627880a88777149c2cb42ff8a460bfa0ecc4ed03b10ede293844c82f314ec0bc40af88a202ba1d6c4f303a5078603887e70736015c7f184a303c10e9e0dd8200874707bc1de414d89ce05340964399885a1e021c9c0b71b990e4629d82ae86973f6c7e183150696046a1c4c1470d2505a60898115026205f40b4811a870b044c08a814303310dbe19481da86d70f941e243698c1e17220d2c51f03490d7e1af8f9b0a523de21afc5270a4a3db21adc4451f350d1e298834686b303443da435383da01d21a6d02907890cce2e5862106650d2e0988950868f065c1ba856c846308c42d382a8867b197c2e7433388461852198c09b01290cae78685251e410c761888f7b0a4a3e3a188c5270a523eda05ec0d1017905de2988176861f0bfc3db8f9085ff149c2948fb885c3110c475813a840b068c102801084a7094c3e54177832605da16fc4431ea90b76133905481cb233c1f480e483a714540e942d98c1e173215bc1a920bd0aae15582b685af0fa42a642d583220452169c60f0be10b462238354859f051c15942c78c1e0ae608a80618b9a01842e541d38bb625c40a281d3025a044c0f182c1048a080215bc5370d210ad606890728567044c0fa812c855f1a44155c19102510aa61cd81cd01aa17a2152c53507250a6629c84de851b220430280bc8517148414542318736073435f828d04620162146c39b039a1afc02c801d06450a2e2918e0e84430884180428581a20f4c1e340a38fce07342f4839b0146017211cc35f06b60d6426a82390aa907560028dc6809b0f341e3404781a20e0c18c82810e7e1d0421e83510c52011c026809303aa01bc04e82848513) (ReplayFast.packedGroup 6 0x400c3cb808d040a3b321fac42302621d7a1c6c423040a1092192c0b704410236046864906c216fa07fc4ef067603fa16bc4ef01ff0c941c683f501fd088621184251da23aa47648e4d07d208946ec80291d960b5c1108ece85af084c3af8621026210547f084130e020f2c16b443d87ca0cbc26888b286630fa411283310c5a3f82219c4ed03a510ae2f9863b0a6e0afa213c51d09bd109667780011bb1108e74e80051bb110861f38e4488370a8410f44198a42400a10fc0b71d4505e613a8179043e07ea208ccf300023772015c3cd0f4d0096194802a80470094011411da0820472206c37b0941101e70880051de90c661f48fdb20f23f0c18c837d00f50f6e0d18034871712f425f83da814b20340528499071605621fdc80d01fa02921fccfa304ce3b021f8c267076e40b405e43e386520bb21dfc093116a0cd21d5c26707550ec61e4902906610eae29384450c69059613381648747143c1d143a99f1e19247c54399800238ca1bfc0011a7d05fe1128fe106fe17820a1c1b102fd05060a0814301e10e5619c8194872319842e54379861210ac18342f983d20be2136c73f0eca014a04bc0d10362025a090c3e50f3103ce090842101e506e60dc826d01e10c9e3b184fd0f410b161d482c5064d0a8e1c1876680b703441d540358a560a8a017c2870d6e0e5c3c781c9093a1a3c017805a80670df41cc401b806600d40be801a86eb0484210839501e50db6133825686a7000468043518002342a1a6c00119cd0d161b986b6868700146ea433d800a37fa19bc0051c0d0c8e0028e3a85ef0f74474404d91ce0132179c29d00690b8e221804c857b01c409e82bd00a9092e2e585cf0846092a16cc5ab0e0503b616180ec856313cc14fc7b106760e341bc832285370fc40ab40b98a4a02e20d3c22d034d0936295829e840713c410140d589da035210fc24d043d0a5e0dc83e2832b0e6c0ca40ef815e03ba13dc53704f50a3e30785c905360b620e8c3bf003a0d4a025c4e5009503e62fc85f303a203e4251841d01e509fe29e810c8167058405982471c29094e33a84d884a3378c71784431c71093e68480011bed08fe13f823f1e8e0f9c7ad423f87d20fb47a04211918a173a106cf1f000a38e20f5c2c9057618fa0abc65f0b92084419e820d052e09440f580f10cf614b40ab863e84230c0c108421f83d216da108c33d0cbe1724128820d02ae197c2968569067a172410882510c2a12fc263864306ea113a108c33d0cbe1724106829704a214b410880f10cee18fc17182fa842308340f182fa82af09c40ab420d8a5a137c296865f0422083431f4211867a0a3c32f85c90a5a15ac12882710b5203c2106c52d0cbe15dc2b541f186860c2421280228297083410880f082070de419240a78776099c0a540298ed623941a280a7086605540178029049e153a080ce471cd6081473681030202408c734852106160d844484103820607c41578e6482030f2c10f8e6503220e440808e711cd2037c735421f9cce087c1528e68843f0f2c2948e6b043e08e63d38e6e840b0bb41bd8204843f037c05b8e7083e30cec46c82ed0d460f2c7368e690a46391c4708e6a821f03c40a6814f021d04f60388058825713cc095411989ca0ce428984231181034e069830a80970ce4025407f8d0a42da01dc07f007503ee23a802a80ff13a403f830909d201fc17982f710b61584185407f8b82046201dc03b016e04f201dc13d081a137c17881eb03e2155c07d807f007504f610f8615098e137c2ab885b05e214cc09e421f85ee0ac442d413d93fa199a07dc47d0aba199a07cc4c1099e0fe207ac539021a1a8c81183b106d9024e20388a2812314842ce83630a950216112878c80970c94191823906f1005e62880f9178a012c07a8017188e024c83c87630c521d04029c1db06521f6c35540518a4a087a025c017188e0f9c5e2401781f203d45e2808506520ce419d833718aa2cc400b86ad0d5e1ac41a886290f36024c04883dd07d2086462f84ef0096309c09c823f0bed012e07c80fb01ea155418a8e1506fa06a4028804b16c2014c12987f2810b10445e280f507f630441848307075a0f2c23b8c27027a317c27787b10646017c042413d87d20d34217401781f203ec1948339002e31540988139027a309c1538c1088232cc40008b9c876b14941c1821e80a30ed402843ff87ee347c2918d3087ef14a42908d2284f314a413c43af86fa1b3a120c03b048215ba1d5c225012d0e9e66080011ab506f61648429037a03c4107819a855b415c7f982ac874b0aec0854385884e184a1bcc49f01fd0b4e27182d2860b0c14250436d8a720564182844b06b90d1e7ed836e80830d1402088e485f713a417d434193e60d1c2c08954867f03441f387b482b7141c36e405180a2056a19ac5fd131d009e013854f06110c56279812c80cb0194187c3710d6d04a626a80a1075e04a2175c4070b79079e0f3869885970b2c17542fd848e03c217dc6750a66164a17cc25501e10bce28586dc85d712a407642e3851e0aec07842b38312042a153c4f3056501964aa806501fa00c2152c53501970dcc06542a188ea24fa13fce671cde0f94735425f800a37920a5c7130dc202ea04bc11f0c5a025a06bc26701ad05260a4814b01e1090624082a110b108ee299825e84730ebc119c341060d)) (q (ReplayFast.packedGroup 6 0x38620dcc5290a4a3cf208dc0c91b1504162948d2881b308b406c40eb837e06e2071c4f30551030e29282d080cf041403340ab9c06000468a4099998600046af409787663c6a04ac0d108cd016e033842b00b602544d18efe812b016c21580671e1a3974033842b016e0d3c78a838d1e220874291834b1de5016e4d1805b012a025c0338e45088602dc73083e520621e7c33c837d07061d9472c81b304f6359204bc05b012a025c215821e812f019c22182730132025c0618451016e02aa061c44307ce0894231879f064e19ca055c0ab0a52148477d81231e5102ae1398d8d07ce018c79683d70652076c39f8741204a40641aa855107850266033800107e6114204bc067197209a422c409580ce10ac6f58e5b000233fc10f8461088621a4112839f079204c43b19079085e02540688099046a361202dc0671cbe3c040338def0002340c215821f016e3c7c11283ed00b63bd429480970f5e3c7202dc067016e3c7c215821f04ea0d9c3c781a900b6362204bc3ed044a025c6c483d70652007c18b81310e7e3f5402cc07101560b9c1778059089a0702033c0c300ce2334071842b000a38a471980eb00ae101a075c1350a52021423f40c383aa019e215821f00ce08dc14480eb119a038c2218269063204d41b381a90ed2046a033c237119a019c06188b680cf0a2411b80eb01c6001405b826908860f9c0338e18863300141fd4289846e0c6414440c3800a186406180b71bc50c6600289a306310e7e1f48fe10e161e7a18cc619018611f2144c8cd000a268c7104237846e03ac07180051b76110c1a68521039227cc6e5423781d600146e08dbb0a5205fe221834c81d70a242158619000a37141cf80c3826a08941f48fe102fe08dc075870101861b2c80e87e9012a0f141e490b9081e116c1ea4289919a10ac14440678a521efa016c02d00cd09a618c876304d101ee1f4879f0f821d8c1be90791f8601ea1a5c27506ce0fa41a54393800a38a21a5c1a90835038e21580e3043d09ae0d8826a815b14a409040358706169c27081b10a520d2c386874d02d600d4056412188ea0482071c8cd085611bc238800508f235646ad813501c602dc2318d5e81c70e4c1f28679043a1e7c6b485210ec6038c6e54479800a0e0c23c8dc701a2119c23fc0b71c7111e61c18005088609cc818839288e311c400289a31aa911c600284711346387a238c00508e204d423c80d1046e268c23ec0b71c4911e64d18dc288e310ac466846f000a3724068847107d210bc814879e88ef13ac14f4471919a02dc4d18fa488df00146ab80051c5638a46e280b7026a03447178237846e3f82236c0051aad11ae6b78d730f5e35c2234d0571165119e1f6822509951196290834c88c709a43858fe08767148427f426b84d6417a1cfc0b71c5d0bee0028e0e84e70e0c022423b8006001466841bb800e09cc07841878cea14cc11d811f8c7e11cc334403b8432047c0d482fb0b360ecc01d839f0932061a0c6c4e30a3105d62968275031a06ec0ba4461816e3c2222ec1711de1039e80e905707ca039a22cc0b71a11114605b8df6823b08941f6811c885714e4004829887f702dc71e4375a0ae407421b435d8a460872135c1070dad04361b983fb0d45002600480fd8d460dcc08680fd06b900263519023021a00241ba41d9811a097c22c8e9f03b2087c215830d04d510ae215845108ba1494230813520ba3f0c7f084eb1c9511862758ec288bb13ac763445789d21182228c4e909d63b12215c4eb1d350d0e2768eaa843f097c10f834309da10aa1a1c21f08ae097a10fc25f011a1174228834304ea0d9c0d4821f026a417c00285210e1e377a10fc08d04be11741a18367035209d474f8e9b1c8a0f9c10f841b844a233c23186fe8687106c23285290685119627480051bae378c10e8dda88373a6c74c8529016e106a228c1d91171106e74f8ea307ca114420d446389ba4064369446189da3aca22fc4ed09d63a9a22ec4eb04bd11662748ea288af13b474b41d989c2097a04fc22d025a027c1bc41c38386076222ac3e713490586025816084d7023474d8ea507be21a472280b104d619ca229c00119ed0e8e4508cf48553065415483a30d7d11360be81a91fe90d361a6901a884700046e941a58ef21c440d244218882037c1a6c3cb1ff60c2a12fc34d089a0d3c12f842087af0c241eb806684bf097c046442189be147474d83df2006406421083c8869b0a7c211834c84bf109c12f445186522322226c2451d3d112e4138dd2885700146e944278172154406f44238006108a212c0051bad108e0028cc4869b0d346e843f5865e0cd21c6c3e504410c961f289b6858b0f744db429787ca2692122c0051bb500d61b08034811b023427684270489070e0e184ed05620b140958297016509160468423048a13c40e98424862b14ac28040d99c2a06f406c42459da2091418a8ebe85430cbc1504315843a3b22094c129060d09160468423075a10920b0c22d09e20c5402182b10d660584177824504aa10ac0fd422186f6226201ac17d00690236110808d071a3b3428f80b71da502367648dd90442109407f8ebf011a3b3c1e6889f07ce3932046c08d1d520884212878d20be08640d483871d6e06c46bd8325057a07ea192c2130845023621184250262044c08881fd02fa0c9476983f51d9e) (ReplayFast.packedGroup 6 0x1340ea80bd1e1a3c4c78a802b1bd90136186804d048200ca026c38301e63c7c7968f2f1bee1104292804c81e70e0c1ef903106563fda043c5fd02ce021c2dc40bd83aa13fa04fc2f509fd022e4498032808714ec0dd403781a21a52007c0370086003c1de8d82801f010c01b8163011636240b08d651b0a003c3bb824301c5010e0458161006e1ddc1c380431de20b6c1824043806e022c1c3800f0eee090c11684f1008604b409784df05b606a40e5858507be097c2f983d1083a09541ee809f01e2052c1898259052a05bc2e7871307961b8480e80bd0786397a059c4db07da11a2045c0370116362408d8d870eee363c0598d8501df359406ac52508a902ce04582b1006e03ca045c0370166022c78080fd1e1a1ddc19584fe811700dc05980d51e12046c78a83830eee022a075cdeb1e0e035e220806281ab00dc05980d50eee03f472d8e630546397206ac0b3006e1ddc1de80d708a20bd406a82630646010478b40d7806e035410e80310485035674d8ef100823c2a059c04b0562035c4d180371e42070c77a81711e1a13b4075845107be397c13383f1056a06a41be8e150256035405940d7806e035c158824e81af012c15880d681d70bd484380ae81af00dc10b817108a2070c22680410eee0c5a064c3830569014615d80eb04ed0106133834c806f032400280fd006e356406480fd006e00141de8777063a0b1201bc005006e01041c38d571a9e354c22180d70eee3582020c3bd01ee1ddc26d901d1aae35841928d5e806f001401b83bd06360bb41bd832906160f2c03c8e2f04f2386201bc037008213b41de8051045a1ddc0218185025e04b426f8201039608440a44051877a00143bb820109fe0874717403784120aa40018037070e1ddc16d8105044e0e0c3a7805119c900de00180fd0eee00dc082821d047500de00180fd0eee0c341fe8451009e00dc0778d35034a098c67140ef81de0f94193821d01a2074422189e6842316141e884d907ba0c4c0a58295042103de00780f6864f33941518cdc81930c9c064434d87d20d62064c00501920e1c70f87771bae383471382db1c3a0d6c06b40c9800a387c00283bd01fa03241af8e1d0687108471340c989da421c7128e0d1c3a0324711432785621ddc104817100060014113842719a50416193852502090c9e69b85271a3d070e0b0877703850c8e17a8ef31dfa116477a43059de63bf41da8ef4815f02bc1828ef2856b111c15a41d583aa3c5c28f8f108487090c77e851f1df10c1605785211df1022e797808b1cc10bd60ed836d0a4e3c5a162c4ff1c510a261f383e51d1109362078f7b0a463ec2120c37b049a0c2a0e8cd370a3e0bd469841a59a96147c6a2419984ce11140d2411b89da1be2004c4dd0011040e0e8824081fb14d407e40f3851232e2070c0b70235034e279853901c206641c7810301e6034a0fcc0011c6d01ce03981c083af136c0028ff3203a180470e41cd9c3e000469640ed81da00b209ec44308c903b61ec8304808b1ddc02240e387ce136c44f905706dd02be294879c808b02bc071804501da07342f481f9045208b420383fd022e01141a181d704ce0b140028003027a333a162c04f1e02397c1ef8f1f07da2a820ebc04506463c82061c44701860d8406e404581c6011206bc4f1045a075c06b4045815e03b4022832706b60d7c1a640d7876e035c389866b203a0b141e8432781da011470e81cd0bd208a41f14045864e109c19380ed011a11141b883971c1e371413383e70f6a011411380cf06fa1f421cbc0ed064e0234222800506e303b40e685e9043208a41b8432781da0c9c276825f088627f4100834c864f0c9c78b427d84fa22021b7c3cb06de0c2206ec2670776037405d42238d9a088c1dd40ed839a13b42f483970a6a01742d680ec88b3115472c445189da097a1f1c001027a34aa1a1c34304bd0dc66f68e5d06e204f468043b1800235021bbc32f11850dc61f383b08237046c6c64369819a1d92147d019083108ce4438369051e199a0f3c377046500de1bd82ed032e27cc0f3803686a3033c399426387ce098a1a0c3e703b900c61f283710061056e184815b0b99031e35190230652031a18bc3511bf100ce01983171dfe10ac785851f0a4e3c141a0845c862f05947718f0f062e016c78b431782ca00cc786851f1e220c6c78a83e5011a168c3b18fdb07c624fa036c139087900c6018830b06520f2c036831682cb00cc0b2842b08b2114477e44598856019412141658a3e149c22880651df100ce01982a51dfd00ce0198f0d01cf136c80e905700a63972019c16505b614d426d803301ce3982019c4db203a0f9c3a780330791059677284511dea3a7c22c842b02ca3c8222cc3451b11114629a8009096d113667e80011bd100361ee800c887714941a642319a0600046f740e38462038a190c52906760c1c18483cb06c20c82217c45f04bd108e0fe80688837016c0338f1887d70fac7f8440f8a5214847c443fb8002344217fc17105fd0f5668880011bfd0db60ed8ef286ab108c674434b9a3e0004707428b851638b2193c0051c610c666c980671b0d0b46223836c85530aa42eb8cb88553000c144c0011aa109ee0008d2884d300047044217842e335a11bc1130876045211ac2250a4a20c20edc5290a4a3bf20eac5210a4a3caa0dfcd270002)))) (q (q (q (ReplayFast.packedGroup 6 0x8c08b80590002036a02cc75f04260c5408a806104aa067c17c802900b2105406a822b20d601ac15d8713057a17fc6b140db8ebe084c18a811500c209540cf82f9040208dc0f3850d0a220c2418383cb02b20d8408682e1196d01663af8213062a04540308255033e0be401483b9082a08ac835806b057e0aec38682bd1fb635d421c81fe80ab008c18a820100aa016405ec0e31b8902764538cbc80b302740008058813b038c10e80fd1d110166699834119b90156210804982fe038c72a4023862a080418680230ebe084c08a804700c209540248fb71c523b246d6826702d200040d480551a5d0126011875f04260c5408a806104aa067c17c8201008e0c340248e3b1b72073c02a83b08093008c3af8213062a04540308255033e0be40be8201008e045c024823703ce14342888309060e05641b0810d017a35f202ac02900aa1052024c75f04260c5408a806104aa067c17c804700520ee420a822b20d601ac1d282bf0e260af47f98d7d08722132011c3150402008c7d98c7f1f6e31f47d887091fa2192434f84491d063b2413383b70776027412b8631035606bc0c08225043610fc8574023862a008c71d8e371bb60b4471a4023862a0c3406d80010236047c6dc870900e21a7c0f8802300b20ca409880fd0091047e38484db20061b8c34f8ff30f2e030c0148ed91dae3b54324808701fa3b6a08dccf11a8234f41688d3a81fb00a408d81150c42067c07e810e8237083c10580fd0209025e078813b0801008618a80970041039613b82ef04ee083c07240cd9fa2099c22380cd0d810276384878d0d3e04c404e4073829a01cc078410d839e0e7433f82e8820b03c40a6840081fb13a4115867d09b103e60ae82ea81ef108470d40f59abe03146ae40f3816e33da077c2f70fcd03ae09c83f481d3149c2948e3081cf386c2928e0e81cb0bc4148824881c3062c08881e502e501562748071029a19f402a82c301f103660b88e72817b099c2238744815f19ec04f40ad9ef6229c6d640a589d2094a04fc11f0c890276456811080430dec0d180110d064284010815e8137148410e409786f60f6a04acd3f1fc2337a045c0e31ce901367b78ec106b6029a024cfa31d1e007c7dd4047822a044c0be809a808b10a406c403d97420a2a01dc0311dc9002e01e800a8063011400740138002011a006c00d00263622015c32d079e0f84301809d082d004e01580310246003c00680131b0a00ac21583191b16106480c803b1b1a0f943cf8d76807702dc01540138056004c018402b8062003c29b802b061a022c0068d8f01de00ae006802b1b0900e61e680de8063003401c80311b0a00ec05b838d1b1900ee0068d83001e00e421580e1063100e6007800d006200e40b28d86807300346c18d8f0a4e00342108d8e80630034015c4eb053e0aa2006c00b00563c042758def053e081a005c00f001600ac77084eb053e1bda005c02b001e002c00680311e1600e401d8eff20460dcc052403b888214dc74d8baf1e12396c2328869044a1a8409f8f0480733c2c01c81651dfd00e62208ef103621194782837b06360c2c78483cb01ca396a006c133134605c41ef81d909d60a7c18b844d03620fc410b400b801600ac0068031919a016c781401389d6422a006c9a3001700c401d801303b600e477e83211a1606c4384904320be136c313814300163c9c024833906fa003446440398062004c0ed84208027004c01d84eb053e0c5a009c03b09d6004c14f88f2802714dc01d84eb00620a7c01c852508820d2438490030172018c821818306c237cc66388ef00260a0c6f8403b806200ac785852501d500c601880fd1e2e0bd477981b11fae099c0ec4031821a3c5c78985370072075478887092006410c0c1801303520e1c0188e5c802705ec1ef80128063233c78a402b801e00ac7728031006b233420d40319dca0c340188f210a4a0e0c15680351dea0e1c74f8f1f012a397a01ac71305ba3a7a018c1651e1900ae0158031006a003c079402b805600c401a800f01ea3b8a018c035001e3bbc0188eef05463bb4274844113fa409c7744031801e00d401d8eed1dc6003c0188ee9007f147c10e403b85b63b8a01ac035009a00ec1c1809704e640c4730403b805600d4026803f012e09cc01d85291cb1025e1a48443043d00fe01a803f009900ee33a84e90a660e0c1a4830d06ae0a043a683dd1f86130c3b782d30075013604b8383069201341ef9030812f0e1c1a4809e806b003c05e802b061a003c01a8097006602b478a8ef306ea1c044688e5c815b138437c4097801e0c3449b8032806b0c3418d838705b63bcc0198233079600d4194825d1cb900d60c68131218a39742188700805700ac00780ad1dca10ac786841b012e00d40918ef4815b003c05780e91dbe039c77680f7015a3b8a07bc03106ba3ba2074c00f015e00ac074800f1dc603ce05b8eed07ca048429082211dd103a629980b71dda0f94074827e815f03cc007802b085602f407384ff0a5202bc1c68efa81e7003c01580bd0766048c466805b1e45039e05b802a817b0c34466803280730dec3878197061600e42b7847b05261992015c0f3005613a405e86f90636090c07384db1fe60e0c3a788531c8902f60798f211dea149c07e80bc81e70e1c015c0fd005502f627f8f0c809b0ed4797402b801e) (ReplayFast.packedGroup 6 0x402c405d9a4e33ac1cf8cda808f013c00f8f7b1c22005c10989a3069e3dbc2748f8d00023484011875f1cee04c408e838300d6366a01ec533002a113c2608499078d007e040804f0426044c098805d007a007c71780851b89007e00b804f0102007c02e8213007a011c07a834f00be008c035c0ed02b5017e00b8213008e044c1dc8117046e095412384130b9641ac03582590c721c4c0b48ff303520ba41be805f10a605641ce8d4e80bb007c040805d009e084c08983b9022a005c4d1834f0a6601b402782130226045c11b8247010e01ac386871300023f6c80e8d35086e34aa02ec04f0426044c1dc8115003e020400b834f0a6601b400b82130a52011c08983b9022e08dc12a82470826172c835806b04b218e438981691fe606a400082e906fa017c4298159073a32da00fc081049a013c10980170226011c09889a300ba387c7198e391b8e35641f9801f199e0ca41eb405d809e084c08983b9022a093400b834f0a660174036c02302b605341ec82710cf61914835844f05821264174405d8426044c0988117046e091c035870d1f86000404a404f802e017403f80830102005c4d1807500ee013c7c18f811efa347c0368f6c809f021c027407780ee332a03ac24d1ede01d46904083802e017403f8083007a021e00083fe81070174041407f804604540a6819f00fd020e08b8115022608dc0be82470e4607ea027c001009e110c675405d802e083c105805d020a01fe1388533015d017600b805d010e00f403f80bd1346387203fc087007a020c02e820b041e005c4d1807f02fe37846ee8dd700da378a043c001010701741ff8083199a05fc662408380ba082c1078017134601fc1ff80831a56087469a408389b640740bf8cf501e6209c676407f830e07cc05240779c2e383470c806d1c25017602e89a3002d017603b8081049a01fc1cc800100b9020605b801680ff000470f4077802e348469d8d2f016e031469f40759f163e1c0758f8c80bb38dc0758e3880ab084c08a8113046e0954030404d8326008c08a820f012e09bc0e380b4802f01340118017055e284c130851d0262041413782b70805013600b826103220b543038a13038207b4078826f080607140da8075099222ba016c1f703ea0b3200ed0230d460a7400e83a0802f0a9400b4029888a0232011c20b0c41005e08b8017004600a40168f6f1eda102c18a84651ee500b63af8213022a07a402640298046005c0148f6d1c1e11dc0008d1e805300b423b802900460c54100805502fe375202ac27b0a4a1104000804f80c63492016c0290046005c1af8e0d1ef2035c7ba40298046005c7b7802908ee3482014c0550047005c08b802900461d7c109811502fa07a4016804f009b012c02685cb01121b9c015404f811a38747cd835b0093088c04180a6805b084c08a875f00920554016875f0092054c0aa8213022a05f42058315033e043c0308415045641ac12c874506c20c1c185801d05e5012608b8049009600aa024c2130ebe045c2058049060600aa024c11500c2095411b851106120c1c1e58361036d00ae109802b046d008e014804908ee013c18a82ff0046139419c88c106f20c7c2028118804711dc02e8ccd1c5622ec45381a91aae06541cd802280bb136c80e80011a6603bc04e404f80520124027831505fe01740bf8de480bb0c540148049009e0bfc0bf800119f1013e18a82ff08410126014801706be012470e8f9906b6018a024c34308423eac20480628053005c08b80290ebe084c08a817d03d20c54030808f009a01247cb404d84aa012c21a82d7082901260278e1f1f46102c02680770102231a016c0ff0dce2364044833280570b9c06080e520d500a618a8311002e00a47cb8fb31f6e38a47d880ad200619241ca87971f5e00040438d2f01fe3ed2014c3150622005c01488a700560cec37388d906c200b41f5402b9f463e7c7d0840b07f2095a014c311002e00a40e684e506722304477837906c20ebc18f4029862a229c0e6811b000238cc6ac88bb032a0e6c0d480239202017416582e8802f0c541008023002e00a4045875f04260c5408a806104aa04c408b8049046e00ac16380599b8237541cf8e1880931d7c1098315022a018412a819f05f2055420a822b20d60aec15e80e31cfa0ed46b4402b84aa04c408b8237058e1444184830707960d841708ceb1c920cc475e4029802e008c18a820100523e147078f8103ba018c1f384451c9900a60118017062a08040148049088211540318e788053038c6e0401780460c5410081171c223dec00b875f0426045403082550056105400080291a4100ae3af8213062a04540308255033e0be47c78eb91cee0b1c115823720d6096415d82bd0192366a00bc023062a3e247bd8f8f1c22005c1008f8b075208f420c8ff31fa241743cb81830f2639dc02a8d2100523ae47c384470d82213401580870122095c31783650702099403f405580023842011c3150402045c011805504260454023806100b2036c3af8255042604540cf82f900521054115906b00d60aec7ea82bd04da35aa06dc75f04260c5408a806104aa080411b860f0a220a24464405980aa1d7c1098315022a018412a819f05f208040238023022e036c02c823703ce14342888309060e0f2c0ac8361021a0b846a740db862a080402a8213008e)) (q (ReplayFast.packedGroup 6 0xf7c01c8f2f01aa398201cc01502c6002c818837d0002026c1c681de805f13b42708007002a13ac0158033009e003400b803b09d23c940148ef703921e3c13a81d91e4e188c06a837d1fc6085a015c0050047002400b8007007613ac27480230056019c0178e1b1c32039c14b8e0e805f03a402f402b802a37b46f480298a52017a011c03b002e008c0038015005200346f6878f04ea37e406a8dbc8053138403380291c7e38c409a8de5073e373a014c02907ca0f243b18fdb1f8624fc194830706c202c471581351fc23712011c4e90076001c00a8df71c5e019c72182510875005e27580171bae001c00b84eb0076008c0048e1c804700546f580671c4e14940bf4017800a0a9401d8007002a13ac27484e1001a3c247818eff00b63c2c2928e5b00f60762003c00909da005c01d84eb000e3d0c0268f3e800f001c01184ed0679008e2768017007613a4015800709da005c01185210f0d008e10e803a800f001c2768017007613ac2748ee11dda3ba4011809b1dc5008e003800d09da005c77484e91dda13ac770803b005e0a1c76f842d0a461f6200bc00700720034187803b004613b400384e900723bb41f2800d09c23b9c00b8ee31bce00f40ab83d907960dac3b18fdb1166103467d403d801a3bac1e687a70a52015c76f40398072001427680091bfd00e600b803b004613a427682ed06f6048c194830b079600e429480791e7500e6176837b06160f2c194825d079608e2011c03b09d613b4274801700120dec0918f3f06163cc41e58529047e227a00bc03b09d613b400b8f49054a109c79f40178012005c01d84e909da008c7b5852500b1008e1c6803a802f00ec27682ed06f60ca418583cb04ba39a2003c007054a13b400b803b007213a47a98f55007e0c547a74017854a015401c8007007613a427084ed1ea601a400b88271ea2011c20a803c802f1384274805509da001c01d8f531e9a00e41f2806900463d4402384152032005c109875f1e9e0e440a790030086148c79940238ec21e0c3b187b3079a0c04451821903fa008c089811500e207ea034c4ed000e37fa02ac00709da0a941ea403d86d60f2c2098dff104e3d4201cc4eb09da001c1528f3e80573d8c29080e31cdd001e27684e909d600ec2708007005600e40268f4300aa3cc4294803c80ab01a40378175120900e600384ed09d213ac01d84e1007213b427084e90156015468d8d1919920f3441387a70ec214a429087831a1a345c21188a280ab13a4276832f04d20f9449f874120321e7c2258eb0807300ac055801704261d7c08a8237047e05f4123825520d605e4209825907960f143b187651fb63f5445983f702da3432015c02b007201547b48f5f1ece01dc68c405580aa38247058e03199201de1f2852506ed01561e680df0002347201ccf491bfa00e47a2402b80aa05dc015400789da13ac003803b009a00847a1404d8a4200f60bf845e800f13b426e80770a52148402680831e6e008c01e800706cd020e2768020809b149429081b9009a3d9203bc03b043a00ec02cc17f08ad00ee27484ed00b23d6c03b8f350106001401d800900423d2c7ac824d20063f4436f8fd5204a3aac0618085818a3d72041c4ed00b2380203bc4ed00b201dc040c8f1007501de26e82ae80b3002400a84e9041a005427584e10102101c02c831d00fe01da040c01509c20204006823103920af43c7408180ce00147148e3b1c6608d46e3407f802a016a03bc01500ce10ac77b85291e1d01d608a811300e309c4085406d8002001466c81011cad00d6036803500060b6c17d406d870e00d4001806d00ce001407b406d800601ae00a8406806b0e1c0018035002a3bc4001801501c6396201ac003002a13a41f78ef4803701c422382670035000e02f803500d6000c036833b02e20c1c1b0806704d600146b080b91aad01b6001801504d60aa2001c17103c2019c0018005044e1084669406b80be00d423b8208806b017c0b88015001a017c0ca803500d637b419d835280d7005427587cd03b1017e1528059802a0164006806b002a003402f826b08d9017e00a800d00be0ab43808713218a041c2ef405f802a003403380051ab2358422a8d4c80b301641a2805f00d723f40eb842480bf017c033806b00da00141138dc51c6201c41f3802904ce40bc1a887b480db019c0bf806b811a00146f284551b75017e1c9824500ce3f4400281b31faa40940618e3a80bb099c3ca8369016101661a280588037006c05f80bb014e1b7c0be875104f9016600a81d900ba3c0477f8e5b00f601642108f0a80bb00540ec803501c605fc72e4059802a016c05b88cd1e4900d600a81d91e1a00d41ef8f211fe23f441b081b31faa037201ac015006900a62208028809f0d2400a811702c9011e0a98214802300440d1831506f60bb42968102804300440d18021062a0dec176852d0fca040a00bc0650426197c2e5829b04e2044c12a81ac802b00541028015022e008200ac0150856005a00ac017002a14ec13a803d008e41ac1b382c101c20bf43af4047802e0054845853b04ea00f404f858b06cd00f60c7881c803f054416c85ab070a145a00ac015119a005a00ac04f0426005c299801f00461d7c08a814f029a09c433d906b002a18fc16084730079007e00f834b009e007c0238017069e13a43af813100ba) (ReplayFast.packedGroup 6 0x4400680130076370473d8e7907ca00ca009c21300a1001e00a800300620b3c0038f7102e23df2003c015000e000c0188011059e10a420a800d00263ddc70683e9006601647ba83cb0825004e001803100220eb4153812902620ca40098069037d004e0028003006200441678429082a00347c983e90025001600180050061004e0018031001a011402c90190796168c209802b1f29001e06c8e74800b012c0ce8052800700340018013000e39947988005003e00ac06a8f3c800b001c00180131e62003473283e71bf600cc014800500023b7c68682130ebe007408a40078006001c7238013001a008400d801e8043031c753401b8026000c0038ea7001a391c01580d51d69001e01580210196000c003803700da0034001801f01aa006a01bc01b0006010c73840078006007c003801b8042004c00680031cce37f40158f490036032c00f40218026003400180211cce37f429a801f003600ac7a4401b803600fc7a1401b84ce110c0008d0f0036011c0688037051a15240244021800601540108007800636fc00683e70886001c0158e0500ba382a02ac00300da00340638043801a0f9c001801f088601843cf83610ec60d1c18340218a6a007a009c013061a000c0b8801f002a10bc0108eae802b01e4006401388ee004c0018171003e04f4006401380060d52006c003002a21b400a800300863d6c735800d003e1a8c0b8832900f63d02006c0150006015c7ac8043001a3aac7008067008e11dc7358c3518723d0411f805506c60d9400940679eb63aac00d808480af005400180210101010e001800d002a380402180011a2603fc7a08e011d56000468982a50056007c7ae806f0036011a00ac0310022005471c8057022607d444e4057806205141bf4015802a0032025c0310426066a01ec17d0079005601882cf0046005402b8131028a012a02bc0310222044c0be81f5007b00f4093404b809634e40348d3c809707e40348398802b00c400882cf085210540118329061204a41e5854f071608bc50788dd039a0cbc69e8cdf199e17f403883ed00fa240a008c057045a012a006c0031e6a00c4708800108663482001c00d000601aa006c00d00ce000c0028dd51c36370422280111c1e1a8c0b883290ce63832008c00d00ce000c00284271c3500360018015001a396477a8e991bd20d1477980771df6000400881e119f9005e222801680ff04540be807e807f00843d44007800e27f201ec03f03523f5401e40878cc6159c2e8403585ca0bbc10781ac80533ac401482a5003d00a601a8f39010e3d8401580291ed1021e19b80211dd500a601480cc800700a4001408380520efa03fc0291ffd00de014803680f700a407d4079805205fa03bc02900f501c6014809280df00a4156406980520cd2031c0291fad0186014825a802700a4009405f80521d7202dc02900c50166014889e80ab00a444d40458052400a01fc0291fa100f6014816a806b0aac19b8eea803f3d2c0148dff003e39a47a883cd00763cfc44f83e91ea603fc1fd401f867a3b8c00f8f4a806700fc474401f9bfe084c08a817d1d520b54799802b1eaa0b7c02440198052006200bc0290f7d00460148034801f00440198017001e007c02b8055007a0f040224057885213c4116811303f60acc08a4055802200cc01d801680a30b3c21484150572172c85381ee803f00f400b80110066003c2148213041e0154114822d01e20144273801e80ab003c01e8017002200cc1c4804b00a300ec022ccbf1b6601146db404b8712084c27881a7037a04ba022c029016500f6219800e807700a40714017802200cc0078017028a02a46b68d7307ca00f40894017802e08a40078d6d008a00ec278818920d5005e0078429002e01146b6803b042606b4835403b8052003c1678d4d09e210a401d84d903ba06f41ee81090bee167c09b404580520044019800f1ada32d46b983e5007a044c0a382a11add00f6014803c802f00a40088033001e08b46b68d7307ca005c01ec213007607746a64017805208b410c800f0852044c0f78147049611aa008c00f0056005c279801103a600f401d8029001e04a4153804b065204c40288098807b005c2148213059e0ae420f86dd0141005e2148017059e0112019cda1006636ac6aa80111b4a00f46cf828f00aa00ec1718d78807b00a402a803b0a724244801901900ae07f46aa83cd11d20bac01e83dd0bf6080a02bc00f214e066a02ac00f04261e2c47f4033805236840078d551af2111401981450ebe018c01d4053845241aa00bc213002e0452028c335074d0046008800e809f00a482e404d80520872023c0291b2a00ac6cb80470842364a023c02902e2365482e8fdb200640646c880531acd010e01484da807f00a43c8403d805203e201dc0291b6a00ec0bf8d80807736c46da8d71005205c40718da680730b2415d809e8067000465d402f822604540d081408057002c1a740298a3a002c26f4017845a13c400b402384260454167888d09da1ddc4fe8061082a08b400bd06b025e0a44028400b802e001c00a803b09d613a427084ed0056013c019802f004600a477d8015005201fc77e844107ca0f243b18fdb127e0ca4459903106fa005400581d9013619e4183837b03bd008e0038015005600343c784ed09c213ac019804f0046005c01d84e904ea))) (q (q (ReplayFast.packedGroup 4 0x7dc03f4005800600c400b800500a6012a002c005001e003400a804d1d0100560018031085200540fe81f5041e006c00e8111025a049c26e8039010e07aa00ec00f000600c41678131028a020c465401b828203c408881e3024d005600180170062003408981fb024a01e400a4017806210a40fb8074802b003c001803103a60a6466e80011b8900160018031059e003c00682a70252001406981310652013c03c87891d0e16ec742400f800600c40098015075a0a9c09481310652005c00d8001003a01a4007802b1a91003e00b8003002a001c0068041001d00760018031002a006c000800d002e0fa41d68013059e00746a1400f8146003a00ec0330019006e0068017002a001c0018777014605c4007804100f238c200bc015002e000c0188011001a01e40b88e2e802f001c0018031002a00040088013075a005c00683cd0eee028c6a5800f088a099c14240179c8200046a340158056003400a83e90026006c00e801700663eaa00ec0171c4d006e026800c802b004c003800300620044214800d00560054133801b07ce1e5419f83ab0f6a1d94007866b019e3f541dd83b702fa06a408a820f005a01ca00dc4451f5238941e6805f0c920c547d3401580763eb2009c003004600c2003c00d002a001c0098065007639d2009c0030062) (ReplayFast.packedGroup 3 0x2475d8dd5001f0f340384009800600c40fa8009007a0442004c0030062084c0fe8007000a04c40a280830745001e0028003006200440068e531bc600ec76283ad08a50016001803100220034003800f000a002408a817d002a012c0178e931d2206640158e94802b0054004c0030062004400780051b9a00341098e9300f2016c744844508563a52002c005000600c400481f50335002601884290036083c01a81fa800b000c1148005002e002409740178396000a002c00f000a00340038017035201e403182671d15005e00a81fd001e000c009800d07a6007403c8e86802b00548528002802b000c003803104b2)) (q (ReplayFast.packedGroup 2 0x408981310f16001c00282cf001a393c66a800900463942004c069087a0ca40948e4a8003001c002800300620b3c00681fd042600046dd8e4f001e3942000c0030062084c003800508520b3c00683e900123b746ee88e90ec63f6c0008cf3075a051401380251d8500260018031042607f40038005001a) (ReplayFast.packedGroup 1 0x400583ee8003000c01882cf000a00043c58411000e000c0188001022604c43c58005002600241e58309065201a41d14009801a001c00c80030062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29125 : (runProg 6 (evenMask 217) (s29125,get4 s29125 0) p29125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h70 h73 h74 h89 h98 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u6 := (R u70 Z247 70)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s29125 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4751,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1327,Z5358,Z1327,Z1327⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z6332 u77 77),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3061,(R (R Z7220 u74 74) u105 105),Z3061,Z3061⟩⟩,⟨⟨(R u2 Z476 2),Z4937,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u32 Z1523 32),Z5693,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2390 112),(R Z6604 u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3260,(R Z7367 u75 75),Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5042,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z5867,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6798,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3505,(R Z7532 u105 105),Z3505,Z3505⟩⟩,⟨⟨Z1104,Z5185,Z1104,Z1104⟩,⟨Z1988,Z6164,Z1988,Z1988⟩,⟨(R u119 Z2823 119),(R Z7079 u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3760,Z7664,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4807,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1378,Z5415,Z1378,Z1378⟩,⟨(R u112 Z2279 112),Z6396,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3113,(R Z7259 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z588,Z4958,Z588,Z588⟩,⟨(R u96 Z1561 96),Z5738,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),Z6668,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3331,(R Z7405 u77 77),Z3331,Z3331⟩⟩,⟨⟨Z967,Z5063,Z967,Z967⟩,⟨(R (R Z1813 u67 67) u97 97),Z5960,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u49 Z2687 49),(R Z6822 u105 105),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3536,(R Z7551 u105 105),Z3536,Z3536⟩⟩,⟨⟨Z1139,Z5224,Z1139,Z1139⟩,⟨(R u48 Z2038 48),(R Z6188 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2864 u55 55),(R Z7138 u105 105),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3823,(R Z7779 u105 105),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z309,Z4878,Z309,Z309⟩,⟨(R u32 Z1431 32),Z5506,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2312,Z6440,Z2312,Z2312⟩,⟨(R Z3154 u121 121),(R Z7290 u74 74),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z677,Z4981,Z677,Z677⟩,⟨(R u96 Z1603 96),Z5786,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2474 112),Z6742,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3397,(R (R Z7454 u77 77) u105 105),Z3397,Z3397⟩⟩,⟨⟨Z1016,Z5101,Z1016,Z1016⟩,⟨(R u98 Z1856 98),Z6012,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2736,(R Z6868 u105 105),Z2736,Z2736⟩,⟨Z3647,(R Z7598 u105 105),Z3647,Z3647⟩⟩,⟨⟨Z1186,Z5259,Z1186,Z1186⟩,⟨Z2084,(R Z6240 u75 75),Z2084,Z2084⟩,⟨Z2984,(R (R Z7176 u74 74) u75 75),Z2984,Z2984⟩,Z3861⟩⟩,⟨⟨⟨Z359,Z4921,Z359,Z359⟩,⟨Z1480,Z5582,Z1480,Z1480⟩,⟨(R u48 Z2352 48),Z6488,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3191,(R Z7318 u75 75),Z3191,Z3191⟩⟩,⟨⟨Z743,Z5006,Z743,Z743⟩,⟨(R u32 Z1640 32),Z5840,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6773 u75 75),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3447,Z7492,Z3447,Z3447⟩⟩,⟨⟨Z1041,Z5143,Z1041,Z1041⟩,⟨Z1924,Z6121,Z1924,Z1924⟩,⟨Z2774,(R Z7052 u74 74),Z2774,Z2774⟩,⟨Z3697,Z7624,Z3697,Z3697⟩⟩,⟨⟨(R u32 Z1221 32),Z5290,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2198,(R Z6297 u77 77),Z2198,Z2198⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7199 u74 74) u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4760,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1333,Z5372,Z1333,Z1333⟩,⟨(R u48 Z2248 48),(R Z6344 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3075,(R Z7225 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z518,Z4941,Z518,Z518⟩,⟨(R u32 Z1533 32),Z5698,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),Z6612,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7375 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5050,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5871,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2664,Z6804,Z2664,Z2664⟩,⟨Z3515,Z7537,Z3515,Z3515⟩⟩,⟨⟨(R Z1121 u6 6),Z5192,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z2002 u55 55),(R (R Z6172 u74 74) u75 75),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2830 119),(R Z7088 u105 105),(R u119 Z2830 119),(R u119 Z2830 119)⟩,⟨Z3764,(R Z7668 u105 105),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4818,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u89 Z1397 89),Z5459,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2286 112),Z6402,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3120,(R (R Z7265 u74 74) u105 105),Z3120,Z3120⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4967,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1575 32),Z5744,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2437 112),Z6684,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3339,(R Z7415 u77 77),Z3339,Z3339⟩⟩,⟨⟨(R Z984 u81 81),Z5067,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1818,(R Z5968 u75 75),Z1818,Z1818⟩,⟨(R u49 Z2700 49),Z6828,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3589,Z7559,Z3589,Z3589⟩⟩,⟨⟨Z1148,Z5231,Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R Z6203 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2870 119),Z7143,(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z3830,Z7794,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4896,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),Z5529,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2316,Z6458,Z2316,Z2316⟩,⟨Z3163,(R (R Z7295 u75 75) u77 77),Z3163,Z3163⟩⟩,⟨⟨(R Z695 u6 6),Z4991,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1607 96),Z5807,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2478 112),(R Z6751 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3427,(R (R Z7461 u77 77) u105 105),Z3427,Z3427⟩⟩,⟨⟨Z1021,Z5110,Z1021,Z1021⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨Z2754,Z6882,Z2754,Z2754⟩,⟨Z3656,Z7604,Z3656,Z3656⟩⟩,⟨⟨(R u119 Z1190 119),Z5263,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6248 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7182 u74 74) u75 75),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3866⟩⟩,⟨⟨⟨(R Z375 u6 6),Z4925,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R Z1488 u25 25),Z5597,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2362 48),(R Z6574 u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3210,(R Z7324 u75 75),Z3210,Z3210⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5018,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1645 96),Z5853,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6780 u77 77),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3454,Z7496,Z3454,Z3454⟩⟩,⟨⟨(R Z1064 u17 17),Z5147,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z1948 u6 6),Z6136,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R Z2781 u114 114),(R Z7056 u75 75),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3704,Z7631,Z3704,Z3704⟩⟩,⟨⟨(R u96 Z1238 96),Z5303,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2205,(R Z6304 u77 77),Z2205,Z2205⟩,⟨Z3034,(R Z7203 u74 74),Z3034,Z3034⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨Z158,Z4776,Z158,Z158⟩,⟨(R u89 Z1340 89),Z5380,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2259 48),Z6353,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3099,(R (R Z7231 u74 74) u105 105),Z3099,Z3099⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4945,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5706,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2409 48),Z6628,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7390 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5055,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5895 u77 77),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2674,Z6810,Z2674,Z2674⟩,⟨Z3522,Z7541,Z3522,Z3522⟩⟩,⟨⟨(R u70 Z1127 70),Z5196,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u119 Z2015 119),(R Z6178 u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2834 119),Z7098,(R u119 Z2834 119),(R u119 Z2834 119)⟩,⟨Z3771,Z7681,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4843,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R Z1411 u75 75),Z5480,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2302,Z6418,Z2302,Z2302⟩,⟨(R Z3127 u57 57),(R Z7271 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z621,Z4971,Z621,Z621⟩,⟨(R u32 Z1579 32),Z5750,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2459 48),Z6712,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3357,(R Z7420 u77 77),Z3357,Z3357⟩⟩,⟨⟨Z989,Z5071,Z989,Z989⟩,⟨Z1843,Z5981,Z1843,Z1843⟩,⟨(R u113 Z2714 113),Z6858,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3615,Z7569,Z3615,Z3615⟩⟩,⟨⟨Z1160,Z5242,Z1160,Z1160⟩,⟨(R u112 Z2061 112),(R Z6216 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,Z7149,Z2958,Z2958⟩,⟨Z3847,(R Z7798 u105 105),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z336,Z4904,Z336,Z336⟩,⟨(R u96 Z1452 96),Z5548,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z6465 u105 105),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3175,(R (R Z7304 u75 75) u77 77),Z3175,Z3175⟩⟩,⟨⟨Z735,Z4995,Z735,Z735⟩,⟨(R u32 Z1628 32),Z5815,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2482 112),(R Z6762 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3433,(R Z7466 u77 77),Z3433,Z3433⟩⟩,⟨⟨Z1028,Z5132,Z1028,Z1028⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6109 u77 77),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2758,(R Z7039 u74 74),Z2758,Z2758⟩,⟨Z3666,Z7609,Z3666,Z3666⟩⟩,⟨⟨Z1195,Z5267,Z1195,Z1195⟩,⟨(R Z2158 u34 34),(R Z6272 u75 75),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z2998 u114 114),(R (R Z7188 u74 74) u77 77),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3870⟩⟩,⟨⟨⟨(R u70 Z380 70),Z4929,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u89 Z1505 89),Z5652,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2376 112),Z6584,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3235 u55 55),(R Z7331 u75 75),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z775 u75 75),Z5028,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1649 96),Z5857,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2616 113),(R (R Z6786 u77 77) u105 105),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3462,Z7503,Z3462,Z3462⟩⟩,⟨⟨Z1070,Z5164,Z1070,Z1070⟩,⟨(R u98 Z1956 98),(R Z6142 u105 105),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u119 Z2815 119),(R Z7065 u75 75),(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3719,Z7654,Z3719,Z3719⟩⟩,⟨⟨(R u96 Z1247 96),Z5308,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2212,(R Z6316 u77 77),Z2212,Z2212⟩,⟨(R Z3046 u121 121),(R Z7209 u74 74),(R Z3046 u121 121),(R Z3046 u121 121)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨Z184,Z4782,Z184,Z184⟩,⟨Z1360,Z5410,Z1360,Z1360⟩,⟨(R u112 Z2269 112),Z6372,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3105,(R Z7236 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z565,Z4949,Z565,Z565⟩,⟨(R u96 Z1557 96),Z5727,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2429 112),(R Z6648 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3322,(R Z7399 u77 77),Z3322,Z3322⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5059,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5934,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2678 u114 114),Z6815,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3530,(R Z7546 u105 105),Z3530,Z3530⟩⟩,⟨⟨(R u70 Z1133 70),Z5203,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u119 Z2020 119),(R Z6182 u74 74),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2838 119),Z7110,(R u119 Z2838 119),(R u119 Z2838 119)⟩,⟨Z3794,Z7773,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z4858,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u32 Z1420 32),Z5493,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2307,(R Z6423 u105 105),Z2307,Z2307⟩,⟨Z3135,(R (R Z7276 u74 74) u105 105),Z3135,Z3135⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4976,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5760,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),Z6734,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3392,(R (R Z7427 u77 77) u105 105),Z3392,Z3392⟩⟩,⟨⟨Z999,Z5083,Z999,Z999⟩,⟨(R u98 Z1847 98),Z5998,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2724 113),(R Z6863 u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3619,Z7575,Z3619,Z3619⟩⟩,⟨⟨Z1175,Z5253,Z1175,Z1175⟩,⟨(R u112 Z2070 112),(R Z6232 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7157 u105 105),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3856,Z7811,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4911,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1466,Z5576,Z1466,Z1466⟩,⟨Z2348,Z6474,Z2348,Z2348⟩,⟨Z3181,(R Z7308 u75 75),Z3181,Z3181⟩⟩,⟨⟨Z739,Z5000,Z739,Z739⟩,⟨(R u32 Z1633 32),Z5827,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2487 112),(R Z6766 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3439,(R (R Z7471 u77 77) u105 105),Z3439,Z3439⟩⟩,⟨⟨Z1037,Z5139,Z1037,Z1037⟩,⟨Z1899,Z6114,Z1899,Z1899⟩,⟨Z2763,(R (R Z7046 u74 74) u105 105),Z2763,Z2763⟩,⟨Z3675,(R Z7613 u105 105),Z3675,Z3675⟩⟩,⟨⟨(R u32 Z1215 32),Z5280,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2179 98),(R Z6288 u75 75),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3009,(R (R Z7194 u74 74) u77 77),Z3009,Z3009⟩,Z3874⟩⟩,⟨⟨⟨Z471,Z4933,Z471,Z471⟩,⟨Z1519,Z5671,Z1519,Z1519⟩,⟨(R u112 Z2386 112),Z6598,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u119 Z3251 119),(R Z7340 u75 75),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5033,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z5863,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2646,(R Z6792 u77 77),Z2646,Z2646⟩,⟨Z3498,Z7507,Z3498,Z3498⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5177,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u98 (R u70 Z1968 70) 98),Z6148,(R u98 (R u70 Z1968 70) 98),(R u98 (R u70 Z1968 70) 98)⟩,⟨(R u119 Z2819 119),(R Z7073 u77 77),(R u119 Z2819 119),(R u119 Z2819 119)⟩,⟨Z3735,Z7659,Z3735,Z3735⟩⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),Z5324,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z6324 u77 77) u105 105),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R Z3051 u121 121),(R Z7214 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4753,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1328 u25 25),Z5362,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2242,(R Z6338 u77 77),Z2242,Z2242⟩,⟨Z3066,(R Z7221 u74 74),Z3066,Z3066⟩⟩,⟨⟨(R u2 Z477 2),Z4938,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u32 Z1530 32),Z5694,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2401,Z6606,Z2401,Z2401⟩,⟨Z3264,(R (R Z7370 u75 75) u105 105),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5044,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z5868,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6799 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3506,Z7533,Z3506,Z3506⟩⟩,⟨⟨(R Z1116 u6 6),Z5186,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1990,Z6166,Z1990,Z1990⟩,⟨(R u119 Z2827 119),Z7083,(R u119 Z2827 119),(R u119 Z2827 119)⟩,⟨Z3761,Z7665,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4808,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1379,Z5417,Z1379,Z1379⟩,⟨(R u112 Z2280 112),Z6398,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3114,(R Z7260 u74 74),Z3114,Z3114⟩⟩,⟨⟨Z590,Z4960,Z590,Z590⟩,⟨Z1572,Z5741,Z1572,Z1572⟩,⟨(R u112 Z2434 112),Z6670,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3333,(R Z7409 u77 77),Z3333,Z3333⟩⟩,⟨⟨Z969,Z5064,Z969,Z969⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z5962 u74 74),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u49 Z2688 49),Z6824,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3564,Z7552,Z3564,Z3564⟩⟩,⟨⟨(R u70 Z1140 70),Z5225,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u48 Z2039 48),(R Z6198 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2865 u55 55),Z7139,(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3826,(R Z7781 u105 105),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z310,Z4884,Z310,Z310⟩,⟨(R u32 Z1432 32),Z5507,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2313,Z6444,Z2313,Z2313⟩,⟨(R Z3156 u121 121),(R Z7292 u74 74),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z678,Z4983,Z678,Z678⟩,⟨(R u96 Z1604 96),Z5788,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2475 112),Z6746,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3399,(R Z7455 u77 77),Z3399,Z3399⟩⟩,⟨⟨Z1017,Z5103,Z1017,Z1017⟩,⟨(R u98 Z1859 98),Z6018,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2748,Z6871,Z2748,Z2748⟩,⟨Z3649,Z7600,Z3649,Z3649⟩⟩,⟨⟨(R u119 Z1187 119),Z5260,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6244 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2985,(R (R Z7179 u74 74) u75 75),Z2985,Z2985⟩,Z3862⟩⟩,⟨⟨⟨Z360,Z4922,Z360,Z360⟩,⟨Z1481,Z5583,Z1481,Z1481⟩,⟨(R u48 Z2359 48),Z6490,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3192,(R Z7319 u75 75),Z3192,Z3192⟩⟩,⟨⟨Z747,Z5007,Z747,Z747⟩,⟨(R u32 Z1642 32),Z5846,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2603 113),(R Z6777 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3449,Z7493,Z3449,Z3449⟩⟩,⟨⟨Z1042,Z5144,Z1042,Z1042⟩,⟨Z1927,Z6122,Z1927,Z1927⟩,⟨Z2775,(R (R Z7053 u75 75) u77 77),Z2775,Z2775⟩,⟨Z3699,Z7625,Z3699,Z3699⟩⟩,⟨⟨(R u96 Z1229 96),Z5293,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2202,(R Z6298 u77 77),Z2202,Z2202⟩,⟨Z3030,(R (R Z7200 u74 74) u77 77),Z3030,Z3030⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4763,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u89 Z1335 89),Z5375,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2249 48),(R Z6346 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3077,(R Z7226 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z519,Z4942,Z519,Z519⟩,⟨(R u32 Z1534 32),Z5699,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),Z6620,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7376 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z920,Z5051,Z920,Z920⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5872,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2671,Z6805,Z2671,Z2671⟩,⟨Z3517,Z7538,Z3517,Z3517⟩⟩,⟨⟨Z1122,Z5193,Z1122,Z1122⟩,⟨(R u119 Z2006 119),(R (R Z6174 u74 74) u77 77),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2831 119),Z7090,(R u119 Z2831 119),(R u119 Z2831 119)⟩,⟨Z3765,(R Z7670 u105 105),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4820,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u89 Z1399 89),Z5470,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2287 112),Z6404,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3121,(R Z7266 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4968,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1576 32),Z5745,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2456 48),Z6686,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3341,(R (R Z7416 u77 77) u105 105),Z3341,Z3341⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5068,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1824,Z5974,Z1824,Z1824⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6848,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3593,Z7560,Z3593,Z3593⟩⟩,⟨⟨Z1149,Z5233,Z1149,Z1149⟩,⟨(R u48 Z2048 48),(R (R Z6208 u74 74) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2873 119),Z7144,(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z3831,Z7795,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z325 u3 3),Z4897,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u96 Z1446 96),Z5537,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2335,Z6460,Z2335,Z2335⟩,⟨Z3165,(R (R Z7298 u75 75) u77 77),Z3165,Z3165⟩⟩,⟨⟨(R Z697 u6 6),Z4992,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1608 96),Z5808,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2479 112),(R Z6752 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3428,(R Z7462 u77 77),Z3428,Z3428⟩⟩,⟨⟨Z1023,Z5116,Z1023,Z1023⟩,⟨Z1873,(R Z6102 u74 74),Z1873,Z1873⟩,⟨(R Z2755 u50 50),Z6883,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3660,(R Z7605 u105 105),Z3660,Z3660⟩⟩,⟨⟨(R u119 Z1192 119),Z5264,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2136,(R Z6260 u75 75),Z2136,Z2136⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7183 u74 74) u75 75),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3867⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4926,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R Z1489 u25 25),Z5603,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2363 48),(R Z6576 u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3211,(R (R Z7325 u75 75) u105 105),Z3211,Z3211⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5019,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1646 96),Z5854,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6781 u77 77),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3455,Z7498,Z3455,Z3455⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5152,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1950 u6 6) u34 34),Z6138,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨(R Z2782 u114 114),(R Z7060 u75 75),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3708,Z7632,Z3708,Z3708⟩⟩,⟨⟨(R u96 Z1242 96),Z5304,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2208,(R Z6313 u77 77),Z2208,Z2208⟩,⟨Z3035,(R Z7206 u74 74),Z3035,Z3035⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨Z159,Z4778,Z159,Z159⟩,⟨(R u89 Z1342 89),Z5389,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2260 48),Z6356,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3101,(R Z7232 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4946,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5707,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2410 48),(R Z6632 u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7395 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5056,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5903,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R Z2675 u114 114),(R Z6811 u105 105),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3524,Z7543,Z3524,Z3524⟩⟩,⟨⟨Z1128,Z5197,Z1128,Z1128⟩,⟨Z2016,(R Z6179 u74 74),Z2016,Z2016⟩,⟨(R u119 Z2835 119),Z7099,(R u119 Z2835 119),(R u119 Z2835 119)⟩,⟨Z3773,Z7685,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z4848,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨Z1413,Z5484,Z1413,Z1413⟩,⟨Z2304,Z6420,Z2304,Z2304⟩,⟨(R Z3130 u57 57),(R (R Z7272 u74 74) u105 105),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z622,Z4972,Z622,Z622⟩,⟨(R u32 Z1580 32),Z5751,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),(R Z6731 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3384,(R Z7421 u77 77),Z3384,Z3384⟩⟩,⟨⟨Z992,Z5072,Z992,Z992⟩,⟨(R Z1844 u34 34),Z5982,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6860,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3616,Z7570,Z3616,Z3616⟩⟩,⟨⟨Z1165,Z5243,Z1165,Z1165⟩,⟨(R u112 Z2064 112),(R Z6224 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,(R Z7152 u105 105),Z2959,Z2959⟩,⟨Z3852,(R Z7800 u105 105),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z346,Z4905,Z346,Z346⟩,⟨(R u96 Z1456 96),Z5561,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2345 u77 77),(R Z6468 u105 105),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3176,(R (R Z7305 u75 75) u77 77),Z3176,Z3176⟩⟩,⟨⟨Z736,Z4996,Z736,Z736⟩,⟨(R u32 Z1629 32),Z5816,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),(R Z6763 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3434,(R Z7467 u77 77),Z3434,Z3434⟩⟩,⟨⟨Z1029,Z5133,Z1029,Z1029⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6110 u77 77),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2759 u50 50),(R Z7041 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3668,Z7610,Z3668,Z3668⟩⟩,⟨⟨(R u32 Z1206 32),Z5272,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2161 u34 34),(R Z6274 u75 75),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2999,(R (R Z7189 u74 74) u77 77),Z2999,Z2999⟩,Z3871⟩⟩,⟨⟨⟨(R u70 Z382 70),Z4930,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1507,Z5657,Z1507,Z1507⟩,⟨(R u112 Z2377 112),Z6592,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3236 u55 55),(R Z7334 u75 75),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z777,Z5029,Z777,Z777⟩,⟨(R u96 Z1650 96),Z5859,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2617 113),(R Z6787 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,Z7504,Z3464,Z3464⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5166,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u98 (R u70 Z1957 70) 98),(R Z6143 u105 105),(R u98 (R u70 Z1957 70) 98),(R u98 (R u70 Z1957 70) 98)⟩,⟨(R u119 Z2816 119),(R Z7066 u75 75),(R u119 Z2816 119),(R u119 Z2816 119)⟩,⟨Z3724,Z7655,Z3724,Z3724⟩⟩,⟨⟨(R u89 Z1281 89),Z5309,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2223,(R Z6318 u77 77),Z2223,Z2223⟩,⟨(R Z3047 u121 121),(R Z7210 u74 74),(R Z3047 u121 121),(R Z3047 u121 121)⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨Z185,Z4783,Z185,Z185⟩,⟨Z1368,Z5411,Z1368,Z1368⟩,⟨(R u112 Z2273 112),(R Z6376 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3107,(R Z7237 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z567,Z4950,Z567,Z567⟩,⟨(R u96 Z1558 96),Z5730,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2430 112),(R Z6652 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3324,(R Z7402 u77 77),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5060,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z5943,Z1796,Z1796⟩,⟨(R Z2680 u114 114),Z6816,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3531,(R Z7547 u105 105),Z3531,Z3531⟩⟩,⟨⟨Z1134,Z5211,Z1134,Z1134⟩,⟨(R u119 Z2022 119),(R Z6184 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2839 119),(R Z7111 u105 105),(R u119 Z2839 119),(R u119 Z2839 119)⟩,⟨Z3799,Z7775,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4865,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u32 Z1425 32),Z5498,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2308,(R Z6424 u105 105),Z2308,Z2308⟩,⟨Z3146,(R (R Z7277 u74 74) u105 105),Z3146,Z3146⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4977,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5783,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),Z6739,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3393,(R Z7431 u77 77),Z3393,Z3393⟩⟩,⟨⟨Z1002,Z5091,Z1002,Z1002⟩,⟨(R u98 Z1848 98),Z6000,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2725 113),(R Z6864 u105 105),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3620,Z7576,Z3620,Z3620⟩⟩,⟨⟨(R u119 Z1178 119),Z5256,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u112 Z2071 112),(R (R Z6234 u75 75) u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7173 u74 74) u75 75) u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3858,(R Z7832 u105 105),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4913,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1474,Z5577,Z1474,Z1474⟩,⟨(R u48 Z2349 48),Z6476,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3182,(R Z7311 u75 75),Z3182,Z3182⟩⟩,⟨⟨Z740,Z5001,Z740,Z740⟩,⟨(R u32 Z1635 32),Z5830,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6767 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3443,(R (R Z7472 u77 77) u105 105),Z3443,Z3443⟩⟩,⟨⟨Z1038,Z5140,Z1038,Z1038⟩,⟨(R (R Z1920 u69 69) u97 97),Z6116,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2764,(R Z7047 u74 74),Z2764,Z2764⟩,⟨Z3677,(R Z7616 u105 105),Z3677,Z3677⟩⟩,⟨⟨(R u32 Z1216 32),Z5284,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6290 u75 75),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3018,(R (R (R Z7195 u74 74) u77 77) u105 105),Z3018,Z3018⟩,Z3875⟩⟩,⟨⟨⟨Z472,Z4934,Z472,Z472⟩,⟨(R u32 Z1520 32),Z5679,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2387 112),Z6600,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u119 Z3252 119),(R Z7341 u75 75),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5034,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z5864,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2647,Z6793,Z2647,Z2647⟩,⟨Z3500,Z7510,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5178,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u98 (R u70 Z1969 70) 98),Z6152,(R u98 (R u70 Z1969 70) 98),(R u98 (R u70 Z1969 70) 98)⟩,⟨(R u119 Z2820 119),(R Z7074 u77 77),(R u119 Z2820 119),(R u119 Z2820 119)⟩,⟨Z3756,(R Z7660 u105 105),Z3756,Z3756⟩⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5342,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z6326 u77 77),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3052,(R Z7215 u74 74),Z3052,Z3052⟩,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4754,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1329 u25 25),Z5368,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2243 48),(R Z6340 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3068,(R Z7222 u74 74),Z3068,Z3068⟩⟩,⟨⟨Z478,Z4939,Z478,Z478⟩,⟨(R u32 Z1531 32),Z5695,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2402 48),Z6608,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7371 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z883,Z5046,Z883,Z883⟩,⟨(R u98 Z1749 98),Z5869,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2660,Z6801,Z2660,Z2660⟩,⟨Z3510,Z7534,Z3510,Z3510⟩⟩,⟨⟨(R Z1119 u6 6),Z5189,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1992,Z6168,Z1992,Z1992⟩,⟨(R u119 Z2828 119),Z7086,(R u119 Z2828 119),(R u119 Z2828 119)⟩,⟨Z3762,Z7666,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4811,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1380,Z5448,Z1380,Z1380⟩,⟨(R u112 Z2281 112),Z6400,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3115,(R Z7263 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z591,Z4965,Z591,Z591⟩,⟨(R u32 Z1573 32),Z5742,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),Z6672,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3335,(R Z7410 u77 77),Z3335,Z3335⟩⟩,⟨⟨Z971,Z5065,Z971,Z971⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z5964 u74 74),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u49 Z2698 49),Z6826,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3566,Z7555,Z3566,Z3566⟩⟩,⟨⟨(R u70 Z1141 70),Z5229,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u48 Z2044 48),(R Z6200 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2866,Z7140,Z2866,Z2866⟩,⟨Z3827,Z7785,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z320,Z4889,Z320,Z320⟩,⟨(R u96 Z1440 96),Z5508,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,Z6448,Z2314,Z2314⟩,⟨(R Z3157 u121 121),(R (R Z7293 u75 75) u77 77),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z692 u6 6),Z4985,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1605 96),Z5801,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2476 112),(R (R Z6749 u74 74) u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3424,(R Z7459 u77 77),Z3424,Z3424⟩⟩,⟨⟨Z1018,Z5104,Z1018,Z1018⟩,⟨(R u98 Z1860 98),Z6020,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2749,Z6876,Z2749,Z2749⟩,⟨Z3651,Z7602,Z3651,Z3651⟩⟩,⟨⟨Z1188,Z5261,Z1188,Z1188⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6245 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R (R Z7180 u74 74) u75 75),Z2988,Z2988⟩,Z3863⟩⟩,⟨⟨⟨Z372,Z4923,Z372,Z372⟩,⟨Z1482,Z5585,Z1482,Z1482⟩,⟨(R u48 Z2360 48),Z6492,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3207,(R Z7320 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z748,Z5013,Z748,Z748⟩,⟨(R u96 Z1643 96),Z5849,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2604 113),(R Z6778 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3451,(R Z7494 u105 105),Z3451,Z3451⟩⟩,⟨⟨Z1057,Z5145,Z1057,Z1057⟩,⟨Z1932,Z6124,Z1932,Z1932⟩,⟨Z2776,(R Z7054 u75 75),Z2776,Z2776⟩,⟨Z3701,Z7626,Z3701,Z3701⟩⟩,⟨⟨(R u96 Z1232 96),Z5297,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2203,(R Z6300 u77 77),Z2203,Z2203⟩,⟨Z3031,(R (R Z7201 u74 74) u77 77),Z3031,Z3031⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z4767,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u89 Z1337 89),Z5376,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2254 48),(R Z6348 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3078,(R Z7229 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z522,Z4943,Z522,Z522⟩,⟨(R u32 Z1535 32),Z5700,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),Z6624,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7377 u75 75) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5053,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1765,Z5883,Z1765,Z1765⟩,⟨Z2672,Z6806,Z2672,Z2672⟩,⟨Z3519,(R Z7539 u105 105),Z3519,Z3519⟩⟩,⟨⟨Z1125,Z5194,Z1125,Z1125⟩,⟨(R u119 Z2009 119),(R (R Z6175 u74 74) u77 77),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2832 119),Z7093,(R u119 Z2832 119),(R u119 Z2832 119)⟩,⟨Z3767,(R Z7671 u105 105),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4821,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u89 Z1401 89),Z5472,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2295,Z6414,Z2295,Z2295⟩,⟨Z3125,(R Z7267 u74 74),Z3125,Z3125⟩⟩,⟨⟨(R Z616 u75 75),Z4969,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1577 32),Z5746,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2457 48),Z6688,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3353,(R Z7417 u77 77),Z3353,Z3353⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5069,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1826,Z5978,Z1826,Z1826⟩,⟨(R u113 Z2712 113),(R Z6849 u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3613,Z7564,Z3613,Z3613⟩⟩,⟨⟨Z1151,Z5236,Z1151,Z1151⟩,⟨(R u48 Z2050 48),(R Z6212 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2892,(R Z7145 u105 105),Z2892,Z2892⟩,⟨Z3832,Z7796,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4900,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z5540,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2342 u105 105),Z6462,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3166,(R (R Z7299 u75 75) u77 77),Z3166,Z3166⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4993,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1624,Z5809,Z1624,Z1624⟩,⟨(R u112 Z2480 112),(R Z6756 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3430,(R Z7463 u77 77),Z3430,Z3430⟩⟩,⟨⟨Z1025,Z5122,Z1025,Z1025⟩,⟨Z1879,(R Z6104 u74 74),Z1879,Z1879⟩,⟨(R Z2756 u50 50),(R (R Z7037 u74 74) u75 75),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3663,Z7606,Z3663,Z3663⟩⟩,⟨⟨(R u119 Z1193 119),Z5265,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2146,(R Z6264 u75 75),Z2146,Z2146⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7186 u74 74) u75 75),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3868⟩⟩,⟨⟨⟨Z378,Z4927,Z378,Z378⟩,⟨(R u89 Z1497 89),Z5624,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2364 48),Z6580,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3233 u55 55),(R Z7327 u75 75),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5020,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1647 96),Z5855,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6784 u77 77),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3456,Z7499,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5156,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u98 Z1951 98),Z6140,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2783 u114 114),(R (R Z7061 u75 75) u105 105),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3710,Z7652,Z3710,Z3710⟩⟩,⟨⟨(R u96 Z1244 96),Z5305,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2209,(R Z6314 u77 77),Z2209,Z2209⟩,⟨Z3044,(R Z7207 u74 74),Z3044,Z3044⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨Z161,Z4779,Z161,Z161⟩,⟨Z1348,Z5391,Z1348,Z1348⟩,⟨(R u48 Z2261 48),Z6368,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3103,(R Z7233 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4947,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5712,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2411 48),(R Z6636 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3318,(R Z7397 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5057,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5922,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2676 u114 114),Z6812,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3525,Z7544,Z3525,Z3525⟩⟩,⟨⟨(R u70 Z1129 70),Z5198,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2018,(R Z6180 u74 74),Z2018,Z2018⟩,⟨(R u119 Z2836 119),(R Z7100 u105 105),(R u119 Z2836 119),(R u119 Z2836 119)⟩,⟨Z3774,Z7686,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z4854,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨(R u32 Z1414 32),Z5486,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2305,(R Z6421 u105 105),Z2305,Z2305⟩,⟨(R Z3131 u57 57),(R (R Z7273 u74 74) u105 105),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z628,Z4973,Z628,Z628⟩,⟨(R u32 Z1581 32),Z5752,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2462 48),(R Z6732 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3385,(R Z7422 u77 77),Z3385,Z3385⟩⟩,⟨⟨Z993,Z5077,Z993,Z993⟩,⟨(R u98 Z1845 98),Z5994,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6861,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3617,(R Z7571 u105 105),Z3617,Z3617⟩⟩,⟨⟨(R Z1172 u55 55),Z5247,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u112 Z2065 112),(R Z6228 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,(R Z7155 u105 105),Z2962,Z2962⟩,⟨Z3854,(R Z7801 u105 105),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4907,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),Z5573,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2346 u77 77) u105 105),Z6469,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3179,(R (R Z7306 u75 75) u77 77),Z3179,Z3179⟩⟩,⟨⟨Z737,Z4997,Z737,Z737⟩,⟨(R u32 Z1631 32),Z5823,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2484 112),(R (R Z6764 u75 75) u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3436,(R (R Z7468 u77 77) u105 105),Z3436,Z3436⟩⟩,⟨⟨Z1031,Z5137,Z1031,Z1031⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6111 u77 77),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2760 u50 50),(R Z7044 u74 74),(R Z2760 u50 50),(R Z2760 u50 50)⟩,⟨Z3670,Z7611,Z3670,Z3670⟩⟩,⟨⟨(R u32 Z1209 32),Z5274,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2162 u34 34),(R Z6276 u75 75),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3005,(R (R Z7190 u74 74) u77 77),Z3005,Z3005⟩,Z3872⟩⟩,⟨⟨⟨Z404,Z4931,Z404,Z404⟩,⟨(R u89 Z1510 89),Z5658,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2378 112),Z6594,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u119 Z3248 119),(R Z7335 u75 75),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5030,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z5861,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2628,(R Z6790 u77 77),Z2628,Z2628⟩,⟨Z3465,(R Z7505 u105 105),Z3465,Z3465⟩⟩,⟨⟨(R Z1090 u81 81),Z5167,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u70 Z1960 70),(R Z6144 u105 105),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u119 Z2817 119),(R Z7067 u75 75),(R u119 Z2817 119),(R u119 Z2817 119)⟩,⟨Z3726,Z7657,Z3726,Z3726⟩⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),Z5310,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨Z2232,(R Z6320 u77 77),Z2232,Z2232⟩,⟨(R Z3048 u121 121),(R Z7212 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨Z186,Z4793,Z186,Z186⟩,⟨Z1369,Z5413,Z1369,Z1369⟩,⟨(R u112 Z2274 112),Z6380,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3108,(R Z7257 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z569,Z4951,Z569,Z569⟩,⟨(R u96 Z1559 96),Z5731,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),Z6656,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3326,(R Z7403 u77 77),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5061,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1797,Z5951,Z1797,Z1797⟩,⟨Z2681,Z6817,Z2681,Z2681⟩,⟨Z3533,(R Z7549 u105 105),Z3533,Z3533⟩⟩,⟨⟨(R u70 Z1137 70),Z5217,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u119 Z2023 119),(R Z6185 u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2852,Z7113,Z2852,Z2852⟩,⟨Z3810,(R Z7776 u105 105),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z300,Z4875,Z300,Z300⟩,⟨(R u32 Z1426 32),Z5500,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2310,Z6428,Z2310,Z2310⟩,⟨(R Z3152 u121 121),(R Z7281 u74 74),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4978,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z5784,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2472 112),Z6740,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3394,(R Z7432 u77 77),Z3394,Z3394⟩⟩,⟨⟨Z1005,Z5097,Z1005,Z1005⟩,⟨Z1852,(R Z6002 u105 105),Z1852,Z1852⟩,⟨(R u113 Z2726 113),(R Z6866 u105 105),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3644,Z7577,Z3644,Z3644⟩⟩,⟨⟨(R u119 Z1181 119),Z5257,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2073 112),(R (R Z6236 u75 75) u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7174 u74 74) u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4916,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1475,Z5578,Z1475,Z1475⟩,⟨(R u48 Z2350 48),Z6484,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3184,(R Z7312 u75 75),Z3184,Z3184⟩⟩,⟨⟨Z741,Z5002,Z741,Z741⟩,⟨(R u32 Z1636 32),Z5831,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2511 113),(R Z6771 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3445,(R Z7476 u77 77),Z3445,Z3445⟩⟩,⟨⟨Z1039,Z5141,Z1039,Z1039⟩,⟨(R (R Z1922 u69 69) u97 97),Z6118,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2768,(R Z7048 u74 74),Z2768,Z2768⟩,⟨Z3680,(R Z7617 u105 105),Z3680,Z3680⟩⟩,⟨⟨(R u32 Z1218 32),Z5287,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2189,(R Z6292 u75 75),Z2189,Z2189⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7196 u74 74) u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u2 Z473 2),Z4935,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1521 32),Z5686,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2388 112),(R Z6601 u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u119 Z3255 119),(R Z7342 u75 75),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5035,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z5865,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2648,Z6794,Z2648,Z2648⟩,⟨Z3501,Z7511,Z3501,Z3501⟩⟩,⟨⟨Z1095,Z5183,Z1095,Z1095⟩,⟨Z1977,Z6160,Z1977,Z1977⟩,⟨(R u119 Z2821 119),(R (R Z7075 u77 77) u105 105),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3758,Z7661,Z3758,Z3758⟩⟩,⟨⟨Z1307,Z5353,Z1307,Z1307⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z6328 u77 77),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3054,(R Z7218 u74 74),Z3054,Z3054⟩,Z4746⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4757,Z141,Z141⟩,⟨(R Z1330 u25 25),Z5371,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2247 48),(R Z6342 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3074,(R Z7224 u74 74),Z3074,Z3074⟩⟩,⟨⟨(R u2 Z479 2),Z4940,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1532 32),Z5696,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2403 48),Z6610,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7374 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u2 Z895 2),Z5049,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5870,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2662,Z6803,Z2662,Z2662⟩,⟨Z3514,Z7536,Z3514,Z3514⟩⟩,⟨⟨(R Z1120 u6 6),Z5191,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R Z1998 u55 55),(R (R Z6170 u74 74) u75 75),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2829 119),Z7087,(R u119 Z2829 119),(R u119 Z2829 119)⟩,⟨Z3763,(R Z7667 u105 105),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4812,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1383 u25 25),Z5453,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2285 112),Z6401,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3119,(R Z7264 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4966,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1574 32),Z5743,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2436 112),Z6680,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3337,(R Z7414 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5066,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z5966 u75 75),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u49 Z2699 49),Z6827,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3572,Z7556,Z3572,Z3572⟩⟩,⟨⟨Z1143,Z5230,Z1143,Z1143⟩,⟨(R u48 Z2045 48),(R Z6202 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2867 119),Z7142,(R u119 Z2867 119),(R u119 Z2867 119)⟩,⟨Z3829,Z7789,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4893,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),Z5526,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2315,Z6457,Z2315,Z2315⟩,⟨Z3158,(R (R Z7294 u75 75) u77 77),Z3158,Z3158⟩⟩,⟨⟨(R Z693 u6 6),Z4986,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u96 Z1606 96),Z5806,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2477 112),(R Z6750 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3425,(R Z7460 u77 77),Z3425,Z3425⟩⟩,⟨⟨Z1019,Z5107,Z1019,Z1019⟩,⟨Z1869,Z6026,Z1869,Z1869⟩,⟨Z2750,Z6881,Z2750,Z2750⟩,⟨Z3654,Z7603,Z3654,Z3654⟩⟩,⟨⟨(R u119 Z1189 119),Z5262,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6246 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R (R (R Z7181 u74 74) u75 75) u105 105),Z2991,Z2991⟩,Z3864⟩⟩,⟨⟨⟨(R Z374 u6 6),Z4924,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1486,Z5586,Z1486,Z1486⟩,⟨(R u48 Z2361 48),Z6572,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3208,(R Z7323 u75 75),Z3208,Z3208⟩⟩,⟨⟨Z749,Z5014,Z749,Z749⟩,⟨(R u96 Z1644 96),Z5852,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2605 113),(R Z6779 u77 77),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3452,Z7495,Z3452,Z3452⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5146,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1946 u6 6) u34 34),Z6134,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨Z2780,(R Z7055 u75 75),Z2780,Z2780⟩,⟨Z3703,Z7630,Z3703,Z3703⟩⟩,⟨⟨(R u96 Z1235 96),Z5298,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2204,(R Z6302 u77 77),Z2204,Z2204⟩,⟨Z3032,(R Z7202 u74 74),Z3032,Z3032⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z4773,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u89 Z1338 89),Z5379,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2255 48),Z6352,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3080,(R Z7230 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z531,Z4944,Z531,Z531⟩,⟨(R u96 Z1546 96),Z5704,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2408 48),Z6626,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7382 u75 75) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5054,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1770,(R Z5887 u74 74),Z1770,Z1770⟩,⟨Z2673,Z6809,Z2673,Z2673⟩,⟨Z3521,Z7540,Z3521,Z3521⟩⟩,⟨⟨Z1126,Z5195,Z1126,Z1126⟩,⟨Z2014,(R (R Z6176 u74 74) u77 77),Z2014,Z2014⟩,⟨(R u119 Z2833 119),Z7094,(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3769,(R Z7672 u105 105),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4833,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1404,Z5476,Z1404,Z1404⟩,⟨Z2300,Z6416,Z2300,Z2300⟩,⟨(R Z3126 u57 57),(R Z7270 u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4970,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1578 32),Z5748,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2458 48),Z6708,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3355,(R Z7418 u77 77),Z3355,Z3355⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5070,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R Z6856 u105 105),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3614,Z7566,Z3614,Z3614⟩⟩,⟨⟨Z1159,Z5239,Z1159,Z1159⟩,⟨(R u112 Z2058 112),(R Z6215 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,Z7147,Z2946,Z2946⟩,⟨Z3842,(R Z7797 u105 105),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z334,Z4903,Z334,Z334⟩,⟨(R u96 Z1451 96),Z5541,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2343 u77 77) u105 105),Z6464,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3167,(R (R Z7301 u75 75) u77 77),Z3167,Z3167⟩⟩,⟨⟨Z724,Z4994,Z724,Z724⟩,⟨(R u32 Z1627 32),Z5813,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2481 112),(R (R Z6757 u74 74) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3432,(R Z7465 u77 77),Z3432,Z3432⟩⟩,⟨⟨Z1027,Z5127,Z1027,Z1027⟩,⟨Z1885,(R Z6108 u75 75),Z1885,Z1885⟩,⟨(R Z2757 u50 50),(R (R Z7038 u74 74) u77 77),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3665,Z7607,Z3665,Z3665⟩⟩,⟨⟨(R u119 Z1194 119),Z5266,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2152,(R (R Z6268 u75 75) u105 105),Z2152,Z2152⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7187 u74 74) u75 75),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3869⟩⟩,⟨⟨⟨(R Z379 u6 6),Z4928,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u89 Z1503 89),Z5649,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2375 112),Z6582,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3234,(R Z7330 u75 75),Z3234,Z3234⟩⟩,⟨⟨(R Z774 u77 77),Z5021,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1648 96),Z5856,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2615 113),(R Z6785 u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3460,Z7500,Z3460,Z3460⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5160,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u98 Z1955 98),(R Z6141 u105 105),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2785 u114 114),(R Z7062 u75 75),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3716,(R Z7653 u105 105),Z3716,Z3716⟩⟩,⟨⟨(R u96 Z1245 96),Z5306,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2210,(R Z6315 u77 77),Z2210,Z2210⟩,⟨Z3045,(R (R Z7208 u74 74) u105 105),Z3045,Z3045⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R Z166 u3 3),Z4780,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R Z1359 u74 74),Z5407,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2266,Z6370,Z2266,Z2266⟩,⟨Z3104,(R Z7235 u74 74),Z3104,Z3104⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4948,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5720,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2428 112),(R Z6646 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3320,(R Z7398 u77 77),Z3320,Z3320⟩⟩,⟨⟨Z936,Z5058,Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5930,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2677 u114 114),Z6813,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3528,Z7545,Z3528,Z3528⟩⟩,⟨⟨(R u70 Z1131 70),Z5202,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u119 Z2019 119),(R Z6181 u74 74),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2837 119),Z7106,(R u119 Z2837 119),(R u119 Z2837 119)⟩,⟨Z3793,(R Z7769 u105 105),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z4857,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨(R u32 Z1419 32),Z5487,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2306,(R Z6422 u105 105),Z2306,Z2306⟩,⟨Z3133,(R (R Z7275 u74 74) u105 105),Z3133,Z3133⟩⟩,⟨⟨Z634,Z4974,Z634,Z634⟩,⟨(R u32 Z1582 32),Z5758,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2463 48),(R Z6733 u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3388,(R Z7426 u77 77),Z3388,Z3388⟩⟩,⟨⟨Z996,Z5078,Z996,Z996⟩,⟨(R u98 Z1846 98),Z5996,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6862,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3618,Z7573,Z3618,Z3618⟩⟩,⟨⟨(R Z1173 u55 55),Z5252,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2067 112),(R Z6230 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,(R Z7156 u105 105),Z2965,Z2965⟩,⟨Z3855,(R Z7802 u105 105),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4910,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),Z5574,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6472,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3180,(R Z7307 u75 75),Z3180,Z3180⟩⟩,⟨⟨Z738,Z4999,Z738,Z738⟩,⟨(R u32 Z1632 32),Z5826,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2485 112),(R Z6765 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3437,(R (R Z7469 u77 77) u105 105),Z3437,Z3437⟩⟩,⟨⟨Z1036,Z5138,Z1036,Z1036⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6112 u77 77),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2762,(R Z7045 u74 74),Z2762,Z2762⟩,⟨Z3672,(R Z7612 u105 105),Z3672,Z3672⟩⟩,⟨⟨(R u32 Z1210 32),Z5276,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u98 Z2176 98),(R Z6282 u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3006,(R (R Z7193 u74 74) u77 77),Z3006,Z3006⟩,Z3873⟩⟩,⟨⟨⟨(R u2 Z470 2),Z4932,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R Z1516 u77 77),Z5661,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2385 112),Z6596,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3250,(R (R Z7336 u75 75) u105 105),Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5031,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z5862,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,(R Z6791 u77 77),Z2645,Z2645⟩,⟨Z3488,Z7506,Z3488,Z3488⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5173,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u98 (R u70 Z1963 70) 98),Z6146,(R u98 (R u70 Z1963 70) 98),(R u98 (R u70 Z1963 70) 98)⟩,⟨(R u119 Z2818 119),(R Z7068 u77 77),(R u119 Z2818 119),(R u119 Z2818 119)⟩,⟨Z3733,Z7658,Z3733,Z3733⟩⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),Z5312,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R Z2236 u105 105),(R (R Z6322 u77 77) u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3049 u121 121),(R Z7213 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨Z187,Z4802,Z187,Z187⟩,⟨Z1377,Z5414,Z1377,Z1377⟩,⟨(R u112 Z2275 112),Z6384,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3109,(R (R Z7258 u74 74) u105 105),Z3109,Z3109⟩⟩,⟨⟨Z586,Z4952,Z586,Z586⟩,⟨(R u96 Z1560 96),Z5733,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),Z6664,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3328,(R (R Z7404 u77 77) u105 105),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5062,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1812 u97 97),Z5958,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u49 Z2686 49),Z6821,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3534,(R Z7550 u105 105),Z3534,Z3534⟩⟩,⟨⟨(R u70 Z1138 70),Z5221,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2025,(R Z6186 u74 74),Z2025,Z2025⟩,⟨Z2856,Z7137,Z2856,Z2856⟩,⟨Z3813,(R Z7777 u105 105),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z308,Z4877,Z308,Z308⟩,⟨(R u32 Z1430 32),Z5505,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2311,Z6432,Z2311,Z2311⟩,⟨(R Z3153 u121 121),(R Z7282 u74 74),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z671,Z4979,Z671,Z671⟩,⟨(R u96 Z1602 96),Z5785,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2473 112),(R Z6741 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3395,(R Z7453 u77 77),Z3395,Z3395⟩⟩,⟨⟨Z1015,Z5100,Z1015,Z1015⟩,⟨Z1854,Z6008,Z1854,Z1854⟩,⟨Z2734,(R Z6867 u105 105),Z2734,Z2734⟩,⟨Z3645,Z7597,Z3645,Z3645⟩⟩,⟨⟨Z1185,Z5258,Z1185,Z1185⟩,⟨(R u112 Z2074 112),(R Z6238 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7175 u74 74) u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3860⟩⟩,⟨⟨⟨Z353,Z4920,Z353,Z353⟩,⟨Z1476,Z5580,Z1476,Z1476⟩,⟨(R u48 Z2351 48),Z6485,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3189,(R (R Z7313 u75 75) u105 105),Z3189,Z3189⟩⟩,⟨⟨Z742,Z5004,Z742,Z742⟩,⟨(R u32 Z1638 32),Z5837,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R Z6772 u75 75) u105 105),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z3446,Z7489,Z3446,Z3446⟩⟩,⟨⟨Z1040,Z5142,Z1040,Z1040⟩,⟨(R (R Z1923 u69 69) u97 97),Z6120,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2769,(R Z7051 u74 74),Z2769,Z2769⟩,⟨Z3682,Z7620,Z3682,Z3682⟩⟩,⟨⟨(R u32 Z1219 32),Z5288,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2193,(R Z6294 u77 77),Z2193,Z2193⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7197 u74 74) u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3877⟩⟩,⟨⟨⟨Z475,Z4936,Z475,Z475⟩,⟨(R u32 Z1522 32),Z5692,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2389 112),(R Z6603 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u119 Z3257 119),(R Z7364 u75 75),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5036,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z5866,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6797,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3503,Z7531,Z3503,Z3503⟩⟩,⟨⟨Z1102,Z5184,Z1102,Z1102⟩,⟨Z1978,Z6162,Z1978,Z1978⟩,⟨(R u119 Z2822 119),(R Z7076 u77 77),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3759,Z7662,Z3759,Z3759⟩⟩,⟨⟨Z1324,Z5357,Z1324,Z1324⟩,⟨(R Z2240 u75 75),(R Z6330 u77 77),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3060,(R Z7219 u74 74),Z3060,Z3060⟩,Z4750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29125 ok29125)
