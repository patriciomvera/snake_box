import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s29282 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7600842263873569800208) (lf 2113540) (lf 2113540)) (node (lf 130304812884133) (lf 6715425583125804515368) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948553) (lf 1157540563022135318) (lf 16174948553) (lf 16174948553)) (node (lf 8389566517) (lf 1044919783864991770) (lf 8389566517) (lf 8389566517))) (node (node (lf 113810124955783) (lf 6715398552731947221016) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416639157) (lf 7379508373079091216430) (lf 12416639157) (lf 12416639157)) (node (lf 14967070931) (lf 141298385190950) (lf 14967070931) (lf 14967070931)) (node (lf 3219847) (lf 909820591136653354) (lf 3219847) (lf 3219847))) (node (node (lf 1270046982769180699) (lf 7600770212876601507868) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325151) (lf 9372062982216054931510) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 666610817961197582) (lf 1810593) (lf 1810593)) (lf 3440941)) (node (node (lf 125906229502117) (lf 6715398556030482104350) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314800843) (lf 141303082745889) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314162220) (lf 7453232284685629177876) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3441009))) (node (node (node (lf 2751668229) (lf 8043708236831480463376) (lf 2751668229) (lf 2751668229)) (node (lf 855780147877691534) (lf 7379535391378320605224) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916693) (lf 1157533966220705818) (lf 14295916693) (lf 14295916693)) (node (lf 66528440393817) (lf 7453376408669798318116) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 29139004497941) (lf 7896017195049270280216) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325099) (lf 9371864819434403758126) (lf 12819325099) (lf 12819325099)) (node (lf 8389369933) (lf 93469293854762) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 945864781318471750) (lf 3211529) (lf 3211529))) (node (node (lf 981886983952621706) (lf 9150341751067296202780) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105505) (lf 9371864833728054919240) (lf 2105505) (lf 2105505)) (node (lf 1876133) (lf 7748398200965493506062) (lf 1876133) (lf 1876133)) (lf 3506497)) (node (node (lf 127005875364007) (lf 8855256897381701435422) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906480331) (lf 909815644944941070) (lf 15906480331) (lf 15906480331)) (node (lf 9298240007368015970476) (lf 1071938083094380564) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3416479))) (node (node (node (lf 13624369291) (lf 6715326495137909162008) (lf 13624369291) (lf 13624369291)) (node (lf 1523894) (lf 8855401018067335692328) (lf 1523894) (lf 1523894)) (node (lf 119311441748119) (lf 765702107411333156) (lf 119311441748119) (lf 119311441748119)) (node (lf 139654890078394) (lf 1071946879053185060) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 47832447000599) (lf 7896044216647034552344) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107757) (lf 9298276001523035996206) (lf 8389107757) (lf 8389107757)) (node (lf 8523604059) (lf 1044946175029739594) (lf 8523604059) (lf 8523604059)) (node (lf 3375385) (lf 1071967769774112842) (lf 3375385) (lf 3375385))) (node (node (lf 52228882915351) (lf 7822257242551085383708) (lf 52228882915351) (lf 52228882915351)) (node (lf 127007486189767) (lf 9298140910026889052236) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 945833994858676238) (lf 132506789404873) (lf 132506789404873)) (lf 3391821)) (node (node (lf 101166412513444) (lf 9150485867354883948574) (lf 101166412513444) (lf 101166412513444)) (node (lf 100949364644900102929432590) (lf 693635715132768276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 891795197510860822) (lf 140203907735727) (lf 140203907735727)) (lf 6862873421732043227152))) (node (node (node (lf 112161730035856) (lf 6862945483724127797272) (lf 112161730035856) (lf 112161730035856)) (node (lf 65425170161687) (lf 9150485875051465343020) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885015) (lf 141298250989604) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711701987074490430) (lf 945847189132427302) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 963870386017198214) (lf 9371873814539030609944) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8523341883) (lf 8043681236124437119030) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 1157554862176436328) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 129750291873900) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 9372080982320913285148) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 9372081013107238862932) (lf 14027399367) (lf 14027399367)) (node (lf 15906726091) (lf 6272586620770541846548) (lf 15906726091) (lf 15906726091)) (lf 3539297)) (node (node (lf 129205167055019) (lf 9371927861033094037534) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297806) (lf 1157554856539291668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946281) (lf 738675009203240986) (lf 62129856946281) (lf 62129856946281)) (lf 6862900443329807499280)))) (node (node (node (node (lf 303109) (lf 7896026197850478526480) (lf 303109) (lf 303109)) (node (lf 25841409253391) (lf 7896017203845363302440) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 1157555956185153558) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 1071941381629263898) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842263877932630150) (lf 7600842268271616311320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622761) (lf 9150404811357684154414) (lf 12416622761) (lf 12416622761)) (node (lf 14698569931) (lf 1157533967294447658) (lf 14698569931) (lf 14698569931)) (node (lf 3285391) (lf 945849388021465130) (lf 3285391) (lf 3285391))) (node (node (lf 102815008792731) (lf 9150296715071022415900) (lf 102815008792731) (lf 102815008792731)) (node (lf 1056829) (lf 8043681238323460374586) (lf 1056829) (lf 1056829)) (node (lf 2105553) (lf 7748308128972945932302) (lf 2105553) (lf 2105553)) (lf 3359023)) (node (node (lf 1368103) (lf 7600842271570151194654) (lf 1368103) (lf 1368103)) (node (lf 1053962173263995018) (lf 725162012908371982) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 139104127639725) (lf 7305676346494193844244) (lf 139104127639725) (lf 139104127639725)) (lf 3539313))) (node (node (node (lf 4899151889) (lf 9372080975723843518480) (lf 4899151889) (lf 4899151889)) (node (lf 1071961176664227982) (lf 8043618178033072422952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1044923634571608090) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 891802894092255268) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981059645284720644) (lf 7379517368183718068248) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1532075) (lf 8855364992568851546158) (lf 1532075) (lf 1532075)) (node (lf 14832853197) (lf 945864784204152902) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 1071965570885075014) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626875818004) (lf 9297933718055750565916) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15369674953) (lf 8855401035659521736776) (lf 15369674953) (lf 15369674953)) (node (lf 16040911047) (lf 765690009897746446) (lf 16040911047) (lf 16040911047)) (lf 3211591)) (node (node (lf 1035927981531660455) (lf 7600896314765679738910) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15906513101) (lf 1044923633766301710) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574799) (lf 738672810045767702) (lf 69826572574799) (lf 69826572574799)) (lf 3539325))) (node (node (node (lf 11611119755) (lf 7600770210677578252312) (lf 11611119755) (lf 11611119755)) (node (lf 11363716799950966136868) (lf 9372026945722454507560) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 999917878962176198) (lf 909817295487451172) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2072701) (lf 7453250308979743342630) (lf 2072701) (lf 2072701))) (node (node (lf 1252047979033067543) (lf 8855337958876459368472) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107357) (lf 8043618184630142189620) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 1157555959674814538) (lf 8523604047) (lf 8523604047)) (node (lf 3195163) (lf 8781695129655400267858) (lf 3195163) (lf 3195163))) (node (node (lf 34636696838159) (lf 9297996768450533867548) (lf 34636696838159) (lf 34636696838159)) (node (lf 127007083520135) (lf 8855401038958056620110) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803273) (lf 1044913186795225102) (lf 136905372803273) (lf 136905372803273)) (lf 3391829)) (node (node (lf 127555698237604) (lf 7896134291938117009438) (lf 127555698237604) (lf 127555698237604)) (node (lf 114912858267791) (lf 747686058761961492) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407411798191) (lf 909809595886157846) (lf 131407411798191) (lf 131407411798191)) (lf 5829873768000938803216))) (node (node (node (lf 43433863553039) (lf 7822176175558769311768) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639127) (lf 7896134299634698403884) (lf 12416639127) (lf 12416639127)) (node (lf 14564368537) (lf 1157533967026012198) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 1062940779444273190) (lf 2105473) (lf 2105473))) (node (node (lf 5972893719) (lf 9150548914451132366872) (lf 5972893719) (lf 5972893719)) (node (lf 4228243487) (lf 9371864823832450269238) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 127554154315880) (lf 761945) (lf 761945)) (lf 3227943)) (node (node (lf 270353) (lf 6715371534432717832222) (lf 270353) (lf 270353)) (node (lf 15638077641) (lf 9372062999808240975958) (lf 15638077641) (lf 15638077641)) (node (lf 16040943787) (lf 8559982885914686996500) (lf 16040943787) (lf 16040943787)) (lf 3342697)) (node (node (lf 1053944578930204810) (lf 9372080983420424912926) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 7583965261) (lf 141297177231380) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107241) (lf 7748398207562563272730) (lf 132507192107241) (lf 132507192107241)) (lf 8043492064049366286352)))) (node (node (node (node (lf 13355835527) (lf 7600896307069098344464) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 7379517376979811090472) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14631469267) (lf 141297311465494) (lf 14631469267) (lf 14631469267)) (node (lf 69827109511255) (lf 7748380198661611896868) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3288473615) (lf 8855220865286147522584) (lf 3288473615) (lf 3288473615)) (node (lf 16711622825) (lf 7600959373956556062766) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 1157540564364312618) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 1062942978333311018) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 6420223628153316507676) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 8043708259921224646714) (lf 1564857) (lf 1564857)) (node (lf 1925349) (lf 693632415859687438) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 161631833489447) (lf 9297942726354516951070) (lf 161631833489447) (lf 161631833489447)) (node (lf 59929625469003) (lf 738678859104550926) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091565) (lf 8707628896098669903892) (lf 139104396091565) (lf 139104396091565)) (lf 3424633))) (node (node (node (lf 1171595) (lf 6862891440528599253016) (lf 1171595) (lf 1171595)) (node (lf 7583703085) (lf 9150485872852442087464) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003847) (lf 1071945232335880218) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058409375531192) (lf 909817292467552292) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 117110136348821) (lf 7896026202248525037592) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124085) (lf 8855401021365870575662) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 1157554859894734918) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 8781596046065551425610) (lf 3457297) (lf 3457297))) (node (node (lf 103914386186389) (lf 9150395794262824747036) (lf 103914386186389) (lf 103914386186389)) (node (lf 15302557896) (lf 9298239987019668127816) (lf 15302557896) (lf 15302557896)) (node (lf 1908841) (lf 7748542316153569624078) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 1384489) (lf 9150422816960100646942) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1071945231530573838) (lf 1695823) (lf 1695823)) (node (lf 1648386740367253582) (lf 7453250300183650320406) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3506559))) (node (node (node (lf 13758603409) (lf 8855148807692109463576) (lf 13758603409) (lf 13758603409)) (node (lf 12416622741) (lf 8855220876281263800364) (lf 12416622741) (lf 12416622741)) (node (lf 1777753) (lf 1157540563961659428) (lf 1777753) (lf 1777753)) (node (lf 14020102025498287898684) (lf 765703203903062054) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 100615582834823) (lf 7600977376260437671960) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980091061) (lf 9371864822732938641460) (lf 16980091061) (lf 16980091061)) (node (lf 14967070927) (lf 141300801126474) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 1062964968565866578) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614550798358) (lf 9371846795140289593372) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1035945575865450695) (lf 9150666037728258162766) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052579048063176) (lf 1071934784559497230) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490139)) (node (node (lf 1342104577880981547) (lf 9298086841542593069086) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 131406606491851) (lf 891801246838079508) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773255855) (lf 8781596017478249103382) (lf 140203773255855) (lf 140203773255855)) (lf 6862891436130552741904))) (node (node (node (lf 1216014783430770703) (lf 9150341748868272947224) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 855785096552431766) (lf 9150548925446248644652) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1794139) (lf 1157540564095877158) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 7748524317148222898218) (lf 1056881) (lf 1056881))) (node (node (lf 7969822190145161576596) (lf 9372062965723380514840) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325103) (lf 9371873831031705026614) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 141303082827884) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162411)) (node (node (lf 1319057) (lf 7822176178857304195102) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 9372026973210245202010) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 693635714394570772) (lf 1941613) (lf 1941613)) (lf 3162479)) (node (node (lf 11068316686594672508964) (lf 6641611585233067819048) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7583965201) (lf 1157516373765963798) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 891797396399898650) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 6862945479326081286160)))) (node (node (node (node (lf 891803995751956615) (lf 9150485859658302554128) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 105015105904783) (lf 8043600163634562908200) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544308438262509879316) (lf 1157516374034399258) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8523800631) (lf 7453250307880231714852) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940559) (lf 6715425574329711493144) (lf 14026940559) (lf 14026940559)) (node (lf 1414164371881812010) (lf 8855337970971087274030) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 6241869853) (lf 1071950180607967274) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 8560199086184591867974) (lf 3514795) (lf 3514795))) (node (node (lf 837756402579759242) (lf 7379454319987958022172) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1548449) (lf 9298140900131284402234) (lf 1548449) (lf 1548449)) (node (lf 1908965) (lf 747675611254013966) (lf 1908965) (lf 1908965)) (lf 3350935)) (node (node (lf 100616656707719) (lf 6863008537417445982238) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027432139) (lf 765700456868823054) (lf 14027432139) (lf 14027432139)) (node (lf 139104127393965) (lf 909808496508747796) (lf 139104127393965) (lf 139104127393965)) (lf 3187075))) (node (node (node (lf 10403045515) (lf 6198817661073102192664) (lf 10403045515) (lf 10403045515)) (node (lf 12550856885) (lf 7896134297435675148328) (lf 12550856885) (lf 12550856885)) (node (lf 65426780905495) (lf 88521021767706) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980336827) (lf 945846089620799524) (lf 16980336827) (lf 16980336827))) (node (node (lf 116560313417877) (lf 9297978751853001097240) (lf 116560313417877) (lf 116560313417877)) (node (lf 4094074925) (lf 9371927869829187059758) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 141300532674630) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 1044946172144058442) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939732) (lf 9371765730346996776988) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 179225630408775) (lf 8855365009061525962828) (lf 179225630408775) (lf 179225630408775)) (node (lf 66527500509225) (lf 909805197973864462) (lf 66527500509225) (lf 66527500509225)) (lf 3244363)) (node (node (lf 7046766629) (lf 7600959365160463040542) (lf 7046766629) (lf 7046766629)) (node (lf 61028197556239) (lf 88520216461326) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090799) (lf 765694407810039830) (lf 132507192090799) (lf 132507192090799)) (lf 6198790635077291409424))) (node (node (node (lf 112160656195722) (lf 6346436649659320827928) (lf 112160656195722) (lf 112160656195722)) (node (lf 1499191) (lf 7379535393577343860780) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 1071946882073083940) (lf 8120901705) (lf 8120901705)) (node (lf 1153060608667254972) (lf 891803993603883046) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 118209782145159) (lf 8043708241229526974488) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564735) (lf 9372080995515052818484) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1157555960211685458) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 1062977063327989864) (lf 3408159) (lf 3408159))) (node (node (lf 8191075032088930599054) (lf 9150566931048665137180) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1035945575865442438) (lf 9372062995410194464846) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9150666052579047833768) (lf 675621315750838292) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440993)) (node (node (lf 102816082665643) (lf 9371909846634584522782) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532684431) (lf 945844442366623764) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762365821102) (lf 1071939182471790614) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 8043483056850111528976))) (node (node (node (lf 96217938927759) (lf 7379472332187444281368) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639543) (lf 9150666019036560490540) (lf 8120639543) (lf 8120639543)) (node (lf 12765570287955625000986) (lf 1157554857747251238) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105585) (lf 7748542331546732412970) (lf 2105585) (lf 2105585))) (node (node (lf 32437673631771) (lf 6420178592157042720796) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 9298122883533751631926) (lf 12819292319) (lf 12819292319)) (node (lf 2105567) (lf 10805493876) (lf 2105567) (lf 2105567)) (lf 3309867)) (node (node (lf 1315079681447600132) (lf 6862963501421172195358) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 181425459019851) (lf 9372081028500401651824) (lf 181425459019851) (lf 181425459019851)) (node (lf 68726792233005) (lf 8781388850795878055956) (lf 68726792233005) (lf 68726792233005)) (lf 3309935)) (node (node (lf 130303739125925) (lf 8855220874082240544808) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448465) (lf 1157533965952270358) (lf 14027448465) (lf 14027448465)) (node (lf 974931) (lf 8781596019677272358938) (lf 974931) (lf 974931)) (lf 7895981161854204739600))))) (node (node (node (node (node (lf 1138823) (lf 7895990169053459496976) (lf 1138823) (lf 1138823)) (node (lf 15906218149) (lf 7379508369780556333096) (lf 15906218149) (lf 15906218149)) (node (lf 1728595) (lf 1044923634303172630) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 1062934182240288794) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113811198697607) (lf 6862972505321892069400) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416639145) (lf 7600878309163263246382) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066907) (lf 91270270599206) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 8560235099588448108586) (lf 3227907) (lf 3227907))) (node (node (lf 1270064574955225115) (lf 7822131141761518780444) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 9371806279240076607646) (lf 9372080996614564446262) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1777873) (lf 666610818095415310) (lf 1777873) (lf 1777873)) (lf 3457325)) (node (node (lf 125355869667493) (lf 6862972508620426952734) (lf 125355869667493) (lf 125355869667493)) (node (lf 120410416439435) (lf 10805583988) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441399271468) (lf 7748380189865518874644) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3457393))) (node (node (node (lf 4899151877) (lf 8855364976076177129488) (lf 4899151877) (lf 4899151877)) (node (lf 1071961176664260774) (lf 7527109343968265453608) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564368533) (lf 909815645750247450) (lf 14564368533) (lf 14564368533)) (node (lf 66528440393785) (lf 7748524313849688014884) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46731190542357) (lf 9150395792063801491480) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325083) (lf 7822347324439237607470) (lf 12819325083) (lf 12819325083)) (node (lf 6241755165) (lf 141298653642794) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 8781695123058330501190) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 9371702679952213475356) (lf 1286173) (lf 1286173)) (node (lf 1153025970829459616) (lf 8855365006862502707272) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 16040927463) (lf 8560054940210190172174) (lf 16040927463) (lf 16040927463)) (lf 3522881)) (node (node (lf 127005338427527) (lf 9150404802561591132190) (lf 127005338427527) (lf 127005338427527)) (node (lf 1679563) (lf 1157536164438687758) (lf 1679563) (lf 1679563)) (node (lf 9298226494919463764140) (lf 81371780251668) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3441021))) (node (node (node (lf 13624500363) (lf 6862900447727854010392) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 9150548923247225389096) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1157518573728776228) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654889947322) (lf 1071946879187402788) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 47832447049751) (lf 8043618169236979400728) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 9372062977818008420398) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 1157552661139882058) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 1071967769908330570) (lf 3408153) (lf 3408153))) (node (node (lf 34636696870927) (lf 8043618171436002656284) (lf 34636696870927) (lf 34636696870927)) (node (lf 113812943986823) (lf 9372026965513663807564) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789404841) (lf 945833994992893966) (lf 132506789404841) (lf 132506789404841)) (lf 3457357)) (node (node (lf 1044936279962468516) (lf 9298059819944828796958) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912858300615) (lf 1157509776561881108) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 7748542320551616135190) (lf 132507191861423) (lf 132507191861423)) (lf 7600743184681767469072))) (node (node (node (lf 1171471) (lf 7379454317788934766616) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 7600977387255553949740) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 765703206922960934) (lf 14564384921) (lf 14564384921)) (node (lf 17114718431) (lf 1044926380800540710) (lf 17114718431) (lf 17114718431))) (node (node (lf 963870386419851398) (lf 7896161310237346398232) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309039) (lf 8855337975369133785142) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 1071984265468428392) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 130849803501678) (lf 3326245) (lf 3326245))) (node (node (lf 270367) (lf 6346436652957855711262) (lf 270367) (lf 270367)) (node (lf 14564270279) (lf 9150666042126304673878) (lf 14564270279) (lf 14564270279)) (node (lf 15906726059) (lf 7305604288900155785236) (lf 15906726059) (lf 15906726059)) (lf 3178857)) (node (node (lf 837765199746654346) (lf 9150666011339979096094) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8781650092566125265038) (lf 1071945231933227028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991998988336) (lf 7748380193164053757978) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 7379409277394614468624)))) (node (node (node (node (lf 2483200005) (lf 9150404794865009737744) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810471) (lf 8043591156435308150824) (lf 61026049810471) (lf 61026049810471)) (node (lf 119861130461395) (lf 88520753315862) (lf 119861130461395) (lf 119861130461395)) (node (lf 8523817079) (lf 84670315135002) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581174410) (lf 7822203197156533583896) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416622745) (lf 9371765740242601426990) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 909820594022334506) (lf 14698569883) (lf 14698569883)) (node (lf 3293443) (lf 945849388155682858) (lf 3293443) (lf 3293443))) (node (node (lf 120407194837147) (lf 9297870667660967264284) (lf 120407194837147) (lf 120407194837147)) (node (lf 466993) (lf 9150485882748046737466) (lf 466993) (lf 466993)) (node (lf 1712289) (lf 675618017215954958) (lf 1712289) (lf 1712289)) (lf 3506479)) (node (node (lf 30239724216359) (lf 7895990176750040891422) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212746) (lf 1157507577135939598) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104396091621) (lf 7453250299084138692628) (lf 139104396091621) (lf 139104396091621)) (lf 3252619))) (node (node (node (lf 4899282961) (lf 5829873772398985314328) (lf 4899282961) (lf 4899282961)) (node (lf 3288719405) (lf 7600959370658021179432) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587159) (lf 1157552657918656538) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955257345633878072) (lf 8560199067492894195748) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99516339658901) (lf 7527091320773662916632) (lf 99516339658901) (lf 99516339658901)) (node (lf 1532059) (lf 9150512897748741242926) (lf 1532059) (lf 1532059)) (node (lf 16980353243) (lf 1157540566243360838) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 108859570946118) (lf 3375377) (lf 3375377))) (node (node (lf 10478164998020239958042) (lf 6862972507520915324956) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15369674957) (lf 9150548940839411433544) (lf 15369674957) (lf 15369674957)) (node (lf 16040911015) (lf 8560181040999756775438) (lf 16040911015) (lf 16040911015)) (lf 3227975)) (node (node (lf 1035923583082487942) (lf 7896044219945569435678) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712333) (lf 1157552657113350158) (lf 1712333) (lf 1712333)) (node (lf 69826572574767) (lf 738672810179985430) (lf 69826572574767) (lf 69826572574767)) (lf 3359103))) (node (node (node (lf 13758603403) (lf 7822131139562495524888) (lf 13758603403) (lf 13758603403)) (node (lf 11363716799950966136852) (lf 9372062974519473537064) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8191327264458147414166) (lf 909817293339967524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 7748398214159633039398) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1252047979033116695) (lf 9150485864056349065240) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091067) (lf 7822320306140008218676) (lf 16980091067) (lf 16980091067)) (node (lf 6375989279) (lf 111061479882826) (lf 6375989279) (lf 6375989279)) (node (lf 3277083) (lf 1044950570056351826) (lf 3277083) (lf 3277083))) (node (node (lf 52228882882575) (lf 9371783744745506291740) (lf 52228882882575) (lf 52228882882575)) (node (lf 127008023109831) (lf 9150548944137946316878) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803241) (lf 1062927585170522126) (lf 136905372803241) (lf 136905372803241)) (lf 3424597)) (node (node (lf 1400875) (lf 8043708244528061857822) (lf 1400875) (lf 1400875)) (node (lf 122609439695047) (lf 1157516373631746068) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773452495) (lf 909809596020375574) (lf 140203773452495) (lf 140203773452495)) (lf 6198808649475800924176))) (node (node (node (lf 43433863667727) (lf 7895963151853741735960) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292327) (lf 8855364991469339918380) (lf 12819292327) (lf 12819292327)) (node (lf 16711885001) (lf 909818394999078950) (lf 16711885001) (lf 16711885001)) (node (lf 1056895) (lf 1071947978564812838) (lf 1056895) (lf 1056895))) (node (node (lf 84628054252200188107210772) (lf 9371909843336049639448) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341871) (lf 7896134305132256542774) (lf 8523341871) (lf 8523341871)) (node (lf 761937) (lf 141302814392424) (lf 761937) (lf 761937)) (lf 3260711)) (node (node (lf 1319071) (lf 6862945487022662680606) (lf 1319071) (lf 1319071)) (node (lf 15638143177) (lf 9372081014206750490710) (lf 15638143177) (lf 15638143177)) (node (lf 1925323) (lf 8707556838504631844884) (lf 1925323) (lf 1925323)) (lf 3178861)) (node (node (lf 1053944579064422538) (lf 6420241649148895789096) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5436448785) (lf 88520619114516) (lf 5436448785) (lf 5436448785)) (node (lf 132507192107217) (lf 765696606833295386) (lf 132507192107217) (lf 132507192107217)) (lf 9297870661063897497616)))) (node (node (node (node (lf 11208417415) (lf 7822257235954015617040) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 7600878305864728363048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14631485651) (lf 738678859909857306) (lf 14631485651) (lf 14631485651)) (node (lf 69827109511223) (lf 747687705881919524) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5435957263) (lf 9150368770466037219352) (lf 5435957263) (lf 5435957263)) (node (lf 16711622809) (lf 7822320302841473335342) (lf 16711622809) (lf 16711622809)) (node (lf 6241869909) (lf 1044928582843695146) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 1071950177588068394) (lf 3416479) (lf 3416479))) (node (node (lf 102815008776331) (lf 6641584557038233780252) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564833) (lf 8043735281518988918842) (lf 1564833) (lf 1564833)) (node (lf 1925351) (lf 738668411999256590) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 161631833538599) (lf 6862999530218191224862) (lf 161631833538599) (lf 161631833538599)) (node (lf 1495245659191222346) (lf 1157515273717448718) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 132507057627309) (lf 8781415872393642328084) (lf 132507057627309) (lf 132507057627309)) (lf 3449251))) (node (node (node (lf 1269899) (lf 7379400274593406222360) (lf 1269899) (lf 1269899)) (node (lf 3288670225) (lf 9298059825442386935848) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 1157555956453589018) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058409375531192) (lf 909817292601770020) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 98966516727957) (lf 8043600154838469885976) (lf 98966516727957) (lf 98966516727957)) (node (lf 4094124077) (lf 9150548926545760272430) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1071965573770756166) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 945866980207509578) (lf 3490065) (lf 3490065))) (node (node (lf 14832345243) (lf 9297969746852769595420) (lf 14832345243) (lf 14832345243)) (node (lf 15302557900) (lf 9372026963314640552008) (lf 15302557900) (lf 15302557900)) (node (lf 66528037642313) (lf 8560199055398266290190) (lf 66528037642313) (lf 66528037642313)) (lf 3408201)) (node (node (lf 2751782949) (lf 9297996769550045495326) (lf 2751782949) (lf 2751782949)) (node (lf 61028197556295) (lf 1157555955648282638) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648379043718479918) (lf 7748398205363540017174) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3539327))) (node (node (node (lf 13758734481) (lf 9150296712871999160344) (lf 13758734481) (lf 13758734481)) (node (lf 12685058213) (lf 9371729710346070769708) (lf 12685058213) (lf 12685058213)) (node (lf 5973401685) (lf 1044925284308811812) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792886373586534460) (lf 765703204037279782) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 118207768879239) (lf 9371864807339775852568) (lf 118207768879239) (lf 118207768879239)) (node (lf 12684992669) (lf 9298113875234985246772) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 1044950573076250706) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 1062964968700084306) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614550798350) (lf 8043699236229295472668) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 963883583378350214) (lf 9298239990318203011150) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9150666052579048063144) (lf 78073245368334) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3318163)) (node (node (lf 163830319906859) (lf 9371873817837565493278) (lf 163830319906859) (lf 163830319906859)) (node (lf 131405532717199) (lf 1157533965818052628) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 945838392905187350) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 7526974222785304559632))) (node (node (node (lf 87420906365063) (lf 9297915701458217795608) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515577) (lf 9371909854331165917228) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 1044926383820439590) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105599) (lf 8707755008982864412714) (lf 2105599) (lf 2105599))) (node (node (lf 972878685320454294) (lf 9372080980121890029592) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325087) (lf 9371900852629469298742) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 141303217029230) (lf 1827037) (lf 1827037)) (lf 3195179)) (node (node (lf 1351717) (lf 7895963155152276619294) (lf 1351717) (lf 1351717)) (node (lf 1486237360290627659) (lf 9372081016405773746266) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930637) (lf 6125057704176870785044) (lf 68727060930637) (lf 68727060930637)) (lf 3211631)) (node (node (lf 11068532865974057410602) (lf 7379481348182792060968) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14027448525) (lf 765700457405693974) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011597586640) (lf 891797396534116378) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 7379454313390888255504)))) (node (node (node (node (lf 1677860869) (lf 8043699229632225706000) (lf 1677860869) (lf 1677860869)) (node (lf 131404458746027) (lf 8855256902879259574312) (lf 131404458746027) (lf 131404458746027)) (node (lf 12544308438262711230484) (lf 765700457674129434) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7986667575) (lf 7748398213060121411620) (lf 7986667575) (lf 7986667575))) (node (node (lf 114359947894926) (lf 7379508360984463310872) (lf 114359947894926) (lf 114359947894926)) (node (lf 1414164371881811994) (lf 9150485876150976970798) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 6241820749) (lf 1157555957527330858) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 909835984165224518) (lf 3547567) (lf 3547567))) (node (node (lf 981871590655615114) (lf 7600815248872875294748) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2105533) (lf 9371927876426256826426) (lf 2105533) (lf 2105533)) (node (lf 15638241445) (lf 747675611388231694) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 127005875314855) (lf 7600878300367170224158) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306155323595) (lf 1157518572252381198) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 8781596016378737475604) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3219847))) (node (node (node (lf 11476787339) (lf 6346391613663047041048) (lf 11476787339) (lf 11476787339)) (node (lf 12483739828) (lf 8855364989270316662824) (lf 12483739828) (lf 12483739828)) (node (lf 103367511432038939215151174) (lf 141297579900954) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114554555) (lf 1044925281288912932) (lf 17114554555) (lf 17114554555))) (node (node (lf 1237015) (lf 9371765728147973521432) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 9150666020136072118318) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 108862456643654) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8781713139655863271498) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 7379535384781250838556) (lf 1302559) (lf 1302559)) (node (lf 179226167279687) (lf 9298086866831360507980) (lf 179226167279687) (lf 179226167279687)) (node (lf 1621361844068098088) (lf 8560235084195285319694) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3260747)) (node (node (lf 101716168335525) (lf 7822320294045380313118) (lf 101716168335525) (lf 101716168335525)) (node (lf 61029271330887) (lf 141296774594574) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735783) (lf 765694407944257558) (lf 140203907735783) (lf 140203907735783)) (lf 6346364587667236257808))) (node (node (node (lf 112161729937546) (lf 6420223625954293252120) (lf 112161729937546) (lf 112161729937546)) (node (lf 31339772698647) (lf 8043618180232095678508) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901657) (lf 1157555957124677668) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 909818391979180070) (lf 2089087) (lf 2089087))) (node (node (lf 819742003801809030) (lf 8855364980474223640600) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4228341815) (lf 8043618185729653817398) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 141301337981010) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 1071984262448529512) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843104918) (lf 9298140883638609985564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 9372081009808703979598) (lf 1646665) (lf 1646665)) (node (lf 9150666052578913616040) (lf 675621315885056020) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473761)) (node (node (lf 96218878664843) (lf 8855419026968287068190) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297862) (lf 1157540562887917588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762097385646) (lf 1071939182606008342) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 9297861653864642740240))) (node (node (node (lf 113811198713999) (lf 7600833261072361553944) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639541) (lf 9298239971626505338924) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 1071947981584711718) (lf 14832853203) (lf 14832853203)) (node (lf 3162371) (lf 8707773023381373927466) (lf 3162371) (lf 3162371))) (node (node (lf 50029859676187) (lf 6862900449926877265948) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 9371909859828724056118) (lf 17114325175) (lf 17114325175)) (node (lf 1826977) (lf 17247944820) (lf 1826977) (lf 1826977)) (lf 3326251)) (node (node (lf 99517413531813) (lf 7379472335485979164702) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 9372081032898448162936) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441600868428) (lf 738671710534139924) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3342703)) (node (node (lf 12684992683) (lf 9150368779262130241576) (lf 12684992683) (lf 12684992683)) (node (lf 14027432137) (lf 909815645481811990) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 945840591928442906) (lf 8389599349) (lf 8389599349)) (lf 8043555114444149587984))))) (node (node (node (node (node (lf 1130630) (lf 8043564121643404345360) (lf 1130630) (lf 1130630)) (node (lf 1062952877763674276) (lf 7600869298665473605672) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 50033618231379) (lf 1157552657650221078) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 1062934182374506522) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6420178585566483398790) (lf 7379481339386699038744) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639129) (lf 7896026214343152943150) (lf 12416639129) (lf 12416639129)) (node (lf 14967070923) (lf 141298385207334) (lf 14967070923) (lf 14967070923)) (node (lf 3252619) (lf 8707809052178392956970) (lf 3252619) (lf 3252619))) (node (node (lf 1270064576834289691) (lf 7895918118056491204636) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 516157) (lf 7822320309438543102010) (lf 516157) (lf 516157)) (node (lf 2105561) (lf 6272568603073497448462) (lf 2105561) (lf 2105561)) (lf 3506477)) (node (node (lf 125356406538405) (lf 7379481342685233922078) (lf 125356406538405) (lf 125356406538405)) (node (lf 1053962173398221003) (lf 725160913396727822) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132507057873101) (lf 747678909788897300) (lf 132507057873101) (lf 132507057873101)) (lf 3482023))) (node (node (node (lf 4899282949) (lf 9150512881256066826256) (lf 4899282949) (lf 4899282949)) (node (lf 1071952929991475342) (lf 7822257249148155150376) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832803989) (lf 1157536165243994138) (lf 14832803989) (lf 14832803989)) (node (lf 66528305946681) (lf 8781541981979301953572) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 46730922074117) (lf 9297969744653746339864) (lf 46730922074117) (lf 46730922074117)) (node (lf 1564859) (lf 7896134300734210031662) (lf 1564859) (lf 1564859)) (node (lf 8389369885) (lf 909835987185123398) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 1062958371630317638) (lf 3211535) (lf 3211535))) (node (node (lf 51129237069845) (lf 6862963500321660567580) (lf 51129237069845) (lf 51129237069845)) (node (lf 14295867593) (lf 9150512912042392404040) (lf 14295867593) (lf 14295867593)) (node (lf 15638257863) (lf 8781415869095107444750) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 127005875298439) (lf 9371765731446508404766) (lf 127005875298439) (lf 127005875298439)) (node (lf 14832738507) (lf 945844441963970574) (lf 14832738507) (lf 14832738507)) (node (lf 9298240007367613317292) (lf 693636813771980822) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473789))) (node (node (node (lf 11611021451) (lf 7379409281792660979736) (lf 11611021451) (lf 11611021451)) (node (lf 64324987297813) (lf 9150666016837537234984) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976631447) (lf 891802896977936420) (lf 122609976631447) (lf 122609976631447)) (node (lf 138554170359994) (lf 90167873273892) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 1252030385236410391) (lf 7600959361861928157208) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107381) (lf 9372080992216517935150) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 1157554860163170378) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 111058594201674) (lf 3424537) (lf 3424537))) (node (node (lf 52228882915343) (lf 8855274910680699322396) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023060679) (lf 9372062994310682837068) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608430249) (lf 8781695092272004923406) (lf 128108608430249) (lf 128108608430249)) (lf 3490125)) (node (node (lf 127554691580068) (lf 8043699237328807100446) (lf 127554691580068) (lf 127554691580068)) (node (lf 131405666967755) (lf 738678859507204116) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 8560199059796312801302) (lf 140203773485263) (lf 140203773485263)) (lf 7895891089861657165840))) (node (node (node (lf 25840603766799) (lf 7527028270378879615000) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437260579666835849238) (lf 8043699245025388494892) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564368585) (lf 1157518573862993958) (lf 14564368585) (lf 14564368585)) (node (lf 17114718399) (lf 1044926380934758438) (lf 17114718399) (lf 17114718399))) (node (node (lf 1253401) (lf 8043744270026546003992) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 9150485880549023481910) (lf 4228309023) (lf 4228309023)) (node (lf 778321) (lf 1157555961688080488) (lf 778321) (lf 778321)) (lf 3162407)) (node (node (lf 270365) (lf 6420223629252828135454) (lf 270365) (lf 270365)) (node (lf 15638012103) (lf 9372026971011221946454) (lf 15638012103) (lf 15638012103)) (node (lf 1958123) (lf 7453178241490100633620) (lf 1958123) (lf 1958123)) (lf 3211625)) (node (node (lf 1053944579064430763) (lf 9298239963929923944478) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8781650092016033906830) (lf 1157555956050935828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991730552880) (lf 747682208323780634) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 7600770206279531741200)))) (node (node (node (node (lf 10134610055) (lf 9371765723749927010320) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810447) (lf 9150395800859894513704) (lf 61026049810447) (lf 61026049810447)) (node (lf 119861130461395) (lf 141297311449110) (lf 119861130461395) (lf 119861130461395)) (node (lf 8121147479) (lf 6272640672762163413028) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581174406) (lf 7895990173451506008088) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16711622837) (lf 8043618181331607306286) (lf 16711622837) (lf 16711622837)) (node (lf 14698504347) (lf 1157536166317735978) (lf 14698504347) (lf 14698504347)) (node (lf 3318163) (lf 1044928579823796266) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558603) (lf 9371657643955939688476) (lf 102814874558603) (lf 102814874558603)) (node (lf 96718788214909369626001440) (lf 8043699252721969889338) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9445732885817342951584) (lf 675618017350172686) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391797)) (node (node (lf 1324087980348211239) (lf 8043564129339985739806) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1679437) (lf 725164211931660302) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 7748398204264028389396) (lf 132507057823917) (lf 132507057823917)) (lf 3375481))) (node (node (node (lf 4899282969) (lf 6198808653873847435288) (lf 4899282969) (lf 4899282969)) (node (lf 3288719377) (lf 7822320299542938452008) (lf 3288719377) (lf 3288719377)) (node (lf 48934106488855) (lf 1062938033081122842) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754200363192) (lf 8707773020082839044132) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 117108525703317) (lf 7600878297068635340824) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550758555) (lf 9298086850338686091310) (lf 12550758555) (lf 12550758555)) (node (lf 14832853149) (lf 1044943976006484038) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 8560235117180634153034) (lf 3408145) (lf 3408145))) (node (node (lf 10478164998020239958036) (lf 7379481341585722294300) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 14228750536) (lf 9371909869724328706120) (lf 14228750536) (lf 14228750536)) (node (lf 15503777959) (lf 891790799330131982) (lf 15503777959) (lf 15503777959)) (lf 3260743)) (node (node (lf 1035927981128999046) (lf 8043618172535514284062) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1810637) (lf 1062938032275816462) (lf 1810637) (lf 1810637)) (node (lf 62129856700463) (lf 747680009434742806) (lf 62129856700463) (lf 62129856700463)) (lf 3383707))) (node (node (node (lf 13758734475) (lf 7895918115857467949080) (lf 13758734475) (lf 13758734475)) (node (lf 93091568025198314593222676) (lf 9372080988917983051816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999917878962176150) (lf 1157536165915082788) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727329235005) (lf 8707628905994274553894) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 87421443301511) (lf 9298059816646293913624) (lf 87421443301511) (lf 87421443301511)) (node (lf 12685058221) (lf 7896107282434980642868) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 141300801110090) (lf 8523603999) (lf 8523603999)) (node (lf 3375389) (lf 1044950570190569554) (lf 3375389) (lf 3375389))) (node (node (lf 52231030431767) (lf 8043681221830785957916) (lf 52231030431767) (lf 52231030431767)) (node (lf 118211393151111) (lf 9298122896727891165262) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789159081) (lf 1062927585304739854) (lf 132506789159081) (lf 132506789159081)) (lf 3359063)) (node (node (lf 32438747504683) (lf 8855364983772758523934) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717255) (lf 765700457271476244) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452463) (lf 8560235088593331830806) (lf 140203773452463) (lf 140203773452463)) (lf 6346382602065745772560))) (node (node (node (lf 1215997190170869775) (lf 8043537104443686584344) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12819292311) (lf 9298086849239174463532) (lf 12819292311) (lf 12819292311)) (node (lf 14564270233) (lf 1157536166049300518) (lf 14564270233) (lf 14564270233)) (node (lf 1056893) (lf 1071947978699030566) (lf 1056893) (lf 1056893))) (node (node (lf 828750302635278484) (lf 9150666008041444212760) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8523341855) (lf 8855364996966898057270) (lf 8523341855) (lf 8523341855)) (node (lf 1056861) (lf 1157555961956515948) (lf 1056861) (lf 1056861)) (lf 3309863)) (node (node (lf 1319069) (lf 7379454321087469649950) (lf 1319069) (lf 1319069)) (node (lf 1044953874766045382) (lf 9150666044325327929434) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1925291) (lf 8781343814799604269076) (lf 1925291) (lf 1925291)) (lf 3309933)) (node (node (lf 1417261) (lf 9150359772062875484200) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 141297177247764) (lf 7583965257) (lf 7583965257)) (node (lf 132507057856721) (lf 765696606967513114) (lf 132507057856721) (lf 132507057856721)) (lf 6346436645261274316816)))) (node (node (node (node (lf 13355901063) (lf 8043618164838932889616) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 7822239234749645635624) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1157515274522755098) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 747687706016137252) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5436219409) (lf 9297942723055982067736) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 7896107279136445759534) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 1157552658992398378) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 1071950177722286122) (lf 3449251) (lf 3449251))) (node (node (lf 120407194820747) (lf 6715371533333206204444) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105535) (lf 8855419042361449857082) (lf 2105535) (lf 2105535)) (node (lf 15705358564) (lf 738668412133474318) (lf 15705358564) (lf 15705358564)) (lf 3391803)) (node (node (lf 100617059377319) (lf 7379508364282998194206) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249124504285802504266) (lf 747686058359308302) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104127590605) (lf 765693308432629780) (lf 139104127590605) (lf 139104127590605)) (lf 3506553))) (node (node (node (lf 1400971) (lf 7600761203478323494936) (lf 1400971) (lf 1400971)) (node (lf 7583703081) (lf 9371846801737359360040) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003799) (lf 88521021751322) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114833131) (lf 8781596025174830497828) (lf 17114833131) (lf 17114833131))) (node (node (lf 116558702772373) (lf 8855256894083166552088) (lf 116558702772373) (lf 116558702772373)) (node (lf 4094124061) (lf 9371909855430677545006) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 1157555959406379078) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 945866980341727306) (lf 3522833) (lf 3522833))) (node (node (lf 12684861589) (lf 6863008536317934354460) (lf 12684861589) (lf 12684861589)) (node (lf 1630279) (lf 9372062992111659581512) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 8707773007988211138574) (lf 66528037642281) (lf 66528037642281)) (lf 3162443)) (node (node (lf 57727112241189) (lf 9371783745845017919518) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 88520216444942) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503584177088541343790) (lf 8560054944608236683286) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 5756068777307456864272))) (node (node (node (lf 13758734493) (lf 9297870665461944008728) (lf 13758734493) (lf 13758734493)) (node (lf 12148056213) (lf 7896026213243641315372) (lf 12148056213) (lf 12148056213)) (node (lf 8120901719) (lf 1157552658589745188) (lf 8120901719) (lf 8120901719)) (node (lf 16980484317) (lf 8781541983078813581350) (lf 16980484317) (lf 16980484317))) (node (node (lf 100615985488007) (lf 7822347312344609701912) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091053) (lf 9150666023434607001652) (lf 16980091053) (lf 16980091053)) (node (lf 14967070879) (lf 1157552661676752978) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 1071972167820623954) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550765582) (lf 9371864809538799108124) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1035941177416278150) (lf 9372026966613175435342) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8855486620552901755048) (lf 6272568606372032331796) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375457)) (node (node (lf 163831125213227) (lf 8043735266125826129950) (lf 163831125213227) (lf 163831125213227)) (node (lf 131406606491847) (lf 909815645347594260) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762366017710) (lf 945838393039405078) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 7600761199080276983824))) (node (node (node (lf 96216999387271) (lf 9371702677753190219800) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655861) (lf 8855419034664868462636) (lf 3825655861) (lf 3825655861)) (node (lf 50033349713947) (lf 1157552658723962918) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105597) (lf 891806192492920874) (lf 2105597) (lf 2105597))) (node (node (lf 972878685320454292) (lf 6198817663272125448220) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 17114325179) (lf 8855401025763917086774) (lf 17114325179) (lf 17114325179)) (node (lf 1827033) (lf 130852689199214) (lf 1827033) (lf 1827033)) (lf 3244331)) (node (node (lf 1315075283132653572) (lf 8043537107742221467678) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 181424653697099) (lf 9298276037806919712880) (lf 181424653697099) (lf 181424653697099)) (node (lf 68727060930605) (lf 6272631656766815633428) (lf 68727060930605) (lf 68727060930605)) (lf 3244399)) (node (node (lf 11068532865974057410596) (lf 7600842277067709333544) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14027448521) (lf 1157518572789252118) (lf 14027448521) (lf 14027448521)) (node (lf 974965) (lf 909811794909413402) (lf 974965) (lf 974965)) (lf 7895963147455695224848)))) (node (node (node (node (lf 2751602693) (lf 9371864802941729341456) (lf 2751602693) (lf 2751602693)) (node (lf 131404458746023) (lf 9150404808059149271080) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564368595) (lf 1157518573057687578) (lf 14564368595) (lf 14564368595)) (node (lf 69826975031351) (lf 765702104391434276) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220629) (lf 7600869289869380583448) (lf 1220629) (lf 1220629)) (node (lf 12685107371) (lf 9298059828740921819182) (lf 12685107371) (lf 12685107371)) (node (lf 8389369941) (lf 93469293838378) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 909835984299442246) (lf 3383707) (lf 3383707))) (node (node (lf 981886983952629915) (lf 7895963154052764991516) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515681) (lf 9372026955618059157562) (lf 1515681) (lf 1515681)) (node (lf 1941733) (lf 7305676343195658960910) (lf 1941733) (lf 1941733)) (lf 3408193)) (node (node (lf 127004935774343) (lf 7896026205547059920926) (lf 127004935774343) (lf 127004935774343)) (node (lf 14027432139) (lf 891801246435426318) (lf 14027432139) (lf 14027432139)) (node (lf 9298240007368016167084) (lf 945837293393559572) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375485))) (node (node (node (lf 13624270987) (lf 6420178589958019465240) (lf 13624270987) (lf 13624270987)) (node (lf 1491124) (lf 9150512894450206359592) (lf 1491124) (lf 1491124)) (node (lf 103367511432038939215052822) (lf 747687708901818404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 15772377275) (lf 1044925281423130660) (lf 15772377275) (lf 15772377275))) (node (node (lf 30238650343447) (lf 7379535382582227583000) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 9298239972726016966702) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 141300532691014) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 1062960570519355466) (lf 3277079) (lf 3277079))) (node (node (lf 17044242358287) (lf 7527109337371195686940) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167328839) (lf 9371900864724097204300) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621357445551554600) (lf 8707809036785230168078) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3293515)) (node (node (lf 128104447402149) (lf 7896107270340352737310) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197523471) (lf 725162013311025172) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 8781541974282720559126) (lf 132507192058031) (lf 132507192058031)) (lf 6420151563962208682000))) (node (node (node (lf 918828892453732490) (lf 6641584554839210524696) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 65424767508503) (lf 7822320301741961707564) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384981) (lf 141298250973220) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893308837950) (lf 909818392113397798) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 963857191877664902) (lf 9150512885654113337368) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228341807) (lf 7822320307239519846454) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 115459526410322) (lf 17114587343) (lf 17114587343)) (node (lf 3195173) (lf 1071984262582747240) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627843104910) (lf 9371927859933582409756) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7047028807) (lf 9150666041026793046100) (lf 7047028807) (lf 7047028807)) (node (lf 16040960235) (lf 6051225691885624573972) (lf 16040960235) (lf 16040960235)) (lf 3490145)) (node (node (lf 129205167038635) (lf 9150566932148176764958) (lf 129205167038635) (lf 129205167038635)) (node (lf 8191291231262545068174) (lf 1044923634168954900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372022478413690945710) (lf 82471291879446) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 6198817656675055681552))) (node (node (node (lf 113811198697611) (lf 7895981166252251250712) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639529) (lf 9372026947921477763116) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439131) (lf 1157555957258895398) (lf 121510733439131) (lf 121510733439131)) (node (lf 3187075) (lf 8781559999676346351658) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 7379409283991684235292) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 9150666024534118629430) (lf 12819226783) (lf 12819226783)) (node (lf 1810649) (lf 6051198666989325418510) (lf 1810649) (lf 1810649)) (lf 3375405)) (node (node (lf 125905692598437) (lf 7895981169550786134046) (lf 125905692598437) (lf 125905692598437)) (node (lf 129206509478091) (lf 88521021857818) (lf 129206509478091) (lf 129206509478091)) (node (lf 1639378441600868396) (lf 738671710668357652) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3375473)) (node (node (lf 15906218155) (lf 9297942731852075089960) (lf 15906218155) (lf 15906218155)) (node (lf 16174948557) (lf 1157536164975558678) (lf 16174948557) (lf 16174948557)) (node (lf 8121131061) (lf 945840592062660634) (lf 8121131061) (lf 8121131061)) (lf 6715398548333900709904))))) (node (node (node (node (node (lf 172037) (lf 8855220860888101011472) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 7822230227550390878248) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1157554856673509398) (lf 6107619411) (lf 6107619411)) (node (lf 66528305913909) (lf 1071941381495046170) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600770206283894702214) (lf 7527055291976643887128) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622839) (lf 8855256906177794457646) (lf 16711622839) (lf 16711622839)) (node (lf 14967070875) (lf 891806195512819754) (lf 14967070875) (lf 14967070875)) (node (lf 3260675) (lf 8781596028473365381162) (lf 3260675) (lf 3260675))) (node (node (lf 87421711769739) (lf 8855148809891132719132) (lf 87421711769739) (lf 87421711769739)) (node (lf 516145) (lf 7896107285733515526202) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 7453160223793056235534) (lf 1777825) (lf 1777825)) (lf 3522861)) (node (node (lf 125356406571173) (lf 7527055295275178770462) (lf 125356406571173) (lf 125356406571173)) (node (lf 1053955576194228362) (lf 1157506477624295438) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 132507057873069) (lf 747678909923115028) (lf 132507057873069) (lf 132507057873069)) (lf 3506545))) (node (node (node (lf 2751668241) (lf 9372026932528314974224) (lf 2751668241) (lf 2751668241)) (node (lf 1071961176664260750) (lf 7896044225443127574568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990910679573217428) (lf 945844442769276954) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 113643749955258445950812216) (lf 891802893958037540) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801155093) (lf 6863008534118911098904) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550758555) (lf 8043708253324154880046) (lf 12550758555) (lf 12550758555)) (node (lf 14832853205) (lf 1157536168196784198) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 1071965570750857286) (lf 3244303) (lf 3244303))) (node (node (lf 10478020867438799962132) (lf 7379472334386467536924) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15369609417) (lf 9150539933640156676168) (lf 15369609417) (lf 15369609417)) (node (lf 15638257831) (lf 765690009763528718) (lf 15638257831) (lf 15638257831)) (lf 3162439)) (node (node (lf 819750800968704134) (lf 7379535385880762466334) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15906480331) (lf 1157540562485264398) (lf 15906480331) (lf 15906480331)) (node (lf 1957999) (lf 6125057705276382412822) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 13758505099) (lf 7526983234382605828120) (lf 13758505099) (lf 13758505099)) (node (lf 11363464596172608667668) (lf 9298239969427482083368) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 118211661586583) (lf 1157533966891794468) (lf 118211661586583) (lf 118211661586583)) (node (lf 139653681987770) (lf 7305676356389798494246) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 1252047977422454807) (lf 7822320290746845429784) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107373) (lf 9371765743541136310324) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 1071967772794011722) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 8707908153360427843666) (lf 3490073) (lf 3490073))) (node (node (lf 52231030431771) (lf 9150422815860589019164) (lf 52231030431771) (lf 52231030431771)) (node (lf 118210990497927) (lf 9372081008709192351820) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108474212521) (lf 1044913186661007374) (lf 128108474212521) (lf 128108474212521)) (lf 3359055)) (node (node (lf 127555698237606) (lf 9371864810638310735902) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405666967751) (lf 1157515274120101908) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485231) (lf 8707773012386257649686) (lf 140203773485231) (lf 140203773485231)) (lf 8043465042451602014224))) (node (node (node (lf 43432789811215) (lf 7600815246673852039192) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639143) (lf 9371864818334892130348) (lf 12416639143) (lf 12416639143)) (node (lf 16711885013) (lf 891803996489564198) (lf 16711885013) (lf 16711885013)) (node (lf 1153061708313116862) (lf 1062940779310055462) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1677910037) (lf 8855401009271242670104) (lf 1677910037) (lf 1677910037)) (node (lf 8523341879) (lf 9371846809433940754486) (lf 8523341879) (lf 8523341879)) (node (lf 1056863) (lf 141302814376040) (lf 1056863) (lf 1056863)) (lf 3211559)) (node (node (lf 270361) (lf 6641584558137745408030) (lf 270361) (lf 270361)) (node (lf 128107668906183) (lf 9298276023513268551766) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 7748326146669990330388) (lf 16040943819) (lf 16040943819)) (lf 3309929)) (node (node (lf 1053937981860438154) (lf 9372026940224896368670) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436465169) (lf 88520619098132) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279994892218925104) (lf 747682208457998362) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 7895918111459421437968)))) (node (node (node (node (lf 11208351879) (lf 7527109330774125920272) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 9371756729744811786280) (lf 61026049777679) (lf 61026049777679)) (node (lf 14363033811) (lf 88520753332246) (lf 14363033811) (lf 14363033811)) (node (lf 8121147447) (lf 7453232293481722200100) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 8043564126041450856472) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 7527172397661583638574) (lf 12416524441) (lf 12416524441)) (node (lf 8191345281055680184474) (lf 945849391041364010) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326211) (lf 1044928579958013994) (lf 3326211) (lf 3326211))) (node (node (lf 120407060603019) (lf 6346436651858344083484) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564861) (lf 9371864826031473524794) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 693632415725469710) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 161631296618535) (lf 8855220868584682405918) (lf 161631296618535) (lf 161631296618535)) (node (lf 59928820162635) (lf 1157509776159227918) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091597) (lf 8560054943508725055508) (lf 139104396091597) (lf 139104396091597)) (lf 3408249))) (node (node (node (lf 1188989886728962052) (lf 6420169582758764707864) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 3288702993) (lf 7896107275837910876200) (lf 3288702993) (lf 3288702993)) (node (lf 52232641470487) (lf 1157554856941944858) (lf 52232641470487) (lf 52232641470487)) (node (lf 140754200232120) (lf 8781559996377811468324) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 117110136316053) (lf 7822239225953552613400) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 9371873826633658515502) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1157552660871446598) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 8707809069770579001418) (lf 3440913) (lf 3440913))) (node (node (lf 10537361557) (lf 7600842270470639566876) (lf 10537361557) (lf 10537361557)) (node (lf 15302492360) (lf 9150666034429723279432) (lf 15302492360) (lf 15302492360)) (node (lf 1071984270166769830) (lf 891790799464349710) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3293511)) (node (node (lf 1035927981531652230) (lf 8855274911780210950174) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1941709) (lf 1157554856136638478) (lf 1941709) (lf 1941709)) (node (lf 69826438094895) (lf 7305676347593705472022) (lf 69826438094895) (lf 69826438094895)) (lf 3441023))) (node (node (node (lf 11611119761) (lf 8043492068447412797464) (lf 11611119761) (lf 11611119761)) (node (lf 12416622757) (lf 7600842279266732589100) (lf 12416622757) (lf 12416622757)) (node (lf 999917878962077846) (lf 945846092506480676) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14020102025498824769596) (lf 8781415882289246978086) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 118208171548823) (lf 9371846792941266337816) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 8043681235024925491252) (lf 12685058205) (lf 12685058205)) (node (lf 14967070935) (lf 111061479899210) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 8781713144053909782610) (lf 3391773) (lf 3391773))) (node (node (lf 86441664234464075638292494) (lf 9150485866255372320796) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 127008023044231) (lf 9371909873022863589454) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835670185) (lf 1071934784425279502) (lf 136904835670185) (lf 136904835670185)) (lf 3359067)) (node (node (lf 1342104577880981547) (lf 9150512888952648220702) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 113813078204559) (lf 1157518572655034388) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407143362735) (lf 8707809041183276679190) (lf 131407143362735) (lf 131407143362735)) (lf 6420169578360718196752))) (node (node (node (lf 1216014783430656015) (lf 8855193843688383250456) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12282290327) (lf 9371873825534146887724) (lf 12282290327) (lf 12282290327)) (node (lf 16711884953) (lf 945847192018108454) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 91267384901670) (lf 1056889) (lf 1056889))) (node (node (lf 972865490711134356) (lf 9372026936926361485336) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819325111) (lf 9150512902146787754038) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 141303082811500) (lf 1056857) (lf 1056857)) (lf 3326247)) (node (node (lf 1319065) (lf 7527028273677414498334) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 9298239996915272777818) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 693635714260353044) (lf 15772246187) (lf 15772246187)) (lf 3342701)) (node (node (lf 59926403964965) (lf 9297933724652820332584) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416017) (lf 725164212468531222) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011731837136) (lf 7748524308352129875994) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 6715371526736136437776)))) (node (node (node (node (lf 13356032135) (lf 7600959357463881646096) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 7896026211044618059816) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544200349672429731860) (lf 747686059164614682) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523800663) (lf 7305676355290286866468) (lf 8523800663) (lf 8523800663))) (node (node (lf 10035389090458612408334) (lf 9371729699350954491928) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 34638576050203) (lf 8043681231726390607918) (lf 34638576050203) (lf 34638576050203)) (node (lf 8389369947) (lf 1157554858015686698) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 93466408157226) (lf 3482023) (lf 3482023))) (node (node (lf 120409073868939) (lf 6862945485923151052828) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548473) (lf 9150566947541339553850) (lf 1548473) (lf 1548473)) (node (lf 15906709733) (lf 7453232281387094294542) (lf 15906709733) (lf 15906709733)) (lf 3506491)) (node (node (lf 96218610196615) (lf 8043591150937750011934) (lf 96218610196615) (lf 96218610196615)) (node (lf 1495254456089575501) (lf 1157516373229092878) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 139104127590573) (lf 909808496374530068) (lf 139104127590573) (lf 139104127590573)) (lf 3539321))) (node (node (node (lf 1663115) (lf 8043483061248158040088) (lf 1663115) (lf 1663115)) (node (lf 7583703057) (lf 9371864816135868874792) (lf 7583703057) (lf 7583703057)) (node (lf 65427317907479) (lf 141297579884570) (lf 65427317907479) (lf 65427317907479)) (node (lf 16980467899) (lf 945846089486581796) (lf 16980467899) (lf 16980467899))) (node (node (lf 116560313385109) (lf 9150404799263056248856) (lf 116560313385109) (lf 116560313385109)) (node (lf 8389107771) (lf 8855419035764380090414) (lf 8389107771) (lf 8389107771)) (node (lf 14832738461) (lf 108862456627270) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 8781695125257353756746) (lf 3277077) (lf 3277077))) (node (node (lf 14832345237) (lf 7379517370382741323804) (lf 14832345237) (lf 14832345237)) (node (lf 1468220762757857351) (lf 9372081006510169096264) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129453998121) (lf 909805197839646734) (lf 62129453998121) (lf 62129453998121)) (lf 3195211)) (node (node (lf 7046766631) (lf 7527172388865490616350) (lf 7046766631) (lf 7046766631)) (node (lf 52232104534031) (lf 141296774578190) (lf 52232104534031) (lf 52232104534031)) (node (lf 1648386740299874350) (lf 8781415873493153955862) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 5829855753602429288464))) (node (node (node (lf 94568470151306) (lf 9371657641756916432920) (lf 94568470151306) (lf 94568470151306)) (node (lf 846777897163456660) (lf 9371765739143089799212) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8120901717) (lf 1157554857613033508) (lf 8120901717) (lf 8120901717)) (node (lf 16980484285) (lf 891803993469665318) (lf 16980484285) (lf 16980484285))) (node (node (lf 118209782210711) (lf 7896134288639582126104) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 9372026952319524274228) (lf 16980091037) (lf 16980091037)) (node (lf 14967038159) (lf 1157554860700041298) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 1071972167954841682) (lf 3359007) (lf 3359007))) (node (node (lf 7010483411371519295630) (lf 8855419025868775440412) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1035945575462789254) (lf 9298276019115222040654) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150634525732254580904) (lf 7453160227091591118868) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408225)) (node (node (lf 163831125229611) (lf 8855401012569777553438) (lf 163831125229611) (lf 163831125229611)) (node (lf 122609439662223) (lf 1157536164841340948) (lf 122609439662223) (lf 122609439662223)) (node (lf 8855513644349823500462) (lf 1044917584841736214) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 7895909104260166680592))) (node (node (node (lf 113809185431687) (lf 6420241640352802766872) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655833) (lf 9298140892434703007788) (lf 3825655833) (lf 3825655833)) (node (lf 12765570287955625001034) (lf 1062940782329954342) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105593) (lf 891806192627138602) (lf 2105593) (lf 2105593))) (node (node (lf 1269787) (lf 6346391615862070296604) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 9150548930943806783542) (lf 12819292335) (lf 12819292335)) (node (lf 1827025) (lf 141303217045614) (lf 1827025) (lf 1827025)) (lf 3260715)) (node (node (lf 1315079681179164676) (lf 9150341752166807830558) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 181425459003467) (lf 9372063014101892137072) (lf 181425459003467) (lf 181425459003467)) (node (lf 62129722466349) (lf 7453223277486374420500) (lf 62129722466349) (lf 62129722466349)) (lf 3285391)) (node (node (lf 11611234469) (lf 7895990182247599030312) (lf 11611234469) (lf 11611234469)) (node (lf 16174948559) (lf 891801246972297238) (lf 16174948559) (lf 16174948559)) (node (lf 958547) (lf 909811795043631130) (lf 958547) (lf 958547)) (lf 6862963493724590800912)))) (node (node (node (node (lf 4899086341) (lf 7896134284241535614992) (lf 4899086341) (lf 4899086341)) (node (lf 131403384938639) (lf 9371765736944066543656) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804051) (lf 891801247240732698) (lf 14832804051) (lf 14832804051)) (node (lf 66528440393833) (lf 765702104525652004) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944596496389) (lf 7822230218754297856024) (lf 15944596496389) (lf 15944596496389)) (node (lf 1548475) (lf 7600977388355065577518) (lf 1548475) (lf 1548475)) (node (lf 6241820701) (lf 141298653626410) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 945864781184254022) (lf 3178761) (lf 3178761))) (node (node (lf 981886983818403978) (lf 8043537106642709839900) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2105529) (lf 9372080998813587701818) (lf 2105529) (lf 2105529)) (node (lf 15906676901) (lf 7453250295785603809294) (lf 15906676901) (lf 15906676901)) (lf 3473729)) (node (node (lf 100617059360903) (lf 8043600158137004769310) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832738507) (lf 1157533965415399438) (lf 14832738507) (lf 14832738507)) (node (lf 8855504637150434525356) (lf 945837293527777300) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3391869))) (node (node (node (lf 11476885643) (lf 6641539518842936737816) (lf 11476885643) (lf 11476885643)) (node (lf 1523892) (lf 8855392010868080934952) (lf 1523892) (lf 1523892)) (node (lf 119311441748167) (lf 1157516374705487908) (lf 119311441748167) (lf 119311441748167)) (node (lf 139654890078426) (lf 1062939679932645412) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 47830836387863) (lf 7600896311467144855576) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 9372026949020989390894) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 1157540566511796298) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 1062960570653573194) (lf 3326231) (lf 3326231))) (node (node (lf 34636696870935) (lf 7600896313666168111132) (lf 34636696870935) (lf 34636696870935)) (node (lf 118211393167559) (lf 8855419052257054507084) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361843598065704) (lf 8781596013080202592270) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3342667)) (node (node (lf 128105521160357) (lf 8043681222930297585694) (lf 128105521160357) (lf 128105521160357)) (node (lf 61029271330831) (lf 725164212334313492) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735759) (lf 891795197376643094) (lf 140203907735759) (lf 140203907735759)) (lf 6715299469142098378768))) (node (node (node (lf 112161730035850) (lf 6715371531134182948888) (lf 112161730035850) (lf 112161730035850)) (node (lf 34638307581975) (lf 7896107278036934131756) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 90170758971428) (lf 14564384969) (lf 14564384969)) (node (lf 14093889002892771967038) (lf 945847188998209574) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 963870386419859607) (lf 9298086838244058185752) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341791) (lf 7896107283534492270646) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 141301337997394) (lf 14966972575) (lf 14966972575)) (node (lf 3227941) (lf 127551268618344) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627843072142) (lf 9372026939125384740892) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12101532535098593321030) (lf 9372026969911710318676) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1941739) (lf 6125012668180596998164) (lf 1941739) (lf 1941739)) (lf 3514795)) (node (node (lf 102816082649227) (lf 9298140884738121613342) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781587041621250719886) (lf 1157552657516003348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 738675009069023258) (lf 1974385) (lf 1974385)) (lf 6420178585559972954128))) (node (node (node (lf 96217938911367) (lf 6641611576436974796824) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639513) (lf 9372080991117006307372) (lf 8120639513) (lf 8120639513)) (node (lf 14832853195) (lf 91270270582822) (lf 14832853195) (lf 14832853195)) (node (lf 3195139) (lf 909820591002435626) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 7526983236581629083676) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 9372026953419035902006) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 6272559595874242691086) (lf 2105565) (lf 2105565)) (lf 3391789)) (node (node (lf 125906229469349) (lf 8043555122140730982430) (lf 125906229469349) (lf 125906229469349)) (node (lf 129207314784459) (lf 141302814277665) (lf 129207314784459) (lf 129207314784459)) (node (lf 1639371844329504812) (lf 6272640663966070390804) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3408241)) (node (node (lf 12684992677) (lf 9371729708147047514152) (lf 12684992677) (lf 12684992677)) (node (lf 14027432081) (lf 945844442500841494) (lf 14027432081) (lf 14027432081)) (node (lf 8389566549) (lf 1044919783730774042) (lf 8389566549) (lf 8389566549)) (lf 7379481334988652527632))))))
set_option maxRecDepth 524288 in
private def p29282 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c344873b06f111de3d0877e885b10cc216847709e21d3c3d687549f1f3e3c02c4f919e321b227c7c38d0b053e3601a81f700ad3e2e06286bd0d121bac0c84f8984b6097c18647478f5a1d1a7c3c7990ed53e1655c83769ef73dec00e82091f073c647c0c6f303a53dee00e801b027a082477e825f04b6048c0488169011e001c00481ed057e3dec09686cf0da61a4c34b871d0e060c340fa866d0ce201841c6857b1eff1dac33e86e58dca063a7bec67d0ed615ea7bdc13d003600741048efd04b212640c786e70d021b240828f79852a09027bbc6bd0d121bac0c74f598e1a1c3c34986950e3a1b4418684ed89da04b277ec18d018a1bac66dc7770d790f4e33c86750ce62d6c2d58b528387062433c86750ce60c540e185650c820aa41e985d30baa088403e8083000933167ac83388e5f1d4c39747399e720de237acf7103ad1a0e34180008d1b08240eb43d39dfa070c29185650cea19cc32082a9052a18fc238867907a61bd46518cd119d606dc34681d7040e17641d887388d1b19e433986f30df21a0434686e70e7a063c1bc82070762176237ac1c30aca19d43398efd0a46190414a86790cee336c37a85d9040e33140eb86f30d021b9c3948193031e3ddc7bc85370c322dda7bccefd0386159433a86730c820a5433c86f50bb2081c66281d70de61a0439486e70326186c19d4f778c2a14e419d4cc58386159433a86730c820aa418a81890cf21bd42ec82210a463bf466d8529198a187c64f4f738db61b92662ccc51eab00347874cc5831219dc28284f9063e0c545fa8271089e098c21c8af68deb070c2b286750ce618fc23886410552148c77e83d319b60ec437a8c8d0e730de439b86810e523d5237ac3d303860ec42b286750ce618fc2388641052a143c2918efd19b6062418f8f730d0a1bd439c81d5198a07b40e38182998b19e433a81d506f207b4626859d03de33127b9c72b1eab0d7419c4cdb8bea339a1e9cefd0386148c2b286750ce619041548cdb0bf20f4a78bc6790cee3d521e9c3d3052a062433c8673062a328c6758f730bb2088401e8f7706ba0cec2198f1718213dde397868d0dda3dd60db818e9ee70ec41ae83390e62075c348c6910df50f4e33c8673040e17641e985f9194608245dd4cdb8386159433a86730c7e122466d4efd9dfa070a7b8c6f91edf0004345c68d0d153bf62948efc9edb0de455c81d69ed73ca419c4f698d221bba7b3c6ef067a3d9634887309ec704f408280710d923d863cd86a49ebf142427c848907ba3d76223801501c53d6e33c86770aa2154c1ad81b10672063c7acc72f0ea61bb27abc6790cee14dc29c8afc9eab14dc29c8b62950f1e2c39c41c38cea19cc54381c30c7d3d4e37a81750d0a1b7a7a2cf4519b11b8e34886e28387070c7a1cf4319b53d461d183329e9f19e433a831b006e0e8c2cd8f4d840a017a7a5c5f919453d260bc8f478db61bc27a2c5f719e53d0e2fc85f719f53c460008f1102f13d061b285509e7f083c0c941c3950e19d433984890c820aa40e14f3d99ee0ecc65e40a7814e2fa236dc7990db53cee1bb8f3980021ce4791c78b0d05070e78e81c30a1e0a5423886790cea3c8c2cd82951e1211c41c68ee70df21a3439e83771e013cde30e8ac29e6b18545ac4f338bf62d4a791c189062a088c79985251e123ccc1058ee71e463c0437c868d0e7a0de41dc85f5176e3c360188f0c9e673bf47848ee71e021be41d98ee593fa0de20e1c2950a2a3c7428c81c295731be44fec7530e79070e28e8189062a088c23881c30a423b941058ab90bea3c8a0e1c51d0a42062418a82230cf219d4339831f063608140e18f3304163b9c4fc89fd13fe27ac37c85a90aea1a34662873d06f13cce18f818903860c5411186790ce6142427c8c97192a178452489f9041e16bc5cd8a3b00620f6c786c01100092ae662e81b519cd2a1e33a86730abe15ac2b68ab90c863c0427f84f9091e11c40c483150446144c7868c9719da082c54383790e6e3cc634086e71e373c6c1204a87831219e4339831f062a0ec41dc83b3175e32c4008835919e2111c603827104c62a1c2d48a8a9e1b3c347844f2f87663cb61bc8f2b867a3ca678387369e1b3c040c4831504463c3478e4f2784b20902786c4711e1a0902792c1ed03a53c7e2fa826318193c361058f0d0d021b9c78dc25903253c36379873703a60ddc33c86750aee15e455e4ab98ada15ac2af863d15723c0666885f519992ae62888295062a144c33b8f0d0312088c33c8f091e3a082c7738f1b0de61be40d886810d1a154c37387730e7a2ae47808f231e3e064a791c6790cee19d46788cfb19d6178455d85fb15793c7e1318f1f1e4317d46774f1f8bea30346738efb0bc232e41d985b29e3b3c146794f1b84163b9c3798f198d021b9c0c74efd9dfa32e255cc6790ce62adc55c85a906f13c267848c9e9e2f00340024f1582ee3c4e0008f118db61e6433d4f0f80620012786cc3b0bea30da785c00b02f13c262fa8ca29e0f1e6c3944f058bea33da781c78b0de93c0623a8cda9dff30cc664847519b13bf62fa8cbc9df7111c2094ef79dee32fa77cc5770af22dba77bc5f71999336e66d85f519bd3bd67738ef383263bc63798eef8f361b9a776c3b306793bae604820b17e93ba633c8673042e1752773c20b03ad3b9664a81b51885) (q (ReplayFast.packedGroup 6 0x1bac12a8061071a13b4103820d06ea1cdc34086b9018e10a42098d831b3638ae29581ae9b27023c003800900ae01640f6838d1b26386c55cc375157207526c9c08f00b20e3402b80bb0036007400386eb04b203146c986b88dd7090411e8f771f1518b60d1820701fa096c091813d01ee02ec00f808f00c6001c00486eb000600dc6bb80611446383c70c8c4d1892083471785650a5606bc28a826704d61464193862d02ae38cc7188e2b0c3e2702511ce230a42061c14082531445388e1208f27047935de00d8007001207b46bb8259018a1ae434086f31c4607b40ff81d51c92322c6468f7f84ce261a375c0fd024604f400d808f0012015c02c81ed0dd6385c12c80c50d721a0437983a31c47075470c4e1784820b1c6c0c3af04091bae091808f00ae016412d80bb000e10b60ff86eb074600142168bdb8502288e12a8d8117ae2f544c3c26b064510b629083a3047e06142168199050602cc05c8c6b1c2d1bae1d18f888d4b15942958514885b0e8c2908d8117ae2f540c282a503760c8a0d1c42d08ea068c07e847104b604f407b80bb00360074031800700121a9412c80c50d721aec34086850de61a9c03883710772075c7258e1b0a42261c0c1819b0dd5261e0268987047205ec5114987847e06147bb8195130d1a9621684750346000c07e847104b6048c09e80f70176006c0478063000e0024120823d1eee1a94030838d17b6386c0eb8f7f0de60ec41dc83b50d021ae406384290826384471a8e230a560d625edc007047a093c12a8241058a13b40eb86f30d021ae4063842908262f6a276c23d049e095412082c5179a2f3c27646a588e2007c00d801d000e00240f6804d1f163e441b880710d4a1a0437981cf1c353e464b78847136e0a247c7c16f08da03ca7c5c24f1f2205ec208841310721174710c16f01e510b60d1803701fa096c09e842d0036002412c80c50d721a043798e211f16075c70c4f8b800e14840c3825503ae362a710c1ed039e39246458e19191a099c1358c4b83fe0c8a216c1a3006e000c24c80fd04b604f400d809302d2001c0048241047a3c9c7078e191896075c37986810d4a1ae403880c7076212fc214842d1c4214b41ac4f27858a3c9a6bbc241047a0b147c48c4d189235dc128c2a504a20c8a0d1c49901fa096c091813d0176006c00e809302d2023c003800900ae01640f681a3039e1bcc34086a50d7201c406380c504b210a425f83b108e200147c78f8b08ea0ed42098241047a3e4470880171c453e461638255049e2f6e5ec8bdb09d93e3e2b5838a9f173e2c7c4c2411f1208f27c5ce0f1896005c2168e209f130b1c793c255049e2f5c5ea84ed854a0c8a0d1c38d08e203dc031800700120e8c0028f2709da11d472581a50346067412089651eef05ac179815689db392470c8d8b034a13b2793c471000e002479385111eee11d47bf83b90dd53dfe03883751ef71a943cd87369c9735fc7ca8e4a9eef14447248e191b16095411e819903093c9e2388f2708ea14542908e1a9e4f19f470c4efd80e239ce6c6872a9ce314a428a4e3f8ad21452716c2c31f45385e23480f29b1b1e2c353476b850209c235ec2070b0119f6290851489db095411e443b8ade0e2a12dc01d003604f433e8f7b0246023c031825b040e083c034843b09da10be7c98379052a1cdc34086b91e4e0312215c42f085613c2276c01b08e211d43b580351c2e007400d867d003e001c0048e1b0a4213b419c872d0d121af406380c5085209642098d8d0479386e70d8f951ae913b6375833309da39c42108d889c2f00d41c6800700120dd439b86810d72031c062842904b2104c11e8e1b1b1b09546c6476b803a006c33e8189011e01642c0876a9b271a0439b83748b0315b42c0476b871a02ec003800906ea1cdc34086b9018e10a43b586eb09da364600c80048ed70cac290840b1c351bae28a85651b263e54743443b8246002421d805700b21bac0fb83a31c651bae1d18e808dcb1eb4389467d84c63e2a2c0c2a903d5139e2b2851484b7007409e8f971f2211c400e801b027a3bf41318f7b0246023c00380090762096c71683b9076a11d40c786eb0d121af406384290cfa000c01a84e700c2160427683588cfb015c02c84e703ee07f471f45819c2e080c73944e7875e3a147ca8d9084b700747bf825b05863e44004800702d202447bd801d003604f477e8f9b09ce0dc42c144ed8a523a52273c009000e05a4048801d00363bf47cd82630246023c7c7843b806a00dc740425b9f221264004800702d202447bd801d003604f477e8f9b04be096c0918fa309da04b434e86cf0da61d3434986970e3a1d0c7c4801d027a3e5c33884ef09ce007400d813d1dfa098c049808f000e00247cc86e50cfa1dac2c08e2d08763ddc063443b876a11d421d4f9986e20e4a7cbc0710d4e1a14374818e9c5b3e5c02b80591f3207dc0fe83a31c593e5e01a80371f2e386412a8d8a9f5715942e94f91803a04f47c8801d00363bf47d4c2591ef13e9e33584c90cc13e467c881049f4b19ac33044ed8d9a1c6c2764fa38cda1294186812d0e3a3e863d086ce9f3f19c42f28f9d861a1e0c3c2871e9f370afc0f886ff0e061a4c34b871d0da613b62768f889f333e6410183a71c313e661d18e7a9f2f00d401b8e191cf6148410181869f2b10842084f93820a) (ReplayFast.packedGroup 6 0x13c420b8fd38eae1e843a44fd187ea0c5416c82fb09ba21042868e3308d619bc4294fcf85b2210c08082ef05ea1b2442088570d0209d433586b9061a031c3908453098a1d7634c875d09e13f1e1788fc710853f3624d813505b2055c004800702d2024c048801b003e03dc09e81a312f60c24158884302020bbc17a86c91082215c34086b9018e114c262861d1f9713c43aa869d0f5619727e0c135062a04f400d8009000e05a40498091003a007c07b81a312f6055c415816d108a20e405d80630966119402480051f820a547e381fb00d221241fa8fb90a1a06647e4c4dd06053f1e16c82f705fe210442b8fc58cd638ca7e0c009000e05a40498091003a006c00f80f7027a068c4bd8157108a119409a88390176018c421810105de0bd417886c91082215c0fd868100d21ae442480c707ea0d0c7dc861d06da06f42108e29086638e209ac13d0036002400381690126024400e801f01ee068c4bd8157105605b44228839026a0b3c7e08139096612dc25c8fb7108e215441d8fc385823eea7e0c13d0036002400381690126024400e801f01ee068c4bd8157105604d4167816d108a20e4058884b1f6e20ec38083229f7f126c2bb87049f730d0c00c47018cea19dc33c885510a6214424e82c10c06115c2ba841b03ea1d2c3c987009f6f05ec02a81c91f5b151c19941358012001c0b480930122006c00f80f7027a068c4bd8157108a20ac41f8fad026a3edc15782d305ae20ec42a8fbb108e0c9442586091c6235ea09ac13d0036002400381690126024400f80f7034625ec0ab882b026a3ee27dec45108be11ac232884d10a6212c13d8607093a10da7ddc4a10af21c160fa83970e0a1d163af87449f7305a4048801b027a068c00480070126007c07b897b02ae20fc7d6882b1f6f05b41914faf9f6e05b409b8fae9f6f19c415c80090976137426b8857109a0bac2d58fb5018a1ae434086c9020207340f8865f1f621bf27dac2750c3a0c347d28fb38e363ec63d687aa9f5f0fd428680b788ca02da7d6c007001219a433986750cee215c42a8853057a181413d824d0e1a1a4c38e830d05c20b9c08080c51f471b247cdc79b0d713e6633486730cea19dc42b885510a60bac7cbc2bd04f6261e3028e3482af002400381690126024400e801b003e03dc09e81a312f602ec031816b02ae056417c82fd0602261c16c830f09e6137c4db81391efe3e243358e3313863e5c42d806910cd3e5e12a8f939c4607027c8c6130c3a23a27c5cf5900960cca719c2b104ea0c3471982469f13225c03488e09eff220403488ac9eb300147388f27838e005c1b64e71837a0d946c849c390fe01a444e49b7905e01a441a497b8176018c0b780ed1c42114427a850508d211b4237846302b226f44dd89c111fa19bc05589950c0e09ec21b849b093a26dc4e182d706460b6402a897b057238d6126830d1c671c343d0871c886f19bc20d87490d261d5c3c784f1086e189a718c521030d38be28c83309c5714b428a4e23854a386e13582409c33153c3194e178abe167a6c1c2bb1b05383e0b78e210a0a0c8a706c12d049a1b443c9870e9b2715b428a4d8385b635e67ac82469aef145c28a4d75859a0c8a621c51f030d2f6e0b581569447157c28a49878626018c0ac82f305fa13d426f8e2110e722fc03488828e771b5418686990e411bde5e48bcb06451a264398f8f146513b60b5816f107110b66318c650645096e2b28e7083f726147c7883c8347096c091813d0036023c0d1803500ae01640fe81fb03ee0e34004825104b2031435c86810e6e0e8c216837708e215b41548645096b19d4217c4b50cb110b67078c4d18923dfa128c2a90481068e0d1825b024604f400d842d09da10bc00d808f0012094412c80c50d721a0436486f30e6e041414a823f12ca0a040f682cd03a638346208c43130d09460478241047a0a5408286cb0d121bdc39d8965058a0a54003800903da073c6ba8c4118860942276c42d0346096c091813d0036018c276842f80d210ba276c0bb0036023c00384ed04b2031435c86810d921bcc39b8105052a08fc140825304aa25940f681d31afe09ac37544ed81ee00740478007048208f414a8f7704aa093c08286cb0d121bdc39d84ed12cb01841c6837689db0b1414a81ed02f6073c4b282f10dd510b6004842d09da00dc316ce330bea38c2276c42d0346096c091808f00ae01640f6813d01ee02ec00f801b003a018c00483a3000a38647078c4909da074c70b820d04d606940cc8e2f02ae15944b683270a2913b637986f70d021a2435c86cb018a3ea4082442d84b6048c09e842d006e001c7118a2303fe35dc14a8bdb047d10b605d808f000e015c2168058834718b423a81a300d203f4238825b024604f407b80631b26000c2768069040e006c04780070012386c1068d7904b2031435c86810de61cdc7934d799b0610442108d791c5635ca6c1ce111c5638d2276c06301ee04f4091825b08e203f40d180690c5a11d46c980bb0036023c2768259018a1ae434086f30e6e360a793c1d506ea392e0f68d9b871a01826c1cd8300c20e341ba4d838a42001c0f6804d03fe0ccc197846503aa392c133826b1c421bac5e7c25501651bae5e68bcf064513b603180f7027a048c12d847101fa068c034862d08ea364c00180bb003600740478007047a))) (q (q (ReplayFast.packedGroup 6 0x21d4335886b085e21a4170885f0c3a055c32e885d0f560a3434e88710eaa115419284f1092a21920e2c4f7063e0c440b4806305120a0c14884b90a9e21ec0028197003208a411083490ad207a42e9854d0be607e40e2487b82d2270c7bf815710e504a605d806302d60c440af84e109b6135425d8169025202ec031816b0622057c27084df09aa2f6c139808f05120a0c43d80330622047c02b8137000921ee0b48f89136e270c7bf82bb05ce35e2085c10b05f20bcc120487782f607220bfcde102fe3e2a3d7c12f1afa05ec02d47a3906622f415a81270e271b3434e871305351d2e2358e188e7723740348892897312e4467470986c60f72382c37b00b11bf61a180048d930f741f185670ba91ae61fa836d068206bc0e342b984ea360a085c16b0176018c5ed815f09f2042c084823f059e0c8a094c82d10ea21b4435866b09320ae4094466188660ed446b46398066015a313c87700d221ea2a7c66b0cde23c2262c69b0ec1042e05d810a85731b34367869d0d261d3c3ab842b08f1042e031816b02be135427c8bdb011e042c15c44b98cd622a444d815711790ae6019811e821705ac0898057058e0c8a080c16b018a02ec00f801d0122024c0b48063000e0024080827306220a2c147828505262f6c0af84bb09ea13dc26a84db09be138407784c50216042405682b90972055c50c8a17085e285225cca27145210bc51242b99416281c2178a088217007426280c5003e02440b48063000e0024085854f023e0ae45018919057612e4093454f800600fc11082270a5606b2262c66b0cde292a15cc0c5003a0244049816900c6001c004810b057212e40938923123a244c48a82e71f6a169c15682268973001c00486cf0da21a4c34a871d0e1e0c341238a0f05ce280215cc3050972248c48e8913122a2484002861308aa0ae448781d90442089c00b85a706da198429887af0c521a543c844b98576282c5068a0909321154184c12905fb13c436787a10ead042e0b4810b05fa0aec09386d10d2a1c3c12342fd923601a4488410b93e201a4502410182d602ec0768e2108a213d427e850508d211b4237846302b2057c16c82f305f20bf41808309021602ac25c84c5020219ac3378b348203153c2498101159a38cc56f454f959e38cc57044c5964e2b2c56e866f1c6512e6585866f160a2c1c584842f89260402184c2d9061228845188a1112320ad4337827908331cec093430981720b64184892d126e25444a7893b0cd609e4202817b124e0acc0e6830d03e21c7420bc7a10dfd0c261878309024e1b3c36886d30d261a5434b87570e961c0c202817b0832127c20b841b097210bc0fa81f10ae2073432c8a9b0c062a72217ca5f085e298225ccb07161610be337842a883329745828a93039a07c2202ce2f03910c2615a82bf14b205ec7c941a3892212b4259884f1096040625e8404818b05a40498091003a006c00f813d0346031403180bb01ee0c445ed810110720986144828304790846192805a82af0b6c719413783b2065c1104101863a09cc05d800700120a2c1478285052623d44b6896912ce25dc23680ef015a25c43038457026a0ae4158896302020154364896f0d02126c35c8437018d04d6337824d0e1a1a4c38e878f061a098431340c5834604f407b801f00360074048809302d2001c004897b02ae20ac41c884502da04d41878315018a04dc09c84b3096e12e4425884710aa095c0bd883b0582106209bc0c5026a0c5409e801b0012001c0b480930122007400f80f7034625ec0ab882b108a20e4058884b026e20ec10888470612106624d8fbf10a210042a685f30ae21c12184c2110012006c00f800702d2024c048801d01ee04f40d1897b02ae20ac41c8135018a04dc058884b108e126c41d830905660b04421810110aa0bd436488570d021ae406384c5080a18e44274211827a006c004800702d2024c048801d003e03dc0d1897b02ae20ac41c8135018a04dc41d80b110960b6442280bb00c60fec02580050832153c42483431f7206240cc819703f610bc14a81cd060607c426e86fd07c61a742d38709042110be003884302020bd436488570d0219ac35c80c7098a10bc1fd860987460f722a7c2d9108a05a403481fb05ee0bfc0cb884110ae071c298854d0a9e214442985a904f23e7a20cc009000e05a40498091003a006c00f80f7027a068c4bd81571056031409a830f0096001441c8137107602c44258315108a02ec031830905660b04421810110aa0bd417886c910ae07ec34080690d7221240638343098a1064217c4d1109e124c202441987f60f741d3842e826f02c409e8fb71089031609a830f027a006c004800702d2024c048801f01ee068c4bd8157105605b441f80c50272124425684b3096e12e4427813710950316004800702d2024c048801d0036007c07b813d034625ec0ab8845017604d441f8fc703f601a442483f5062a20ac41c80c5107610647d78850883315340e48c430be504de42388551f9a19b4304864f0f461e9434a86970e961d0c20c84750725031609e801b02ae002400381690126024400f80f7034625ec7e0884b108a02ec09a8fc703f601a442483f5062a20ac0b6813700aa211c24d8fcd1f9e0a547e88857060619ac12c80c50d721a04364810309821014426845f09ae1432202c453080a) (ReplayFast.packedGroup 6 0xa2418f831d02d2023c03180330c72016418b81d9023a1ae4193806712361c1218bc317062208840dd8d80885705a4440842b00ca0b8c415883f0612214a215c83d105e21fc449840582920c2615d866f0831097e034806710790976147828305120c441398169011e018c6ae81bb1f1a357c6b0822104122204417887f04be0aec6bc413781720a3c14480b28173040406280bb003e006c00e809302d2001c05c813710c625b448c8e2102961144234846f145a28c424f866f061104de05c8101018a02ec00d801d0122024c0b4808f00c6001c0048f8f107201940a4814b00ce216c433813704b90ae6178832284bb002400380bb1f1e20e4433840507ea00cc02c825d10ba0ae4189831505e20bdc08e885f09a212a4061850d08be21aa15cc639059a001c00486611f1a060411385cf119d097641680070012097417882f710c20ae442f425d8c7200cc02c825d0231101605d8bbf1aba2f0c290818503060b3419182f703e3217c061886b08be071626b833f089d04de05d8f8f107202ec7c781c50f4604da0e2c3f506260c5417b885f018621ac22f84d7067e14341b683dd0a3210947a8413781763e3c41680b3026e218415a81270d9e1a4c38e875701763e3c41680b3026e218415a80b50e76243c02681c510ca19a433b8c3709460c34438862509e1071601b83f5059a01344398323084221941ee8c2716fa128c19f842b10d504de16282551826305419140b98202007c00d808f00c602e40f881c5108a019444280330c72001408c82f1026d07160f88101038a00cc202491389a21432123c2470605071648981c503e2023c0038009122a18e248dc3f509a21a04384850d06f61194199491582f60b34330491383e202e404787a38f4602d2488c4cf0a19233e2e48514915322a4002887b832e0702439c4f909f60c8a41ac5450a8f151c28a47a380661cee192805886cf13441fa8315062612a41bd850d07c20f741b3821d038d1c1641a889d117e0ae445646b99056210442182b9107d17ce33c85f284bb0e340f6800700120a5416386611f1a1bac55c825d06460e8c5eb425d87462f52123c06900ce07ea0e2c0b903e20404062801b0122001c12381c50066023c031811b02320bd412e83f50dfa134438283dc84bb09743358f88848f02e40f88101018a02ec00d808f00c6001c0048247006602cc08c8057058e22a433042478066091a340c4a709520cca123c247023519865e38bc50645091e031808f00b2091c313c3fb0dfa134425cc37b07b9091e0b489b713860aec09386d10d2a1c3c123827b0e76103633b874a866f0bfc17882f709710c0e42480651111097616c8169136e270c12e82bb024e11ac367873b0d2609ec11dc71d061907c605c8101018a007c00d8169000e07c416c823b108a019444282f10f4508ee0f88315062602e4062801f0036023c0318007001208ec1818d5d02f63e3402b80611ac200dc1c683ad064a0ebc6b28d6b0c4e0ec4384837509a2135c39b840d0d02359c3948773066e358c35c820710f50cde21983368c4f03140038303011e08ec0048d5d02f6018402b8037064a3e346b081f10172040400f801b01221984448817b17820c5416c80bb02d226dc3138873057e0bbc0938f7f0d9e1a4c38e8e19061a09e439d4303817208ec18181f0915339c40028197038d0c0e05a830311230bc417b82408607023c192805900c2000c0bd81c104d6042a11dc1f1062a0c4c05c80c50176023c0318007001202cc6ae85211f1a38c46b081ed040608ec1fa830306663d441d6804d0e1213d47ac430387ea03140038d6b0012357405d801f00c611947ac80370606081c0e986f30d021ca43b9889106ca21ec0e3821d07c122461d883391ac521ee1d8836507aa35a46b687038bc216ca181c063000e031423280bb07ea00246ae8f59000600dc3818101003e0c0c177823e8d730fd46b5831506ca0f546b485f31ada08342f0889086070ec400383030d720a541b281d51ac61bee37d8f6506711c0e1fa84dd05fe0bec1ee83650d7108ee0628007001202e40598d5d1c62148405d801b00c608ec1998f5107f601343308f588477001c048801b017207c406280b31782119412e82f105ee08ea236c0c31159097618a82d902d226dc4e182bb024e1b3c349871d061a09ec70c873a83e302e408080c5003e006c048816900c6001c0048911108a20cc03281490296019c44288c508da07c443c817b182a21ea0f8c2bf024e1b3436786d30d3a1a4c34b87ab0e3a1c0c0f881cb0442089c0ca85a70ba222a4467866b1f4a0974186491181720314003800912211c261fa87090a1922064208065110124462368911177e35745e18253064519866b2845f06c6103c6b186611acd21ce3138873039a07ec03388889223023c05a8911182a05ec4874911811e21ec487c32500c121ee0bd8c131ae911b60598bbf1aba2f0c6258e30817302ec0b780ed1c4211a423680b8880b0a8c08c41c585e200cc08c40b9880a095405c4129825201a40338984825326e40328a90821707040e48527035d040606280bb003e006c00e8091012605a40318007001205ac080810b04e60c445ed815f0976135426d84df09c204a40848107038a218c43a886d10d6218433582e110f60a1c140887110ba1844478c2b10cba22f67d9830c90f7)) (q (ReplayFast.packedGroup 6 0x68c33486750cee04d40bf81c511ba237c46a827588ae0ae20bfc3150176151c33b867302fe22c44758f91097505fe33b86730a1202ec06188bb116e18440bf812f17d907ee45780c311c504d618a80b1026a2f0a0d1c2cf02da02ec19182ff05ee38642a781fb038a238445688dd0c2609e413a88d508ae101446c84ad099e14341fd840111a2236c24d84f10eaa1d5c3ac869d0d261a543d587410f223e940d1839683f70b3c0b6832305fe0bc417b8e190a9e0ac41fa810d03f60b6445888e911d6238c47284571f22101216cc0c3115e10bc45941fb859e05b425980b1027200cc09041f18296019405d816900c6091c0e2888d018622040fd888b08a607c433486750cee225444982b98c0612742788fd3083507c61fa810d111e10bc3378e191125031e0b4808f00c6031c0f884f509fa117c2358465109a214c425866f085e213c15c828f826200dc45441f183e221041478849038a213409b88530c2a12ec420884d10a6185433783f5021a213c217827510950a3e0f88841051e19a433986750cee19e442b885510a6214426482e704f2184c2d48fa50f561a7438d877d061a1794160853110ee20ea147c1f110820b3c0b6832305b20bfc42b84c906123864429861304ea212c22b828f080a213c2568910880b19ac2498fca86130b3c0b6832305fe215c33582d903e22104426861d1c32214c22a8275109610bc427828f02fe0ae608788a8851f132433583fb0802211c428849b0b5213c47d28fb10ea909d6167816d096602c409c8033064a1eba063c169011e018c12380c709ea13f422f846b08ca2134429884b0cde10bc427827502af055c0878383026109d6429884d1082185413a810f0c4e1eba13ac131006e0dec02d817b1bc1031e1fa81c5109a031c09b88530cde07ec425842f109e04343808fb7107507ee167816d096602c409c803302af1bf400281990031031e0e2884d108204dc4298615097621040e2884d026e214c30a866f07ea0b3c0b6810d109e10bc42584b30162031c09c8135922a00cc108410d82da1242063c3f502da12cc058850d021a3f2205bc009000e024c048801b003e040405c8111018a05a403180b70292052c03381fb018e1144282845f08d6119418482b1026a0a3c11f413582da101445888e911c609d4337860702ae04d446082af057110160b680c3116e22bc337827b081a181c2178323086e22cc24d836711550ac646b81f108d9031e05d8405056204dc0e280c705ee151e0ca8270818f05b406388b111d219bc0ab88c105920bc4191867311d6184c25d40c7818622dc20680c70ce622ec30884bb97da04bc61d40c782da0c8c17f82f11176229c30880c6892312b4489440d84f619bc15782d7061a22e438e86050d261c3412642b182da07c44568275081a04dc46e866f02ae22fc16483230cea0ac446f440d85fe0bc44708fc5117d101605d889d038a0c2645080c3113207c617b81f083f7019405d816900c6091c43f81fb08a2117c2358465111a224c445866f04f6181c2178437111e126c44382938096189a0fdc3f500ca052c0a480bb02d204dc449866f04f6071444680c311020a4c0fd8675112a0ac615e898683f705b40fd850c852712b4259888f085e222a0fdc4dd112e1844063828f1105068e2f08628818f09ec33788f0816f002400380930122006c00f810101720444062816900c620fc05b82071f8e07c442080c7081a214a063c0b902da040400d809102d2001c004866f04f6055c0d1884300e20b2435383230d0a19d435d8855018e0af43028455026907c60ca82210452071c29185690a8d068e13d866f02da055c42182c9064619cc33a867910ae215442882e70c260af42d488bd1f4d04de33b8e18816f20fc0b680bb02d2018c12381fb016e04dc22884fd08be11ac2328fbd109a214c42588550cde09ec303842f05ae10dc42781390936043c3138846826f20fc7cc83f502da07c442681371c32214c3378292826f07c4426883f10823864429866f0c2a055c42181a3021b0b241fa816d0272043437e836d1ce235f205bc0b702da20fc7cc874b10a619bc1fa81f1109a04dc149c29303461432149c27b0cde12ec26e88570c220bac14788f110850a3e0b682c905de0c8a0f8c3f502da135c19f850d06da12cc25b8fac826f20fc0b68f990e96214c337827b07ea02ec4268455026e212c3038437085e1244489884e826f214c420884d0c2a0fd40978de11eb20ca40248186822305b405d816901da38847c780ab015a114427a84fd08de118c0888065026e08fc16482f11c1d04de0b4812915262a545408a9b0c0e09ec3378437085e126c54b8a8f06f604bc098c40f091d044605d8e2108c611bc0b680ed015a02ac7c78123137a26ec4bd89951382181c098827b0cde10bc70789bf05b204444d382b11c6902e608080c5003e006c00e809102d2001c05c8273026e07c4431896d12320a2c149814914060c2451841f184e60a241478291113621144198405119504de05c82730202031405d801b003a02440b48007026e0c5c41c882d00ca0524033885b10ce152420c82bb10ba0a040f8454987ea0c7c335866f0ce221d4438842b90de17442a485f0862f0a2c142823c84bb14840c24137817209cc08080c500360244003800905120a0c1478291026e0974215828f0506) (ReplayFast.packedGroup 6 0x15cc18484f906420c7c18d8315002200541a3815f1c1e301c57d89a5017e22ea02ac3250ce619e457f86771602015450f853504fa19d458186690a0a0c8418f8af30c06115c24e862b0f1e1a4c3a4842b0aea295c029880d004e22ec07a809d083510ae33a8673160619dc5808af30c060c2467740558612015467786730cee2c0433a8b030c060c94579435f8ce619dc580845515f60d1c00243378cea19cc58182c3094a19e457f83f1046e05a433b8b010cd20c84315878f0f221a4c34a86cf0d5e1d64095809709e203dc0a280630126269202ac6730cf22bfc33a8b030aea295c19b8677160219a42828321063e0c94579860308ae12741af85310c561e3c34987490836027407a88bb014601521afc6750ce62c0c33c8aff0aea295c2848505063e0db40e3801705f9053605d86750ce62c0c33484f906420c5425282c309e204ac186814d01ee056c4d243378ce619e457f8675160615cc574857514ae19dc5808505063e09f413f827b143e22ec56380c71c42004c17e43098a3a157c3398677160219e433a859b08560c2433c86750abe166c19b85710ce619dc5808b030cd2114404e84530c0618145798ac7015e02c419288bb12722b9c25282c306be1a4c3cf865086bf19cc33c8aff07da19dc580827f02ce19a428284f90d861ccc3c780eb06be18a405d8439089a2bea229c451013a15c43398675160619a4229893908db059425282c30ca61e9c34c86d50259114e22886790cea157c2cd859d066e15c4339867716022bfc33484530c561e4434a878100a62034231c23707e2179a229c27f04f622ec0558ac688a30c2433c86750abe166c2ce867308a2015419b85710ce619dc5808675160619a42828321063e10dc13f80f5117511463398677160219d4581850509fe180c2138af2886f0b0c252862b0ca61e3c206c7a10f3d0c2633c86750abe166c2ce83370ae219cc33b8b0115fe19a41848a1f04fa08d421b8451081a18aa228c6790cea157c2cd86730cee2c04215c45708b210ac57944378cea19cc33b8b010bf62c0a217c0af01e910ae1928ae6881b1e4434a87810bce0fc4202c05310190d9e7b98190861319cc33b8b01061219e433a855f0b3a0cdc581831f06360d9c563817b04ae1454202860308422bca202cce70a4e07c464043678ce619dc5808ae708b219e433a855f0b36167419b8571160619a430282bd04f618ac3c786930f3e194c252805580aa24e2184c55f0612151428a43098ce6157c33a83370cee2c045818ce70c0a0c2456343378ce619e457f8677160214d450f85310abe08f428e8308862f178c03185a7044d0c2633c8675063e21dc2ce42fd809a0012173cbed0c3e2f7a16ccaf10996269216bc4a502590b3e12b823c8573176c28985d885630a9c12042af8a0a0c8418f80f485270aac120428f992e33b41058c7884eb19d433985650c8109ce1558118848f14a41ac41fb8f321a7a0f8c6750ce618fc24581c2838b1bbc7b2833a83470c5400b8011044105fe7908cf082af0c54009800d044104d62238358822300e4002410d848a3c2a080c54b0c6503b624c84bd0171031e0bd81c0818b031415b82b31251031649282c1129102e617e812c816f13e433986c881270c5427c815c8123007c00d801d012605a40318007020202e40488273063e0c5c130883910c60194033885b10ce152405b8869021a114422f846b10d621c4061842f10be21b4140885d0c0e10dc24d829310c902de1fa831f02da02ec25984650a1a135c43580c310be055c1888005006a099c11040918172040405d801f00360074048809302d2018c0038009016e031441c886300ca05240a5806710b6219c06380ed0cd219d433b868910e2044413a8868822319e443780b1178e1484192818310ca080c2b98be081db0b3c0b680ed026a043422f811082af067c7dc4135859e0fd40b684b308ca143426b811190d6030c42f82f70645031e05d885d018e19a433a86770d123e5c43840c790ba218c0b680ed018e21a4086845109ea13f422f846b10d621c4217827b0c0e21b421b849b10ca0dec384410f8b2a1452086c86907ea0434087886d085e21aa063c86308ca031a076c66f01da21c2087c3f502da135c19f850d06da12dc28c833281db0fd43358671085621d2063c86307ea05b405d84b30a1a135c43580c310be0bdc1918863055e0b4c16b88590d123eec1928864818b05b405d816901da38847c780ab015a1144282846f08c625b45018a2d146228bc032860704f6030c4f984371422127417b8a3305ae0c8a05bc0b90202031400f801b0122024c0b4808f000e002408880b7108a01940a4814b110a031c08786690cea19dc46688cb026a02c413a88c6826b19e44648675119a0c545e18915006621e402d8575075e2f82087c2cf02da224419140c782da226c19b80c7064619a433a8677119a3e5c46540c7859208fa05bc009000e024c048801b003e040405c811102da031405d8169011e018c05b82cf018e05240a58067026a114427a84fd0a0a117c235846502ae0ac419182ff05ee07ec0bf88b111d63e4420288e506ce043a0bfc2ff05ee153c05d80c305b222ec45b83670c22043e147810f0f5d055e03280bb02d2018c123888d1126222c061866f110210bc0ab888e826b019c0a58149017605a4047806303e2)))) (q (q (q (ReplayFast.packedGroup 6 0x19d45a38669015a02c44698ad108b6092a18bc50906420c7c18b81c08497181415e824b083318ac38687a10f1d052e33b8673168a141418f827f04f2234c02a80d11c41052620c8231066e13fc190831b02960524137800505b200cc01884510272024c06d80ab0479052620c8f0f029110660a58013001e05220a5c3370462315c339831f0831052612485310cf219cc5a185090642026c40e82370cd20fc42f387830d2e1d6c38f87810d2a1e4419b8baf170219dc5a28675168e13e418f831b062a301c707815f11a6271c22d827f0296052431584f10c9a0c3220cc1c118f206cc51b42d78d361ad2124c4190cee19cc5a2867916860b5c51b853517be08c462a833704920b6400282af11a6106c0738c048837004c2294419846219dc3398b450cf22d0c16b8a370a6a315419b824905b2001420c80f70836114e0d98c74883308c419b824905b219cc18d8005013a19dc5a2867916860b5c51b853516fe08d413e82050cea2d1c33484f906420c54615812f054e255402c8b0f02320b0c20c82db00e6015406a815e883719dc3398b450cf22d0c16b8a370a6a30ac27c8321062a004c0078c0502b62eac09e89c687db04f45d542d7846209ee18f81c8849308c419b86730cee2d1433a8b470cf22d0c18f8a670aea338429a81c9146d08c619b86730cee2d1433a8b470cf22d0c1188a370a6a092453381830aea146c67042498cee19cc5a28675168e17ec124818103ee19dc3398b450cf22d0c1188a370a6a339c21785530a46106a124c6770ce62d1433c8b43046228dc29a8675168e2b440c286050a36339a118c1730ce619dc5a28675168e19e45a1866905ae2c8422c83ed0a6608c4533817b15a2181415e827b0c5609243c74231846215d416081f50bce11dc37f42d7866e19cc33b8b450cea2d1c33c8b430a12141427f8321063e0c6c16b86050c062b4459e817b14ce15d422880b101ea04e45f088d30066039c02d8005180e003404d44518a120c84030805f0062026a16bc1730cee19cc5a28675168e14242828321063e0b5c40e809b0062114c4aa805f094a0b0c0bd8ad104f612dc04e80a108a112de0b28e0c88a70cdc3398675168e19e45a1804f08a50b5e19b86730cea2d1c33c8b4305ae05ec22942d78cf219cc5a183f1046e05a40b98677168a19d45a386690a0a0c8418f8ad1057a09ec25b88d301ea0274126870d0e1e1a4c34a86ad0e3a1b4404b830d09760b5c4aa44bb80c619cc190812f0126271c0a18c36896f19dc3398b4504f619d45a382bd02e613fc190831b08b612dc04e80a112aa04e401984bb04931a4c3868248897719dc3398b4504f619a43c7862b0a62124400244b78cee19cc5a2845b04f619d45a382bd0cf22d0c1f8823702d205cc33484f906420c54126870d0d261ab4361871d012e03ac1868063017605240af89c6893715a477444918a12141418f8f2688df005c0e3445394ce15d4677445181ea234a217c51b0cf219dc29381bd0aa510ae2fd8ce6883733cc64f8673062a088c640820b1541101636787a10d850cde33b8673168a19d45a384050c0a0cdc56844058cea19e418482030cee19cc5a28b43063e10140e48a370a6a339a202c6750cf2145c1f4c55f0b350d7e34b8782866f19cc33a8b470cee2d143018b3d063e19e418482030636095c0588955058615c4252866902ca027409686d50d321e9c3284317801e026a184c5a50a22168216cc31b006a08120a6c55b0a1e156203dc31f038d0156339867915fe015457383ed0cee2c04299867516060c5c52b85750cd208c42f387830d2e1d6c38f87810d2a1b143bf86930dfe1b3c1848cef0c0a2b1c16082d9117609fc0b3807b08b20c7c18d81f502e6095c04e80b101d6053449c43178ce60b6445d807b0cf22bfc33b8b0100aa2b9c29983090cea2c0c2848321063e0c6c19b8605158e0c5c574857319c20d7c12b8205016200d40028059005a026c50f800f018d0d7e33c8677030205ec2ad43378ce619e457f83090cea2c0c677857315d20c5e33982d911760154573802908090b6603d86730cee2c0418b8337055e02bc0568ac7127209ec16c433780f619cc33b8b010cea2c0c3028ac7015e0aba18bc07b0ce619e457f867716020c2433a8b030a0a0c8418f8a570aea33bc302842f158d0b66339867915fe19dc580805515ce14cc22c8675160619a421b83370ae620340298ae880f719cc33c8aff0cee2c0402a8ae70a6619d45818af30c0638bc67340798c0633ba02ac6730cf22bfc02a8ae907d219d45818573094219a4284850500f20db4298807b05b2203411b85e70efe1a4c3a0839685b319cc33c8aff0cea2c0c02a8ae90ae60c242848321013601d403b8a8b15e20ae42d68cec80f71424282807906da14c4339867915fe015457483e90cea2c0c2b984a10cd20c841cb87410d261dfc2f38237101a3c3c04d4079861219cc33c8aff0cea2c0c02a8ae90ae62e041f484a10cee2c04334831f062a0d9420d8ce10a6a287c0e481c70a5a06bc215839706be1d0434986ad0eae1dfc2788079101a016c11b809703ee0c5a03cc6730a120c8404d807b00f20b62215c41b0ce619e457f86751606015457485730612142419080330062024c617809b175e2694406813d00ce301c578833f01c5106e339867915fe19d4581805515d2) (ReplayFast.packedGroup 6 0x14642a840538cf219cc18a80630412088455f40518ce619e4001805101a60044006800f00ea01dc55f8b55057204245fc8bf118123bac1d98bfd0ade079c0298386821319cc33c805100f223bc0698011001e003415740d38a120c8404d40cd8cf219cc28480b7057101463398679104e01e4477805101a5031e33c86770ce60c7c29185510a22146c43d85d480a3042406686730cf2209c028867716ee01e4477827f08b6059c33a8b790cd213fc190831f06361244298812f00c6003400782c116aa0f9c1718abf00fe279c26582bd060e08bc53e80c715ae1814050862b12be1e3409c869d01ee0c5a15ec6730cf201e44778167063e0c5404b82bd05ca0dea171c6730cf201e44778167063e0c541168097057a0b8c1bdc27100a90b06097800f00c6042424885310ce619e403c88ef104e033433b8b7704fe116c0b3867516f219a4040808313ce2afc174822d057a025c27283eb01ce013c0aa83250dae2d7c34e86030f1a18aa15ec6730cee19e45bb827f08b6059c33a8b790cd20c7c35786b10d2a1a5c3c8871f0c560c3430282c115ae031c53e412f8ce619e403c88ef104e042409785090922151400184f9063e0c5404a82bd07ba02dc1d181970442016c0fb81c0857b04243398679104e19dc5bb807911de116c0b3867516f219a45aa8279157e0ae4034822d17662e7c04b83bb07661ac45d1869707461d6c02784a109e109e633c8673062a065c1108229049b15a42e9412f800619e4339867709f20c8418f8315002a004400b815f038e07044f385250a3604bc2a88b650dfa02fc5aa8067171504263398679104e01e44778027149103363398679104e0144001867716ee01e4477867516f200a459980cd00b62fa4301832516bd033618f86730cf2009c5248109038205cc0148b33092214c433b8b7704fe116c33a8b790cd203340638ad70c0a106412641098cf219cc27c8321062a003c0098197170e057c55f806513cd033633a86730cf22de427f8321063e0c6c16182bd056e257c56b8b1d0272031c084800f032e279c5c38065157d0146339867900f219d45bc80cd094a1274250895f16be013c02888270ce619e4477832501a700a459940cd8ce619e403c88ef019a09e4008800f01a60abe33c86730a0a13e418f8315089e09c45b280c100a909e6339867909f2033418a832102be279c03c88ef04f22d9405f80d284f313e428286730cf201e4477844f025f19e4339850906420d1c04d8b330052209a069c09d0ce619dc33c8b7700f223bc13f845b02ce19d45bc8c0d01d6180c30286c316be2b5c34980d181621b3c124895e819b027433986770cf22ddc03c88ef04fe116c0b3867516f219a428484f9064202ec006801501d61b0c36286930d2a1b3c3a087590492257c097809313ce025427884c309962dc45aa83dd06f60dbc1c9804e815b146c2a840958ce619e428483210136209c27c83e707d62d54304804e80f319d4339867916f219dc5bb86690a120c842648079055e033406880d3001a02b404e89e700aa2d9404d895f02c609e41728455098e209c25282c31c5a025405c4079899219e433980050a9200c4019807912be099433a86730cf22de433b8b770c0618145af80af15ad152626486790ce600140188033006e01e44af84bb04c9151e1068c7c84cb19d4339867916f20b0c25283210126279c05d867716ee19a461b8bb70286070c3278c810f3a09bc34e80550e2209e413244bb8ce619e4190809313ce19d45bc867716ee141427f86030c0a2d7c56b84270976038c1378239163a070c07c8c18897719cc33c83210126279c28484f90812111c5b883dd01f62d545c78c25076a3082056c6750ce619e45bc867716ee0abc0568b5f0c0612ea264c31f06360c5470744bb8ce619dc33c8b7701a2034c02a8b650c2a33ea03cc6750ce619e45bc867716ee13fc190831b0066012c0248139009e0c2453e80ad0af201e45af44b78af233ba23bc61f187511663af86c688af31a4644820b1969114633c86730a56087c2ea441b995e330c1d98ce484930b0c09642358cf219cc11a8533049108d633c8673046a2cca19bc6970d610336282831f019a388218bc6d702a509f63d686d6849700cc049414b9962335c2188cf0814f19e433a8673014e052c5bc42498a72292211ac535146908c633b86750ce62dec30a8b6a829715dc53f40a78cf219cc0534149863e0c6c18a80131c1d029e2b9857914f901ce05e86151821013e11883370ce619e45a18675168e05242ba8a6705b200140a586790ce62d0c33a8b47029215d45338073009e20741f8823702d2029c097809d049214c433b8b450cd213e4190831508362cf422b8603049618ac61b8ad10f221e5405586950d32234c35786c701d6025c05d813d02b6271a039c231066e19cc33c8b430cea2d1c0a4857514ce0b640538005013a19dc5a286690a120c844aa805902ca1294161812d0d9e0c5c3498a370e3a08d404d807500e62a844e382e904fa0c32053c451046219cc33a8b470cee2d1428284ff063e0c6c12b82af084e2b444698b3d0c0a029a228c231066e19cc33c8b430cea2d1c0a4857514ce0c6c10282490a6219dc5a2866909fe0c8418f851906661084157825711a62b4411f845b04fe0a9c12581390142255220dc09d049214c433b8673168a)) (q (ReplayFast.packedGroup 6 0xc7c0e385210499033e05b86750ce6012c00280510a120c8404d882907e205a404e80490cee2dec33484f9062a033c19f8b6b08aa049c0ae8107022604544b08b1f16e60ad407641278a4210bc0a480b70cea19cc0258127000a1424190809b105219dc5bd89e901c608c40328ac5032a09360c28183015e013419940cf885e01242968149024e19cc33a85090642026c41480b70cee2dec5ad8359019e27a40338231976e2eac30f8bba829302dc33a8673024e00142848321013620a402488f30052009c59b8a4d0292101419f824d032a024c06d41498ce619d42848321013620a40b4804b013a049c05d867716f6116c13f80eb0d8e1d7c3c38027149a02dc002805107e208dc33484f9063e0c540e385310bca169c114824d006e0f82093c6730cea1424190809b105205a4025809d00920cd405b850509f20c7c18a80f302be23cc4f48029004e2cdc5268127067e2d6c1268067171602f4581819504aa088400281df047d049e33a86730cee2dec22d827f063e0c545b580bf098e303407586c10f5a1d3421e861f04623014581842f04e1034602480b70a1213e4068800506a60d5c01b852907c1034602480ad00a219d4339867716f62cdc29980b7088e00141bd8c04815b19e433b80ac809719d433983210a12012c04d8828815b1494056404b816e012c068842f1796001407bc0330385012e33a867300962cdc190831f0a0a03d4479808f016e11dc1718392809719cc33a8321063e141407a8148809302dc33a8673064213e418a8049009627a2024c0b7009201e601b8004809301e404e86750ce601244b080510a120c8404d882907e208dc33c84f907ba2d6c0338127174603dc07d80f916e62c7c5cf83b3038618f45d98b970a56174a063c3a3006e016203cc6750ce601242848321013620a428284f9063e03d44798029166e0db428c8027149a15141718b8717a6019403380c7158a2d6c7ad8be507ba17245e5849b085e3d3a024c0b70cea19cc03c89e90092001203cc0b7064213e418a804b84960572024c6730cea1424190809b1052014433c84f9006e012402583dd14fe0c245a38b5b0aee01e223bc32109fe0c6c04e824b02710b8e04e86750ce60c7c18d8961014602845b08ad9064a095c0bd806081a319d4339867701a22dea063c6750ce6142427c85a7077a0f8c5ad40b78cea19cc05b8b3706421424282831f013620a4063801501e6052601488f2818f014433a86730cee2dec05b8b370a66142427c80c7175632bc0a48cc307ba0ed45ad40c78ce619d42848321013620a405b86790cee13e418a814d018e0f8c12681970451093633a867316b6014456285ad0939052633986750a120c8404d8829016e0b8c29083a3065d031e33c8677018e053205bc6790a12141427c814906860f7423b836d0a4602dc06986790cee1424282831f062a0db428c8553032e0704110800303ee0e8c02d41498ce619d406988290cf21424282831516b60524248801500260db424e822902ae148c126449d8cea19cc5ad8679158a0ae40348bb2892319d43398b5b0292034c41486790642141427c831f062a03cc0af88f313d2019c5d9802705722934248854504f10fb63af86b2829319d433980510a0a13e418a85a70b5a2b141148149033e004c00b88f307da2c0a23bc50909f20d0c1f14419846e0fc404b4405812603721f6c44f04c90eee4148393804e29321bdc6750ce6024c019803113d20fb461543179986123c615847516e50b9e33c86770a1213e41f083dd0a460d0c2a8412782d2019c26580970d561ac43d687850dae1b4c0a98305024d0b8e33a86730a12141418f81c906da29340158b36858307bc62a42bd888e0372132c6750ce608c41328b6a855f1d7c36a4265818230420c5c18b12ba252c07f890c8317062c4da80fb163509267ce85e6831703f407c89e0814f14a42e94095831631d203cc067175d01ce204844c80a7148419840518cea19cc33c8b790cee2ddc03c88ef02ce116c13f805315ae01cc0538051012a0012097c167094a028412440958cea19cc33c8b790cee2ddc0298ad70c0a0252039c6790ce601e4477812f13ce19d45bc867716ee014c56b860500a20014018803300e6257c04ac049009629f418484b7009d01ce09180a101662f0c09e8b8680a702540288053000a19cc33c812f13ce13fc190831b006200cc5db8139186e04f44af82651819014e04a80530ce619e409789e700a201e4477867516f219dc5bb850509fe0c8418d860316be109c0028f0f006600dc09c895f09760abc07c80fb163a2dc411c840900aa01cc5b242af88ee30aa068c2e717d1025602980510ce619e403c88ef04aa001401886790ce61424190831f0392026c5248027104d014e28c86770cf2014c293855106ca19cc33c850906420144029842f000a00c404d8827006e0c7c18d8257055e027409789e70cee2ddc03c88ef08b6059c33a8b790cd213e404a83dd16aa132c03384f1176e1d5c301869301a22d7a157c6750ce619e45bc84a5093a257c0588b5e849700cc00241e78f261b12097c05101260012053c95f094a0284124840501d5024e19080310495014e02880050cf219d43398321062a00d40188033025e08840498abf13ce01944138047008a013c18480a7192e014c63c412f806200cc0e18b968213) (ReplayFast.packedGroup 6 0x168434e86c11e7e1766373879b0de61a3414a86408b5b19e433a8aa90aea2ab22a3c6770ce62ad43058ab2874f0e9c104820f19350e9e2a38c64812b076425080630a0a13e422485130a1e148c1dd83210762176404a825900f616b434e86c10412064c373879b0de60e9c0c184a104123c921d3c69d0a26143c33c8675074e16740a581d303de31442188c468d8331a42188c708d3b32442188c888b5b15142508caf18ea1b3c2a445458cee151436040958bb2148c18a84a100c6088418485ad0d9e176c34e80948d9f32541048c748d930cf42cdcf070de50e9e289850f0cf219d418d8205074e166a363c3b9077a329a362cc6904c62fe20ecc0470a26076413ac2a903d107662508063062a1b1411481d904e91b1602385808b4332d42188cd88a8b19dc2d08f170a891b0e1da8cc88d3b19dc11a86130c3a1a7204ac6770ce61b0c11a809514691b0e309861d16551b062d08b2b0a6a28ba250c4a10d77144c22ac6750ce6115235cc33d0b661abc39546b58c0628fa359ccc503251ac62db872a8d5f1e2c3ba469b8ae6013a313c6790cee189a345c0010d161bb22dbc78b0eea16da34cccf708723022319c6330d3632f2319c6990c651a4e5ac8aab0b562d422adc6790ce6156c55244a189422e6c34986730a2619d4320831f06360c54326842c894319a4293852b0a5a1a4c25046ad8cee19cc0288b690a662cb2353caeb0c262d2a34fc6790cee2d8c3098af48d3b3c5c521469b995610d45fc4699886210e460045a18cf2168234bc5f919a91a56661841b1ed91a4e0078689808e0012250c6730a2619d431f850909f22eec5d58bb307c62e7c2508ba3091217e45d344a18ce6144c33a8641052a19e433b83b309422ebc2f080510c162d42342c4330c0d19a633985130cea190415581c3190a19cc28986750c820aac0e185f51901193615581c2899319e433b8675099118ce66f8433182116865208f17165108d633b867300a208d42d085371669189633c86770c4918a629a85371535189e55d89f90a722a62312cab313ee14d455846098872181e19e85e580021ca43cd867e8bb719e433b85db1eae2b8c29a8ae48bb719e433b8a1b143a14cc50845d98a52148c25c45ad8a56148c03d45a5947628f42998a2a8b4319dc339823514950c2633b86730611156e5a785ab16910c26184855b0c261844542455b8ce619dc18480550c2a2ad22acc79b0ee5153e1d883788a933d9c0c945458a66290a264cb75148e14e459844b98a1214141b644a18a26143c33c86750b3616741c681ed157111de67683b31961045e287832e808f00dc08b81c30ce6144c33a8641052a11dc0318315006a12e411384a1008e19e433b84b7199231b410685270a5a075c6618ca70de60ef43cd8aa915561ca42998338898f16a44038067131d12ee52885a9149d12e623b8063006a00dc1dd44a1806611dc0318315006a0dbc1dd82270972011c289850f0cf219dc33a86730386190431f829508e212841bc873d0ea61be40ea81d703da08342ce8ced008a15d467b80490c162d5a250c3b9076a31f42968cb488ef128401e847709723c02250c477094212e601a836f006212de28484f907760f8223bc477096e00f478044b788ee128601b8ba288ef00c428785130cf219d423b859d06de00d433b83bb17662ebc01984a088ef144c28786790cee19d423b8031006601345d9859b175e12860e18b970a4e14b45d58b9f046212762f083b316a1126e7c281d4892316bc2d6805088ef00d41b7803107751156154864088a7114c3f4806b1009114e0338069131910f633c867313a627342d58988822f144c33a86730c82045c31f40f796822cfc2ba8a648127013c33c8675167216a453185751675011e28484f9063e0c6c18a8037006232345cd83bb19360f8411383b9080a325c02285e101ee3252022c0930cf219d455489cd16a601944118047008a2ce42bc8a6a880b144c28786790cea0ebc2cd43bb8a26142427c83210a520f721c9c129102d03de29380f708590dee09e807100023c8c35343218cf219cc18a82b90ba614ac110431789a6199a184ca891e6e2aca171c3f3097109961fd84a90a19093633885e4838b0b0c32841498a3a0cba093c52d0a5208a208ac00d0109044e0b484a30259041e0b282bf02590346672820b18e90126024803101a20012079c1c50321034618f8049001a003c18a82710ce619d4190831f0092003428280f311e603440568b0304ca141427c844e81a3041c0688005009219d433983210a12141418f800f001a0db40e380f3166e293401688f282130db4029410780620122076c26f0479034602480111e1e0122056c6790cee1494025c3650211012602480ad06ca012a067c035000902de13780e2809719d4339867716f6014405b8535149a012c13d40b7809619d433983210a0a0c7c62a80cf11e603cc0e480b708a6293205bc04b009202dc18f852d04de07240d640cf809619d433983210a120c7c04d81c9077502b633a8673166e012c02480b70cee19e419085090a0a0c7c04d8829005200ac4798a4d01e6072429283570aa2111c28886750ce602dc27f84f90496001401b848f0c7d012e02480b70cea19cc33b8b7b00a213fc27c800500962cdc056853301a2092c01b831719a9012e0248365019e052405b804b000a))) (q (q (ReplayFast.packedGroup 6 0x1ebe23884128f5b1044207843f0f211e0e1e387828f573c4c0ba47a38c8a190417d83168597191c31f82cb0cb11cce00481950e651e861688658850f0a1c317471b876a1c6c19c479f81fe01c23cec421081e1044196843f06c21e423cdc4710f3310a42094795852218ba3c9c35b065d1e4623d84810a191e3e3228659061e199a3c6c0070ab50fde1fb85ee8f17178429e44a189421be23b0c0170ec11e1634881d28f070d841aa47818a4a0d941aa477d83661c3a3bbc20d03a51dd61f9832e8ec314943b0477380123dba3b2c20903251d8e77981d28ec30d941ab475f88c218ba3adcf4703a51d6628c85148eaf08240e944b585a212d23aac35d06751d4e0d881828ea30ed479583748193039c00380c919b6156a3a7c0070d1d1d3614f823e87ff0ffc04d474b8cc6174a3a4c78f081a193a1d6c3ad06651d0e17c815e8e83001c7b7473d83de1cee0dc870f801205d20bcc68300023c0c36d81d502f20a5438742d585aa1962399c1af035a081c0d88f5303a5177e10385df0bad1ca613781ae8e4b09bc120472384de0a4a390c1b1040e06aa38fc52106651c76155823e8e370dd438cc35b0e2b0e3419747118cfe3c1c19d470f848608fa386c01504951a7e1da833c8c3b178c0b2c35f0da902e60b280b8898f16bc26344378cda10da181c5a70c39097e12f83028cd7011c7ad465f8d3e01420e2c66d0389115e22a845684f3011c13c41018cee040232ec2891ae918ae337862a82570594095412d82ca04b22f3c66b0cb905a6335865e812f05a404b41678ce2179a075c16701d5193e336864e8ca719b432946518cda19422f1c6710bc51c1e39287068e0b1d7c3a8468f8e321a3a35fc7190d7d1a8e38c86a28e031e143a146ff8f421c52377c7ad0e9d1b2e3bb86ca8d6f1ddc35b46e78f361d92350c79b0d411b5e3cc876289e31d8427846d58eb613c2367c75709e11b1e3aa84f0861b1c84186467b8e3e0c32000c67b00011a3e34780008cff19fc00041638cf2011c33985d2829f058c0a7415182c605420a9c16302a505560b1815485c7134417143178ce60c5a20cc1690831118e3388462826b005409a40cd808e03321e9c49107a5026e0b8809a827305b409c415f82d6057a0adc16b02b517c633c85f08bdf19e42f740f582de03d2077c16f01dd03c60b780f08cb319d432c46678ce6199a318c6770c6118be33b862e82b305ac0ac415d82d605720fec03503f910ee021843a8d77115464444c5861a13c426287228d531c6c18646a7861a1c9439143e5841e083472343df87ca13dc1ef469d89f214241f18cf71766189c0f8468783e2124418446699e0e1b72326ccd1086232fa22ac56d08a907c60f886770ce61a9a05bc013016d07f62b181fd03d1187631383b31745156e34380008a8f17ec3008ad48973011c28a44b7863e0702250c7530d510eee21c833c833b151c11a4095933a019c4044047812a011c334819d00090c864e78065104907c633b867303e23cd402a41f18c2218745774095812a14b427c85090942018c29583e30a4e1aec28986750ce612e4320863f0c9a0a5423886270a6e3254672820d0d29025619080950a260eec29281f118e90eee32684a10d760eec1d380950a2619d433986270c8218fc0f8829508e231947b68c6c87771aec25080630c9a0eea190c531062a1aec25080630442011c28984b706420e9c2ad852e896f1aec25080630c9a12da34bccb50bc232c225cc52d0a4e12e22d2c9a300ce202a29cc9c100ce206229bc6790b4a14dc29c8535164514de33c867716a214dc59245478a8e1512344c1b70321193604a85130bb319d433984890c7d151e30e85da812b151c04a44058cee19cc63a8c850bb21a7434440958942025429685290d760e9c03183150452149402384050ab633aa2ecc6790cee27d45558535155110162ec864d0942025429685290d760e9c2028063062a08a433b86730d2e1a743068ac28d3b19e433b86110b522aea34bc6770ce62abc3088aaa8d130144561853513fd176625080950a5a14a435d83a7080a10a403183150452149428986750ce60d040ec8c7519d6325418482590bb2064a326c4a1012a14b429486bb074e018c18a82290a4a011c672855b83b20d240024547863e0254292852d038d101604a852d0a4a0c7c0e384a1012a14b429486bb074e018c18a82290a4a10141a281d90d2e33aa202c4a100c614b418a85290452149428986750ce618942a38c74812b1284031850509f20c5404a85270a56112435d82270ab6193434e85a1041a10141de8cbd0612066c25c81d8880b128404a852b0ab6168435d869d041a149c326831500c6089c27c850907c619e455485e1080a052a2adc4a1012a14ac27c80630a0a112418a86bb044e156c0ce86888ab713e428484a100c614ac1f1855b0a4e1b1c282836d0a89156e29585270cf219dc3398b49169e2d2c2ad8cf719ca184c29a8aeb033628e2363ccaf077a3392353c6a7169d16862d08cf683b319dc0ec45a58cf219dc2d2469d8d3a328a360c6c119091b0e33c867516922d342ba8a688c9b32bc675843119a918a663483bd18f9189e36386c31969025628986750ce6025464285478c9a19020ecc6270c5227ec29989f2812b141427c84490942018c28986750ce60c540ec8221012a0e9c18482590a8e) (ReplayFast.packedGroup 6 0x4147d180ca8bb314442ec48c1894201c245cc04303d122d602181ea916700dc1d18386915b081402b48a18d7611541f486790cee19d418d8205188e07bc53d888f8bf629e2431c50909f20f841f48baf0bc2223c5db45598a120e3427c83e106ea1cdc2ac88630bc21c0c439c88f10e5218e28483e9062a089c27c83e10636218c28c8521192a315410281ef0975218e284838d062a089c27c83e1008e19e433b88630b5a083464a80ad0aa21aec1ad86ac90c714241f4838d062a089c27c83e1063e0c6c25d820510c616cc64a80ad085e1aec434842c90c70e9c106842f192921761c68315044e011c33c867719362ecc2d98375074e1cd436d885d19ca1464217855318b606c4387485d8a1213e41f08bb30d2f33cc33c86750bea33dc2f083b91e661a4a325c64b0989132634b84c90a751ab61da864c89931324780814b0a620ec4356838d0c991ab6284850510c5132634b80470cf219cc7d586971e020ec402386790ce615942ea820709911a5e28484f907b61ab4780817f029614c433c850506da1a5c42e8f048d2f0fa433c86770cea1a5c59885fb165d223e33c867711722d42356c5310a1214141b68f0102fe052c44787150d59223e65c86790a1213e41ed8cf310bb17841d98b228d5b32e429d83b10c9b3dac1ba453b808e19e43398faa8993229c35d449d8af2074a0a5c64d0a1214ec27c8047029614542b283db0992127421484130c7a122c12081c30d5a32d463e826f0d311ab622a835b062a1a4c1118195046a228429b464d8a760d74653449d8a76142427c80470a2a15941ed84c90cf219dc282849d16c62d442278f3d0c9a0d7465a464d8cee19e40288455062a1a4c42e8222893b14ec02385150aca0fa41ae8696829714ec264835b0cf219dc284850509f21124447856507b6052c5b186ad169616a424e8cc88297142427c83db02961932447c6750ce613fc27c888e9143185c79e449d89f214ec282844909920d6c02386790cee142428a856507b6052c3568b4b16c616a47a2414b87d2052c24e8cab0bf232f224ec6790cee12747a24601802e0d5a29dc5ff0a763d140bf853b09920d6c02386790cee142428284f90bc2228402883e100220d5c46088ad0c02113466f885d84de186457e460186b613240bf853b0c02142427c88a107c2004446088ad008e0d5c2f085f90cf219dc28284ff09f21134391848f10ba30ea456c5e10cf219dc18a8223157622b410588b2915b31c42fb8c8090bb11d45b646018a763bda2ffc04709cd14ee0238d931e1205fc264835b008e19e433b86750ce6142427c831f06360c5429d8cfb0a2a159467b85e111422dd41f086010bfe004456a8b5d06ae111c2048c110c8608e41558afd02b6278c05e8e0f11d914ee2fa8ccd0bea011c6c9817f09920d6c45688b510ba22fc46381b106b613240238d9302fe22b445a885d0a2a159467985e10a761d9c4fe871506e9231e023831f062a08d430c86170bb615141a68447035609c245fc53108de14da42ec0470cf219cc1d8885d06aa0ae40088017117b0e9c5d948b58a6219e433b867515822aec0ec85730aea11bc1d885b2915b011c6c981a306aa145445e800482ff0fa40bf44c9916a132423886750ce6190c15581c3190a187c45645e78c16179a45ac8b506b6011c00b83550a1213e446688c7117d233645a835b008e005c1aa850909f2232c46383e09197011c33c8673119315942ea48c7916a005c78748c1808e364a45fc8cf07c122f628484f90b9201f41f048b98cf219d479948b58a66014430588b4899314cc028860b099222d61ae8cbc91673d2c64844c98a660144305835b066233ec028860b0a62011c33c86750a1213e42fd85f709922dbc66f851508de10242b283e100220d5a237c047063e11bc1aa48af80220d52450c04711421a4a456c1c31901229e33a8673114d22ae0da818e915309bc06d48a78c7e190423882951ed922864408354913b0d6c44dc3af0291226667385f519d5225e1d88548912b3da43b4489397ea09bc7af489184b2090c11e488f8c8218fc445c2ab091d221e2ae85148b6716cc1ba46fd8dfa00140b18880910b158c28a464d8c9a329a441c13d00e1220618a8011002e08a243fc51f144521ee20686ce90f33b9437c469390ba19e433b86730d250fa628e83e890ef16a455e4875916a02fc4d04873993e08345db4871802e0702437c68b032121a622a862710d10fa633c83e890db0ee41d98b9e90d30e9c3354867841a082c5cb43e98cea0ebc1f446a38d461cc22cdc59b03a521960078f0e897719e433984ba90c70db4197485d892219e433b8673157616a456144bb90b612ec529485b892219e43398a6b0b5629ba42cc1d9092214da03dc00f00f5215628f851490a706cc0dc8c749097095c11f48478ac20e1a422c5d10ccd210600b81ae907f122c208483b8bca0ce2419c23f047a0a5412c8ef4905f0ecc1ba482989ba0f6a357cc0518060c8a2bbc6af150e3c0c1dc820d0aee074a413cf7103a91c5e12a823e8e0b0a6c23c87050e2d209629185149047122c209475383da1d4a081c55b0d96040a40ec52906a92066323864109561e82406c5ef0aa5202e7b881d29013094c3a64807917a05a23c2c289038d16ce3c2873e8aef0dd42bb85b2900b143c1aa41a78d221dea085c10b034d)) (q (ReplayFast.packedGroup 6 0xed402e82070e2a16ca02ec093099232bc7808bab076a0fa467085090a0a0db40668ce50ab20cba00cc09307d2142427c807f00ea006400b84c907ba01740c1842f032e2eac67080cd0c4e339410685ac80bb024c00c80170992004c03a807f008e19e433b850509f20b042a98199032e113c066850909f20f740c686870d39006603a807f0396024c02386790cee19cc18f831504420064214805d096e154c16084c9002a09c40c68309033a01ec1a182b8831b0fa4467405d81260c7c0c185790126060c0e58075062a088403f83e90a1213e418f83dd019a01ec0e3805d19622e7c31385ac80bb024c33c80470cee154403a81cb062a0884066807b003210a402e86c10b420c0c3354019812606340c181b10031063603a807f01260844264818c8423072c18a82210cf219cc00a8871031a055c03d82b9069a3ee42a2415783b20d1c312407b8396219c45e401981260c7c0c18579039601d418a8221019a142427c83dd0126060c18f81c7003201ec0498679008e19dc2a8835b03960c5411080cd1e020fa40ab8259032203cc3748cb1173e15dc65a415783960c5411080cd1e021a74105815680f70fa463c8b970c521b0a02ec50900ea026c00182108033142428280930cf2011c33b8183063e071c2a880750032026c0c3800309fe13e418d80d90892095428a82410c7a0aac2088139064a017203ac07f0126011c33c86770a0a13e40078011001a13240c68183030e06c403d80750aa20d6c22783e90cee19d418f831504e210ac32f86330bb231e42ba80490c162d9a319c31f062a09c432f83e90cea32c4362857515f1176678f80f2885732f419d82550e621d3c5f6418d8126011c33c8677063e0b040e0855280eb0c7c18a800f001a10a413880111e02024c28484f9030601ec03a8157031a0f6c22b869904161a1c642418d80ea00440498679008e19dc001818300f6154400684290c6619cc15c80770421055e04986790ce60c246428cbd0cd60ec415c8f3c80eb003400884290c66024c33c80470cee000c0c1807b0aa201d4108407f8006024c02386790cee10ac0c181870362055c0078011001a01ec2a885d9040e01fc03a81d30de63bbc0c684290c660846108840e831b141418f8e210cee19cc27c818d089e25f45398a7110fa295405e86131821063612c818d04aa1ad22ecc1570022024c33c80470cee10ac0c1807b0aa20d6c006800f036219cc2ec88c90d351ad618f831b062a2fc406486f68d37142427c83db08ae12ec34acc7d18121a64079826319ed176628484f903a61bcc77788cb07b612ec2eac18f18f9055e049842b03060c7c0ab80170af302b40e3442b8396024c02386790cee10ac2bc81571726005c0d18871187e154c1048c55036e27aa2bcc093008e19e433b831f001e004426481c10aa63152215c093008e19e433b8675063e15e40078011099207042a9885313de10ac4f645798396024c02386790cee142427c831502ae005c00a81a310e2057c04d855310a6258c3f689eb00ca2e5c193c77d00123c4a0abcf010396024c02386790cee0c7c18d831509920c9c06682070442065c0ab81d30aa61abc3798bab195e33ac78383b507750c9e0018f0107d20c9c5d98ced0c4e034c42e805a88a3024c2ff41d1963203e44ad409381260742156c1ef02f1024e04985110ce619d432040938126072c15684508a8f09c416740938a2219e433980470126175410385d30762229c228824b0a2219e43398047012617542e985d90a1213e40d1808307b9114633986750a22190414a863f08e219e402380930baa081c2e983b10bb213fc27c831f06360c540e1848f08aa3074216845102ba2e6c7b1889281ef19e433a80f6864f142427c831507c2089c25d40938a32024a13dc37513fa1b82049c52104f605fc0498f1d0bc2146444c40938a12176427c86750cf2151c1938b5307c23c3404945478bb23c04193817f0a42144433a86730a8e317431f864108e20a5422a8c9f03de21e40ea4547812615e428886750ce6190415586730cea14443208047038617d42a388d31909151e33c86770a8d15e628c817f1e3a178444c4327812605fc78e8047076207441dc85190d6a1a542f0857917560c9c457469581263c3435a85191e3a07441dc83b10126148433c867717262eac5db869506521a6a35acf1d09220ec40498511008e0c5443b888106aa1bf401a8031044d1a6e0dc86b514891a560238355110221622bcc5a90d3507462ec8f00812719cc33a85110c820a5478e809309220fa42ec857902fe148429b81ef03a218fc23886f913fa1a5418d8455040a235433c86770a32106c66685e1111d1a5618d83e908aa08142ec85370af207bc46a83b306ee15cc4508cb88af3115464683b30d7514de62683b3188d024e290831b07d2115410285d90a1213e41ed817f1e3a19e433a809314da2d4c2f0851910b5024e290831b07d2115410285d90a1213e41ed817f1e3a1a542bc8093064e146429b885b8582325234ac6730cea144432082950c7e11c4290831b07d2115410285d90a1213e41ed817f1e3a19e442d8a6b0bc2146434a8c9491ab19e433a80490b5229ea469c23911a3005c0d64871863e21c2160c3e905823382467ccf103de318243bc0490cf219d443b8aac919b01442b980488bb317647a148c7827a) (ReplayFast.packedGroup 6 0x17602a8509015a3c040bf84f9062a0f8411381f10d2e3392024c05d009211542288c0902fe01547808315006202b40ec8b8b044e30141dc85e10089012602480930bfe3c72024c0191e1e169c0248093008e142427c831507c21a4c6c9822683e30ee42ac41d98032142427c8f0f08a20f82024c04900b9068e4a989c501f22c320c6c60b19bd0126228804881a723dc4bf80fd12f1012602480d30c1633da069c033038600c418a8035044e142427c83e10066034c024817f1e020fa40c681ed05b2065c21e819d027a011460e85ab051d06764318b97085e2eaa0cbcf010cf219d424883b90b522af42fd8bb6831b0c54113850909f20f8402a8f01097606341dc80ad0461063618a82270a1213e41f0817f0b5a16ac4394157862a089c28484f907c205fc7808b8f183a30cc1dc820d0b5a12ea0a5c06700ca16ca069c0bb09f20c540af80d302b503de252812c81a3024434740cd8256106419b86d2809301242fd805502fe02b40288093113217fc2f08cf2809f2334027407b8cf219d403d8a6514ee15cc53a407b83da19e433a8ef901ed01560a580550312115478080930a1213e41ee853b019a034403d86bb10d22e6a03dc45503120c54110809307d219e433a807b0cd62aa45568cb10aea0632068cf0110da189c5d940cd88aa01540c483150442142427c83dd0126132478083e9192a338420d80d10b5a03320a5c0550386034e01c805d8032001202ac0550a1213e404183dc80ab015402e40cd99ca0fa46708c95062a2eac113820d051d017622a8019062a3c3c02e853b044d015600c8f0100aa034c7878c6907d231e422a831504422e5c06683b5074e16b2069c05518d20fa463c8315063e0c6c22a842d1e02020c1108b97019a0ed41d3828e8107006478740758766193202ac53b08aa0c6c1f4842f040a024c33c80470cee154c00c8f0100aa01d423b80830a6e07bc39984ba810701d41f48f0108ee024c33c80470cee10bc02a85530362316c0f780090f5501d60498679008e19dc21780551e02115418d83e9040a154c0d8867500ea33b462d81ef001229ac53681750ae609ea03acf01012619e402386770aa20d6c217805507d201d462b8cb1001220ea03ac093085e19dc33c80470aa606c403a872b0dbe020c62381ef0e1d020e0498679008e19dc10840758cea19cc7818a8706ea0de41c7847100ea0a54321407583ae075411583d303de3f0a02ac4551e110066780809307d2011c33c8677063e0c6c18a80030032015403a845509921aec64b842d192a003c2a9842f01a62e6c0cb8205076a033464d855900b501d602a801700222e5c284809b09f20c5400a815f0126011c33c8677063e09c46428075069a0d1c2a8846f18ea052c45f82350bb6184c29c407580aa005c642831f062a00541388011172e006418d842d1e02024c02386790cee01d42a98083068607c41dc815718f901d602a8017190a0c7c18a801504e200445cb8f01012619e433981c705ce07c413c83b9057231f202ac055015a024c33c80470cee01542a8835b0aa606c400c84550d7601d40068bf5194601fe21c826301e501d600c86bb08aa19dc33c8047012601542a981890a1213e41ee82791736033443440558032024c02a84550992325202ac18900323c04284850509f20c7c18a8015002238840af809b038e01d41a1834704e201fc02a8b8b177606dc131819992d2285c05f885e80ab01540db816392e628e403387f480ab0c7c18a818904e21414710805502c6186c6084163818603040db883880ab19e433b805515da284c29a8aee80ab015433b83b90b4a18446518cf702af15a40b1407f863e0c540c4827109f2057c33b831b17561abc67581f104c6015404a86110b4901d618f8189038e1424008809b002a00647808093008e0c541388075069a22640a588bf046a176c28a807f19462eec2b483b919ed01fe27c831502be19dc13186130a722e2a03ac31f0312071c00884f9062a00540af80190126011c284835107c201d471f8c9480eb0c7c18a818904e2024c0a58545033a176c60880c3036e25b200cc0930cf219cc18f8315039601d403f80150346004400c807b05720b9c1a68fb9038e09c40418209175606745dd408398ea0674642401980fe072c0d180750cf219cc18f8019015a31d40e3815703b20d0c15c840518f9006600c81ed03a61bcc77780831eea2262041c01903da074c3798eef0126011c33c8677058101fe03a81cb062a01fc0cc8223010614ea160c5530362063a0ccc07f001a01d400c81ed008e19e433988c9033108462a8835b067106661088f01012613240cc80470cf219dc33a86730a1213e41ed828f01a2115c2a8835b06721cac7818a8703aa0de414a84710c850a3e33c8675031a2ab2108c09309923c0402386790cee19cc1d882b90836154c2a881b106b6084463484571f0508461d9869483330fa433c867319c232c40cc83b1057211da0ccc0930cf2011c1f48c79039619cc33588c9051d01fe03a801903da3c040e5809307d2011c33c86770a1213e418a822107ba033403d81d30de61be47838eef13fa01fc2a9855103620d6c2ea887710da063419c8cb0831b16cc2b98aa880ff024c2648f01195e1c6c5d5407583960c6c1f48019040a07b478080930a12141400b800f085e1324657836d1756))))) (q (q (q (ReplayFast.packedGroup 6 0x5a417682e9031607c4546416982da072c4a1816b135a142c22c8b150bde193c0e882c3094a169c0b788c30d7e2c5c22d827f0dca05c440a81610dfa062c26681690f621ecc3ae86a707ce08b458885c315191bf628585ef02e220540b589ad02c207c42df8a8d162208b426583e709891b763a4862a88b305bc0e588c30d7e2c5c372816d128605c440a816b135a058418c850102861b720a2c14507e208dc262830d024a0fb422c8419027a03aa0a2c2370289050e11b827f0586050c0a2c147028a0c341f6841882870b0c25283f1046e116c13f84c509e2050c16b84188dcb072c0b589ad02da0c64280866d0db91b7e0b589ad05ca152c56d46dd8cb2074235fc507063a18ba354c16b05b6152c4cf41cb82d61afc07c81710fd21a5c0e5802712e9072e0b586bf01f21a5c0e5827704fe267c4ee854b8a0e0a1a0e5c6bf01f205ac0b681cb05ba0b6c170898d133e062c0cac1950c9e152c2e386448a970c4c2a5464f8632140432c454b84460a662b6864483e3142c2e085ee83971afc07c817102d61fa40b6850b039608bc116823701a626344ed81f10bde170432341cb8d7e03e40b8816b0fd21a5c2838029137e072c09b89dc83971afc07c816b0d2e05c43f481610a960ad401489bf0d8a276c35486e50d4e1ea418c85010cb21afc15a80f902d605b418c869913be071432786050aea265c069817b040a072c14c46c58a1615342f9454b82d619c433789db0a962772361c56b0a291afe0b683190a021afc32c895a8d83169c33346bf8c92190c32484fb0626199c35dc5650c891ad60b8816b0fc208dc4d746af82d605b44d880fb128d011e0b5816d008d1a860b8816b0fc20fc41f389af0b7e26a234ec16b02da05bc41880fb10851a6e4ac80f913b91a6607c84a513bd1a5e0b5816d02de213c07c88368a97142c2a585f2808f011c4d9404389f6142c01d804307c11a5618c816d02e222b2256c4ad027108c625682308d270a7411f4687851a18c233cc3a1071119de1ab83f506b119d67a481d48ce7157c323466b9182075a32fc253047d197637386dc8c9b0ee439c4633847e18a6140824087e715ac165427986c60cc20cec3f3033a104c13c84108c4f107471746258022021a30ac52506ca14642aa460b844602122ffc17102da01622f4c17102d60c4c0458087001e088a2edc16b02de2bd44eb80bd11cd17660b5816f15f6276405e88ea8baf036c06f8015089117560b5816f109203044e445b98bf22ee22d6c00d010d16a62fc85f719f116962188433181d168e1ae8cd28b4306c40c78c168af33dcc0ba42bd82d605bc15e4577801e02122acc50709f614b422742cf863a0c64167454580ca2e4229dc6a10cfd14e614f8640811b0a2414081ac8117022c001808c8a6f1f9c05e87c48a1b31ac1318bfa8a1308f416282408a0b145c41244ff876a181a27cc23707e209320aac06505d2055226dc283032a071a264c4c9048212ee7bb82f302ba111425d44c985f2035c0ae84bb89aa104a25cc46508ba0d5a100c20100a107fe0ff8050896f0bec26c8666892315942eb447785820d6422f844c88df196427984ab0cce191a22bc1bd0a360a340c2445588d6119c02943a78ade0bdc17788b485ff0bfc1d344518be6174a21ec5210e3e0e24197846509a2129c1fa80548127133c049442f830e0a240c1442b801a106e209841108ba113a160c0170581101620085f087fb003c295821f035d0fa60de818287a7005c1ac43a789ba21121a6c52d10810d0e16c853e8647134426b8412863f1224209409388be024a18dc3b906f1035e17c80d709b6057a038c3b906f23dec03843158ade22e2163c2c700a10c260de85270aad058e0078162842b05ac0b788a8834305ac0b682a70231067e0b6816f179d058e10a8084812b05c440f816b0fce01ac40182e7017a025405d831d062609c40ca819f03420d642fc8162860705b40b780b482c732ec1da8ccf197610cc173817102d605b40b78163004e039c3f38beb027a30e4059804104720462173c17102d605bc46b87c500ce213216cc72f0ecd0b0629683548523144c28785a30b3a0ff42f8428f89b6056213dc0cb067a1afc398427988ba135c02a426589120e2211aceef1e0e0cec30a819084630b4c09c407388ba01ca09bc291026d056e252840d0ca10226046808909b6035c17c803902b508ae1d08846842306dc29f8895032107c62c385b90bdd076624484108387148c2f485d6833b12a42578410832f026c02c418d8bd2167a0bfc55f1aed006600c8d7482af00643ce40cf80321eb2056c0190f21024e00c82648107006448d407b8032197202ec0190e11015600c850c80a30c8c00cc0190ad6024c25c404f83a2277a024cad3114a028c499404781f62522022c6db02e9006600c80050062024c2ff8019000a1154028804902fe011c28484f9062a0f8411380550386011403d804f0b5616a454f857310ed01563868054808b011c024831508aa089c028801907d20c6c0e1805d040a011403dc72918f9011618a84f9044e14241f0817f009e1a4c0cb80450339017627f8055008e012428484f907c204d4247831508aa089c0bf8051009e3c0403d81571dfe11d40c6869280a3006406784510106015428480ad02fe13e418a83e1044e01745d98bab0d2617845dd860b00a1) (q (ReplayFast.packedGroup 6 0x5b408e80f7185a074460d815502e203340f681ef1826015c0018031006e2e34611852100ca019c0c183750e6e1cfc77785a101a208545f740cd81ee05ac0b6811d03a2306c0aa8c2d03e2308c0a58b8d0062306c0a58b8d02e205ac06683770e6e1cfc7838eef0d22074c1038169010a0454008800f17de307c60b8339067a00ac0618190819b306c0a7814b16fa130c2c1857f092e03320a7c76d0ede27f4348837502d2074a066c16102da05bc1f884190d560cdc13e86d5029e054c074830505be033441841f182e205b406341d18a020c6432c8298832b17e461c41558a020c6432c81d103e20ad40ca815502d605b408e80f7185a05c428586bb186219142b5856d1846306c10982d70ae60bac5c680310bd20ec4414824d0b650bae1dc820d0b650b5e27d817102d6142c4ef87eb0932033403183b907c22742109c2b502e205ac1898575039a277c3f5899109320334031822683e30c6428086590d7607440b589ad093205c43f0819502aa05b408e80f7185a30c4206856b0ada18d46118c1b13660b0c2b9857515720ee40664169840e05c40b583b102d105560b5816d023a03dc616821305ae196c0aa820703e227342e88c3109ca19242da86450ef21dec2b5856d13fa1a446118c1b093a0dd20aac2d7042605ac18c8501067e0554175816b0b7e193c4e8433f85ae084c07b816b02da047427d81710a1617bc4e684e50c9219142b5882907c2004419f44e5985a30c40b8865b02da16c43b88f870af6392c2be42d7842603dc0b5816d023a13ec0b8850b0396191c32185ef0ad619244e683db07c2004416b833f8062021216bcc23185a05c40b6807d05ae0e3402c42d786ea3df439a421381ee05ac0b6811d0a160c4c1d882d7067e072c32385ef186215b44f385af131e084c113433f876205c40b5833f03e2022c5c6864f0fd601a44c84169811605a219fc501063205ac175c65913c90b5e1d880f702d605b408e864902aa30c4322856b0ada308c1dc8b8d042700c42f441d181ee05ac0b6811d02e2142c3e48213120e17bc327864303e216fc0e8421382d605b408e80f7185a084c618864f121615cc2ba88ff11ee190c322856b0ada308c60d804d05ae0ec41dc85e917190b5e27d817102d605b428589010b6620a41f0824d840e0044042421382da05ac0aa864f1215074647c808b120205a60348b8c82ab192435d40f785ae072c16b85a703a205b40b480f701fe05c40b580fd0f92055448383f10ce2058418c8501049a0bac27c878704261d72175c16901ee03fc07e82d702da05ac0aa89070a620bac0b6816b0a0e0c743188565121214d419f88f48427125c109433f863a192a175c16d02e205ac3e4816f1056141c18e85230a5214ac2e685cb0c6223e40458901121201a45dc8b9d17522e542998535046a006c33f42d789f60c4c3338194849b05b40b5816f1056116c35f890883a305a40b6816b09f60c4c260818b0cce05b40b480f701fa03fc0b583190a02074415b82138cb2242a0e8c0f702d203fc07e816b02da13040c584bf1202174447c82dd0b4e05bc41584bd120a1afc484827f02e21f240aa890707e208dc28381610a163e7c298853311fa0cfc1b6415582d203dc07f80fd02d605b40b887c902de20ac0aa802911f905560b5816d02e21f240b7882b0d8a009c47a40f782d205c40b5816102da0c6428585010d3a055447d87e103a21afc357827f01ee13941f883e7135e26a42f782130b8619642d3818b1306011c175822d0586201a07bc19509f60c4c33381d102d21a7435f86af08b605ac0b6815511f612640b0862309e20b5c0b887e10b8a26a407b81f1130608b4034809681ef05ac0aa85c51352169c0e881690d3a1afc357845b02da23ec24c81610c461b1c3a3875d0f0e05c43f08507063a142c4d786b501ee09340148535134e25ac0e4836d0a420cd429483c100d2260c2e385148b8b169c0e881690d3a1afc357845b02d605b40aa88fb09320584311875d0f0e0c7410985c50b9626bc35a80f7049a14d44b5864b8cfa0722311c16902d6055425f89a908b21714206462182d60cfc1e689a70a663302206c3190a02196432240f78a6205540b589af02d21a7435f86af08b609fc0b688fb093205c43f085a70c9e13e402387870efe0b0c157840d0dba07143028575132603dc06942138a1616fc2f741d182d6055418c85010cda074207bc16b02da23ec16181710fc20c7418c80f7013a009c12b817b12d5074632c89b283971594323415582aa0656327864282ab06540b8816d02d203ec3e884c30a0e0c740b581610a1605544a285ef03e216fc327892b127e022c0e88047045a01941f38bad0cda2ee43178bb50d5e1884311864a82ab06540b48507063a072c22c81550c5e1aba0aac5a702e205b407d87d1125601941f882370ce2130c34e816108b607443ae86c70e161e1c13e8213049a055429a80bd0322006c345445989f60c4c33341cb82d213ec189866702e205b407d87d109861a742d385d1127e019c0e881cb0d7e1aba0e5c45b039507460b683190a02125c32c8948839705c40b687d107e208dc338850702c2142c3ae86c70f0e1d1c12683c10a6214cc19a836d127506560b8816d02d203ec3e8869d02d60bb417482e5031624ac49a8027032a245a0b4c16b02da072c4d68459162a) (ReplayFast.packedGroup 6 0x5ac0a9806501f21a5c075827704fe267c2a581ca820319cc06640eb82e205ac0a9806501f21fa415a869702c205b433d86a704761c041af87a9005226fc08080eb020e1314251849f03460c944ea410782a6019407c816b137e0ad4066857109c6041c2f1821302261944027411382d6054c03280f9019a15c42c783971389041e271806302d6054c03280f9019a15c427d850b0b4e0efc4e583e107c60dbc2b083410c8a043c1ca89c481d7058403282b5047604040b8816b02a603e407587e8820305c40b5815300ca03e43f482b5019a15c40b683eb07e2068c109858f02b6013a075c67b066e025a032c16f118604040e5845b0cde03ac1268171102a05ac4d68153019a05840328b15028a0ba41728a8d02d2157c013802914522c2441a84da80cb05ac4d6815309f605b4189806505da0ba40c58a8d01731704333406582de230c08081cb08b619bc07580b9049a05c440a80cd0ae205840b6850b020e14c42f881130d4e01943d480610b1e013c2528652822705bc46181010396116c33780b9049a05c440a816b135a054c066857102c205b4117822d14b62a3413e85930b82013c586818b094a194c1f584cd10f5041e3378571086e18ac58c87970b221a9c1178a5a820303ac05c824d02e220540b788c3019a15c4283831d02c21b7c5c186310a62092458a8101053103ae0b788c304fe0a6c0e540b982de230c28380b904ee09fc0b48287039502e606683190abe05c440a80b914b608bc126816f118605ac4d681530ae213ec18e8161062603ac04e812501422b2412b851d03f205cc0e585150c8e07d4337845b082e199c11d85a70b9a16ec0a382e901a22ada075c171102a02e452d822f049a05bc461816101d613bc274845b020e072c15786df061903ae0b8881502de230c0a9816b02da00a458480eb0946127c0d18325162503ae0b8881502de230c05c8a5b00522c24117824d02d626b40a9850702c2041c36882af004e079c51480eb026e04fc0e5866f061902e61268171102a05bc461816b135a054c0668507063a0c6413e804f0cda1294032830b046608dc5148b150202164c0e58b0d0c0a116c1f58ac902f6095c04e812d01721b440a081e701d5019613e804f094a05c440a816b135a03342b884fb0a16050c58a8593161a0fac08983370e02025c1ca806300ca019c1b78a8d1622170c1f0411382e22054066827d009e050c58a8593161a09340b788c3063a0c643698113025e0274564820304ad050e336824d02e220540b788c302d626b40a980cd0ae2141c18e81610286072c31886df0a62118c3c486a7053709dc2a5816884fb09340b788c3019a16442cc8b15161a128c13e86d3025a027414d80a115910a6e0b8881502de230c18e831904ae05ec14cc027145109f60b8881507e208dc066857109f6142c19b870106be10641ca85e300c60ee41b785a707c22c42126c2bf05760b0c58c8a5b019a16245648171102a05bc461831d004e00a45148b0902f620d40e44249846e0fc4124416587e20594231421382d605b44ab80f913b5072e0a981cb162d07e628382870481013e0a9816b02da013a0e8c1f903c9072e0b5816d0d3505a60a9816b02da2b6c4cc80fb1269043e2af810e82ab148c3ac415382d605b408e8c350bea30e20a8c17102d6272c4108065154d053e2ae850482570c4c110852b044d03de28583130b7a17c4293822281d308dc2f140d1846e0fc430e40cd8a1605b40b880d103da05ac08e80f7185a074460d81ef1826015c01b8521006213ec074816902da03440f6817102d6047407b81d11836015c01b8c2300c20e341ba87371ec200c45c680cd1022073403740e982d605b408e80f701a207b40b88c2d03a2306c0f78c1300ae00c45c680370a42308c1dc83b51862096c60f40d1819a05540b5816d023a03dc6168b7d02e205840b78153071a17fc01b8c23071e0e440a787d90f8e205415a82df01a204ac41086cd1f42132c13e86cf01d205420a7c0f702d605b408e8153071a17fc01b8c2306e230b41c880cd02aa05c406887d5029e2042068c1d1063203441028153071a17fc01b8521006213ec285816987c2159414c81ca829f0b7c0a74153819a05b40b88153101e206c0b487d282a7054c2b5840c82a7054c068804d03a205ac0b6811d01ee306c61183770e7e1a440e98213049a30c214cc5cb0a2909362b2840c8427081c0b8816b05d6082c5c68577182d054e06881d106320814066816b02da047407b8c1b02aa054c0b8816d0fa230b40ea86f11f0e084c1618582842705c40b687d1093205bc3e084c30a0e140409586cd0dde11e4201819f177e028c213881282a7055406680f702da05c40b782df0426054c3da4213863203340b681710a0205a414c8213092e093214cc17102da0c6428082b7049b19643ed421382d2055416f84c301ee1c140aa82df01ee100c10986d90dfe0a6a109c0cd01ee05b40aa850709f605c40a880bb017e11343eb416982aa0b7c07b81538932053e15a87130255034606680f702da055428384fb02e205bc3dd87f70ff61f3416f84c309320ad409586cd04fa1bbc0a88479017602fc201844d0ff1033607b816b02da04740e8815501a203320a5c38d0bfd03461c68c1b02e205b418c806103da081402c8031171a01940e986f9033e1d045df40cd82d6))) (q (q (ReplayFast.packedGroup 6 0x6ac0d78283039109de19c82d90f1509962198710849b3c4c39e42498416202a11dc227069908de2238356828b00dc0a2805507860e1a0f5c5110542090417b81ea83d30a7416681e8846b0f2c0a2423380ae0ffc02f422f82da05c402b422d84ce06a2109c257055218a20fec669067107e617b801883eb1cc419d41f38a06113a0a2c39d0289079e28781ca83a30b2409c41cb887e12e420741c58a22143c2e9858b0c7d070e26a815883470164169805a833b03bc44f413f878e17ac09f40b382de05b4059418b840e06a20b4c32307b9059e10b81aa82cb082c4554163855207f20b0c2a9047d043e244810f033a0e2a0adc4a700a9054e23a8f3a828f0a9c11f4145874a01520a1c20b10650506008842a827f14a42484137887a0e1a097c56303a104b62b08678824b0dac31341138aba070a039c4cf00e5043e2b58264820f146c1f441018076058a07ec51b0611019628f806481ef005415e40eb8a5a0f4a074c52d0c01034e01f81a081a3118414340cd8ade22d2062c521065d02e611a853e812f0ef4107854880d310e419d40658406060a027cd2b1a8a0ecc6994047819a011c2af8644808f05ac0b6815300d2062c027804701fe03f40668065097e240404b81710abe043c28a859700c1025e27d83130b96199a032c16b02da054c034818b012e013c02380fd02de03fc415845b02e21f2433780cd0ae2058405c830505ba23e40628065121619443d3875d07d60fc447f89070b0a1912032c0cd012e19bc0a9804f008e03f407f816b02de05b4415845b01720c14034818b05ba23e406280650e0e0a5c18381710f9215c427d8161062607cc06880d2818b05ac0b68497092a242c47f84590b9a043a05cc16b02da054c034818b012e013c02380fd02de03fc415845b02e21f2433780cd0ae213ec18980b90f12031406982b3045e01942758497092a242c47f858f120e1b042f140658f5215c40b5816102da13c43288065121503160b6817102d61f240b080c509e20fac1f888ff0b26241a062c16b02da03a205cc09702a6013c02380fd02d605bc0b680ff105609fc0b887c90cde03340b080c501a602e4074c497092a242c2cc88fe8173054c0b6816b009e011c07f8161012e19bc07e81710f9205bc415827f018a034c034818b08b603342b884fb062602e448580d18b22034448340c5856608bc35340b9812e054c027804701fa05ac0b7816d01fe20ac13f845b02e21f2433780cd0ae2058415b86510d4e1e9c11b822f0eba241c06983eb0b2623fa034c09702a6013c02380fd02d605bc0b680ff105609fc22d81710f9219bc066857102c2130417080691216125c15b86510f4e1ea43ae86a707d60fc411788ff120e164c0694069808e0b84027809702a603f40b5816f02da03fc415827f02e21f2433780cd0ae205840348495092623fc481858f0b32241c06982b3049214cc19288fc80d303340a9804f008e03f407f806505c2130404b816b02de05b4415845b0cde05843638fb10bcd01960b6817102d61f241f583f111fe163c483404782da013c0a9806901f61a740238495092625040b6893d02e205b43e88029064a24ea023c17102da013c0a9806901f61f4402389450986025c34e845b0cde03342b88507063a0584285802702ca245c29885331276157c032404782da013c0a9806901f6130c04b869d08b619bc066857102c203a405c86d50eba1c043d38397127a03a42b8816d0b26163c0628651008d02e6027815300d203ec0b680f7122e05c43e880970d3a09fc33780cd02d60fac1f383ef127a24fc49d85930a9a2494075822f03160bb405c40f782a6013c07d816d02e21f44013869c81d305b424b8495008e163c49e40b982e205b43e8857102c213ac1f5893d0b26163c06280470d4e1ea4328406982d601a44b5804f02a61a740b58171004e1f82034c101009e05ac0b688fb093205c43f0809702a61a7422d866f019a15c40b080b900d214c40748165135d01a60b581710fc2141c0b0850b020e26bc2f880eb0b4e1a842e089a90d8e260c3a38069078200a419a80f6820f15c427d81610626034636080d0817305ac0a9804f0d3a025c06684fb062611cc25f84bd135226ac05c80eb135e199c0b581710fc2141c2858621005203de1b689a681d7142c2df85f081d3150c0bf40b989f60c4c0a78666812f054c027809701fa05ac07d86bf1361025e02781530d7e05ac0b686af01fe2422027c16f02da013c41b81710fb2009c48f8029129a0334283831d0a16157c41a806586da071c0e4852d10a9013e0a9806501f205ac0b887e90d2e03dc08380eb019a15c404b8699009e071401489bf0f4a0d7c16e898d05b6267c013897509b614c42a684630425025e0a980650d2e03e407b810701d61aa40e5845b02d605b4170818b05ba263416d899f052e05c43f482b5019a15c427d81610a1602e410983f10226034c2cc89c5094603a43c383ed0e8a1d7404b8395076e018c1b789cb0ba20f82074c17102d61fa41f884fb06261b04074411387e207cc20b877f02ce009c29884db12e902e627d83130171041e0b8816b02a6019407c80cd02da19c4336821313be163c2c8806081ef05c40b5815300ca03e43f48237042603340b6822f01a616342c3822d131a07f407b851481d7054c032869701d6116c35f81ca81d7) (ReplayFast.packedGroup 6 0x37c214833b005a00ac3de425f8e822f5208cc0c1018620f207dc45902a213ec28583dd0626088415f839303da05c40b5816d02320ed4633875704121be44fe825f0fbe1f3c0a5837708e203ec08d8c1e84bf08241da816b02da05bc12f806711f20a9c04f819f17a104660f68119029616cc1ba82090e6e319c783816b02de097c25ec029067104660f6817102d605b440087e50faa08240a5816b02da2ae414a80f90232305a22cc15109f6142c1ee831304420c740b8816b02da0c640b78c8b085a321c5cc83b508b21f943e18059071a1ab43a88375085202fc39b8bf31dde037c12c802d032111660b5816f04be05c40b68059071a00a4356445189f6142c0a883db0bd20c4c11181ed02e205b402c838d08a212f2175c459173a0bac65944bd8626088c27d850b07b60c740b8831902de322c64c842d190e2e6424c820f0d5a12964448029100111462528cb3198e11445d844a589f6142c1ed84a505d611645ce44a582e205bc6528c6b17420ef410782a71112006c400415182e205ac1898151002200c4252860a82a30afc0cf815103da12f412d8c9917c62ec400382a718f512f629082be89672a0c3fe8067130112960b8816b07b21892248cc830bea31fa0a8c4910062054222dcca10bf2323a0a8c1ed02a20afc0cf845a892307b40a882bf033e124418985a7044605c40b5808508b5124e3a086f88923004422dcb99172a09265c280070491073e33e82be82a3142c2d382bf02a2116c2f885ef0a4a161c42a415189f6142c2d3806307c20c4c11181ed02d605bc00a80f701b60964248823f052a124c0a882ab08a612940c986e91e06073c6458c8f08ea306a252cc6b18de11d460b449389f61404445449184b2114c15f81ed02f60d040e986f30df23bbc4fe82391e7e011c63584710635116e18984fb0b4e199c229850b00c60f841118507063a05ac0b78271096622244c48aaf150602f460786130c5e2aaa229c31d06320c4c252434189f6142c2d3806307c20c4c111831d0632322c21683b9041e128a15fc1ed09f60c740b8816b02da0c64285831302de0814249851d1136016400180310abe145409584910382114c1b283450a520d0406e85f10cce116c15f84a5094612ce18e831304e205c40b583b9098e333c2868a8a857f326462c8ce318f6002415f4453863a14742af851509220704095850709f6142c1b683dd029e116c2298cc7193232cc63d83b50412128a229c45b09f6142c1ee8453063a070418c831309461296106820f0859128e0b8816f1112200401389f4893f302c2fa8c0e893b04f40b585d513351246283850b1c561242229c3bd093232920a8c17102d6114c0a8445b9732116c5c8449987660ee45ce44978a4a05fa15fc209057d125663785f718fd124e18c8d8082170c7408544918a4e0db223cc3bd067911ce0b8816b0b5903362b7850b019a18ec15c446d837206dc61e44638b722e921c9cbb50bea2ee2035c17102d601aa094ccbb0bea32da035c12907261ffc03587e2872705c40b5839288c33ce41ba445b97622e54105875b0ef911662288bb1172a082c1d985b288a30ed417585b3041231ea212c423084a015221ec365038d10de25784268857093c11e4419833608f220bc4130822117426b844e881b196423d84b108210fde2af87a2862f199c18b84d9082502be23480ae85f31174258805482b3157c2b283f681c30be4070815887ff003407043f98b2e19620f1c2ef04e1035e2908182816300d40fb81e2807308e420984110162047408f803901ad01fe0db835d00fd07e6140827503f216020f4c511006a07a434943f1836221ba078c0c90f1a096435b823d048602a2057c0af01e10fbe00980da84d3099c009826904790fb6120876b047d09a6134828b01b50ae62ee82b90a4617ca1f5c4b302710fa629483d50e9501de02c83f900ee065a054c0e7000e02a2199c35d1075024e1988333012610421f3c5f91db90206040812085b7001c16d421f8a52087a087c56b021d0f5e336846c84eb15b413a42b580820ad210ac01304290f4e10b852b03550d9e0da836687970f3412343c9880217ba1e0c2431e210ad62b582b4877f17dc74643b784b2032a1d2c5f70bf2382a1cecf190cfd0e5e3b3853e872b11d41bc43018602199a0cec68b0ec9027604e80bb01ce06721b3c36702e90e46333863e819704f4065855a871f096406f4105827a04142ad438b8bf217dc72240cb99b6032a1bdc20b1ede1bb437c837a8713082c1bdc1d30ea6063a1b8c08d00310bd617a8666828b15ac0a2435f9cc217d472f43579baa17d46e9433f9d1617d474443379b3e17d46ce43239bf617d46fe430d9dae17d476a430b9d6a17d4759430987720ba2183cf711dcd0c167b8868c85db07bc0e942e9841a0dea172c65d0f150b8610681d685bf0f5c1e48054846b07bc16e4145846a121423f814485bb083440542bd836a082c15e421f843e09f2082c6cb020908d61c5823507110b6e1ae80e7036e00ba16cc5f51da50b5e1da873885a70ed479642b7827a0ada14bc00b052d0b2628e8ed08587146474142bf836a0af62bc88aa85773bf419c42b78872032a15ac48d07150ace004824c855f07bc33a42a79ede1be43ab429b877a181a14cc20d077a1ae214bc2451e210a1e121817684ff1444287845084fb)) (q (ReplayFast.packedGroup 6 0xed4104868d067a1bca175c31d0026071a0d6c1ad08da31ca139ccad19d210c4669408b88a6022a0d6c1b3036e314a0b4c5f918dd04a65dc8431173904560b8816b096502560f884fb02d605b42808095091e00cc1394095842a05ac0b780f702523294635811502d6085407b8129194a31ac645804d062605bc1108ba102d210a420481ad01b609643b286ed0e5e0cec1ad8ba11c5e02520d6c04d05b905a60b5816f05d504a607b804d042a11c418e817102d60c64285831302de04a4643842d068205a45cc83b5071e0dcc0d6873708523c1c77780df067209640c8802b005a1f0a1c7c17102da366a1a0c313063a0c6410a842d01ee321c12fc16b02de0452094c25f01ee04a212fc2bf02d605bc12f8115801a036c12c80dd085200c4043c00d02e205ac08a838f010d0afe10a849084bf03dc0b5804d042a11c40b7825f057e319c169842905d7037416ec003045d0afe238817102da259415cc7370e7e3bbc14cc6910eca3ea4346425f809a11c40b8816d039e2e14030838d06ee1d3c39f41df98ce03ee07d868c83ab001c0e78bd080cf05c40b587f300ce25b2013c17102de205c46280271455074e2b681df042e1e8a0e7c16d02de108405a41ad876a1a7c794837282fb0e840a441518a4e1d62084cba518de0cd428384fb063a05c40b5816d0a16334c2d1836d038e06dc3f9896d00ce28ac06383dc81e30d9471740a39262028c451409582123292044c43901e101360268865057e013428384fb0a16085404a852d0112113407583e10a42139a044c04d012a14b400b82bf062605440d5822702fa022411f417d809a005c29681ad057e08e412e415183a60afc0cf817d02f608f40a88259082610a40648beb0bea2f9a04ac04d042a0afc0cf8095039e2e245fd8bbd17ee2ffc1da80070b4a181a0e7c2bf033e013410a80950a0e13ec227850b07ba02460e781d5033e097c5ea8b8517b20ed4048425f83aa039c173846283ab10cc21c8cdc839f2e7465d8bd11952039c21a82e6812b141c026821509f6113c15f819f082611c429081cf194a2f4400386a50129073e15f819f0a0e013410a84fb089e104c23881cf03a610e46678bb917d60ed4003873883a7013410a849e839f141c026821509f6113c2098471039e2e241698bfa839f0afc0cf8507009a085427d844f081e104c28583dd08e210540e782e705a6039c5ea41cf81e22e120c0c4fb0a160f740b5824905ce2bac05e89c882a3013415f817b083208fc31e8514812b2e743268cb281230254048860682130084660409f837a149c0d440898302139a010c50709f6142c19a835d07ba0db4035401d916e22c430888ba803705c40b7801d0fde006c42f401d82e205bc010801d0f7d013615f8151009a067c283850b0a0202242138109057e021628d80538a46139a026c04d057e067c04485230a1e02140a88053010a000c0b5816f01b600c404f4053863a000c0b5831302de09c406e85070a16073c0c2823906da011c2048052839f0c740e3409f82a213ec28583dd0626088402682bf033e02242898507089e0fb4209863b04060ae2044c08502a207b4044408b84123262044c003011205ac0b7808b01ba073c2148c6b18c631ec633869f08a6166a045c17102d613ec28583db0626088c04580890492075404f81d30412083463d41d382e205bc0e9888910021bcc78384bc813f0c4c111816d02de32cc1f28bd1125e222404f82dc849309246528499196509261da83bd198d0756189822309f6142c1ed816b02da05bc6458c99190e2fcc5e683b508a624bc4448989013e02fc30341cf82d605bc06d80dd04b210a40a58c99012e321a0a5c75701f73bc43b2408982e205ac27d850b07b60c4c111808b01f5013615f819f010a05440f684fb02e205ac2858313039e15941ed82230116022411e824102f60a5431e841308520134062835b029603ee07d8b9482970c7418c83130286052c0ea84930ded052e3ab86f30df23c1c19d874117a1050e1a08c988113073c2b28089063a0c4c042800302de05ac06e827081f72ec41248b98811305c404280030626088c27d850b02a20f6c044842904b2073c15f81ed10fe0bf40a58239028603ec6458ca518d6331c10483bd0a91052e02384090e3d050e189822304b2144411c8637030a06c407d814318c631ec6338c7705d6126414c84530ae62ab20a1c1910dda1ba43978f030d3e1d5c64340fb97622e640a18b94810b05c40b5845101f6021408a839308e50216042831306320c7415f819f0dee318c0f68141052a124c0ea414186260fb2042c151057e07b41898085190e067c5e887410df2075414a83ec810b02140a0825f08a20c741898565039e148c13884591ef211c40f6814b093511665f98c9300fe32820a0c0fb02a2114415f850709f6142c280819f0aca073c291836d02820eee2138052810b03ec228817102d6021404383938b9e17240e7438f840e225a12fc0fb02a20afc0b8816b194a31ac1c7825f040e022c1d88bfb0726067c5ea43938e9e1cc41dd8cce84bf322c15f8f250df2067c12f438f991607b40b8816b022a11cc10383b11f020cf60b5816f1e0e3bbc19e819308520e3a07dc0fb17421164635820903da074c07d8ba108b231ac1048151194a0c4c110817102d605bc3798f071dde1d940c782591b22) (ReplayFast.packedGroup 6 0x5bc05a8325038201ac1f08143022a08242518249089a0d4a035c16d02e2031c030816f016a0c9419584fb00c6142c12d805307ba01ac2d485a31951022e010831d06320c4c00480070cc10096010816d02e2031c03083af004a00c40138694804b00840048b90804305b40b880c71f1a013411780310122073c0108007170900860b68171018e3e34026822f006218e427d850b0626022c0108221024e0f8408a40218a421a940b8816d018e3e340268639045e00c4290818301b6003427d850b07c200840cd85590a5a09240c0849d004a307a010c16d02e2031c7c6804d045e00c4189822709f6142c1f081070122073c04b80eb000e07540108bdc812f05b40b880c70122073c04b800717aa0ee45f1409782da05c40638f8d009a08bc00184fb0a1600c41f080910a0e0c4c04b8227035e08e4023840908520c642808061075e0c7432c8259020e18c42f981cf01b605ac052832101922f745f3861f17d502960b6816f154622245548a4f125e2ab45558603014a15d41eb411581b60c740b58319062631ac60b842d18f60ee409e820d1311022e189816d02e2031c7c6804d045e00c40c482210a42060c0d88061071a036c00684fb063a142c138812707c2022c0c781150dda098c4fe8ccf19ea0ee41ba412782e205b47c680c7009a14840c1831d0aca05540e3409182da05c40638f8d009a08bc01884fb0a1614840c18639012e140424780470472067c28384270662049c1ee800d0896024406d4127863a0c4c12d823b0879044e292800d0a0e13ec18e862f089a155c07481c08213262c05e888c80c305c40b6806100b200d40264103860e082c33f82951e610406160822081f3149c0bf40f78dc60a1a079c20d0de9037e09e810281b7003424f40a3809a0c4c2b280a3044d0336026812b014700c411740a1852a19d204bc16d02e2031c2908187012b3e34026404982da05bc02486030145021e063804c80cf22dc05f8af68077009c1898581024e0aa401d8d930b0209d4154856d0632140410b824107f21e8a01dc00d028100b6210840e804f05c40b58101063a0c4c006827104a100960068bef087230e2011c239016500360118215012a034c0138c17005a08540118027001a073c24a400d801a085418e80df038203340118027187a2f2401280a11e29009600680cd042a02540698c1702d605bc0334023801a085404a831d02e205bc0048023000e007c01287b9012e067c0e040278076009c0068215012a034c27d81710a160c4c0b780f7183e0d7412f8c29171a021c61883e304520ef410784a4804f00ec04a80d3004d03360b8816d02de1f2c014882c80770334016816b02de005401d402d801a02540b8816b02da05bc01640cd801a02540b8816b02da05bc066802d805600b43da87b701f20aa43e040cd842a025418e817102da03347c681c081b30e3406240cd819a02540b8816b02da036c06c40df812a05c40b68f8c81b7003404a817102d605b40b7802910723e34622839d04be1512066c00d0366085418e8173038202540b8816b02da033401480d98f961f7407c82a90fe1033604a816b02da05bc4168067907203e415488608077037c06d4027832a309a006c03b042a02540b8816d1f1a00d40668c67188a06cc00480f3000a00345ce8027012a05c40b68f8d188a00d4002822f01b207b41e0823c804f018c04a817102da3e3401d8c45042a319c0d9831d038200d4209840f00b20b8c1928067004d03ce10a8c670a0e13ec0b5816f0bae037e12c886e819b025401a8015000900ee0b5816f0076096406f842906761cc428384fb0bae1a3c04a8009000e073c04bc17102da3e345e2403b857e033404a816b02de00ec21480dd0006003404b8ba5039e03cc5c2409782de05ac01d842901ba003400180cd042a0cd4283850b0626025c3988339077a04a40b48229033a0424175836d022606dc033419d810e02520b4c581012904a60b7816b08520374001809501e7001c7b786ed02d1025e0b7816b01ba000c0ce80948077033419d80f30e6206dc0d9803b012e1d3c0898c4f033e2f6201dc03b174a073c3a78b84822702540e78be317ba021e2b48154807702540b5816f001a00ec043825901b503360b7816b0a0e0cd427d84030892037400685d704b2085404a81df086204a464182dd0cfe20ec77783b1076a0ef43448193199e33d413982070876044c06642dd82e205b40048f8d18bd077e0b7816b0a0e0cd427d84030892037400185d704b2085404a833b0e623da42c085f9040e064c641419d9ed205a635e819281f70ee41ca409585ba07c404a804702d605bc10a838f0006036c12c8239016600c407d8c8b189231ac5ea8ba10016067207dc38f006202540b5804702de000c06d823901660374214821505ba0c7418c831301f630f464186f7172a002c27f8c6701ee05a207dc38f012a011c0b5816f0006036c11c80b305ba077c07d8c4100162f3207dc2dd071e0254023816b02de000c06d8239016600c40ef830504b20a5407d43059722002c5c241df871e00c404a816b008e05bc00180db04b20374214821505ba0a5418280f703be0e4c19e834117210e4e27f8b98860b116c1828462871f07c41b9c04d045d0d060d9886e83bf321c0ef8b9c85bb07c40268095008e05ac0b78521030e08e416e80da867b)))) (q (q (q (ReplayFast.packedGroup 6 0x614141806282270aa411f8113048104563bb83bd0df5044e1408315074e0062087c2390f45042e1ae81fd0e750426351802e819b046c066811e81d7197429f409981320162074c44701d1009e013841281d3104c00a8026807f00fc1498087028d0386152864705f6090206dc41f0821034e2a68404819f0dac71740cd85e6057a064c1af011a0904063c2c505e2010a04ac0170a5a06ac468825d01ae0bdc04a405184561474096805102f9030e20e8046818306e4172873c80c30e8c03040bf87ea011a05ec3c7008d02d600584211b2902ce070815c815b380c0f78dea814b1084006403989160a4c01c871c814714b4075867709a2011a041c4d1094e1074041804700a21dd200ec0dd01c611a400e409d802a08da04bc369065d0036006840e81273d9c0c7400d801a024a04ac00d06e1024600684248117003417c4087801a07e2041c00d05bd01f6006814480f70034087406b801a07fa033c00d0401018e00682c680c3003409b4019801a006202ec00d02ad015e00680ce80ab00340564051801a020a026c00d00f50126006805c808f003402a4043801a014201dc819047d00a670e85f51c3d009e006850f06b2134433b840f03ce056a011c36107320e1c19780031009008606e801d850a03d2006c16d02e2031c006803300ae034c026401b8a3a221a006c1f1003a006c030838d004600345ce8bb90d1e1cc4010400d803a006c347873f001a333c65d83b506e9003600d801d004e19fc7cd868f0e7e1cc427d850b07ba141c006844f005232940a983770f5e32a2014c0db02e205ac0b782b7087201a429b802905cd009e00e80db1872307c6118b8d08721d42011c031004e0dca010c5f501b610e4665869f1769007606d84fb0a020074290819f004200ec28a8023008e11c4021871f06fe123c12d840f08523c34064801b17c62e143268bd4808700740118047063a0c4c006852100760904138851500e603a4075832507020182011c01d0a4200ec28a8507063a142c02181830c5e012400e85210076145402181870472008c1a6403b803a148418e81710a5a14940e3818302da07c404a4021803a148418e80210076018c0128515038e0d3c1a2818305fa0312031c03b063a141c00e82590c5e0904290850b0a26010c0c18049887a071c06285510b0a096c2f740438a260774361804c80770964120801d0a4214b41a68e2b0047078436180a28043096400e8021002e03ac1a682410a420c4c154825b044e01f40024021807614a418e82590042071c011804280770074290831d04b200840e3818309f6142c18986670be2022c048806b0b56018c11181db0075010e00e85210306067c28385010a2a0d64021871f084e090431e8412808705c40b6837d0129008e00e831d02e2096401081c70a42060c0b682410086104c01183490a2a0774043404384b20904008801d0a42008428583130c76024431e85150a5217c4114808b00ce01aa010c01d0a4214941b283510d7e3d040ac8024803b003428384fb063a0084226801d03820274024809701b5007600e84fb001a141c010844d0a5a005c075876104fa085c021803a813b13ec0068507089a0c74189827103820294024c1ad0a320d94089401d89f600342838021089a0c74189804904e2070400e856502aa02740d680a581b605ac0b78198813b0c740e080db035a025e04b80c3018213b204bc0db02d605bc43580bd12e5007618e8313001a09c427d86670446025c30a806b003a024404580678b56018a00ec507063a18c418984fb0cce036c00e85d9150a2bdc50b85ab0a6a338a00ec507063a18c418984fb0cce05ac00e8981134a268c2d5861119e90076283831d0c62036c0b780bf00ce007442f853519d101ae06d816b02de01ac43a85da812f142c2f784970be1018e06d816b02de018c084408b81b6022c63d409181b605ac0b785d90186030442b408b84c633d2035c0db02d605bc2ed80c301822142031c0db02d605bc08c404989f600342838021089a03ac29680170ec209f417f83190a020124715851d0cb2001431f8383091d012629680488043073c006831d063214041898021008e104420982a904ae08f41388559002e01240128e2b04fa1474194865905820bfc31f4049802e0c74283862f0a1614442af85650ad617bc7a080a304f900860e7831d0632008431e884a8043122423881cf001a0c7418c8313004a0724024851504ae08fc11e8161052a18ec12c8271002e06ac0108409065203a2010c207002e142c28e8507063a18c40e780db081e10a4010806304fe087c1d88f6d1846231c5d0406386263c3c11340218632140432c831d04ae0c4c6208c9d0dd609140104049863a073c0068319062614b42a340258a4a1d62011c5070a02067c1dd402181b6141c024809c803700940118047055200940118047003608e4059808a803700840b68171018e01841d786950006006c03183030656042c06680a30a29018e01082ce804b00840b68171018e01841d7803301a61a52011c16d02e2031c27d8501091e073c045401b811613ec280816d02e2031c01280350342073c24780470046008418e81c10036018c01280db04c60b72031c021001230f2012c08b039e13ec0b68171018e01841d780210632081431c869500060c4c012806304420034283831d0a16) (ReplayFast.packedGroup 6 0x38242fc8df8820f149c09882e3020e0b7c1d985f91bd2082c15c819285bf14946f985f91bdd0ae630d861905c1059e68885f51a1d02262078089082103de15e8e08814310e427f4025804a028407b8167074a0c8a113c421081e3e54044c42908e23cba029cdf11b4a02246b74025874a0284171802500a60c8a110c00b0c11014e0f3816b0386014c1108ded1c0a380470581ef052e35c4210840f08520792110c0530bea37fc6d280ad08720796113873a80a714640af805303ca37b47028e0b1ae207bc14b41e58bea369470380090571009601281599be617d46f840258142079c0e1802501ce05642fa8e05056638020acce03056637fa073c0e71bd9009600b80250f02056402541d3876606420e0ceed03571e6c1bc408d83721b843b38221038101362af8087055205841288e23000602340e981ab009a07920e9c1d30cae010a15ec5f51c0d0ae61d9860882cf364c103808704a2388c13b800303a607e40b342778ada081c0b0810f04a1098e1da822f85720de210dc3b304ed07ae1d5832e83d31e6c34f41db852a3c6a0bfc03503d207ac02141658d160592098c1db1bc50286050810d8212379a078c05d088e04c409a404b8c2a012c078879481ef147444240a18386043407b8e0103ce38140508ded025700d404340a183de00241b38259014103de2fc810d038604ac2fa8dff1be206d41ae82df01ee18343aa412b838604340f3817f0a22086c12882a9047e0a0440c82fb04e2047c095421b8bea37ec6ff80ad023e00246d2826306cd05fe6c985150aca17d46ff80ad1bd6381c00482bc821b070c10d810d020f041c6fe410d8a3205fc05284e71b2638146b88e091bda082c0f782ed0de21b6c0868e0a8437070c28c8d9302fe17d4056832683cf1474511413f9b260aa42b6822f027e0fb41fb82f70b2e079209fc08700060aa46c9856d023e079c1f6821b01c204fc02a41938326152437486170b6d0b966c982a904620fb2050c23d0482090c05041098bea3792083c5f71c15039e2fa8dea80c7018c38b409f8866039a00cc09f0032041a073c00701ce042208fc447002a047c77d42e39bea17d46fb42e19dda0ecc35842858766082c14242df8e623da439386d7036e1a24307853e838737842fa8dde809f013c0e18eb7076a3a8a0e1c3bd07723a6209bc1c3026d02ce05980dc850b0d746628f74831b080c0c64147802a111c1a98efb06c213540a3840e848f111c00a802081df03d407782851eb9083e1ea824683bb159c1c283c503b905060a0820f041a39220a0cd170416347a071c4650281014601b80508043008407142dd8bea34da0c3c2df07f60c941b18187081504c616e84210952134409842df895212bc20540c38826103c24180c285bb108420542d988ba051a167cdc901ce365a165c3ab0189040620f83ac814f08c400883ed002e06ba008c3c70a52159431d82a9014e1774200801102010b1e146875e858b0b2c0cc878e82d315ac1e788b2817f05a420f8181017e0cba160c273033105a61cf8168857f133c26b8384853b107c23d84108533011c02a844508250a3e109825105170b4408740a38a5a103c0518412850f3da414c42839eea177c124427f85b20b2213ecd590bea356a13ac5f90bee368a139c3cd0a52159c1d18387070a000c242847f06aa0f2c22f8361008d097e2fa8d4084bb17dc2fc8e96849306dc29e42458376010a11dc58f096908de1988437065d08c628882a5048208fc17d8818845f03a46c94211853a0b340f2410581961e6c08240a3802e028a07bc009042214fc12c876901ee08f2115c23f04820fb4140830f04ad08a60e082278cd21d52034c5e500d1088e0dc835d06861d52110c5fd0a7d087e28882070c7d085612086450c86159425b4207881a0b443a64205877a1b2417041ff885211c416941918d1e1cfc1bc879b0c0d05de000867f0db63bbc0bb88910321031e009826f03fd003e00780c684030eac19641ff8a1e03220c6c55d0a2e06320fec209073907e628882a903e30794026823e83c31d3411e82670085077e2fc8eaa83bb0f4402341db8bee37920eac5f71d25073e250806e83930bb4250888282df07bc0b740a98f1a1adc05440b986ba06dc37380b88147129c25c80a280b7016c11f41c1837200240bb4077800601da051c0170145034e29080d2835f14a43c141ad8aca0fa20d3c29d0cbd00461ec80108343138418040d391360ebc101806501a6385a084c35d036e04243aa419f81c20e420cec0550825066e24380468333136417a41958c8a134c320401985e200620c7cdc11b960ed468641878906011a043c251010e05820c0c56b09120e120bec3b90f3e0c6a057c28b015d05c62fa8dac8023004440e40f18a4a0d9428c855108ce03c206cc35b01b105be1068777034e1c0a0b6c5bb0ccd03ae0dc80eb0e7905ae009826f019105a61cc80468193032411e40238786008a063c1af011a031a0afc519014901ee01e807a803b111c00a801d081d056e209841102af110c0a3c41f008d018e290825500b7018c11e405980b208c402d4145862e18fa0a1c47505ad050622f840e817b0f5405e4137851e104a096c3bd05d104ae2fa8dfa8253099c21541278826047e20783590cee134425384b9008d01f601b807c823711ac3174119806e01ea031c2ef030e)) (q (ReplayFast.packedGroup 6 0x4fc378802b008904fe1de820d039e1dda09dcec100363af209ac5110149049e69b81d31a9d046e19a8dd7031e0cca08bc3bd066502363528489011a0762066c0cd1c49006e295801a80b301642aa40c186ba0302080c3eb082103a600880c5818a38a2066c0830022169c06180cd1c51036e1448256819b0044062c5f51c4d029e1c580a6818704ac00f406f818e0294076826f04820ac428484bb00dd02f60038d72812f0eac04b40a7856a384204dc287045e1cc40f440778a4e05aa00fc01f00ee390a00fc01f005101be1348256803f020c04d80bd0c5a065c00f8227014e35ca00fc22700a60ecc0618429082611c41bc87370e7e3c1c7b083390d1e219409a820d003e01ba061ceed0e56363454385e510ca04d4106817d040902f601c80828147001c05140af827610a405b40a7800e074a051c4610e3220ea04dc04101070e2c0da404182ee051201ec41d033900ce31680410039009e2fa8e1480430d74388401d803a3852008cf0d002100762fa8e12802300f400e81dd003a008403980110a420074052805b001a090c20a802701523662013c0110a420084006805b015e094c01980a5003a096c013822501060b8c264813d0bea3b0416781411079020e0418513014d025640481291c46010a008c03d002101de2fa8e4080e7097c6e540598236154a024ce5d0bea396a019c52d002e032404a826b0489009e0748276803b007429480270a420404006841d017a012406680c3006501261b082ca804f0dbc008c01d009214a400d818104b6009c04182310006005c008813f07da107c19581d1053e3d32019c40f08260604093835100060c9404d8058803b00740518181006601cc209840f090211ec20e804706c20eac08b80c5024e0d4411581d100ed01ce21f844300e6056c06d836102b9028e2968017014603240f381cb096e01cc0ad821f06c207aa039c07300aa0d841004175847a078c11f4033803a20fc2458823049600cc20e815b08860d1c0aec3ab113605d419741358012001c67e412f800e35f2078c521014901262948447002a083c02440ef8dda1be41c440e982c20944154824f04e20bdc097402181d20054223841300420032059c2a70ea607f204ecdab0bea36a2024c135013a005422381cb009202cc07880ef02ba03d20abc26704d601741458042828f17d4736411f9ca617d472840a78916208c1558293096e191a02bcd190bea346a008c529023e139c20880570022029c43f822a810700e4411887f02ad01c6106807080430294041841d028e0082013c4e7035e009c066805682eb1444162401d888e03a441180a5003905a6411815789160aac1038214826707bc37086f902ea1c8417640bf883a02fa046c41d011900461528010804705a401141078a3a041a066c41d02ad017671181e0809714940254049802a111c0e5818700ba091c26f804908fa036a019c03309e604cc23e80cc856b05940da40e381c60db2147c1ef03c909ce2fa8db884c737042fa8dbe84bf17d46e442238bee17e46ee41c19d1e17d474641978766065c39789fd0381084e2fa8e9a8423074c692420b9d0602946c7420980fa020201cc82309161c7414982ab0072085414082570cae081a0ffce731105077e30f822283bb0b7469c41a39a1a17d4685419f9a5a17d46974181884201741d5805682ab1474052413f84a204fc172401d8992007209cc4211f2a07fc2074111876a064207bc0f71d0104262b6810881ff1bd407f873881ef17d473f40e78c8212ac32c40d58bf217dc771408b8aca0552040c25f1a8501f62fc85f71aa5010608c81da807b12242098443082209cc2b580f7033e0d2c04581810736039a002c005091a0ad401e82ab01020442002c041091a0ad42b58005055601f426e864680fb0a4c155874302410016020848d05260aac00280d50241008e1d180370ad6008c03e809b034501f601b813900f9076e0b281c3838606d60da8e36838705941c541b58bea38e20d9cd150bea344a0aec31102b906661528240832f1be4376820b03b63b9a0c9c4891f2905de28e84890462087c18f81d9062e117404641458ad61224083814482cf13641f94165801206cc0bb4145840e03840a241398a0613f41d18363065a065c211813882b318fc0cc8644821b17dc0ef410b9d9a17d476541078912104c208845d0ad60e8415f80be81cf076418f84890ad6110c07340f78d860c7c221848903b215ac0cf8207011616541e1818081cf0b142588645058218fa056cea10bea3a7a049c5f51ce90236195841f03b902261d98607080e1ce203ac3a50646014e012805300ea144c287819280eb143c052851302c2084c10882d10b9a14e2029c1590386041c01282e3051e039c029810d0a5603dc1d983350a26143c1ae810b011201d419c81ed083a0e343978117011a0db4200859f0159014e0da809302ce143c052833506ba3d54006841502ca17d40294093876a098c10484710f32024a0b2ce0b0ee602320acc159004a14b408680250a52070c08380e7051e059407b428f9c0217d46ff4165801205920c9c0a50211041e095810682130a3c0b04107820e0b8c012850f014a148c29281c302b204247048d710263002c0e941098a4e042429185250386056407382bd0766082c2fa82b90d661d8c1ad889b0159041e0128523020e) (ReplayFast.packedGroup 6 0x1bc68f402b80260014008802b003614740528041008a34746948d2519fe0ecc1104045808a0012020c0050056006c02080131a3e011628e80a500360422015c0230026001400880251a3a34a421c80251a52004468e808b1a4e077c69140238046004c002802b008a002c0268d25044e33fa026c27700090116009802b000a09dc108402b800a004c00882771a39008e009800500a609dc68f4013808a00ac00280130046023400d852b02d61a94045804d08e2002416b8088809b004420d8663043d0116015801300460014022801b011601342148439082611c400482d702350136295801b0d4a05ac045803f0012046c15685f51d790116002808d002500ae00280130a5605ac0118025005636ec012852b02d609ca015c119004a00ac2148439081e104c7408471076a02d439c402b8d4a14ac0b5802b007f004416984710836105c33181c5043d00ae08c802501ed004e0028039004600ac03a803f000a13240098e23008a013413782690a12010a026cddb0bea3762022ce23062e0144022800b009a10a4207842104f90136005820d040a11e43958d8d1e062a1c0be82ed1aae05546e3404580f201ca01fc0050992004c011802b009a011401f8db6809b011401f8db1044e04c46aa4013800a00e401580130046001403a804d085210e4207841308e201b476182d70842002c6d0406d827a0ef4106807103920aec44e8ebe809b008c009802b00ea013400482ad09fe1c4444e8eba809b0ef410681ff08f1004e002802b0026008c0228e951d02089c0988d948027008c002843900260dbc1da869f0e5a336c00883df087202ec01c8e23026e01d418b813d056e274c4e482590c2608f416389ce802701340298023000a004c036851d014a0202009c43900260452040c00b02c6362a036c2771cf5014e0208004809b008c002802b00220f7c2b880bb0072388c09b8075062e04f402682771cf9013621c83bd13a6186413d402b82320012011c005005614ac0b5801104c600140158023009a006c0048011055a3a92026c0110a5639dc10b8569009a05fc28a4023800a008c015404d84c208b2011c0390232014c011852b002201340048f6f02f21be40368259047a090412182951e2a05040eb406d83da1a0c6c6868f0e7e04f4065810508520734209806d08e2023c06f83770246366a026c025012500ae002802b002200e4264804d010200fc6de4081801200ac002836f00721324026812b0102388c18b805300f308341dc80ff00f10206008803f1b5d01361b7803900a6388c09e804d01020044754831700f1020600880451ced01361b7803900a604f47118317009a01e400885f51d4d01e61dc820d00e219ac23882950c86191c2af8206809b01140088092808b09442b68156807f09bc06380b704d20fbc052844101e900ae00280230022010474e4023802204641094013807e04cc1284005801200140268013004a14ac273856502d61d6400d80231b9e36cc1268dcc8047008c1568ec71da601e416440239d160b0c03c8e8880270134002802300260204015833f061a01141ab8051841a0ef439282950cd602bc102404583ce04b403a8293034a092a015c02b1a420ab469e402b808a00ac07d40458e4a05ac07682950a4e090c0a28045055e03cc76740459d0e3a140278e82805701140158eb101423b5a015c3bd0c1200aa009c023009a004c002402b80563b4a022ce87008a3a2a009c051002501e621c81de802715ac0a880131a7e34f409f8d20802715ac0a8808701f6004c03c40fb9b66373c0158dd0810f1a3c3988f6f010e1be421c8ed701f63a2a043c29b0e220d747644023809a00140438113022e044c15480f90e4a008c1ab4087809a00140898087022f34fc69883b305521c9468486091a85021e154856d02a21c940118dcf1ba237346e1804f86ba06e410d4023804610e476b81171d99013602680870036013a08dceb9049a3afa044cdc7049a3712027c52b0aca1d642fc804e810f013400280870bf2046c6a880891a71046e08d815b01f2050c09d415b82863b0c08b8eb882870ed40a1868500ea02243918dda82773b0c0158ebe82373a540448e80822b13fc14d8e7c810f01342fc80870a4e146436140fb841a0ef4176833906ba3b62043c051009f17dc76f8ee1049a3a5a026c025009e149c026404f800a044c15487250bf20cd408d868504ca0d740274023853613fc08a8710800b00240028208802f35341598d48800b001407d80170045009604380030049005e0458016804b388c2b28217055207c41e940178a56096c00b816b0b4e006c0d785f3035a05741d8815b004a0ab413f4025802e0ab409d873908ea009209dcebf0bea04ea0adc0171c46096c0ad833f1c46005c12d815b04b9057600b847682b7085c0fc83d281f7001407d4133876e01d2026c04d02b503ee01180fb0a5a079c0b5801702ba0d5c0128f6f02ce04cc7674167846a0c24757415d844600942fb85f91d8a0c2477140fb8a5a079c0ad833f0a5a079c0ad801701f60096125802481f70754347873f0bee03ec73f415b855215b412887a304d611bc168823e800b0014011c10d015900160028022828b39e47578eb11d5a0ef40b740bf883e122418f8167017d05060d8818a827f030469d411586ba3ada022c439053500ae0f78777022a))) (q (q (ReplayFast.packedGroup 6 0x6f429380590792019c2f7406b8a3601ac22b83c901f901be0e9804880d706ec29380848083041c02040538002059406140478d4a0106017808b009100e62fa8e58802b079c00a852b1c46018401440178bea394a00ac015005a00e200ac1e70a3a1c7414982810556157c035810f0caa024400a852f002e121c32380e100de068426c8271015603740018120802b02442af871d05260aac28e806b021e1954140805301260104023864701c201bc0d084d904e202ac00a80dc812714741b083a9065d024638e82930502157c28e806b021e195c0168256811f000401a4025804a015c09c808d80960082045c02102aa012c02b83b5005a226c009835b001620ea042c4570aa501a603480090d1d01a66d380bd00d23852007c00f00090106340819a807717d4010c0211c26148401d8e6b010a016c404824f0081009602b874f00490216010802d1c25008603e803b1cd639bc01a8e5f0022053c72b8e63001206e41ae80211ede18341cb407d9cce021403e8e56810f0464024407d8256394401d8e6b1cde022c73181ef00f900ee01d80378022395c0438e13023200dc02440899eaa015a043c0870076148403b80a5009236141d980a2810f395c042c0110075019e281862f01f9018628f812901f2019c03040818532110401e406b80d6139a033c067048a195c148403d807a103a03fc2d50f4238c203ec35d03ca183407540358bee00d2035c52b00fa0004035407d83b614ac035c03b0a5617dc032c5f51cc1014672c85f51cad012e2fa8d86807739bc2fc8e5e806f089c0988d84806b17e4737403382ca001c00080110105001e003802f800205940094007800200cc0b2802301163d5400385f5000200bc7134007800238a46be8dab000e38f2017c0011af636a40038e3a804b0ed4398873f03561a7a003c0070a760b6a000c189005a00dc000856d034e0aa4028802f004a199c2378194805f0bec12840258552069c0b0824f0076010a000c00104ba0004017833e800300040128085009600d406a404b8066001c13a4025800200bc1858085005e146c019807f0bde012c01240418082010a000c5210002016a020c2a5007715940324025804a17d476a80411d3d009676b80411d410006019802504ea0002012c06b000e00042fb80251cfe0dec7604025800217dc0358007004a00ec6f58e931d223a343a781530bc21da41c68793049100ee2fb8007049e094c7b786ed01de3b6c01d868880d7000412d80070bf217dc12e810d1dbe02cc04f807d1eaa088a012c00101120004003829304b200940038087000e0202012c29304b2093c2b280250cca01ac1f88182811300cc13a408790de06dc1df408190de040c0db83e680030004017833f04b600bc040837b061902060198007066d0006017833f015a042c0198337000e02cc33f80b9000101fe2818369046d01ce22a8686809b146c12781bf030900d6290837a805f0624017802d02d100be019852100b6094c1278075005e07dc01a804304660a8410c80b0805f148402d8253049e0204017402d805a0132017c0110a42016c121800d082a00bc201803300e6021c044820b1b2a01fc6aa4089800e02a433f8dbb017236d2043cd89015236ba040c079008500ee12c803b048101e6136819880ef1484038402f823200ba036c51b00da016a03ac4ad020100be01780738a42016c1278253001a1074021802d012e0a942068055042a0672017c52100b6093c129800d083a00cc0c4804d081a05a41f5802f008a01540ce821500770a94021402f83120134008852100b6090c0198073054a1e1412080d704b209b417d81ed007615940a5819f001a105401740738a42016c129806d849e010a017c02f1a8e353c1428d36805f17d468680a91a0500067b786ed000207ec7508d431d9a367c0db835d00420b6c344802f085201b46ea4071820e02fc0ec406f8c8e068408e406d84b203941ff40658cca0142031c06b03050186033818280a3039c32340338312059402880a50a42057c0088421081e3e5401984710a1e10a409a8061018a01942fa80631c75019671e80638eaa0d74393872b0e621b5c5438f690a9e0a0a030c1650022008a029c42304f10136290820300ca10bc0e34037806e0132016c02d01a501460b28063038501362b58060808b00c41d58098808314841d980ef0e5e27f419c80d9105d00b61d7818c802f00b400b403f9e1a0db2016c3a906d20522014c8650009004e00981b2804b0aac01d40138026001405340178122033c0234013802604ac0144013800a00440628033003a0ed404d4005802600140d940138026001400880170047030c06640178a5605ac002809d000a03a40028017011a18b200bc52b02d600141da86a5007e06442148439005a04ba009c083000b004c020852b02d6068c00280410036008c009808b002e10e42fa8d4b051e351a002c00500260092020c00500821474052801300a600940ee80450bea35440988d0280830014009802300a6009402080450bea35346a881ef044e0a5c68140459a9e049c113800b1a01010669a802b80120ab2012c011033d008e009802b004614ac0b580251a09008e0158013000a004402983df0082008c28e80a5008a34746948d051a4a01dc13780ed0766348c2848243045206e430d80db1425010600980051a0e) (ReplayFast.packedGroup 5 0x99c12980428007002c29583fd047a142406480050006093c12a80430012087403a81a902f608ca005c0110026090411e800b0a4e003a005c119002a014c024801900221464052801304820a94284801b1b0e01b40e9800b0185006e00a80530075006600a8053028e0082009c0150032030c00980110a32029400f81650035007e187831104da00b200dc0150032030c00980210022146405280710092006c025800b0222022200dc013002214640038207012e00f4092805502b20344138851304c2203200cc0110a36016c1298239009a049400382070086025c17d80550c85005600d8013805200440038058801f003c1278018802300440098033002a025401980110026007c0148039006d007e00980111d4e17d4754401b802200cc00ace5500f600da009c013002a0254002401590ca004e009801f0066006c2fa80f10a42023400684151eaa36b402d82430151004e00f8033003600540098057041a0ef40958225000e00442908077001a0f7c20f807f00b62ab403985fb1555007e019801b003e001c011c5f51cd1007e00d85f50026005401980c30182399200ec0010041006e0198020802b005400d8033005239b200dc0150186001c2fa8033005201f200ac0010a42006c2fa80150041006e2908001002a39b2009c12b0026007c000812b012a047a00ac12900b6094c71180628027004c00a817300510056095801b002a00bc02b812b003a35fc005811900dd00760c981390091006e0b28e4e802b0594003812b1c9a013c035401382560702004c2a31c35001e00a851d014a006c03081e7012201e4009805d0c660a5403a812b000e05940288021008200242fa8e53104e07b41d7803100bd001e00d801300ba0044003801c802714740f380a500360184048801500ea008c0a780470026011401f40478046021428e81e7014a006c0308091002a01d40388051008e0114011814f007f226c00880e28047021401f851d03ce029400d8061012201e41468261053a0044011852f02ca01440a6835b06d2020401e8069085207d2042c01b005100fe00d8029007e14740f3829d0abe004429785ed0a82020401e80850902056411d832e80a30594033403f8a3a17ac01e808b0a3a029400d80610bd6079c29580930abe004427a84810c7e08ec01f800700a100fe0f3852b029e1474020803f065d024e2dd83168123157c3a6829f0cae0b340ca864102da1672042c011010a022e16c800c810b13dc0f940798a3a029400d804300c30c3c1888e2300f200b612b8174803700b40f3801b1c46018203dc0110071018e122806280d701ec02440678022014202cc06b0a36)) (q (ReplayFast.packedGroup 2 0x140148173000e0254003808f00060004032801c800f000c0414005806a0d7c001c033000e000c0028025010d001e0018066800b3d540018005000214840788021001a016c20a8243011a02a40b84005800600cc0108027000600cc0108007004600cc00180210056000c0958016800700a402e800304d6) (ReplayFast.packedGroup 0 0x66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29282 : (runProg 6 (evenMask 217) (s29282,get4 s29282 0) p29282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h5 h9 h50 h57 h68 h70 h73 h88 h89 h98 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29282 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4818,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1139,Z5340,Z1139,Z1139⟩,⟨(R u112 Z2073 112),Z6268,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2953 57),(R Z7477 u123 123),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z344,Z4967,Z344,Z344⟩,⟨(R u96 Z1440 96),Z5511,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u125 Z2333 125),(R Z6440 u122 122),(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3320,(R Z7665 u123 123),Z3320,Z3320⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5065,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),Z5706,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),(R Z7050 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3530⟩,⟨⟨Z927,Z5223,Z927,Z927⟩,⟨Z1911,Z5934,Z1911,Z1911⟩,⟨(R Z2758 u53 53),Z7219,(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4878,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1195 u88 88),Z5363,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u98 Z2171 98),Z6316,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3055,Z7531,Z3055,Z3055⟩⟩,⟨⟨Z471,Z4985,Z471,Z471⟩,⟨(R u89 Z1503 89),Z5558,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2362 48),(R Z6486 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R Z7780 u123 123),Z3352,Z3352⟩⟩,⟨⟨(R Z670 u73 73),Z5085,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1657 96),Z5760,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7111,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3618⟩,⟨⟨Z980,Z5254,Z980,Z980⟩,⟨(R u98 Z1956 98),Z6138,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2784,(R Z7288 u123 123),Z2784,Z2784⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4925,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5404,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2219,Z6354,Z2219,Z2219⟩,⟨(R u125 (R Z3153 u121 121) 125),(R Z7561 u122 122),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z522,Z5006,Z522,Z522⟩,⟨(R u32 Z1534 32),Z5584,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2404 48),Z6606,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3432,(R Z7812 u122 122),Z3432,Z3432⟩⟩,⟨⟨Z737,Z5141,Z737,Z737⟩,⟨Z1797,Z5809,Z1797,Z1797⟩,⟨Z2660,(R Z7155 u122 122),Z2660,Z2660⟩,Z3672⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5274,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2002,Z6175,Z2002,Z2002⟩,⟨Z2822,(R Z7368 u123 123),Z2822,Z2822⟩,Z4740⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4941,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1379,Z5470,Z1379,Z1379⟩,⟨(R u112 Z2274 112),(R Z6396 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3236,(R Z7616 u123 123),Z3236,Z3236⟩⟩,⟨⟨(R Z562 u73 73),Z5035,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1576 32),Z5667,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),Z6656,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,(R (R Z7846 u122 122) u123 123),Z3495,Z3495⟩⟩,⟨⟨Z777,Z5192,Z777,Z777⟩,⟨(R u98 Z1845 98),Z5852,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2713 113),Z7190,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3764⟩,⟨⟨Z1083,Z5306,Z1083,Z1083⟩,⟨Z2027,Z6216,Z2027,Z2027⟩,⟨Z2841,(R Z7409 u123 123),Z2841,Z2841⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4843,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1160,Z5346,Z1160,Z1160⟩,⟨Z2110,Z6280,Z2110,Z2110⟩,⟨Z2965,(R Z7484 u123 123),Z2965,Z2965⟩⟩,⟨⟨Z349,Z4971,Z349,Z349⟩,⟨(R u96 Z1450 96),Z5529,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u125 Z2338 125),Z6460,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3324,(R Z7670 u122 122),Z3324,Z3324⟩⟩,⟨⟨Z647,Z5070,Z647,Z647⟩,⟨(R u32 Z1635 32),Z5712,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2484 112),Z7061,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3536⟩,⟨⟨Z936,Z5227,Z936,Z936⟩,⟨(R Z1922 u97 97),Z6106,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2769,Z7229,Z2769,Z2769⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4903,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R Z1199 u88 88),Z5368,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2189,Z6326,Z2189,Z2189⟩,⟨Z3077,(R Z7537 u123 123),Z3077,Z3077⟩⟩,⟨⟨(R Z483 u9 9),Z4992,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u125 (R u89 Z1510 89) 125),Z5562,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u112 Z2376 112),Z6574,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3388,(R Z7792 u123 123),Z3388,Z3388⟩⟩,⟨⟨(R Z693 u6 6),Z5100,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u98 Z1752 98),Z5775,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2613 113),(R Z7116 u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3644⟩,⟨⟨(R Z984 u81 81),Z5260,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 Z1962 98),Z6146,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2795,(R Z7317 u122 122),Z2795,Z2795⟩,Z3879⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4929,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R Z1329 u25 25),Z5414,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2236 u123 123),Z6370,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3158,Z7570,Z3158,Z3158⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5017,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5603,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),Z6616,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3443,Z7819,Z3443,Z3443⟩⟩,⟨⟨Z741,Z5146,Z741,Z741⟩,⟨Z1801,Z5824,Z1801,Z1801⟩,⟨Z2671,(R Z7161 u123 123),Z2671,Z2671⟩,Z3708⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5286,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z2010,Z6182,Z2010,Z2010⟩,⟨Z2829,(R Z7374 u122 122),Z2829,Z2829⟩,Z4751⟩⟩,⟨⟨⟨Z310,Z4945,Z310,Z310⟩,⟨(R u89 Z1389 89),Z5482,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2281 112),Z6416,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,(R Z7625 u123 123),Z3264,Z3264⟩⟩,⟨⟨(R u4 Z574 4),Z5044,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u32 Z1580 32),Z5679,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),(R Z6666 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3501⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5196,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1856 98),Z5861,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2720 113),Z7196,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3800⟩,⟨⟨(R Z1093 u81 81),Z5312,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u48 Z2044 48),(R Z6224 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2867,Z7427,Z2867,Z2867⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4851,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1170,Z5353,Z1170,Z1170⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6288 u123 123),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3005,Z7494,Z3005,Z3005⟩⟩,⟨⟨(R u4 Z359 4),Z4975,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u96 Z1457 96),Z5543,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2348,Z6468,Z2348,Z2348⟩,⟨Z3328,(R Z7679 u122 122),Z3328,Z3328⟩⟩,⟨⟨Z654,Z5074,Z654,Z654⟩,⟨(R u96 Z1644 96),Z5727,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2507 113),(R Z7080 u123 123),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5233,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1932,Z6114,Z1932,Z1932⟩,⟨Z2775,Z7233,Z2775,Z2775⟩,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4910,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1216 32),Z5379,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2203,Z6334,Z2203,Z2203⟩,⟨(R Z3103 u123 123),(R Z7543 u122 122),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z504,Z4996,Z504,Z504⟩,⟨(R u32 Z1520 32),Z5573,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),Z6584,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3395,Z7799,Z3395,Z3395⟩⟩,⟨⟨Z703,Z5124,Z703,Z703⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5784,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2628,Z7145,Z2628,Z2628⟩,Z3651⟩,⟨⟨Z989,Z5265,Z989,Z989⟩,⟨Z1977,Z6154,Z1977,Z1977⟩,⟨(R (R Z2808 u51 51) u53 53),Z7335,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4933,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u89 Z1336 89),Z5427,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2242,Z6376,Z2242,Z2242⟩,⟨(R Z3182 u61 61),(R Z7575 u122 122),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z546,Z5021,Z546,Z546⟩,⟨(R u96 Z1558 96),Z5624,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2429 112),(R Z6624 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,(R Z7824 u122 122),Z3454,Z3454⟩⟩,⟨⟨Z747,Z5156,Z747,Z747⟩,⟨(R Z1812 u97 97),Z5832,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2675,(R Z7168 u123 123),Z2675,Z2675⟩,Z3739⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5290,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2017,Z6198,Z2017,Z2017⟩,⟨Z2833,Z7379,Z2833,Z2833⟩,Z4757⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4949,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1411 u123 123),Z5496,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2295,Z6424,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7653,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z614,Z5055,Z614,Z614⟩,⟨(R u96 Z1600 96),Z5686,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),(R Z6684 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3517⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5201,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1873,Z5865,Z1873,Z1873⟩,⟨Z2734,(R Z7200 u123 123),Z2734,Z2734⟩,Z3818⟩,⟨⟨(R Z1116 u6 6),Z5327,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u48 Z2050 48),Z6244,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2891 u88 88),(R Z7458 u122 122),(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z4788⟩⟩⟩,⟨⟨⟨⟨(R Z139 u68 68),Z4865,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1188,Z5358,Z1188,Z1188⟩,⟨(R Z2161 u34 34),Z6300,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u57 Z3012 57),Z7504,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u70 Z383 70),Z4979,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R Z1488 u25 25) u61 61),Z5547,(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,⟨(R u48 Z2352 48),Z6478,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3337,Z7770,Z3337,Z3337⟩⟩,⟨⟨(R Z665 u73 73),Z5078,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1650 96),Z5745,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7104 u122 122),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3613⟩,⟨⟨Z970,Z5247,Z970,Z970⟩,⟨(R u98 Z1951 98),Z6122,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2780,(R Z7270 u123 123),Z2780,Z2780⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4921,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1281 89),Z5391,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2209,(R Z6342 u123 123),Z2209,Z2209⟩,⟨(R u125 Z3141 125),(R Z7550 u123 123),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5000,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1530 32),Z5580,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2390 112),(R Z6592 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3424,(R Z7806 u123 123),Z3424,Z3424⟩⟩,⟨⟨Z720,Z5137,Z720,Z720⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5792,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2648,(R Z7150 u123 123),Z2648,Z2648⟩,Z3665⟩,⟨⟨(R u4 Z1005 4),Z5269,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1993,(R Z6162 u123 123),Z1993,Z1993⟩,⟨Z2817,(R Z7340 u122 122),Z2817,Z2817⟩,Z4735⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4937,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1360,Z5454,Z1360,Z1360⟩,⟨(R u48 Z2259 48),Z6386,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3210 u122 122),(R Z7603 u123 123),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z558,Z5031,Z558,Z558⟩,⟨Z1572,Z5652,Z1572,Z1572⟩,⟨(R u112 Z2433 112),Z6640,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3462,(R Z7835 u123 123),Z3462,Z3462⟩⟩,⟨⟨Z772,Z5184,Z772,Z772⟩,⟨(R Z1817 u97 97),Z5836,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2679,(R Z7185 u122 122),Z2679,Z2679⟩,Z3760⟩,⟨⟨Z1070,Z5302,Z1070,Z1070⟩,⟨Z2022,Z6206,Z2022,Z2022⟩,⟨Z2837,(R Z7392 u122 122),Z2837,Z2837⟩,Z4763⟩⟩,⟨⟨⟨Z334,Z4956,Z334,Z334⟩,⟨(R u32 Z1420 32),Z5503,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2318 u61 61),Z6432,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7660,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z621,Z5059,Z621,Z621⟩,⟨(R u96 Z1604 96),Z5696,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2475 112),(R (R Z6702 u122 122) u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3524⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5211,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5871,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2754,Z7211,Z2754,Z2754⟩,Z3824⟩,⟨⟨Z1128,Z5336,Z1128,Z1128⟩,⟨(R u112 Z2065 112),Z6260,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7470,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z4807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4820,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1140 70),Z5342,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨Z2958,(R Z7480 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z345,Z4968,Z345,Z345⟩,⟨(R u96 Z1444 96),Z5524,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2334,(R Z6442 u123 123),Z2334,Z2334⟩,⟨Z3321,Z7667,Z3321,Z3321⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5066,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1624,Z5707,Z1624,Z1624⟩,⟨(R u112 Z2481 112),(R Z7051 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3531⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5224,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1912,(R Z5943 u122 122),Z1912,Z1912⟩,⟨(R (R Z2759 u50 50) u53 53),Z7220,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4879,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1196 u88 88),Z5364,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u98 Z2177 98),Z6318,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3056,Z7532,Z3056,Z3056⟩⟩,⟨⟨Z472,Z4988,Z472,Z472⟩,⟨(R u89 Z1504 89),Z5559,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2363 48),(R Z6488 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3359,Z7783,Z3359,Z3359⟩⟩,⟨⟨Z671,Z5087,Z671,Z671⟩,⟨(R u96 (R Z1658 u88 88) 96),Z5764,(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u113 Z2602 113),Z7112,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3619⟩,⟨⟨Z981,Z5255,Z981,Z981⟩,⟨(R u98 (R u70 Z1957 70) 98),Z6140,(R u98 (R u70 Z1957 70) 98),(R u98 (R u70 Z1957 70) 98)⟩,⟨Z2785,(R (R Z7290 u122 122) u123 123),Z2785,Z2785⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4926,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,Z5405,Z1307,Z1307⟩,⟨Z2226,Z6356,Z2226,Z2226⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7562 u123 123),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z531,Z5007,Z531,Z531⟩,⟨(R u32 Z1535 32),Z5585,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),Z6608,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,(R Z7813 u123 123),Z3433,Z3433⟩⟩,⟨⟨Z738,Z5143,Z738,Z738⟩,⟨Z1798,Z5813,Z1798,Z1798⟩,⟨Z2661,(R Z7156 u123 123),Z2661,Z2661⟩,Z3675⟩,⟨⟨(R Z1037 u88 88),Z5275,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2004,Z6176,Z2004,Z2004⟩,⟨Z2823,Z7370,Z2823,Z2823⟩,Z4743⟩⟩,⟨⟨⟨Z300,Z4942,Z300,Z300⟩,⟨Z1380,Z5473,Z1380,Z1380⟩,⟨(R u112 Z2275 112),Z6402,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u125 Z3251 125),(R Z7620 u122 122),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨(R Z564 u73 73),Z5036,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1577 32),Z5668,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),Z6658,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3496,(R (R Z7849 u122 122) u123 123),Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5193,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1846 98),Z5857,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2714 113),Z7193,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3793⟩,⟨⟨(R Z1089 u81 81),Z5307,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2028,Z6218,Z2028,Z2028⟩,⟨Z2864,Z7416,Z2864,Z2864⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4846,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1161,Z5347,Z1161,Z1161⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6282 u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u57 Z3000 57),(R (R Z7486 u122 122) u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z350,Z4972,Z350,Z350⟩,⟨(R u96 Z1451 96),Z5531,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u125 Z2340 125),Z6462,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3325,(R Z7671 u123 123),Z3325,Z3325⟩⟩,⟨⟨Z648,Z5071,Z648,Z648⟩,⟨(R u32 Z1636 32),Z5714,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2485 112),(R Z7065 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3542⟩,⟨⟨Z941,Z5229,Z941,Z941⟩,⟨(R Z1923 u97 97),Z6108,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2771,Z7230,Z2771,Z2771⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4904,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u32 Z1203 32),Z5374,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2193,Z6328,Z2193,Z2193⟩,⟨Z3078,Z7540,Z3078,Z3078⟩⟩,⟨⟨Z497,Z4993,Z497,Z497⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5563,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u112 Z2377 112),Z6576,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3392,(R (R Z7794 u122 122) u123 123),Z3392,Z3392⟩⟩,⟨⟨(R Z695 u6 6),Z5104,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u98 Z1755 98),Z5776,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2614 113),Z7139,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3645⟩,⟨⟨(R Z985 u81 81),Z5262,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u98 (R u70 Z1963 70) 98),Z6148,(R u98 (R u70 Z1963 70) 98),(R u98 (R u70 Z1963 70) 98)⟩,⟨Z2796,(R Z7318 u123 123),Z2796,Z2796⟩,Z3880⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4930,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R Z1330 u25 25),Z5416,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2237,Z6371,Z2237,Z2237⟩,⟨Z3176,Z7571,Z3176,Z3176⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5018,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5610,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2410 48),(R Z6618 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3446,(R Z7820 u122 122),Z3446,Z3446⟩⟩,⟨⟨Z742,Z5147,Z742,Z742⟩,⟨Z1808,Z5825,Z1808,Z1808⟩,⟨Z2672,(R Z7164 u122 122),Z2672,Z2672⟩,Z3710⟩,⟨⟨Z1042,Z5287,Z1042,Z1042⟩,⟨Z2014,Z6184,Z2014,Z2014⟩,⟨Z2830,(R Z7375 u123 123),Z2830,Z2830⟩,Z4752⟩⟩,⟨⟨⟨Z320,Z4946,Z320,Z320⟩,⟨(R u89 Z1397 89),Z5484,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2285 112),Z6418,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7627 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z588,Z5046,Z588,Z588⟩,⟨(R u32 Z1581 32),Z5681,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2462 48),(R Z6668 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3503⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5197,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1858 98),Z5862,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u125 (R u113 Z2724 113) 125),Z7197,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,Z3810⟩,⟨⟨(R Z1094 u81 81),Z5313,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u48 Z2045 48),(R Z6226 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2869,(R Z7431 u122 122),Z2869,Z2869⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4852,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1173,Z5355,Z1173,Z1173⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6294,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3006,(R Z7498 u122 122),Z3006,Z3006⟩⟩,⟨⟨(R u4 Z360 4),Z4976,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u96 Z1458 96),Z5544,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2349 48),Z6470,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3331,(R Z7682 u122 122),Z3331,Z3331⟩⟩,⟨⟨Z658,Z5075,Z658,Z658⟩,⟨(R u96 Z1646 96),Z5733,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2511 113),(R Z7092 u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5236,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1946 u6 6) u34 34),Z6116,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨Z2776,Z7234,Z2776,Z2776⟩,Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4911,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1218 32),Z5380,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2204,Z6336,Z2204,Z2204⟩,⟨(R Z3104 u122 122),(R Z7544 u123 123),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4997,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1521 32),Z5574,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),Z6586,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,(R Z7800 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u70 Z706 70),Z5125,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5785,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2645,Z7146,Z2645,Z2645⟩,Z3653⟩,⟨⟨(R u4 Z992 4),Z5266,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1989,Z6156,Z1989,Z1989⟩,⟨(R (R Z2810 u51 51) u53 53),Z7336,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4934,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u89 Z1338 89),Z5430,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2243 48),Z6378,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3184,(R Z7576 u123 123),Z3184,Z3184⟩⟩,⟨⟨Z547,Z5028,Z547,Z547⟩,⟨(R u96 Z1559 96),Z5636,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2430 112),Z6630,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3455,(R Z7825 u123 123),Z3455,Z3455⟩⟩,⟨⟨Z748,Z5160,Z748,Z748⟩,⟨(R Z1813 u97 97),Z5833,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2676,(R (R Z7170 u122 122) u123 123),Z2676,Z2676⟩,Z3756⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5291,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2019,Z6200,Z2019,Z2019⟩,⟨Z2834,(R Z7380 u122 122),Z2834,Z2834⟩,Z4759⟩⟩,⟨⟨⟨Z331,Z4950,Z331,Z331⟩,⟨Z1413,Z5498,Z1413,Z1413⟩,⟨Z2310,Z6426,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7655,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z616 u68 68),Z5056,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1601 96),Z5692,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2472 112),(R Z6692 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3519⟩,⟨⟨Z883,Z5202,Z883,Z883⟩,⟨(R (R Z1893 u5 5) u33 33),Z5868,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2748,Z7202,Z2748,Z2748⟩,Z3820⟩,⟨⟨(R Z1119 u6 6),Z5330,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u112 Z2058 112),Z6246,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2892 u88 88),(R Z7459 u123 123),(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z4871,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1189,Z5359,Z1189,Z1189⟩,⟨(R Z2162 u34 34),Z6302,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u57 Z3015 57),Z7505,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4981,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R (R Z1489 u25 25) u61 61),Z5548,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u48 Z2359 48),Z6480,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,(R Z7773 u122 122),Z3339,Z3339⟩⟩,⟨⟨(R Z666 u73 73),Z5080,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1651 96),Z5746,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2552 113),(R Z7105 u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨Z971,Z5250,Z971,Z971⟩,⟨Z1953,Z6124,Z1953,Z1953⟩,⟨Z2781,Z7274,Z2781,Z2781⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4922,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5393,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2210,(R Z6344 u123 123),Z2210,Z2210⟩,⟨(R u125 Z3147 125),(R Z7554 u122 122),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z512,Z5001,Z512,Z512⟩,⟨(R u32 Z1531 32),Z5581,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2401,(R Z6594 u123 123),Z2401,Z2401⟩,⟨Z3425,Z7808,Z3425,Z3425⟩⟩,⟨⟨Z724,Z5138,Z724,Z724⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5794,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7152,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3666⟩,⟨⟨Z1017,Z5270,Z1017,Z1017⟩,⟨Z1994,(R Z6164 u123 123),Z1994,Z1994⟩,⟨Z2818,(R Z7341 u123 123),Z2818,Z2818⟩,Z4736⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4938,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1368,Z5459,Z1368,Z1368⟩,⟨(R u48 Z2261 48),Z6388,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,(R Z7609 u122 122),Z3211,Z3211⟩⟩,⟨⟨(R Z559 u73 73),Z5032,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1573 32),Z5658,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),(R Z6644 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,(R Z7837 u122 122),Z3488,Z3488⟩⟩,⟨⟨Z773,Z5185,Z773,Z773⟩,⟨Z1818,Z5837,Z1818,Z1818⟩,⟨Z2680,(R Z7186 u123 123),Z2680,Z2680⟩,Z3761⟩,⟨⟨Z1071,Z5303,Z1071,Z1071⟩,⟨Z2024,Z6208,Z2024,Z2024⟩,⟨Z2838,(R Z7393 u123 123),Z2838,Z2838⟩,Z4766⟩⟩,⟨⟨⟨Z336,Z4958,Z336,Z336⟩,⟨(R u32 Z1426 32),Z5504,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u125 Z2327 125),Z6434,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3317,Z7662,Z3317,Z3317⟩⟩,⟨⟨Z622,Z5062,Z622,Z622⟩,⟨(R u96 Z1605 96),Z5697,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2476 112),(R (R Z6704 u122 122) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3525⟩,⟨⟨Z920,Z5212,Z920,Z920⟩,⟨Z1899,Z5872,Z1899,Z1899⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7212 u122 122),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3825⟩,⟨⟨(R u70 Z1129 70),Z5337,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u112 Z2067 112),Z6262,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2947 57),(R Z7471 u122 122),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4821,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R Z1143 u88 88),Z5344,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2084,Z6272,Z2084,Z2084⟩,⟨Z2959,(R Z7481 u123 123),Z2959,Z2959⟩⟩,⟨⟨Z347,Z4969,Z347,Z347⟩,⟨(R u96 Z1445 96),Z5526,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u125 Z2335 125),(R Z6444 u123 123),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3322,Z7668,Z3322,Z3322⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5067,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1627 32),Z5710,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2482 112),Z7056,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3533⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5225,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1918 u97 97),Z6102,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2763,(R Z7224 u122 122),Z2763,Z2763⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4880,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1197 u88 88),Z5366,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u98 Z2180 98),Z6320,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3068,Z7535,Z3068,Z3068⟩⟩,⟨⟨Z474,Z4989,Z474,Z474⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5560,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u48 Z2364 48),Z6570,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3384,(R Z7789 u123 123),Z3384,Z3384⟩⟩,⟨⟨Z678,Z5091,Z678,Z678⟩,⟨(R u98 Z1749 98),Z5765,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2604 113),Z7114,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩,⟨⟨Z982,Z5257,Z982,Z982⟩,⟨(R u70 Z1959 70),Z6142,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2786,(R Z7304 u122 122),Z2786,Z2786⟩,Z3877⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4927,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1327,Z5412,Z1327,Z1327⟩,⟨Z2228,Z6366,Z2228,Z2228⟩,⟨(R u125 (R Z3156 u121 121) 125),(R (R Z7564 u122 122) u123 123),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5013,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5586,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),Z6612,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3434,(R (R Z7815 u122 122) u123 123),Z3434,Z3434⟩⟩,⟨⟨Z739,Z5144,Z739,Z739⟩,⟨Z1799,Z5815,Z1799,Z1799⟩,⟨Z2664,Z7159,Z2664,Z2664⟩,Z3677⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5280,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2006,Z6178,Z2006,Z2006⟩,⟨Z2827,Z7371,Z2827,Z2827⟩,Z4745⟩⟩,⟨⟨⟨Z308,Z4943,Z308,Z308⟩,⟨(R Z1381 u25 25),Z5476,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2279 112),Z6404,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u125 Z3252 125),(R Z7621 u123 123),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z565,Z5042,Z565,Z565⟩,⟨(R u32 Z1578 32),Z5669,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2458 48),Z6660,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3498⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5194,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1847 98),Z5859,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7194,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,Z3794⟩,⟨⟨(R Z1090 u81 81),Z5308,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2029,Z6220,Z2029,Z2029⟩,⟨Z2865,(R Z7420 u122 122),Z2865,Z2865⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4848,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1164,Z5349,Z1164,Z1164⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6284 u122 122),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u57 Z3002 57),Z7489,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z351,Z4973,Z351,Z351⟩,⟨(R u96 Z1452 96),Z5537,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u125 Z2341 125),Z6464,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3326,(R Z7675 u122 122),Z3326,Z3326⟩⟩,⟨⟨Z652,Z5072,Z652,Z652⟩,⟨(R u32 Z1642 32),Z5720,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2487 112),(R Z7066 u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3564⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5230,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1924,Z6110,Z1924,Z1924⟩,⟨Z2773,Z7231,Z2773,Z2773⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4905,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u32 Z1209 32),Z5375,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2198,Z6330,Z2198,Z2198⟩,⟨(R (R Z3100 u122 122) u123 123),Z7541,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z498,Z4994,Z498,Z498⟩,⟨(R u125 Z1512 125),Z5564,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u112 Z2378 112),Z6578,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,Z7797,Z3393,Z3393⟩⟩,⟨⟨(R Z697 u6 6),Z5105,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5778,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2617 113),(R Z7142 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3647⟩,⟨⟨(R Z986 u81 81),Z5263,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u98 (R u70 Z1968 70) 98),Z6150,(R u98 (R u70 Z1968 70) 98),(R u98 (R u70 Z1968 70) 98)⟩,⟨Z2797,(R Z7330 u123 123),Z2797,Z2797⟩,Z3881⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4931,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1333,Z5417,Z1333,Z1333⟩,⟨(R Z2238 u123 123),Z6372,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3177,Z7573,Z3177,Z3177⟩⟩,⟨⟨Z543,Z5019,Z543,Z543⟩,⟨(R u96 Z1556 96),Z5611,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),(R Z6620 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3451,(R Z7821 u123 123),Z3451,Z3451⟩⟩,⟨⟨Z743,Z5152,Z743,Z743⟩,⟨Z1809,Z5826,Z1809,Z1809⟩,⟨Z2673,(R Z7165 u123 123),Z2673,Z2673⟩,Z3716⟩,⟨⟨Z1044,Z5288,Z1044,Z1044⟩,⟨Z2015,Z6186,Z2015,Z2015⟩,⟨Z2831,Z7377,Z2831,Z2831⟩,Z4753⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4947,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1398 89),Z5486,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2286 112),Z6420,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7628 u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z612 u68 68),Z5051,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u32 Z1582 32),Z5683,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2463 48),Z6676,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5198,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1869 u68 68),Z5863,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u125 (R u113 Z2725 113) 125),Z7198,(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩,Z3816⟩,⟨⟨Z1095,Z5324,Z1095,Z1095⟩,⟨(R u48 Z2047 48),(R Z6228 u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2878,(R Z7432 u123 123),Z2878,Z2878⟩,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1186,Z5356,Z1186,Z1186⟩,⟨Z2136,Z6296,Z2136,Z2136⟩,⟨Z3009,(R Z7499 u123 123),Z3009,Z3009⟩⟩,⟨⟨(R u4 Z372 4),Z4977,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1466,Z5545,Z1466,Z1466⟩,⟨(R u48 Z2350 48),Z6472,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,(R Z7683 u123 123),Z3333,Z3333⟩⟩,⟨⟨Z659,Z5076,Z659,Z659⟩,⟨(R u96 Z1647 96),Z5743,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7093 u123 123),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3591⟩,⟨⟨Z967,Z5237,Z967,Z967⟩,⟨(R Z1948 u6 6),Z6118,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2777,(R Z7236 u123 123),Z2777,Z2777⟩,Z3863⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4913,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u32 Z1219 32),Z5381,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2205,(R Z6338 u122 122),Z2205,Z2205⟩,⟨(R u125 Z3133 125),Z7548,(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4998,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1522 32),Z5576,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2388 112),Z6588,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3399,(R Z7801 u123 123),Z3399,Z3399⟩⟩,⟨⟨(R u70 Z714 70),Z5127,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1765,Z5787,Z1765,Z1765⟩,⟨Z2646,Z7147,Z2646,Z2646⟩,Z3661⟩,⟨⟨Z993,Z5267,Z993,Z993⟩,⟨Z1990,(R Z6158 u122 122),Z1990,Z1990⟩,⟨(R Z2811 u53 53),Z7337,(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z4733⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4935,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u89 Z1341 89),Z5448,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2248 48),Z6380,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 Z3192 125),Z7601,(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨Z555,Z5029,Z555,Z555⟩,⟨(R u96 Z1560 96),Z5647,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2431 112),Z6632,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,(R Z7827 u122 122),Z3456,Z3456⟩⟩,⟨⟨Z749,Z5164,Z749,Z749⟩,⟨(R Z1814 u97 97),Z5834,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2677,Z7176,Z2677,Z2677⟩,Z3758⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5293,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2020,Z6202,Z2020,Z2020⟩,⟨Z2835,(R Z7381 u123 123),Z2835,Z2835⟩,Z4760⟩⟩,⟨⟨⟨Z332,Z4951,Z332,Z332⟩,⟨(R u32 Z1414 32),Z5499,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2313,Z6428,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7657 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z617 u68 68),Z5057,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1602 96),Z5694,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2473 112),(R Z6694 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3521⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5203,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5869,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2749,Z7203,Z2749,Z2749⟩,Z3821⟩,⟨⟨(R Z1121 u6 6),Z5332,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u112 Z2061 112),Z6248,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7465 u122 122),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z4875,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1192,Z5360,Z1192,Z1192⟩,⟨(R u98 Z2164 98),Z6304,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3018,(R Z7509 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z459,Z4983,Z459,Z459⟩,⟨(R u89 Z1497 89),Z5549,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2360 48),(R Z6482 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,(R Z7774 u123 123),Z3341,Z3341⟩⟩,⟨⟨(R Z667 u73 73),Z5082,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1653 96),Z5749,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7109,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3615⟩,⟨⟨Z972,Z5252,Z972,Z972⟩,⟨(R u70 Z1954 70),Z6134,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2782,(R Z7275 u122 122),Z2782,Z2782⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4923,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5394,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2214,Z6350,Z2214,Z2214⟩,⟨(R u125 Z3151 125),(R Z7555 u123 123),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z518,Z5002,Z518,Z518⟩,⟨(R u32 Z1532 32),Z5582,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R Z6596 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3427,(R Z7809 u122 122),Z3427,Z3427⟩⟩,⟨⟨Z735,Z5139,Z735,Z735⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5801,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7153,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3668⟩,⟨⟨Z1019,Z5271,Z1019,Z1019⟩,⟨Z1996,Z6170,Z1996,Z1996⟩,⟨Z2820,Z7366,Z2820,Z2820⟩,Z4737⟩⟩,⟨⟨⟨(R u70 Z297 70),Z4939,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨Z1370,Z5466,Z1370,Z1370⟩,⟨(R u112 Z2269 112),(R Z6392 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3234 u61 61),(R Z7610 u123 123),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z560 u73 73),Z5033,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1574 32),Z5665,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),(R Z6646 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3489,(R Z7838 u123 123),Z3489,Z3489⟩⟩,⟨⟨Z774,Z5186,Z774,Z774⟩,⟨(R u4 Z1828 4),Z5847,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2708 113),Z7188,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3762⟩,⟨⟨Z1077,Z5304,Z1077,Z1077⟩,⟨Z2025,Z6210,Z2025,Z2025⟩,⟨Z2839,(R (R Z7395 u122 122) u123 123),Z2839,Z2839⟩,Z4768⟩⟩,⟨⟨⟨Z342,Z4960,Z342,Z342⟩,⟨(R u32 Z1431 32),Z5505,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2328,Z6436,Z2328,Z2328⟩,⟨Z3318,Z7663,Z3318,Z3318⟩⟩,⟨⟨Z628,Z5063,Z628,Z628⟩,⟨(R u96 Z1606 96),Z5702,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2477 112),Z7039,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3527⟩,⟨⟨Z922,Z5216,Z922,Z922⟩,⟨Z1900,Z5895,Z1900,Z1900⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7213 u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3826⟩,⟨⟨(R u70 Z1131 70),Z5338,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u112 Z2070 112),Z6264,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2950 57),(R Z7472 u123 123),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4822,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1148,Z5345,Z1148,Z1148⟩,⟨(R u57 Z2095 57),Z6276,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2962,(R Z7483 u122 122),Z2962,Z2962⟩⟩,⟨⟨Z348,Z4970,Z348,Z348⟩,⟨(R u96 Z1446 96),Z5528,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u125 Z2337 125),Z6458,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3323,Z7669,Z3323,Z3323⟩⟩,⟨⟨Z646,Z5069,Z646,Z646⟩,⟨(R u32 Z1629 32),Z5711,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),Z7060,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3534⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5226,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1920 u97 97),Z6104,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2764,(R Z7225 u123 123),Z2764,Z2764⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4900,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1198 u88 88),Z5367,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2185 u122 122),Z6322,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3075,(R Z7536 u122 122),Z3075,Z3075⟩⟩,⟨⟨Z475,Z4991,Z475,Z475⟩,⟨(R u89 Z1509 89),Z5561,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2375 112),Z6572,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3385,(R Z7791 u122 122),Z3385,Z3385⟩⟩,⟨⟨(R Z692 u6 6),Z5092,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u98 Z1750 98),Z5771,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2605 113),(R Z7115 u122 122),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3642⟩,⟨⟨(R Z983 u81 81),Z5258,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u70 Z1960 70),Z6144,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2787,Z7307,Z2787,Z2787⟩,Z3878⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4928,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1328 u25 25),Z5413,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2230,Z6368,Z2230,Z2230⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7569,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5014,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5597,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),Z6614,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,Z7818,Z3437,Z3437⟩⟩,⟨⟨Z740,Z5145,Z740,Z740⟩,⟨Z1800,Z5816,Z1800,Z1800⟩,⟨Z2670,(R Z7160 u122 122),Z2670,Z2670⟩,Z3680⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z5284,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z2009,Z6180,Z2009,Z2009⟩,⟨Z2828,Z7372,Z2828,Z2828⟩,Z4746⟩⟩,⟨⟨⟨Z309,Z4944,Z309,Z309⟩,⟨(R u89 Z1388 89),Z5480,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2280 112),Z6414,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3262 u123 123),(R Z7624 u122 122),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u4 Z567 4),Z5043,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u32 Z1579 32),Z5671,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2459 48),(R Z6664 u122 122),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5195,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1852,Z5860,Z1852,Z1852⟩,⟨(R u113 Z2719 113),Z7195,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3799⟩,⟨⟨(R Z1091 u81 81),Z5309,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u48 Z2039 48),(R Z6222 u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2866,(R Z7421 u123 123),Z2866,Z2866⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4850,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5351,Z1167,Z1167⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6286 u123 123),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u57 Z3003 57),Z7493,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z353,Z4974,Z353,Z353⟩,⟨(R u96 Z1456 96),Z5542,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2343,Z6466,Z2343,Z2343⟩,⟨Z3327,(R Z7676 u123 123),Z3327,Z3327⟩⟩,⟨⟨Z653,Z5073,Z653,Z653⟩,⟨(R u96 Z1643 96),Z5724,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2506 113),(R Z7079 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5231,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1927,Z6112,Z1927,Z1927⟩,⟨Z2774,Z7232,Z2774,Z2774⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4907,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u32 Z1215 32),Z5376,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2202,Z6332,Z2202,Z2202⟩,⟨(R (R Z3101 u122 122) u123 123),Z7542,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z501,Z4995,Z501,Z501⟩,⟨Z1519,Z5565,Z1519,Z1519⟩,⟨(R u112 Z2385 112),Z6580,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3394,Z7798,Z3394,Z3394⟩⟩,⟨⟨(R u70 Z702 70),Z5107,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5783,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R Z2626 u123 123),(R Z7143 u123 123),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3649⟩,⟨⟨(R Z988 u81 81),Z5264,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 (R u70 Z1969 70) 98),Z6152,(R u98 (R u70 Z1969 70) 98),(R u98 (R u70 Z1969 70) 98)⟩,⟨Z2807,Z7334,Z2807,Z2807⟩,Z3883⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4932,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u89 Z1335 89),Z5423,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2240 u123 123),Z6374,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3181 u61 61),Z7574,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z545,Z5020,Z545,Z545⟩,⟨(R u96 Z1557 96),Z5612,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2428 112),(R Z6622 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,Z7823,Z3452,Z3452⟩⟩,⟨⟨Z746,Z5154,Z746,Z746⟩,⟨Z1811,Z5827,Z1811,Z1811⟩,⟨Z2674,(R Z7167 u122 122),Z2674,Z2674⟩,Z3733⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5289,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2016,Z6188,Z2016,Z2016⟩,⟨Z2832,Z7378,Z2832,Z2832⟩,Z4754⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4948,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1400 89),Z5487,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2287 112),Z6422,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7630 u122 122) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z613 u68 68),Z5053,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u96 Z1599 96),Z5684,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),(R Z6680 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3506⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5199,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨(R u113 Z2726 113),(R Z7199 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3817⟩,⟨⟨Z1102,Z5325,Z1102,Z1102⟩,⟨(R u48 Z2048 48),Z6234,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2890 u88 88),Z7454,(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z4787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,Z5357,Z1187,Z1187⟩,⟨(R Z2158 u34 34),Z6298,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u57 Z3011 57),Z7503,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z377 u6 6),Z4978,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1480,Z5546,Z1480,Z1480⟩,⟨(R u48 Z2351 48),Z6476,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,(R (R Z7685 u122 122) u123 123),Z3335,Z3335⟩⟩,⟨⟨Z664,Z5077,Z664,Z664⟩,⟨(R u96 Z1648 96),Z5744,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2549 113),Z7099,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3595⟩,⟨⟨Z968,Z5242,Z968,Z968⟩,⟨(R (R Z1950 u6 6) u34 34),Z6120,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨Z2778,(R Z7269 u122 122),Z2778,Z2778⟩,Z3864⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4916,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1221 32),Z5389,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2208,(R Z6340 u122 122),Z2208,Z2208⟩,⟨(R u125 Z3140 125),(R Z7549 u122 122),(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4999,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1523 32),Z5577,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2389 112),(R Z6590 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3417,Z7804,Z3417,Z3417⟩⟩,⟨⟨(R u70 Z715 70),Z5128,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5788,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2647,(R Z7149 u122 122),Z2647,Z2647⟩,Z3663⟩,⟨⟨(R u4 Z999 4),Z5268,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1992,(R Z6160 u122 122),Z1992,Z1992⟩,⟨(R (R Z2813 u51 51) u53 53),Z7339,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4734⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4936,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R Z1359 u122 122),Z5453,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u48 Z2254 48),Z6384,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 Z3193 125),(R Z7602 u122 122),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z557,Z5030,Z557,Z557⟩,⟨(R u96 Z1561 96),Z5649,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2432 112),Z6636,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,(R Z7828 u123 123),Z3460,Z3460⟩⟩,⟨⟨Z771,Z5183,Z771,Z771⟩,⟨(R Z1815 u97 97),Z5835,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2678,Z7180,Z2678,Z2678⟩,Z3759⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5299,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2021,Z6204,Z2021,Z2021⟩,⟨Z2836,(R Z7386 u123 123),Z2836,Z2836⟩,Z4762⟩⟩,⟨⟨⟨Z333,Z4952,Z333,Z333⟩,⟨(R u32 Z1419 32),Z5501,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2316 u61 61),Z6430,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7658 u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z618,Z5058,Z618,Z618⟩,⟨(R u96 Z1603 96),Z5695,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2474 112),(R Z6696 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3522⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5205,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5870,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2750,Z7207,Z2750,Z2750⟩,Z3823⟩,⟨⟨(R u70 Z1127 70),Z5334,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u112 Z2064 112),Z6258,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7466 u123 123),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z4877,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1193,Z5362,Z1193,Z1193⟩,⟨(R u98 Z2167 98),Z6314,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3054,(R Z7510 u123 123),Z3054,Z3054⟩⟩,⟨⟨Z470,Z4984,Z470,Z470⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5551,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u48 Z2361 48),(R Z6484 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3351,(R Z7779 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R Z669 u73 73),Z5083,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1654 96),Z5752,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2555 113),Z7110,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3617⟩,⟨⟨Z979,Z5253,Z979,Z979⟩,⟨(R u98 Z1955 98),Z6136,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2783,(R Z7276 u123 123),Z2783,Z2783⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4924,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5399,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2217,Z6352,Z2217,Z2217⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z7559 u123 123),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z519,Z5004,Z519,Z519⟩,⟨(R u32 Z1533 32),Z5583,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),Z6604,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3430,(R Z7810 u123 123),Z3430,Z3430⟩⟩,⟨⟨Z736,Z5140,Z736,Z736⟩,⟨Z1796,Z5807,Z1796,Z1796⟩,⟨(R (R Z2652 u50 50) u51 51),Z7154,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3670⟩,⟨⟨Z1030,Z5272,Z1030,Z1030⟩,⟨Z1997,Z6174,Z1997,Z1997⟩,⟨Z2821,(R Z7367 u122 122),Z2821,Z2821⟩,Z4739⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4940,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1377,Z5467,Z1377,Z1377⟩,⟨(R u112 Z2273 112),(R Z6394 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3235 u61 61),(R Z7615 u122 122),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R Z561 u73 73),Z5034,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1575 32),Z5666,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R Z6648 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3491,(R (R Z7840 u122 122) u123 123),Z3491,Z3491⟩⟩,⟨⟨Z775,Z5189,Z775,Z775⟩,⟨(R Z1839 u34 34),Z5849,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7189,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,Z3763⟩,⟨⟨Z1082,Z5305,Z1082,Z1082⟩,⟨Z2026,Z6212,Z2026,Z2026⟩,⟨Z2840,(R Z7408 u122 122),Z2840,Z2840⟩,Z4770⟩⟩,⟨⟨⟨Z343,Z4966,Z343,Z343⟩,⟨(R u32 Z1432 32),Z5508,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u125 Z2329 125),(R Z6438 u122 122),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3319,(R Z7664 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z634,Z5064,Z634,Z634⟩,⟨(R u96 Z1607 96),Z5704,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),Z7041,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3528⟩,⟨⟨Z924,Z5217,Z924,Z924⟩,⟨Z1905,Z5930,Z1905,Z1905⟩,⟨(R (R Z2757 u50 50) u53 53),Z7215,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3827⟩,⟨⟨(R u70 Z1138 70),Z5339,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u112 Z2071 112),Z6266,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2952 57),(R Z7476 u122 122),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29282 ok29282)
