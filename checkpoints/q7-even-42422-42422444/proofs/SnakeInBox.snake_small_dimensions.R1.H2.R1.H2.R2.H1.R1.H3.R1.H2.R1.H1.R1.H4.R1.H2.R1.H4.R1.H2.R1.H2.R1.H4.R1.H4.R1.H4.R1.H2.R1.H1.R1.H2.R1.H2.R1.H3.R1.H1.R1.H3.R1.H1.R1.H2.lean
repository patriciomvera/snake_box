import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s16586 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 93469293232154) (lf 2113542) (lf 2113542)) (node (lf 67624059232283) (lf 884818) (lf 67624059232283) (lf 67624059232283)) (lf 68727060930605) (lf 3309947)) (node (node (lf 46731190542357) (lf 9126985736) (lf 46731190542357) (lf 46731190542357)) (lf 125358554284229) (lf 140204310192311) (lf 8043555121041219354652)) (node (node (lf 1319057) (lf 213012) (lf 1319057) (lf 1319057)) (lf 48933972254741) (lf 3318163) (lf 9371765739143089799212)) (node (node (lf 846773498580074636) (lf 671770) (lf 846773498580074636) (lf 846773498580074636)) (lf 14832738461) (lf 3547567) (lf 10805641224))) (node (node (node (lf 110512261177481) (lf 1125990077601628196) (lf 110512261177481) (lf 110512261177481)) (lf 8389107741) (lf 131957100495022) (lf 6862891436130552741904)) (node (node (lf 13745439023113) (lf 9395421196) (lf 13745439023113) (lf 13745439023113)) (lf 128656686547147) (lf 69827377979451) (lf 9371864809538799108124)) (node (node (lf 10846928735012546469894) (lf 1107996566926999572) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12618104422856315822102) (lf 3440913) (lf 9372026952319524274228)) (node (node (lf 3288719377) (lf 135250937036836) (lf 3288719377) (lf 3288719377)) (lf 778321) (lf 3490125) (lf 765700456734605324))) (node (node (node (lf 112711552966797) (lf 93469293772842) (lf 112711552966797) (lf 112711552966797)) (lf 12819325111) (lf 66528305913909) (lf 8043483061248158040088)) (node (node (lf 1286173) (lf 909805195020648462) (lf 1286173) (lf 1286173)) (lf 1695823) (lf 68727329366109) (lf 6862999530218191224862)) (node (node (lf 11879653541) (lf 13153894422) (lf 11879653541) (lf 11879653541)) (lf 14564368585) (lf 3277083) (lf 9298122885732774887482)) (node (node (lf 16308986039) (lf 9224281855247157641254) (lf 16308986039) (lf 16308986039)) (lf 2105553) (lf 3408225) (lf 10805690382))) (node (node (node (lf 927837191354318991) (lf 17248977012) (lf 927837191354318991) (lf 927837191354318991)) (lf 1548449) (lf 9150688575524852891828) (lf 6641539521041959993372)) (node (node (lf 34636696870927) (lf 107761669537806) (lf 34636696870927) (lf 34636696870927)) (lf 14027448525) (lf 2105473) (lf 8043681222930297585694)) (node (node (lf 24741897609229) (lf 90165456699418) (lf 24741897609229) (lf 24741897609229)) (lf 1126021967399051466) (lf 3260715) (lf 9298140915524447191126)) (node (node (lf 1107989974287311014) (lf 13154009156) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16712081609) (lf 3228021) (lf 17247649812)))) (node (node (node (node (lf 1543626759) (lf 111061479538714) (lf 1543626759) (lf 1543626759)) (node (lf 12685107371) (lf 16375513196) (lf 12685107371) (lf 12685107371)) (lf 1639378441600868396) (lf 3473789)) (node (node (lf 1243039680132481045) (lf 93467615510536) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 1477229061658452036) (lf 1144050111280234678) (lf 6863008536317934354460)) (node (node (lf 160532187676709) (lf 1098968476816801812) (lf 160532187676709) (lf 160532187676709)) (lf 134704738771141) (lf 3449251) (lf 9371864818334892130348)) (node (node (lf 11879702699) (lf 16778215450) (lf 11879702699) (lf 11879702699)) (lf 6376087583) (lf 3293509) (lf 141296371859464))) (node (node (node (lf 109962438246537) (lf 882796797234806822) (lf 109962438246537) (lf 109962438246537)) (lf 12685058205) (lf 1657395039200477232) (lf 7526983229984559317008)) (node (node (lf 84628054252200188107194376) (lf 747674509460684812) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 44535388921925) (lf 1702429936633724986) (lf 9150566931048665137180)) (node (node (lf 12215189671) (lf 91262015455254) (lf 12215189671) (lf 12215189671)) (lf 16510550231) (lf 3178773) (lf 9371846809433940754486)) (node (node (lf 7583703081) (lf 90167201906724) (lf 7583703081) (lf 7583703081)) (lf 1827037) (lf 3227987) (lf 88520081948684))) (node (node (node (lf 112161730035853) (lf 17248583748) (lf 112161730035853) (lf 112161730035853)) (lf 12819226783) (lf 136905641320629) (lf 7527046284777389129752)) (node (node (lf 33537051025421) (lf 78072573542414) (lf 33537051025421) (lf 33537051025421)) (lf 122609439694991) (lf 114852675792886373586534460) (lf 8043600158137004769310)) (node (node (lf 6789194545579406164104) (lf 13556596758) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 51133398278219) (lf 3490077) (lf 9298140900131284402234)) (node (node (lf 1482805) (lf 107763548586026) (lf 1482805) (lf 1482805)) (lf 1990885) (lf 3514795) (lf 1098966829294845966))) (node (node (node (lf 44531361882121) (lf 17249026170) (lf 44531361882121) (lf 44531361882121)) (lf 1450145) (lf 8121147479) (lf 7600770212876601507868)) (node (node (lf 104464343359630) (lf 134149948997646) (lf 104464343359630) (lf 104464343359630)) (lf 14027432081) (lf 1056881) (lf 8043735266125826129950)) (node (node (lf 59926403915789) (lf 91264968343578) (lf 59926403915789) (lf 59926403915789)) (lf 8389369947) (lf 3506477) (lf 9298239996915272777818)) (node (node (lf 8120639541) (lf 137452107808836) (lf 8120639541) (lf 8120639541)) (lf 136355549839560) (lf 3252619) (lf 141298250317846)))) (node (node (node (node (lf 13745036271623) (lf 137449758998554) (lf 13745036271623) (lf 13745036271623)) (node (lf 1126004373065261226) (lf 137455463252086) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 16175161519) (lf 3383707)) (node (node (lf 47830836387863) (lf 9127477256) (lf 47830836387863) (lf 47830836387863)) (lf 14564270277) (lf 13872528070710259286072) (lf 7822257242551085383708)) (node (node (lf 125355869667493) (lf 13153894420) (lf 125355869667493) (lf 125355869667493)) (lf 134155184308437) (lf 3211529) (lf 9372080991117006307372)) (node (node (lf 11745452199) (lf 765702102109732900) (lf 11745452199) (lf 11745452199)) (lf 8523604047) (lf 3457353) (lf 88520081440780))) (node (node (node (lf 24740957921293) (lf 91270270304294) (lf 24740957921293) (lf 24740957921293)) (lf 4228341815) (lf 16846332147) (lf 8043618164838932889616)) (node (node (lf 32437673631771) (lf 9395912716) (lf 32437673631771) (lf 32437673631771)) (lf 59928551661581) (lf 9372081034554964132026) (lf 9372080982320913285148)) (node (node (lf 10920724719606218145800) (lf 11006148630) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5973401625) (lf 3211543) (lf 9372026953419035902006)) (node (node (lf 11879702673) (lf 882796791933206566) (lf 11879702673) (lf 11879702673)) (lf 1826977) (lf 3391829) (lf 1157559254048997388))) (node (node (node (lf 43432789811215) (lf 1126007669787672644) (lf 43432789811215) (lf 43432789811215)) (lf 466993) (lf 139104933028021) (lf 9371864807339775852568)) (node (node (lf 85837127663781805736230924) (lf 91268994875406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5436465225) (lf 14093889002893577470014) (lf 7600896314765679738910)) (node (node (lf 163831125213227) (lf 16509747222) (lf 163831125213227) (lf 163831125213227)) (lf 67626341195803) (lf 3309861) (lf 9372026963314640552008)) (node (node (lf 12685058213) (lf 11409391658) (lf 12685058213) (lf 12685058213)) (lf 1876165) (lf 3309933) (lf 17247158292))) (node (node (node (lf 82209907429036952849072136) (lf 10805411922) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1613893) (lf 7986667575) (lf 8855148809891132719132)) (node (node (lf 999903581619609742) (lf 909805197302775822) (lf 999903581619609742) (lf 999903581619609742)) (lf 185823505580115) (lf 2105585) (lf 9298140884738121613342)) (node (node (lf 97318390292621) (lf 93463991631898) (lf 97318390292621) (lf 97318390292621)) (lf 8389369933) (lf 3359035) (lf 9372081032898448162936)) (node (node (lf 12416639145) (lf 1098986069003223108) (lf 12416639145) (lf 12416639145)) (lf 136355549610152) (lf 3424633) (lf 2105366)))) (node (node (node (node (lf 40133852274697) (lf 17248321572) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094074909) (lf 1108019656671526994) (lf 4094074909) (lf 4094074909)) (lf 17114685615) (lf 3539327)) (node (node (lf 10256632915856673923078) (lf 137448081276936) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 181424653697099) (lf 16712130745) (lf 9150422815860589019164)) (node (node (lf 3154452519) (lf 884756) (lf 3154452519) (lf 3154452519)) (lf 1761367) (lf 3326221) (lf 7822239241346715402292)) (node (node (lf 11745419407) (lf 111061680865316) (lf 11745419407) (lf 11745419407)) (lf 14967070879) (lf 3293515) (lf 141296639623180))) (node (node (node (lf 1207006483456327693) (lf 11409825834) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 4228309023) (lf 2056435) (lf 5829873772398985314328)) (node (node (lf 1270046982769180699) (lf 137448349712396) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 121509793800333) (lf 68727732084845) (lf 7527046288075924013086)) (node (node (lf 11879653543) (lf 1125991174495322134) (lf 11879653543) (lf 11879653543)) (lf 8120901705) (lf 3473689) (lf 8043708259921224646714)) (node (node (lf 12550856885) (lf 134151559610406) (lf 12550856885) (lf 12550856885)) (lf 1810593) (lf 3473751) (lf 88520215707662))) (node (node (node (lf 9961593105864873598982) (lf 1056850) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1564833) (lf 139104664461493) (lf 9372080980121890029592)) (node (node (lf 1302559) (lf 9076545759876487626766) (lf 1302559) (lf 1302559)) (lf 5436448785) (lf 17114816759) (lf 8855274911780210950174)) (node (node (lf 128654538801323) (lf 1126035154961088534) (lf 128654538801323) (lf 128654538801323)) (lf 67626072629275) (lf 3457321) (lf 9372081008709192351820)) (node (node (lf 11437512784544570728470) (lf 909820588720734250) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 15369543845) (lf 3482023) (lf 141300398063636))) (node (node (node (lf 7674638256168252850316) (lf 137449758998636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 178126521466949) (lf 140204444672183) (lf 6862945485923151052828)) (node (node (lf 270353) (lf 1098956382189486094) (lf 270353) (lf 270353)) (lf 51132995624981) (lf 3227907) (lf 9371765736944066543656)) (node (node (lf 846773498580123812) (lf 107759387836442) (lf 846773498580123812) (lf 846773498580123812)) (lf 14832853197) (lf 3440961) (lf 1157502079175065608)) (node (node (lf 12416622745) (lf 13556875338) (lf 12416622745) (lf 12416622745)) (lf 16846250187) (lf 3539321) (lf 134151224066070))))) (node (node (node (node (node (lf 1006706695) (lf 107762944606234) (lf 1006706695) (lf 1006706695)) (node (lf 67624193450011) (lf 16375513170) (lf 67624193450011) (lf 67624193450011)) (lf 62129722466349) (lf 3342715)) (node (node (lf 46732801155093) (lf 9127018504) (lf 46732801155093) (lf 46732801155093)) (lf 125358554316997) (lf 1144050661371822294) (lf 6715398554930970476572)) (node (node (lf 1351717) (lf 5503139860) (lf 1351717) (lf 1351717)) (lf 51132995510293) (lf 3326211) (lf 7527109346167288709164)) (node (node (lf 1433647) (lf 884762) (lf 1433647) (lf 1433647)) (lf 6376087639) (lf 3178821) (lf 909815644542287880))) (node (node (node (lf 110512261243017) (lf 1157562554194542628) (lf 110512261243017) (lf 110512261243017)) (lf 12685107381) (lf 139654084542638) (lf 8043483056850111528976)) (node (node (lf 31337759301653) (lf 9395453964) (lf 31337759301653) (lf 31337759301653)) (lf 128657491853515) (lf 68727731871803) (lf 8043708243428550230044)) (node (node (lf 100617059377319) (lf 7248429076) (lf 100617059377319) (lf 100617059377319)) (lf 135254830153943) (lf 3457297) (lf 9372080995515052818484)) (node (node (lf 3288702993) (lf 137449960325156) (lf 3288702993) (lf 3288702993)) (lf 761945) (lf 3457359) (lf 882794047046451212))) (node (node (node (lf 94568470151309) (lf 1157562554597195818) (lf 94568470151309) (lf 94568470151309)) (lf 12819325103) (lf 68727329169461) (lf 6862900447727854010392)) (node (node (lf 15944730714125) (lf 78072573509646) (lf 15944730714125) (lf 15944730714125)) (lf 1504253957957607438) (lf 68727329366077) (lf 7822230222052832739358)) (node (node (lf 101716168319113) (lf 107757643005974) (lf 101716168319113) (lf 101716168319113)) (lf 14564368537) (lf 3293467) (lf 9371909862027747311674)) (node (node (lf 1990839) (lf 1098969576328806438) (lf 1990839) (lf 1990839)) (lf 1712289) (lf 3440993) (lf 909815644944941070))) (node (node (node (lf 113261375897743) (lf 16510099574) (lf 113261375897743) (lf 113261375897743)) (lf 2105533) (lf 9298276040562678857908) (lf 6862900449926877265948)) (node (node (lf 52228882915343) (lf 111060204470286) (lf 52228882915343) (lf 52228882915343)) (lf 14027448521) (lf 1056895) (lf 9371864810638310735902)) (node (node (lf 59926403964965) (lf 1125990074983677978) (lf 59926403964965) (lf 59926403964965)) (lf 137453719216330) (lf 3309867) (lf 9371927891819419615318)) (node (node (lf 3825655833) (lf 13154222148) (lf 3825655833) (lf 3825655833)) (lf 16712081577) (lf 3277173) (lf 10805411860)))) (node (node (node (node (lf 2617368583) (lf 10805198874) (lf 2617368583) (lf 2617368583)) (node (lf 138001394393259) (lf 16778215532) (lf 138001394393259) (lf 138001394393259)) (lf 1639371844329504812) (lf 3506557)) (node (node (lf 1243039680132513813) (lf 107761266884616) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1477229061658451976) (lf 66528440393817) (lf 8043600157037493141532)) (node (node (lf 99517413531813) (lf 11140382740) (lf 99517413531813) (lf 99517413531813)) (lf 134705007206597) (lf 3482023) (lf 7896161321232462676012)) (node (node (lf 11879702695) (lf 91270471270436) (lf 11879702695) (lf 11879702695)) (lf 6376054863) (lf 3342661) (lf 1157559253780561928))) (node (node (node (lf 109962438312073) (lf 11141390374) (lf 109962438312073) (lf 109962438312073)) (lf 16980091061) (lf 13577380161132188794928) (lf 8043492064049366286352)) (node (node (lf 118759605141657) (lf 93467883945996) (lf 118759605141657) (lf 118759605141657)) (lf 59928551710789) (lf 140204713140459) (lf 9298140883638609985564)) (node (node (lf 12215238823) (lf 213014) (lf 12215238823) (lf 12215238823)) (lf 135254830153943) (lf 3277077) (lf 9371864823832450269238)) (node (node (lf 7583703057) (lf 1125990074984054820) (lf 7583703057) (lf 7583703057)) (lf 1827033) (lf 3277139) (lf 141296640081932))) (node (node (node (lf 918828892453732493) (lf 909834887673495620) (lf 918828892453732493) (lf 918828892453732493)) (lf 516153) (lf 139104664576213) (lf 9371765728147973521432)) (node (node (lf 51129237069837) (lf 1107963581577773070) (lf 51129237069837) (lf 51129237069837)) (lf 13893197967) (lf 1153060609606779068) (lf 9371765731446508404766)) (node (node (lf 1400875) (lf 671766) (lf 1400875) (lf 1400875)) (lf 51133398278171) (lf 3178789) (lf 9371927876426256826426)) (node (node (lf 64324987297813) (lf 882798990956462122) (lf 64324987297813) (lf 64324987297813)) (lf 1990891) (lf 3539297) (lf 1157559254183215118))) (node (node (node (lf 44533509398537) (lf 111061479604298) (lf 44533509398537) (lf 44533509398537)) (lf 2105521) (lf 66528440148023) (lf 7822131141761518780444)) (node (node (lf 122056529404046) (lf 135249460641806) (lf 122056529404046) (lf 122056529404046)) (lf 14027399313) (lf 2105599) (lf 8043744273325080887326)) (node (node (lf 59927477723149) (lf 1107976775717404698) (lf 59927477723149) (lf 59927477723149)) (lf 6241869853) (lf 3391797) (lf 9372026973210245202010)) (node (node (lf 3825541145) (lf 909834882371895364) (lf 3825541145) (lf 3825541145)) (lf 136355549839528) (lf 3277175) (lf 93469293232150)))) (node (node (node (node (lf 22541666164743) (lf 141304022384666) (lf 22541666164743) (lf 22541666164743)) (node (lf 4094124085) (lf 111057922834506) (lf 4094124085) (lf 4094124085)) (lf 17114734799) (lf 3441023)) (node (node (lf 47830433718279) (lf 9127690248) (lf 47830433718279) (lf 47830433718279)) (lf 13490495625) (lf 13872528070710125068344) (lf 7896044218846057807900)) (node (node (lf 125356406538405) (lf 107757643005972) (lf 125356406538405) (lf 125356406538405)) (lf 134154915848388) (lf 3178765) (lf 8043618181331607306286)) (node (node (lf 105015105904783) (lf 107763145932836) (lf 105015105904783) (lf 105015105904783)) (lf 6375989279) (lf 3162443) (lf 141296639574028))) (node (node (node (lf 42333143965709) (lf 91270270517286) (lf 42333143965709) (lf 42333143965709)) (lf 4228341807) (lf 2007283) (lf 9371864802941729341456)) (node (node (lf 50029859676187) (lf 9396125708) (lf 50029859676187) (lf 50029859676187)) (lf 100344237589254090412032012) (lf 9298289549712696230074) (lf 6862945487022662680606)) (node (node (lf 10920724719606218129416) (lf 882796790993436694) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5973385289) (lf 3277079) (lf 9372062982216054931510)) (node (node (lf 11879686313) (lf 111061815083046) (lf 11879686313) (lf 11879686313)) (lf 1810649) (lf 3539285) (lf 1125988426924900364))) (node (node (node (lf 43433863553039) (lf 17248632906) (lf 43433863553039) (lf 43433863553039)) (lf 96718788214909369626001440) (lf 136905641205941) (lf 7896134288639582126104)) (node (node (lf 120957017759884) (lf 7453232281387094294542) (lf 120957017759884) (lf 120957017759884)) (lf 7583965263) (lf 115457138711704186634616894) (lf 7822257243650597011486)) (node (node (lf 163831125229611) (lf 16778215446) (lf 163831125229611) (lf 163831125229611)) (lf 67626072694859) (lf 3326245) (lf 9371900864724097204300)) (node (node (lf 16443154597) (lf 134151828045866) (lf 16443154597) (lf 16443154597)) (lf 1876133) (lf 3285391) (lf 10804740116))) (node (node (node (lf 82209907429036952849055752) (lf 137449758998610) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 46734412161093) (lf 13798732086666477617206) (lf 9150296715071022415900)) (node (node (lf 1318945) (lf 9002920913168100835342) (lf 1318945) (lf 1318945)) (lf 185823505596499) (lf 3162371) (lf 9371927861033094037534)) (node (node (lf 103915460059301) (lf 13153894426) (lf 103915460059301) (lf 103915460059301)) (lf 6241755165) (lf 3350935) (lf 88520216551438)) (node (node (lf 12416639129) (lf 1126007667170099268) (lf 12416639129) (lf 12416639129)) (lf 2056427) (lf 3449251) (lf 10805198870)))) (node (node (node (node (lf 9740061028098951421958) (lf 909817295487451172) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 8389107765) (lf 17114456239) (lf 6346364587667236257808)) (node (node (lf 10256777044238889312262) (lf 78074720927756) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 181425459003467) (lf 9445854497302812229816) (lf 9297996768450533867548)) (node (node (lf 2751782919) (lf 16375513108) (lf 2751782919) (lf 2751782919)) (lf 65426781003799) (lf 3211535) (lf 9371765743541136310324)) (node (node (lf 12819226767) (lf 11006525476) (lf 12819226767) (lf 12819226767)) (lf 14966972575) (lf 3342667) (lf 738678858970333196))) (node (node (node (lf 1207006484530069517) (lf 17248370730) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4228243487) (lf 2007157) (lf 6346382606463792283672)) (node (node (lf 1270064574955225115) (lf 9529622542) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 990906280989769924) (lf 68727732084829) (lf 8043555122140730982430)) (node (node (lf 12416524455) (lf 882798990016725014) (lf 12416524455) (lf 12416524455)) (lf 5973286937) (lf 3490073) (lf 7896161328929044070458)) (node (node (lf 1499317) (lf 135251071254566) (lf 1499317) (lf 1499317)) (lf 1777873) (lf 3539287) (lf 738678859104550926))) (node (node (node (lf 95668115996815) (lf 2105426) (lf 95668115996815) (lf 95668115996815)) (lf 2105535) (lf 139104664330421) (lf 6198817663272125448220)) (node (node (lf 17044242358287) (lf 9224119712466432475150) (lf 17044242358287) (lf 17044242358287)) (lf 7583965257) (lf 17114783967) (lf 9150422816960100646942)) (node (node (lf 128655344107691) (lf 882795691481792538) (lf 128655344107691) (lf 128655344107691)) (lf 138003676356811) (lf 3506473) (lf 9371909876321398472788)) (node (node (lf 16577405111) (lf 93465736790058) (lf 16577405111) (lf 16577405111)) (lf 974887) (lf 3506545) (lf 1318932))) (node (node (node (lf 7674638256168252850312) (lf 141304022384748) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 117111747322053) (lf 136905775308983) (lf 8043537106642709839900)) (node (node (lf 1319071) (lf 1125977980356362254) (lf 1319071) (lf 1319071)) (lf 64327135158341) (lf 3252619) (lf 8043618178033072422952)) (node (node (lf 792728653582860428) (lf 1098986069003108378) (lf 792728653582860428) (lf 792728653582860428)) (lf 16980353243) (lf 3473729) (lf 88519813005320)) (node (node (lf 16711622837) (lf 134153975529546) (lf 16711622837) (lf 16711622837)) (lf 16846250155) (lf 3187075) (lf 141303753916438))))) (node (node (node (node (node (lf 1543577607) (lf 1318938) (lf 1543577607) (lf 1543577607)) (node (lf 67623924883483) (lf 16509747282) (lf 67623924883483) (lf 67623924883483)) (lf 68726792233005) (lf 3391869)) (node (node (lf 46732801187861) (lf 90169080578056) (lf 46732801187861) (lf 46732801187861)) (lf 1646665) (lf 1144050661371822262) (lf 6862972507520915324956)) (node (node (lf 160531650773029) (lf 882795691481792532) (lf 160531650773029) (lf 160531650773029)) (lf 64327135043605) (lf 3350935) (lf 8043618180232095678508)) (node (node (lf 34637770743847) (lf 16375513114) (lf 34637770743847) (lf 34637770743847)) (lf 6376087631) (lf 3227973) (lf 88519813513224))) (node (node (node (lf 92369178460297) (lf 765703206922960934) (lf 92369178460297) (lf 92369178460297)) (lf 12685107373) (lf 139653681889454) (lf 6346391609265000529936)) (node (node (lf 84628054252200188107210772) (lf 90169349013516) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 128657491869899) (lf 69827243499579) (lf 8043744272225569259548)) (node (node (lf 100067236446375) (lf 135247849734164) (lf 100067236446375) (lf 100067236446375)) (lf 14899937495) (lf 3490065) (lf 7822257256844736544822)) (node (node (lf 7583703085) (lf 909817290185850916) (lf 7583703085) (lf 7583703085)) (lf 1056857) (lf 3539279) (lf 10805673996))) (node (node (node (lf 112160656195725) (lf 13153894433) (lf 112160656195725) (lf 112160656195725)) (lf 12819325087) (lf 1675405039931916340) (lf 7895918115857467949080)) (node (node (lf 33537051025429) (lf 1107963581577740302) (lf 33537051025429) (lf 33537051025429)) (lf 114912858300559) (lf 114852675792889672658288700) (lf 8043591150937750011934)) (node (node (lf 12416524453) (lf 107759387836438) (lf 12416524453) (lf 12416524453)) (lf 16711885001) (lf 3391773) (lf 8855419042361449857082)) (node (node (lf 1990843) (lf 1125991174495682598) (lf 1990843) (lf 1990843)) (lf 9445732885817342951584) (lf 3473761) (lf 88520216166414))) (node (node (node (lf 1187857) (lf 17248993398) (lf 1187857) (lf 1187857)) (lf 1515681) (lf 2023543) (lf 7379409283991684235292)) (node (node (lf 52231030431771) (lf 9530130446) (lf 52231030431771) (lf 52231030431771)) (lf 14027432137) (lf 1056893) (lf 8043708244528061857822)) (node (node (lf 59927477723179) (lf 11140382746) (lf 59927477723179) (lf 59927477723179)) (lf 137453853434058) (lf 3326251) (lf 9372026971011221946454)) (node (node (lf 3825639465) (lf 134153572876356) (lf 3825639465) (lf 3825639465)) (lf 16174882985) (lf 3309941) (lf 17247862804)))) (node (node (node (node (lf 2617434119) (lf 17247649818) (lf 2617434119) (lf 2617434119)) (node (lf 12819325099) (lf 135256305746036) (lf 12819325099) (lf 12819325099)) (lf 1639378441399271468) (lf 3539325)) (node (node (lf 17044108140551) (lf 9002893888271801679880) (lf 17044108140551) (lf 17044108140551)) (lf 12101460473106039078920) (lf 66528440393785) (lf 9371765730346996776988)) (node (node (lf 125905692598437) (lf 91264968343572) (lf 125905692598437) (lf 125905692598437)) (lf 1098999269854716100) (lf 3514795) (lf 9372026947921477763116)) (node (node (lf 11879702671) (lf 747687703600218148) (lf 11879702671) (lf 11879702671)) (lf 8523604055) (lf 3375433) (lf 1125988426656464904))) (node (node (node (lf 900812294652559497) (lf 17248337958) (lf 900812294652559497) (lf 900812294652559497)) (lf 12684992669) (lf 1974449) (lf 8043555114444149587984)) (node (node (lf 972878685320454280) (lf 107761535320076) (lf 972878685320454280) (lf 972878685320454280)) (lf 42336231399437) (lf 9372081034555501134042) (lf 9371927859933582409756)) (node (node (lf 1384489) (lf 135247849275414) (lf 1384489) (lf 1384489)) (lf 16510599383) (lf 3293461) (lf 7896161326730020814902)) (node (node (lf 11879702701) (lf 93469628776486) (lf 11879702701) (lf 11879702701)) (lf 1827025) (lf 3293523) (lf 88520082161676))) (node (node (node (lf 1171471) (lf 107762944933956) (lf 1171471) (lf 1171471)) (lf 516145) (lf 139104664576181) (lf 8043618169236979400728)) (node (node (lf 85837127663781805736280084) (lf 90169483231246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 999913480378728590) (lf 1153060609204125884) (lf 7379535385880762466334)) (node (node (lf 1342104577880981547) (lf 884758) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 67626206978075) (lf 3227941) (lf 9372026955618059157562)) (node (node (lf 93091568025198314593222676) (lf 111062083518506) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16242262244) (lf 3178861) (lf 1107974028549603342))) (node (node (node (lf 82209907356971112272592904) (lf 111061479817290) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 2105505) (lf 8523800663) (lf 7895918118056491204636)) (node (node (lf 122058542678175) (lf 137448483930126) (lf 122058542678175) (lf 122058542678175)) (lf 50033618231379) (lf 2105597) (lf 8855419026968287068190)) (node (node (lf 90673421238059478307602444) (lf 1125991174495322138) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8389369941) (lf 3424565) (lf 9372063014101892137072)) (node (node (lf 8120639529) (lf 9224281871739832057924) (lf 8120639529) (lf 8120639529)) (lf 131956697792680) (lf 3375481) (lf 107762944606230)))) (node (node (node (node (lf 40133852209159) (lf 765702107411333156) (lf 40133852209159) (lf 40133852209159)) (node (lf 4094124061) (lf 9076897073632771997770) (lf 4094124061) (lf 4094124061)) (lf 17114734767) (lf 3473791)) (node (node (lf 47832447000599) (lf 134149546344456) (lf 47832447000599) (lf 47832447000599)) (lf 972891882211803272) (lf 16712130805) (lf 8043618171436002656284)) (node (node (lf 125356406571173) (lf 13556596756) (lf 125356406571173) (lf 125356406571173)) (lf 134155184283844) (lf 3244301) (lf 9297996778346138517550)) (node (node (lf 12819226795) (lf 882795692421578788) (lf 12819226795) (lf 12819226795)) (lf 8523603999) (lf 3244363) (lf 141296639590412))) (node (node (node (lf 42334217707533) (lf 1125991177113255974) (lf 42334217707533) (lf 42334217707533)) (lf 4228341791) (lf 16846348531) (lf 9372026932528314974224)) (node (node (lf 50031738724379) (lf 134149814779916) (lf 50031738724379) (lf 50031738724379)) (lf 100344827939109294114897932) (lf 9372076526007534436538) (lf 8043537107742221467678)) (node (node (lf 92919941079177) (lf 11140382742) (lf 92919941079177) (lf 92919941079177)) (lf 8120901717) (lf 3408153) (lf 9372080996614564446262)) (node (node (lf 11879686289) (lf 11140743206) (lf 11879686289) (lf 11879686289)) (lf 1810641) (lf 3359063) (lf 1157562552583929868))) (node (node (node (lf 43433863667727) (lf 671777) (lf 43433863667727) (lf 43433863667727)) (lf 1564861) (lf 136905641074869) (lf 8043744270026546003992)) (node (node (lf 120958896832669) (lf 747675610717143054) (lf 120958896832669) (lf 120958896832669)) (lf 5436465169) (lf 14093889002893577273406) (lf 7896044219945569435678)) (node (node (lf 102816082665643) (lf 135247849734166) (lf 102816082665643) (lf 102816082665643)) (lf 50033349713947) (lf 3309863) (lf 9372026965513663807564)) (node (node (lf 1098981675520925860) (lf 135251339690026) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16443547845) (lf 3408241) (lf 90170758299668))) (node (node (node (lf 79724190736521) (lf 134151224066156) (lf 79724190736521) (lf 79724190736521)) (lf 178125984563269) (lf 140204444672243) (lf 9297870667660967264284)) (node (node (lf 270365) (lf 78072574001166) (lf 270365) (lf 270365)) (lf 1744981) (lf 3187075) (lf 9372026940224896368670)) (node (node (lf 95119232770189) (lf 909834881834975258) (lf 95119232770189) (lf 95119232770189)) (lf 8389369885) (lf 3375425) (lf 93469293944874)) (node (node (lf 16711622839) (lf 9224480030123436720196) (lf 16711622839) (lf 16711622839)) (lf 1925323) (lf 3473785) (lf 10805411862)))) (node (node (node (node (lf 9740205143287027277830) (lf 90170758676516) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 4094009373) (lf 139654084772046) (lf 7895891089861657165840)) (node (node (lf 10256777044239291965446) (lf 9395404812) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 181425459019851) (lf 2056315) (lf 9371783744745506291740)) (node (node (lf 3691372583) (lf 16509747220) (lf 3691372583) (lf 3691372583)) (lf 12618104422856315822162) (lf 3244303) (lf 8043618184630142189620)) (node (node (lf 7010555477762724118670) (lf 11006738468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 17114587295) (lf 3391821) (lf 747686058225090572))) (node (node (node (lf 1207006484530167821) (lf 909820594022334506) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 8523341871) (lf 68727597867093) (lf 6862891440528599253016)) (node (node (lf 1270064576834273307) (lf 909805195020632078) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 990906280989769868) (lf 68727732019293) (lf 6862972508620426952734)) (node (node (lf 11342766217) (lf 11408850966) (lf 11342766217) (lf 11342766217)) (lf 8120901657) (lf 3522841) (lf 8043735281518988918842)) (node (node (lf 1990837) (lf 137450094542886) (lf 1990837) (lf 1990837)) (lf 2105561) (lf 3318163) (lf 765700456868823054))) (node (node (node (lf 113260302041231) (lf 1319020) (lf 113260302041231) (lf 113260302041231)) (lf 1548473) (lf 9298276040563618513108) (lf 6346391615862070296604)) (node (node (lf 34636696870935) (lf 93468018163726) (lf 34636696870935) (lf 34636696870935)) (lf 5436416017) (lf 17114587327) (lf 9297996769550045495326)) (node (node (lf 128655344124075) (lf 11006148634) (lf 128655344124075) (lf 128655344124075)) (lf 122060556427466) (lf 3162411) (lf 9372026969911710318676)) (node (node (lf 12819292327) (lf 1125993373518938154) (lf 12819292327) (lf 12819292327)) (lf 16711983273) (lf 3539313) (lf 111061479538708))) (node (node (node (lf 7674638256168252833928) (lf 78074452492296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 125907840344261) (lf 140204310421687) (lf 7527046286976412385308)) (node (node (lf 1319069) (lf 180244) (lf 1319069) (lf 1319069)) (lf 46734814781461) (lf 3260675) (lf 9372026945722454507560)) (node (node (lf 846773498580123788) (lf 1126007667169984538) (lf 846773498580123788) (lf 846773498580123788)) (lf 14832804045) (lf 3506497) (lf 141296371138568)) (node (node (lf 12416524441) (lf 135253487173706) (lf 12416524441) (lf 12416524441)) (lf 15772246187) (lf 3219847) (lf 137449758998550))))) (node (node (node (node (node (lf 2617319431) (lf 2105370) (lf 2617319431) (lf 2617319431)) (node (lf 11585104751533025091626) (lf 16778215506) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1639378441600868428) (lf 3416479)) (node (node (lf 1243039678521868309) (lf 91268592222216) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 44535120437257) (lf 1117028513516011702) (lf 8043564128240474112028)) (node (node (lf 160532187643941) (lf 11006148628) (lf 160532187643941) (lf 160532187643941)) (lf 102762974726248130400518164) (lf 3416479) (lf 7822338316140471222316)) (node (node (lf 25841409253391) (lf 16509747226) (lf 25841409253391) (lf 25841409253391)) (lf 8523604059) (lf 3260741) (lf 88519813726216))) (node (node (node (lf 109961364504713) (lf 1157518573862993958) (lf 109961364504713) (lf 109961364504713)) (lf 12685058221) (lf 1974385) (lf 6862900443329807499280)) (node (node (lf 84628054252200188107210760) (lf 91268860657676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1679437) (lf 1702428837122097210) (lf 8855419025868775440412)) (node (node (lf 11678318759) (lf 137447141425172) (lf 11678318759) (lf 11678318759)) (lf 135254830153943) (lf 3522833) (lf 8043618185729653817398)) (node (node (lf 3288670225) (lf 9224281854147646013476) (lf 3288670225) (lf 3288670225)) (lf 106390194915959185433296928) (lf 3162451) (lf 909815644810723340))) (node (node (node (lf 112161729937549) (lf 13154656324) (lf 112161729937549) (lf 112161729937549)) (lf 12819292319) (lf 1675407238955171892) (lf 8043492068447412797464)) (node (node (lf 51129237069845) (lf 9529671694) (lf 51129237069845) (lf 51129237069845)) (lf 14966972619) (lf 114852675792889672121417788) (lf 6863008537417445982238)) (node (node (lf 11342749833) (lf 1098986069003108374) (lf 11342749833) (lf 11342749833)) (lf 1794139) (lf 3440925) (lf 9150566947541339553850)) (node (node (lf 133053390700724) (lf 9224480013630762303526) (lf 133053390700724) (lf 133053390700724)) (lf 1925349) (lf 3490145) (lf 88520216379406))) (node (node (node (lf 9346855575561) (lf 16778535034) (lf 9346855575561) (lf 9346855575561)) (lf 2105529) (lf 8523817079) (lf 7526983236581629083676)) (node (node (lf 34636696838159) (lf 9530343438) (lf 34636696838159) (lf 34636696838159)) (lf 16174948557) (lf 1056889) (lf 7896161313535881281566)) (node (node (lf 59926403964941) (lf 909818389160312858) (lf 59926403964941) (lf 59926403964941)) (lf 6241869909) (lf 3391789) (lf 9372081014206750490710)) (node (node (lf 3825639449) (lf 135253084520516) (lf 3825639449) (lf 3825639449)) (lf 16711753897) (lf 3342709) (lf 141303619682324)))) (node (node (node (node (lf 1122313) (lf 17247862810) (lf 1122313) (lf 1122313)) (node (lf 16845856939) (lf 137455329034356) (lf 16845856939) (lf 16845856939)) (lf 17114734827) (lf 3359103)) (node (node (lf 30238650343447) (lf 111059801817096) (lf 30238650343447) (lf 30238650343447)) (lf 14027399365) (lf 113643749955258445950812216) (lf 7600896313666168111132)) (node (node (lf 125906229502117) (lf 11408850964) (lf 125906229502117) (lf 125906229502117)) (lf 120960776315076) (lf 3547567) (lf 9372062976718496792620)) (node (node (lf 96218744414351) (lf 93469494558756) (lf 96218744414351) (lf 96218744414351)) (lf 6376054815) (lf 3424585) (lf 725157614727577612))) (node (node (node (lf 1155085) (lf 909818394999078950) (lf 1155085) (lf 1155085)) (lf 16980091053) (lf 16577896691) (lf 9371765723749927010320)) (node (node (lf 972878685320454280) (lf 111060070252556) (lf 972878685320454280) (lf 972878685320454280)) (lf 59928551710733) (lf 9372081034555501134010) (lf 9372026939125384740892)) (node (node (lf 22542605918217) (lf 137447140966422) (lf 22542605918217) (lf 22542605918217)) (lf 5973401673) (lf 3326229) (lf 9371900852629469298742)) (node (node (lf 11879702697) (lf 107763280150566) (lf 11879702697) (lf 11879702697)) (lf 2105567) (lf 3342675) (lf 141296640294924))) (node (node (node (lf 25840603766799) (lf 141300398391364) (lf 25840603766799) (lf 25840603766799)) (lf 499761) (lf 139104933028053) (lf 8043699234030272217112)) (node (node (lf 85837127663781805736280076) (lf 6272640660667535507470) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5436465229) (lf 2089087) (lf 7527109338470707314718)) (node (node (lf 163830319906859) (lf 16375513110) (lf 163830319906859) (lf 163830319906859)) (lf 52232909905947) (lf 3260709) (lf 9371864833728054919240)) (node (node (lf 12416622757) (lf 11409178666) (lf 12416622757) (lf 12416622757)) (lf 2007269) (lf 3244397) (lf 1125988427059118094))) (node (node (node (lf 82209907429036952849072140) (lf 1126010968322555978) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 9445588753034933305504) (lf 8523800631) (lf 8043492070646436053020)) (node (node (lf 999903581619609742) (lf 909805195557945358) (lf 999903581619609742) (lf 999903581619609742)) (lf 185823237144659) (lf 2105593) (lf 9150566932148176764958)) (node (node (lf 97318390292645) (lf 11408850970) (lf 97318390292645) (lf 97318390292645)) (lf 6241820701) (lf 3359031) (lf 9372081028500401651824)) (node (node (lf 8120639513) (lf 107759387951172) (lf 8120639513) (lf 8120639513)) (lf 136354744303784) (lf 3408249) (lf 1318934)))) (node (node (node (node (lf 22541666230281) (lf 11007172644) (lf 22541666230281) (lf 22541666230281)) (node (lf 8389107771) (lf 9224480033421971603530) (lf 8389107771) (lf 8389107771)) (lf 16174932143) (lf 3506559)) (node (node (lf 47832447049751) (lf 135249057988616) (lf 47832447049751) (lf 47832447049751)) (lf 1663051) (lf 16712130777) (lf 8855274910680699322396)) (node (node (lf 1368103) (lf 671764) (lf 1368103) (lf 1368103)) (lf 1098999269854716100) (lf 3293453) (lf 9371783754641110941742)) (node (node (lf 11745452175) (lf 9002893903664964468772) (lf 11745452175) (lf 11745452175)) (lf 14967070927) (lf 3260747) (lf 88520081489932))) (node (node (node (lf 42334217805837) (lf 882798996258062378) (lf 42334217805837) (lf 42334217805837)) (lf 8523341883) (lf 2023667) (lf 9372080975723843518480)) (node (node (lf 50031738740763) (lf 135249326424076) (lf 50031738740763) (lf 50031738740763)) (lf 112713566560397) (lf 2072701) (lf 6862963501421172195358)) (node (node (lf 11342766245) (lf 1107976775717404694) (lf 11342766245) (lf 11342766245)) (lf 5973385241) (lf 3424537) (lf 8043681238323460374586)) (node (node (lf 11879653521) (lf 11140956198) (lf 11879653521) (lf 11879653521)) (lf 2105565) (lf 3424599) (lf 88520215658510))) (node (node (node (lf 9961448981879765196806) (lf 1318994) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 1564857) (lf 139104664461525) (lf 9372026936926361485336)) (node (node (lf 990895282853224588) (lf 9002758783581515202574) (lf 990895282853224588) (lf 990895282853224588)) (lf 7583965261) (lf 14093889002893308837950) (lf 8043618172535514284062)) (node (node (lf 102266259734699) (lf 1108019656671526934) (lf 102266259734699) (lf 102266259734699)) (lf 67626072694811) (lf 3424553) (lf 9372062994310682837068)) (node (node (lf 1499191) (lf 137450362978346) (lf 1499191) (lf 1499191)) (lf 16443547813) (lf 3457393) (lf 93469293232148))) (node (node (node (lf 97316511015049) (lf 141303619682412) (lf 97316511015049) (lf 97316511015049)) (lf 178126521434181) (lf 140204444672215) (lf 9371657643955939688476)) (node (node (lf 270361) (lf 1125977980356149262) (lf 270361) (lf 270361)) (lf 48933972369429) (lf 3195139) (lf 9372080983420424912926)) (node (node (lf 103915460059277) (lf 107757643005978) (lf 103915460059277) (lf 103915460059277)) (lf 14832853205) (lf 3408193) (lf 137449759055994)) (node (node (lf 12416622761) (lf 13556662346) (lf 12416622761) (lf 12416622761)) (lf 1925291) (lf 3506553) (lf 17247862806)))) (node (node (node (node (lf 9740205152083657170950) (lf 141298250907684) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8389107757) (lf 139654084772014) (lf 5829873768000938803216)) (node (node (lf 1253401) (lf 76971317035020) (lf 1253401) (lf 1253401)) (lf 120410416455883) (lf 69827377979483) (lf 8043681221830785957916)) (node (node (lf 3154436103) (lf 16778215444) (lf 3154436103) (lf 3154436103)) (lf 103367511432038939215151126) (lf 3408145) (lf 9371864822732938641460)) (node (node (lf 3288719401) (lf 134151425392676) (lf 3288719401) (lf 3288719401)) (lf 778329) (lf 3457357) (lf 1157516373094875148))) (node (node (node (lf 112711552868493) (lf 93469293559850) (lf 112711552868493) (lf 112711552868493)) (lf 8523341855) (lf 68727597867061) (lf 7526974227183351070744)) (node (node (lf 1270064576834289691) (lf 9529638926) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 990906280989720716) (lf 68727732019261) (lf 8043564129339985739806)) (node (node (lf 97318121808009) (lf 93463991631894) (lf 97318121808009) (lf 97318121808009)) (lf 14564384969) (lf 3244315) (lf 8043744288718243676218)) (node (node (lf 1532087) (lf 909818389697478694) (lf 1532087) (lf 1532087)) (lf 1777825) (lf 3375457) (lf 882794047180668942))) (node (node (node (lf 113261375783055) (lf 2105452) (lf 113261375783055) (lf 113261375783055)) (lf 1548465) (lf 9298276040563618513076) (lf 6420178592157042720796)) (node (node (lf 52228882915351) (lf 9002776797980024717326) (lf 52228882915351) (lf 52228882915351)) (lf 7583965201) (lf 9445881521099733975230) (lf 9371783745845017919518)) (node (node (lf 1417261) (lf 909817289648668698) (lf 1417261) (lf 1417261)) (lf 137453853442267) (lf 3244331) (lf 9372081013107238862932)) (node (node (lf 16577388711) (lf 111063828348996) (lf 16577388711) (lf 16577388711)) (lf 15369576617) (lf 3178869) (lf 10805198868))) (node (node (node (lf 29139004497941) (lf 9126969352) (lf 29139004497941) (lf 29139004497941)) (lf 125358017413317) (lf 135805995245751) (lf 7822194192156302082076)) (node (node (lf 1319065) (lf 135247849242644) (lf 1319065) (lf 1319065)) (lf 64327135158293) (lf 3293443) (lf 7822230229749414133804)) (node (node (lf 846771849111306380) (lf 13556596762) (lf 846771849111306380) (lf 846771849111306380)) (lf 16980353237) (lf 3522881) (lf 765700456466169864)) (node (node (lf 1531963) (lf 137452510462026) (lf 1531963) (lf 1531963)) (lf 68727060930637) (lf 3244411) (lf 141298250317850))))))
set_option maxRecDepth 524288 in
private def p16586 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x94c02680e701e21b8a346c3f71435192e1e0826d04d6008403e446389d60f4c27784f1076e09b413180d70d42118c1f54607815e1942231c4eb0c0e1c7c276875909e21d541e0826d04d6042c0a3870900fa118c319462f87a613c4277813707d5181e27784eb0eae13b43ac843f0c0e28ac43b46079456098c13584eb09e21d54276875908021c240be84ef0eae10fc3d883d309e213bc27583c104da09ac1f5814700fa1e2c31980670f960fdc0cb841e821f043c1f545d784ea2a3c082459f89de13ac3ab84ed0eb2099c131843b087e075438f45918a8a181c29a45098a16175a231c0c102be1004018804b0f5d0dc627884ef07d6008c1f4436d89e213bc1f442e58bea17642c842d7886e1212077c10303a901060778041056b0ef41db831084e7051c08840ef89e213bc0778272849f0ef4136826701550106077882109da13ac39a84ef0e661cbc21e84f10e6203bc39483c1076e099c131824f0e560afc017829510ee1004380803f008218bc346850903da07a41b686f8852b13c42778273879e0fa2127c3ff04e6213a077c29504e213ac278873101de1cac16b84ed0e6a0ffc1b884ef0e661384133826305ca00bc15a859d0b3e141c28585d50c1210ac12781a50352132438086f9087610fc1b6c71b02160752172c4eb01de1cac231800f078209b4135807d154618ba14ac463001e0ef41e0829481df13c427783bd076e03bc172827b07d60f3c18b42e589d613c439880ef0df2118c00784ed0e6a0ef4136826705ca10043808a950c5e005c54f42e589da13ac39a84ef0e661cbc21e8877079e192a077c0ef06da21dc1ef82e50c9713bc276843308b90b96231800f077a0b921b6c4eb09de1ccc2768735077a0edc21d843d0e5e09ec18b40ef88c6003c27584f10e6213b439a83c1077a0edc2008aa50e022a54317836d057e00bc020868d0a121cbc3258aa701dd192e231800f09d613bc39983bd04da099c19e8a9e81df13b4275873504420dd4278873105be06ac07c84ef0e66138413680ee8a1313b4275873504420dd4278873105be06ac07c84ef0e661384136843d066a03be24985ef0be2141c28485450a42170c067806f074e038c02680ef0d950db627584f10e6213b439a84010e022a94231800f09de1ccc27083bd076e09b4133826304e209ec397843d066a0db424985ef0a0e16c418380af0c96020454d4aa389d613c439884ed0e6a0ffc3d78033151a1a32231c3bd076e2a942318aa3061d2a9627584ef0e660ef4136826703de2aac54fc0af0c95118e27584ef0e661cbc19a84ed0e6a10f4278873110be0ffc39584010e0213841358263092617c42848521154a2a543c5862f079e06ac2318a9f0302042c1f54aa589d613bc399872f066a13b439a843d09c2124c2f885090a4213c4398885f07fe1cac200870107820edc5528a9f05260afa54fc02f007e18bc07c8a9e955707b40f786f90046192a554c493154f10ec18b4aa5835206ac37c80210c5d2a8e27584f10e6213b439a827b0e560ffc1498788954306ac54fc2df00e52a7610d84c895371a3402080d6953317bc54bc6070c092a561e0826d04d600fc03e4a91952209e2549c4ef09e20faa548c58b0aa60422547c5510b1316f42c4453d8a1e14f2546c3b704da098c06b4a8b87e612c2515c3d7086628aa544c2f30b5700042d585d309f92a1e0e5810894f30d4c1784a718366042c53842e585ca29e2077c25b075e03ba542c3d302212a0e07e80d494ff0e9c53f84d295030e9c26b8a7f8c1e16fa53ec3d3022529e613d8294853f0b8c1cb8a5114f20f1414f8341050529461bb8379050510d621a8a5094f715dc1294a7985c60b32539ca7304a529de217848494eb143c2e545c78a1217c22d0c6070b61143628685c7074d15a61b8840502da0ad42b485c90b4129ce2ba860f8c22183a298c5fd0a6129c6095814894df26ac1aa89a694db0bc4411c0bf0b5214fe2f4853e90430f44140456d9042208c13740ad81fe02b41de826e8a8f03440e685470be615b2413c825104e09ba535c5410ba61582534c299145328a40a84a6787a20f32532c439079902b607f80ac81d303ec12280e894c70bc4530c29b14bf157c2d44a5d87f60f3252dc3fd079929661fb83cc94af0f4c1e64a55887229422b8c6110ae1294e1fb820f02b929461f983cc89af138c26b4a4f8c0e1512526c4e90852094c2eb85d90af5292e30385d4949316a42ffc5e90bfd291e1eb83cc8b6b10dc1e645ad8c2216d2280c2f10b5a111c28085e48b9b17ec2e644f58aba13d42e6840c8a67174c2994a459482054a521ca2d0a7d141628285649483158c27fc0010a0213fa256c3f309da13ac21c84af041e07fc2568347022e13c4135825b083a107c1608183033a0b2c429883b053a28a40a9451b8bfa146a51fc3550b2b28bc14e44f989f200022afc5e90b2913ee2af810509f615322a9c5050aa528f615b82829477160c2d34a238002288c08445298bf614a251cc0c3017928de2de85ac946b174c2d54a338186022a041c0830fcd152e2fd854a8a2717ec2894a31853628be0008595145b17a427c4a2b89de13b40e9845e9453158c2ccc5bd0b31160e2fd8582944f01d402f4a258002288e2a585fb09e528860b482af018600f250fc5e90abd28761928482943713c42758191083d) (q (ReplayFast.packedGroup 6 0xcf40f781e880d3010427584f1076e0ebc136825b00d203b437a80b306ba1daa034c4eb09de13c43b684ed0ede08841ba83bd04da099c159833501ea07bc04080a90b220332020c08301aa13c427684eb075e09b412d80ed0dea02443b580b307121e641278657011e0104034807f0e4206fc40983f9037212c20dfc4ed09d613c43b784a303721d32034c4eb09de13c43b681ef067a13b43b7822106ea03d406a84e1078209b413580cd0a8a141c29a85c101520e9c00780690399024627584f1077a09b413382b309d613c412d83af010609b407686f509da0ef41db8091011e1d9402081bf06be0c9c1fc847f095d0ace0558656837f13ac278825b075e020c13680ed0dea13b43b784ef0eda13841de83b7067a07bc048808f0eca0104193835f08ca12740df843f03721c820dfc22106ea131454c848e82db13ac278825b075e020c13680ed0dea02c43a684f109d60ef41368267037e0104055808f0cad020e2b5816d09d613c406a826304d6020c0c0870d02d21fa20b6c4eb09e2020c0b685070c0a13b43b7822106ea13bc3b684e108c61324390843b0acd020e041816d0a0e16c427684eb09e21dbc1ba80d509de1db41e083b705660afc138827b0eba10f419a8523060d0ace0b68507077a0edc2b482b3061d15ae06a879485670acc14980828ad3008c30284ed09d613c43b7822106ea13bc3b684e10eba10f419a84c90ad215aa2b7c3d9050515ae2d8854506ea03d423582b1060d15a627884eb0a4702042b542d987b20a02041c2b3028e020a159c4f109d605b428382d90eba15142b482b309d613c41368267077a02bc32b807f0e420f0413580d500fa18d43a880830a46042c018870c8ad313ac27883c104d609b406a807d0c6a13b43b7837501ea0edc2358033021a0afc13d875109d613c41e0826b04da035403e8635077a099c057877d0032195a16cc4eb09e20f04135826d01aa01f431a85b10a8a13b43b7837501ea13bc3b683b7087a0cd416c846b060e00cc13882bf02190b6627884eb077a09b4133808105b1148e27584f1078209ac13680d500fa18d41de82670ef2006416cc0af0cad0ace31784eb09e20f04135826d01aa01f431a816d0a0e16742a284ed0ede08841ba80f5076e0ebc2b4827104f6008c01982d9019e1e7c15984ad052e1ed41b085228ad30ef41db8a2b062d05b627684eb09e21dbc11080f501aa13bc3b684e107820ef41db826d04d614d42f7816d0e42093c32b833d03de029c052800f010201f43ae8635002e006437e87510ade040c085870d00622aa40d1827104f6008c16c85688adf1384133826303aa10ec249416d8a6a13ac27884ef0eda05b42b5c24f0cad07a6270849282db07a407a833d00fe029206ac4ed09d613c43b784ef0eda00bc127865701ee0cf40f7816d0e420354078856e85af03dc1ba807f08d5035627884eb049e195c2bb86f501221d9406a83bd075e0c9c27784eb03be0b5a0b6c0d504ce098c31781d509d613c41278657037615ac020859f02d915662ec85588b3f13bc2758a7682db13ac27784f10eda0ef41d787fb064e05b229bc5f30a6d15de1d7826d04b603b22b7c6af06ea01fc23585910149149e2bc825281ab13ac278824f0cae1fc4276876f09de1db41db826d04c615ac390843f0a4e1f9c03f80d50d5d149e12787f109d613c432b856b09de13b429383cf08bd149e27884eb077a0ebc133825b085e078419385268ad713c427583af04da096c0dd804101da023c37a456784ce098c0ea454781ee02a4039853b8a6e17cc29045278eca0254020452386b21daa28fc6110add143e2e4853a8a1713c42758199083d11ae11080d088c710fc54e442b8a6e17cc2e143f18a16148a0e6c07d0c6906961eb811282db11ac3b2414989de13b4275877108d61d9a041c4f109de0fc2011c083079e13c427783eb004613ac278875509da1d640b684010e12020c1e7826304d605e408684ef07820ef41db826d04ce10cc22f845d01aa06ec187804504fe0a4c03d8149031e29c2041c02309d613b43ac84ef0eae0ef41db826704c6075412783110e3e19443a9843f010505b6011881f09de13b40b6859f10ee0f3c219845f08ba072417a81a5025a0734427821f852609fa0e6c279151e041a0d2c0230b3e21dc1e78a9282db1e24275826b04ce098c12d87f7015a194405087e4821f063c093410d89d62a3435084f10eaa13b43ac826304d6008c0c0870908021ebc3f280c3101d039e28785268047008c54280e7004613bc278810e81cf29f4011c463005e040c27584ef09da1d64278875509c2008c3a782db01ce1c2408683e881cf0694200821f02da10ac52585668047118c017810309d613b43ac84f10eaa073400780210c6603e40d582df00e6147c283856700461c7c08587090802087c0b6402389d607340118651004218cc277875709da1d6421f80e6839b118c27584ef0eae13b43ac83b704da098c0e6843f0e3e042c06a8048839b118c017810309de13ac3ab84ed0eb20ef4136826701e21a8402483750442042c38f81e9039a01fc30341cd81ea151a078c26d076e098c06a40e789d60edc136826301ce01fc06a86a081cf13bc2758757067a07a42768759043613c43aa82df035603e4231802f020613841d7826d04b607342b585070a3e14d42bb806f014a) (ReplayFast.packedGroup 6 0x9e20cfc00909ed04c619981e50556058c0a8814f042608cc16d819f0b2604c414c829b050e0e141b384b085a706a41ed89b4835306a417682d3081611cc48342758b9209d2215c3f301a9102e2ef81a913250d26002847e85db06a42d842d38352177c155899284370a7452f82f08353173c0b185df05da163c28281a908d60aac4b941a985360d240b1850505320b0428a81d7093a0fcc263854d020a042409681270306053c2ae85cd0816103421381a905a6086c215824f087e174a06ac43101a916761aa859c8be3297c14e42ed863617c40b183f3098e161428282ed128117c6155831b128117be2d582ee82cb102c2038165098917ae28c858a85b708cc2a585830b9a042408282750816084c0f2819f05b629322f4c12f0209173e1ed85ce8bc722d40e5889c8b9f173c4c585df02c60fcc4d782ab098e16a423589648bbf0fcc2ecc43914cd174e2628a970ba9173e18d89348b970aac13a84c70b0917262c180008b8b061c0a745c3946e16641aa829b05e20a9c17a856e81370284002809b0a6611fa2e0c4b7081916fe284824e8b7b0f6408a45b985d201ea2dbc5ef152e131215cc2b9050516c618d89308b470aac17e82788b3f04b408242ed855609e4176829a8b3b0a7452f846a8b230aac2b4c3550ad1163e2d485a7143e152c2bb4581800a13fa2bfca370aa115f60cc8126898f287c2af8525029e0a642058183098d159e11784cc8a2b04ac0948183025a14522b0c1830255145627d814e88e70bf42b3442b884210740c184cf029e11cc215856080cf000c03384f90a2a00ea2bdc5510ac615da2bcc16305560a64282c5930b36152c2828577820a053c2bac12d0306049a2b9c2fb05dd15ae28686168ad32984235456785de159651d82788aaf10c4523446b86aa0bca057c0f7015d0ace19b82b283d313940f440f581ea11aa249c4e709251246273849089a7138c26944d589c61352268c4e309a101b607c806c80e703e4039406f81f201ba054c0f70151029607b80a4814f03dc05344c589ca131227bc57309ed14be2b9852e8a3315cc28c45438b7a150a296c5bd0a59145e2de85168a9317cc2db45458be6163a2a0c5d30bc514d62e985408a57174c29545258bd2173a28ac5e90a2914462fe85108a4717ec2ef43a78b960e9a28ec5c5074d141e2e183a68a0717041d344fd8b7e0e9a129c57d04a513ce2bd8252800313cc00044f78a060002038c0f900e109b6080826c815b03e4056407d820201f203dc10100f501e6080807881a703f406940ed81f603b2055c0ff0155133627684cc893713bc24d40eb81f603aa26fc4eb09bd132e27684ca89c3112c41d41318262094c2bc84c98be6155a263c42705821082258c253074e29d42bf44a98aea094a247c2530b0215fa241c075008d11fe27e800088c7063c095445789ee0002225c4ef09d60ef41d7844b086e2872225c68d10ca0f6c41644418b4617642dc442b8ba617aa214c60309510dce131825b095a0842187c3b7075e0d82011c4f109da008c3b484a10e89003e27684eb061e003c3a1849f0e810dc61ac829c861f13b4275830f0e7d0db6432885b06361fc219ac4a914920bca193c565095215cc301430f8ec212843b1400f894a128c00742b580a2014c35f405981b6002402c8001145a1472159c0f5010207ac05442958896115c1e6426d836a01e2127c4e90851087e27681fb08a2126a0f6c1b502f907a611084c6839b0f4410f41bf87520eb415e40d181f200cc1b980d081e3000452180b8815f07bc19e83a708560292007c4ed09d603c435880af001e13b427583bd076e0c5c3af81bf0102093c32c41bf89da13ac00783bd015e0edc18b875f0fce1f6417d87e0815f07a400784ed09d613bc3b8826d077a099c0df87e7052602bc32c81cd0ebe110439181bb0aee1cd43e8808f0ded07a627684eb04da0ef413381bf052602bc32c81cd0ebe020407886b0839b003c15a41bf87a20db20dcc18f02b905b60f6813282930adc02240d78b921492056c1ab05be01ba007c3cf087613b427584ef0ee213c4270826d076e098c056829502da035c35881b90cb207bc19e84930be217cc290800f0c960faa007c0f5001e008c27684eb04d6098c31b802503560b7c0a38148837302b41e7837082db02b41e784ed09d605b41b8865882db00bc056800f087613b427584ef0ee2008c27080f703de0cf424985f10be614840b68aa10c6d05b627780ad052a0f3c278802107d50526039803103021c42056c4ed09d613bc1368267077a02bc32c83cf075e0c94219845f029202b40dd8734829313bc2758482821b10bc06ac3cf079902b627684eb029202b43b340cf8b921522066c42f079902b604a87fa812310cc1e6406980d21ab434e80b70ced01a603486df01661d2a041c27b057d01a605a80b10de501061028150804713c427583b704da098c06a802301ae1aba011c0d509d613c41e0826d04d6099c131825b0106010403e80ad0c6a195c086802300661de405087928083010406a83c1076e033403480f509da13ac278876f06ea08840b68091019e03541358263006e1c34515818080d313ac278800f00d20ad43ae410d876e010406a83c10579033615e810c812313ac278800f00d21d741de83b7012210ec18840918a8a141c2f784eb09e2093c32b84ef0eda))) (q (q (ReplayFast.packedGroup 6 0xcf400c82dd00a2147407c83f1018601b2233c0fd0d2a0ee4130849d09961d241ba822101f61b5c1ca823f01fe1934080863109c603cc252848f0c32135c279874508ce1d1c1f0873705ba0cec25844f381e6123c2ee81010a7618c2252c0fb0dae0e5407f864d020218c427180f303d607bc37d874707c61d1416f83e7049e1cdc2ed833b0a1901c603883f109e5128607d80fd094a128428a449f81f603f424f850b8a161b721eec4d907e6077c21b848502520f741e64085810a09e2386c34705491c2e385890905fa265a12bc39b01da095412b8247048a07540e3470b85f60bfc482470982c20412381c42b09bd0c2e197838b074d06d61fe82a080fb06d403e430986120c2c0ce470187ee065c0ae46fd84be0d5c41146f982ce0abc18646f785fa0bc237ac3f505491bce0b08a3302121b8e295854e8dbf0bc4365ca49094d1b1e08080fd008906960e981a48d770bf422546b789721402358c10101f60172357c10101f6065c16580608d5b0a1401346a189720c140e584468cef065c02d46578a6e149a224c22109890fae160805c868b16042a842f3890a103c1f440158a5a162427f8089002a09da12fc35705e505fe1f583ed068a07ec2248437093505ee0bd825f02fd14ee0d582df049d0cb60f7833d014e14ec0384329865a0eac194465386ae0bc2297c3f505960a82114c52f0b1506be0ba815902b608a40d7464582ea0afa2b7ca8b096a10c4266439787b215bc151827f06820e5c1bb82e3033906be0ba826703ee06bc08a421b86a6086a308c6110989088e0c18158835f088c0d7462f87ee05620d7c1af02c9050e0a1811283ef05d413381f7022918760cc812a844f044411381128b33028400f41f1831e0fdc0dcc1f1037113ee0ae822502b1090609e81268417082c0ad41b3824e06cc0ae41f1824e06ce0ac824103e206ca1cec39b073a1092278c3fd02b506ce0d9822502c913be1828276826b040407f8135004913b608080fb09d5112e225827889d7063c02d44e18b5e0bba226c2a704f1112e51d82f0883f040407d80ff0ca6187402886448813064409543df85560a621e2c245053f0e64076422d80ea120c022822d150509be1fe815d02b208940da818084c70f7c1e6425b89960fcc06ac0d50999090e226822b079a0fcc265422982b2090c0ad400f801e0a7a0cec00f07890596007826e829b08a4541400f801e05341fc826314c9053627081650896003c27683cb09e213ac20f819d0c5e096c0a6416589da13c400783cb089613ac20f819d0c5e206427683cb09e213ac20f800f08960674277826302ca0faa0a6c85f09c213b41e584f109d6107c0c1826309de0fac096840902c613ec0a6440989e2003c27683cb089613ac20f819d0c5e2062203c409080e057c15386568a2b1a34378450b81661a6a276c00f04c612b61fa83cc88471c5438b849f0e25107651b85e4878315fc17843bd872a08fc53f43b7869214cc04c43af8e0619f405886b886e719dc33e430f8cba1aec05a86b684d701d401340a3814612c2011c5ff143e054420284a6801f09ac007844b10a60edc1d7837306c20c3c0c1802286db08140a9402389da217c2708869100e08141ac874902a6008c2b183ff0b310c3e27884eb061e0b04211430f86da0c3c42f436d84d621a2187c853001e09ac27083b7075e0d84225837309da201c10283590e92008c20083ff14d109ae256800f905a0f041d78515059a142c1f9886908960f041d78515059a142c1f9841d061e0f2c1de83af064a09ac1b6800e8a2b20b413184f109de0fac275862f0846048c27085151032058c42f45158a2a206234ec1630a291a363a480b10d5519de05986b88cb30d54178446d8b8e141a186ca290535098e2258263061a1382191c54b02110c361e484ef09d609ac432830d064611b4234870e8647217c0b183d310310c361d783bd079209ac191885f10b60edc1e883cf07a62124186886110320bec0b1870a84d713bc27583bd075e2872131c26b04c60f4c0bc465782b60a8c0ff8347094d19460c180628c971b5436380950c85096e0a5825b040a203c0b187fe8c6f0adc1504635804a0f7c013456d898612c2133c1750221096e135826704c6096c43d856d02c6210a083c1cb020d1076131825b0421067627884eb04d6096c0ce82cb08390c9e19381528c6713ec0a845998b320a6a308ca970a05181e1a982f284a305842a5810481f303e428e850707e214dc038825101511816031805d0c0706c403e45fd800e003444045fb8636026a28cc5190b3517ce18d82ee8ba729040a845cf836605f205dc47f0a6a02ea2e6c7ab0f5209ba2e5c80d101609ba2d8ca41029d164e17d84468b1f0ee41e180fd02020aec022457987a62952282c0010b0606a227ac3430155131e00384f6881729cc26a43338abe0a6a176c5c90b450b6e1a382f085a70a9c1414287852620820fac29b0b26160c13c41a9855609e20b2c1230a2904c60fa849a822f0b4c0d481170352266a08bc5df02ca0fcc08b816310b221544f082ab0b96131c2a685850212041413c8131088613d20b2c5df07e6058c08b849d10b2215450189e1079e0aac2bc84c70a0a172c2a6858505360a141688109020a09e41c2812d02620d9c199850d07da157430584270b9a05920d6c045035a08b40bc41e58b92) (ReplayFast.packedGroup 6 0x88438e82070d1903e607f864d01fa1a54080863101e6094c05883e70e6d02c628780d706760d4203fc43b089e1a341ba84c480e3040431881a703561bec1f1874480a301ac08080fb01e603f42118051016208543158071073e0e941d1833706620cec19e86e90dd61b84377807f019e01a407c8131091e069c0d586b507ca1bb2098c0fb03d60f9c35a40f9877e099407d86190c1a134c232849b0876113c10040cf877e0ec4132825908ee02a6381849a80ff03ec07e8231046e1b240f0806880e303ec02880b1020218ac10a842300d6099407980fd04c2033c35a8017034e07ac098806900e21bb427482df01f208c436481e10dde02a42a3807300fe148436285c70992124c0b6843b01dd02a60f581a7002e03ec07e826104d200bc01880c3061e02a40c08539020615640b640f983d6069c00b825301f2035c18f4071820203ec31580f30826105437280610d7e0b5415a82330ee601c2098c42303d6040407d80b10c56069c00b821501e6138c11b80f9091e094c061861901ae01cc1d084d4819f03ec02880b1020218ac211806b01e603f413083b9046a033c12581e303de079c36486ef0d8a0f8c37682df03c201a4098846508f61bac1c684d30c2e1434233820788a21332098c0fb016204043158215077e087c09884670de210ec26282070c1107861df83b104b211e43818130819f0144058823501f6108c07e80cf049a08cc11882370d7e1b240348123082a1bb41c884190822119c0f082630dc110461d8825909be10e4259426388fa098a1c8c2610772132c185c06d09990c1e1fd84b283c3040407d862b08361b940f08539040f142429d41e1820203ec31582dd04ca03cc12c835101ce0c2c0f084810dd5033e02880b1046a040407d862b00d603cc07e82610772033c0d081ab0d7e1bb420883e5082e105437086e500d215bc16e839109961354233856a819f01440588235020203ec3158215084603cc29382530a6e035c1a886e1019e0f9c3774201898a1bc2067c051016203ec10086c50846040431580f3046a0854293853704a6035c1a886e107ca1bb406784a90ae2123c2d9860d04c20ee410384cd0876116c374836f01a3020405480d1060e004413a420780a20854058806b01f603f4130826908ce1bc40f484c5087e1004362830f021605e40a5820686a3006416e834d81520c7e0618072846b03ec27484e70dda0f8c377420180a2108c03f87da81f3005c0d386570151014607e80510d56029e1dc826104b501b61d8825909560434381405181f603f433782350202188c21184b7042e01b435481ef067a029c5458051034206ac34384150d4d014625b8a8b03de139407e81010c4603ec33780f3091e16942ee849f149a1a9c20986a30726014416140a781fa03ec03583b104b221e405384df00d203ec07e866f072a1394080862301e603e435381ab05be123c25885f90982124a07cc0fb01fa19bc1ca84e50202188c07984d50c26185c30c85c7091e124c0d084c10d0e143420b82d50d45029e27280fd0202188c03580fb01e6119424885ed0bf2183c24781a103561a1c353841509a201a2036c4b7084601b4545806b01fa040431180a70f1a006400b869f07ce19ea053c10101fe029c1f38024814f040407f8026812b00b400b878c80db12dc1df83b104ca096403684df09360fcc21884b280db03ec07e866f084601ac23c868b011e13643fe406b876203f413083b904b21274265806d09be03e423a847908ee01ac053820508460254058868d0d4a1a2c04b8200812b03ec1dc8261093a132c37886c90dd60254100c7f50fd612e40e383f70ff2114c1e640a781f60ee4130849d09961b5c3a4873f0e4e025c3fa84b9092a1fe2035c49d0762096426f84650772098426580fb01e603fc1a6835706a2080410184a109ca01ac059846d0c961b5419885070a920c7a035c4e501f6040407980fd0cc618843448693011e078c11c8331063e1fd42dd85ad097e14f425484fd00d6029a100c0fb01fa128a07cc06d0772098424e84cb01f603f407c8201094702dc05a84a30ce9080624e83b104b2137c232810101fa1294100846d0166188416f82d50d2e104c34742018402080a25dc10101f6189c0d586d8894b03ec07e86db01661a62250c0fb01fa142a236c10101f6189c16f82d50db2104c368420381f603f407f863d0166190a100c351069a03cc1f841d9815a030c05240f9893a0ec412c806d09be11941dc8261099603ec07e80f90402080c23681d90d5202c437741d98846119408080f301fa139c0f7833d092217b42fa85f90a3e142424784a107e212940588393071e037c31186a30d4a07640d0841b09021a0a252c10101f618ac29d81a10dda105435f44a1820203ec24f80b10c5614ec16a86ed08261b9224fc10101fa188c29d82d50d4e104c351446d840a0ee4130849d099603ec07e84670d5612ec25e887510820fdc086446781620dd4378442381f603f407f8647016219021f8c4e703de0cf4236849081f3040407d80f301fa03fc36b86310e921a54326874709ca0dd40f7833d092217d42fb85090a761d14209873907260b54286406d8772098424e84cb020203ec07980fd01fe01a427184a1093e1b5c31887490d2a19341ca837508ce06ac0d381a10e8a1bec21183e307ca105c3a387370e72)) (q (ReplayFast.packedGroup 6 0x4402880b7016a03ec07e838700d20e14334841b0cbe08cc07f8639070619b4067867303de040430f80170ce20b7c0d580f31499005e0288011016a02dc07d80fd002e0e1c1c28069082619a200bc051002202dc05a8053009e03ec07e80a70cea085c1b484e50202187c07f863900d60efc13280f30a1a141c305855b0a8a131421d80170cca0064146827100da19cc1f1849b005a1e3426c8a8a80db10ec07d80fd077e0ee421e83170cd5005e21d80fb01fa029c33a81010c3e03fc31c826504c20f841f286730cb610fc00b81a702da03bc330405381f603fc07e863906760cf433283e10ce5013e00880fb00a202dc05a80fd014e19d410b84e50202187c07f863900d603cc1d082d505ba19a43328413082e0f84034865f0ce608dc0d081ef08150046028806b020203ec07980fd04c20ee410180110cc6189c039804f094a07bc02983a105be0b5436c86d10826105c12d80690d7a128411e81a10442102a029c0510406013c252833d03de01cc07d80fd0022198c1b581010c4e01ac079805300d20e1c28683a70c2e039c29e806d09aa09341a8808f0d9a005c1f286b280a701cc0288203009e129419e80fb01fa0044331836b01e602041d3853d01ce14342fb81ef0202189c03886d1012a105405386bd092612840d08053087a0d4403786d301061b3204ac0fb002201cc0288203009e129419e80fd0cc60dac07980810a1a176c36c84bb049d023e29e80e70699020600880fb00a20e143688071882601b600884bb01f61b640288203009e129419e81ef01fa198c1b581010c4e01ac053853b0942176c2ea822101ae2a5c05281e9087610f421f83ff08021b4c36086cf01020c3a027c07301f6004402880fd00e201b40278383070e1b54067806880e703ec008806b01fa09841dc84e309ca1ddc034830b0db901b607d801100a2080c19b833b0da61b3404183e1097603ec36c80710202189c1f386b3002e01cc06b806c810703ec080862701fa198c1e183b9005e00cc04186ce80e303ec080862705be0b7436c83e10d99013e02880fb01fa0044331836b0202189c10180f30a1a140c1d3860b0ab6293c2d080e70a7a013c36c83e307c21acc36681a703d60d42027c05101f603f4008866306d60404313820300d609841e183b9084e06ac027843b099a12840f483ff08021b3c18780710da6020436081e705ae0d4401780830d99020607d81010c4e09941308081005e01cc00b81d502161aca040c26107860ee41348181057e0f4c085827b07d901c607d81010c4e03f4331826104d2020422180f50d8200bc0c0810302161acc00b81eb0265013e07d81010c4e03f433182610772112436e84cd089e114436986c103ce08641a880d08023040407e805101661884038869705be06ac07d804f00d200441c4806b00ff13542df861480e303ec07e804f00d2138c008810100a202cc3108389040601ac07f80a709aa128454586130c2e18641b488790b8e01c425283e307c2025433c4071820203f431080f303de0cf4249850d09860b54247868f0342105c342404f8022040407e8051016618841c4806b077e099407d80f300e21a5c20a8413081e029c342868f00c201fc25081a1009e0b543e387cf09ca136421587cd09361f24252848b091a15b2038c0fd00a202cc101806b077e0ec4132825900e212940f08689011e1ff426c80a880e3040407e80b30c420b7c0d584e90712080c079833d00e203f413083b906d21a6c26584ab00ff03f413083b906d20d9c34d8691052a1332038c50d00db176c1274011820203f402880b30c42080c03580fb049a08fc07080dd047608e403486850d1210540f08697094a0b7c1968011002e13fc33c85550722048c090883508321364208405181f603f402886d700da1d14038823f047601a420a871280e303f4028869501f61b5c0368745014e1a34110837501fe19340388747067a07bc03f81010c6201ac07980ad00d20e5426a86170c32143424782d503421ce420b8712815b040431880fb0dae03cc20a84130e261ce40d0839305aa12c2052c5b7092501b607f80510c9a01c43a3833d03de01fc07e8695020218c407d86d701e609841dc826903560b7c057868d09961334218806d014a086410e80c501921c74382854708b2005c37d810b14ba05e2036c0fb0dae03f411f806d00d1029605882df035612c412980c70196035c28780ad01b60292058c1ab016102be0d5833d03de088405780b181ca038c06f825301ae143c0ec40af84420dd416f81ab067a07bc25883a701c2037407380ad018602ba038c07f00a203fc32680fd0d2a040431880fb0dae01ac1df826501e609841dc813100e207ac0f181e70df61c9c38e83e303c21d1403482df072a02c4266849b07ce1a34232873706ea0cec1de40b181fe193407e869501f61b5c079843b08aa114439e868d06de0cdc308407f80a203ec36b806b01fa09841dc84e309ca1ddc034868d09560352038c051040204c403880ff0c9a03f434a81010c6203ec36b806b01e609841dc826904a629ec29380d70a1e02c454b84c90e6e03e437d801705661cf403f84cd0d1a0f841ba81e902661d1408182df080201cc382802f030103e60288201026201c407c420181f61b5c07e823f047201a40f08726826303f4028869501f61b5c13083b90432) (ReplayFast.packedGroup 6 0xf3c4fd4233879e23a2055c2cb015508c61ce80ec845f0bfc178422d8a320a6a114c2a7090508861aa8a6105f619620f5c2b103d628ca01ec1670079087e2f5803c8433072c10c421d873603b210cc1691445085e1e889ca842b0f3c1e889f084270bfc03640d38cfe1c1c1c080d28417072c379406d839601b2103c2b103c9080e0b48a8683e30ac413a41e3878e079427b82a70b5e0b6c15141b983c60a92064c2a7019106ce0b1857a8343158c2e2418d8396288a055c0ab054902de27683c7031e06e423140ab8e02065c1e28062804b009c0128285025a175a00ac1cb05fe0052009c1a1079e02ac0d983d1002501ae2bf8106802b02243718106802701ac10580b7040e004c48d890111fa244417d82028027004c4b98985125602840f882ab1305004e1aa82131282253c17e81cb031a1bdc00a85a70aa214a408380130111084e002818d13ca0bb450442079116225443f8883040e0d5437b85a70a52152c2c1844d0191082e4cc870b126225744428203800a06b2035c99b122e252c4488a0313c2028400281cb060a01ac04440b7922a223c4a489fb13be02840e582ff03e20224295852d0a9e179405b89f8815706cc10183cf0155081e17e82ff1119080e0e383a9075a0eac116808304fa0aea041c07501050806543815f03ab083c0ad40ab8792095c0d980aa835b0d54057418d86aa0bfc05740ab83aa0f44055408384d6020c01440ab80ea016c0d682e105760ecc1c0818d008605e412e80ab0c6906b603a81ad0905075603a867683670f1c0d981d5122e252c1658637054a0a844f081e3054e224405081f103fb0f3c50141f183960c1404481eb845209e20f4c30503c9079e10285d283ab0f3c0ea41e380ea071c1cc805c8193072c06441e18332289a0ecc2fb05fa246a0eac3d103660f1c0ec89e313ca24440e582ff05960a94150834705e214042d384b90a9627a4543835b02c607544e441d983b2246c17d81aa83b30bf40d541b38366266a0eac20f14a6064c0ad80ed007e01720e3c075144e071c02e41b3879e06ca0e3c24901d906ce4cf890705fe0f444c981ab859606a61e380d483430f3c0d041a783be10220d0c06f07a22382023c043008e0e04541418b801a28ba0b8c0430b7201220b6c0fd0202010a09ec1df0d39049609d812482130d5453140e386a61ada058c4b9094d01be084806f119a239447488bb11ce238c07085a70dee0d54463406f91d201bc46681c9027a239407180b111ce025c13c85870a82111423488ea81c7239c46e809702c62a42058c0b101c504f645d88e511ce025c239406f821201ba099c13d025104c647481cb1175048e0c884fa80df01bc47240e986aa0a6a04bc3c7054e0a8c1a382f10a02169c202832280df01bc46688bb04e203e447483c90396048c0988097117d03862c180e104f1025e0ef81c70e3203a404b86c2826322fc18d88ea824711cc17785a701c2239a090c13d0055042e0ef8486818b0ddc1be82a280ff0d5414e406f80de23441ed88ea80df031403788cd0212048403f88e311ce06a42c2858b143e154c08588dc8243235c47988f911be06a42c2858b143e154c085c163029e0464082406f818a2334037810991d20c1445d40f786aa28c207ac59b053501be07b88e901ea01bc47b88f5078e0aac0d484b90b0a14942ff840d02be056c0ff84a706b2231a07ac06f01ea04240d488c311f6232400680ce8213161c51a82f10b920d4c1aa800d125d01be1e380b300dd03de46988f111de03dc00688c081ef03dc47940f9862a0ecc18940f7917a172413c800101c3072c2a58523016f2a1c202859280ff2354467816311a60aac0d480b70b0a136429288db09721032037c07f00dd02de1e388cf11a623540b181a90b0a287c2af814f01c20f7a037c4d907920f1c10780b700de12ba05bca53041e065405b81c681eb0bec46988db11aa03be1a980e783520aac199858481c70f1c47680e311cd03960ff818302b9038e25c84470bca17842f385890a4a17fc2a98279080e100c084407f82ee01fa070c2c103061092068c41d0889031646880c501a2233447488dd1176239c27f81630aa22a1a06bc3ab06bd035615082a5054e0d1c22540d1801a22fa067c4f70b5e194a065c3470195031606288e481970a9c15140c981162a1c063c0c102be0122062c0b111da23a417d87c111ce12e406281ff118e0d5c3658652818b0f1c05983c902ba13c40e3819502ee02da058c3c9078e02c205bc1db02c902ce0b8818902b102c626c820f095e13c425a837b0acd02be2d582f0815b03dc1f840a9836604aa053c397054102960f8861c812b0ff4151408f87fa0572041c1fd01550206117837f099501fe1fd820a80e70d941d4836280e3062c095406f84c20ee4266406d946601ae294800080d3040407e862d00661a02029c2cb0de9014600b814e809f0b2c3584019879e12541f440118022201200bc18300b5004608080fb01fa01ac0288011016e02d430f80170ce206ac16f8019009e01a411b807e809f006407e8051002202dc08080fb016a187c00b867105be13a407982610772013c29d85db0a1a0da41b386750cd6132c26684ab0529013e07e80fb01fe18e4198833d0cda033c339401981fa014400880b5016e03ec13083b90032085c10986750cc2133422c82428033)))) (q (q (q (ReplayFast.packedGroup 6 0xd644df424384860d5c1a989668487090c4b6428d87fa0562145c43703be122206bc37701ae0c4213eca5106bd05ce0b981d102b60f1c08a421d80b6087402f427b87a210d213cc2ad053509de26d848484d70adc13f426386ae08ea048c3cf0121097621b8a5684b70bac03e4257859603520bfc3c902fd03961e780e482470fdc091424b87b62682118c3db116d06260c481648407060c10140a589da0292043c52b010d08860cc82cb0462018a109c3470475079651285e883c3051c08940cb8b5e162c06541c7801622fa0e1c5af0b160bec06540238426008a075c4ff0365039e177809309fd02ae1fe80aa81cb10bc24a845c810710dc52d402380462404041802303ca025c48f88fd122a243c12b80e505ea076407385911231039e47e8319063624742198221092a06ec24340e5840a194c10d8a6d0b520b0406c80db143e22ec328836c8107008c480802303ca025c48f88fd121e020c0ec84330959020e10283570ca629b42d480d901b6287c45d836d03060b2c0314049886e12b2011c02305fa24ac4c4804912fe086c1a982c10dee07d42d385af146a0ab42c1819f0692228c13b88c71106071c14283ab01050126011892b05fa025c1fa824b079a0b2c21b88c7130e067c18d84e080470794075825705fa1bdc2d3858304f228d42d785a901ce067c0e184f706920034011889913fe26f447680e5055a06641608a271171008e1538a1f0a7e081451c80bd02a2008c060815f009222ca0e1c2fd139a237407281ad055a0d24160800d115622240f089ac81d70bf40f2809704e20fd412583cd058e0b2c21b81c308660714075832901f2096c12e8a1111da0c6c06d86e684bb194c2d7819f11d6237418d82050e75096e4a8893d12a6081439284710e75079604b821f03c9095e1ab835513fd039e17e894901ce25320f2c3f703ca025c20481c3079908ce1ab89fe83cb0794119825387b62472119c90b03cb0fdc0f2823307b6254417e800d130e06b44fe4233937624d417e809706360bbc2d783cd038a067c38088d083cb025c12582c1079a07140ae81830466094c380825703ca231212bc98700b223aa129c3db0465079617e81e48467025c1e681c504660a9c04a83470dee16bc1298937033e1c0446c42538496025c1e681c502ba106c138843301f2070c17e8329126a0c6c396846f0eb508ce17e847304f2161c51a8233063624a432989388467271c329896a83cb002c27b81e50b5e0a9c11982f0849f036c37e424d838615841b6424b85fa0a8415282a7068e159437b424981b602fa121c355138108f600681e6813b002406d809d08fd08ee00480db047e11fa04ec533013908e6004823786362a22054c19107ee02a211ac42f044108ce1a3809484431254230421f886e2962109c09714a9082e0ba811484070fec0ae420186b20a6a09bc137025206ec08941fd892a0454040c4610102117a0f5c3f914c9078e21c8a5c835f0f6c490413187f6155a070c3f7035d03260028598812f032447e80c9125603244a680c912960bf41e380e712920f4c1e78931129e08840e580e1046e254c2d385510ba21bdc5438097068e058c098893c81cf0d5407341a180160682069c00b09ed03261e980c901a6266a0d5c49105ca0a2a0d4c3d31335032606981a91302040c00988e5122e22c40d580c903960c1400686f3136a02dc4e741ab81a607f20d4c00901a6260448b81fd0193000429484ff0aa20c1403681e5019222c2074c0a10111034e1e980d281cb0d542f886f681a703a406981050352004c0d580e481d3002407480d3020a06b44c141d580ca030402240e983aa03a406989f8835726744e889191306082c45940e981d2034c0d588e683ab034c4fc80e903c506a600988e7123226744c188b3016e26dc006821301c9041617e891881d30bec06980e5879e2822069c3d301a60aac08285a30b0a157c07482fd01ca1414006896481cb034c15581050b4616142af80e90b16154c50f80e503522572072c0d3055604142d185850abe03a4072896e8353058c2bb413187920f1c12140e5820a034c15585a30b0a162c2c3855f0aa628d407486f706a60f1c4c483d3047a0754098895c81a7041406981a905fa0f4c4bf8013133222bc0b480e483530f4c00480d3020a0bf417689990002038411a40d387a6034a072c2b10186087c13c40d381ca041417e8271035210ec07c81eb002605ec100895d131e229406182b102ce034a100c2fd078e08dc2a88a870406058c45541eb847204120d4c10505fa07ac0d482cb046507ae026823a834313fc0d0413182be2a1a072c3d3020a0924100843b05fa0f1c07280130156233409881eb1135080617e83c712ba08dc110855104022622124c3c7015608ee11d810481cb0f1c00480db08fe079429a82a705460a841a382c1017e039402c423b879e08e4474422185fa08dc2f286a0820b0f4c08282ab04760884480410584920f3c48d82fb078e241c48a890f046e058c2a88563020a053c09681190306049c4854249879e246c17d8249054e0ac41e38915113a0a8c0098347001202ba124c3c9078e24040ec891504f208dc2c385d1146a0bc43298347123e090e0ea820f060e057c2e0423f8a6a02fa11ec3cf130908ee1e7891a84730bf40f1c00903c508de2c48a37019709e406582f0846b) (ReplayFast.packedGroup 6 0x3e008800e809f00440ce404b8022059201cc2fb14c500de099812103e613d2019c03f00f900be03c826d036100961ea80cc802f13dc2cd8055053900463f783bf07620ee407f80330656009400b8361002207fc431880510ce08cc42b831b0dfa2a240468654802f00cc431801701fa04040a4825907b620ac1fa8221005d00960128a54805f2014166802f0f8100ce01983f3002e00d621b8a668067009413082590066004410f8210806700941d883b900920d82012c3d1002f005c423802507860ee40b682be80630d4c35d4017802e211a017c7ef001211fc29a8036802f005c019826904c200e401787ef100a036c0be8030806700cc29787c0802f005c0198095036a0bbc1a382c10f821fbc004803509ee16bc12c826104ca09a42e586f70fa500e600b80330fde1b1c3cb8039012a06d41778347058200d43c7403981e21e843f7826504c209a412c819f0b5e00e41a385cd0dee1e4201cc01103fe10e418f4035847601640ff8202806700d44024031806200ca01ac017009e012c27c853f00720bbc02882ad006a01843db81e902621f22030c2ad0fde040407d80fd01fe036c018866700ce030c3f1877b0d5a07c2028c7ef0fba1f0c061803781b602e416f80ba806b000428980350f761edc3e18a210f8d00d63f780fb01fa036c018866700ce030c3bd82750fa900c608080fb01fa00d433380310c5100d608080fb01fa00dc01a861e8073013c025805101fa00e403087dd10da030c15881670cf9018627b859b01f603f4156827906aa0dcc0b38870807301443f780010a2613dc2cd80fb01e603f407f8775107a1f5c42082ad0186081c33e8667007218fc18083030532068c0b580df01ba0b54051404b809e040407e806901ea0144049804b0f4e13e450f8153030613dc2cd810101fa012c07d81350f1e018416083df0f5904d63f7823b06aa1ea207ac01705de01a43f7830f0f1e08ec1a3820e80d307fc00883b107720d72027c10101fa013c1778051009603d403487a503fe0bbc3f78005001a099407d80fd04c209a412c82ad075e0554413877f026a20540b4884082ab07fc07d80fd055a0ebc3f7800502c2059c0bc81550f0d05e63f7800d1065055609a881681eb040407e805100961fbc002800d01fe20f43d38783105e04d440d81610066023418b4069820203f402782ef00a2012c3f7800d00d21e7441282ad05c20c4a034c2e5009f1fbc00487c0802f0c5400b804f100a01a404986c70fde040407d87b30f4e0d6411d878f09d61e7400684f70b360fac1b840f18a5e1e3a049c10101fa05e43d0408586b228c2027c315009e01a404282ef0fde024c15688090f86002406d80f101861f72049c3b107720d843f7826504c209a412c8093101220443dc85cb06a603d2049c0ff02aa1f0c3e7809306b2193a0aac7ef02aa21ac0a5887282ab1fbc11d826306aa21ba049c7ef0f861f142b4809301ed052e1ac823a80d314bc03483b10772005c400835f012901a600b83150fde098412c806904221ef4109801080d31fbc18a8095068e08ec3e0404f802e0c5441b814b0f46013c40187ef10a20ec408080fb0772212c1b0835900220c2c2758829001a13dc27c859b0a7e0a7414d80bd058200dc030815500d1052e00b88371006214418a83b1020203ec07e83b90096013c425836106b20044185815500b5013e04a83470d5e0c2a00bc017009e1b1c3d1404f8296013c0424317862e186a019c10101f603f435c865d0066189202ac0551489013e00b8315009e1efc3f7800909f2287c0a8816710990c4e3f780fb01fe054432486b90626158a18bc0fd01fe18ec0198648802f0c5419187ef002e002427f856302a2059c42e42e182ce20ca00bc7c1062a040407d8017020203ec0a9856309fe0b8418b4323861e1e9218fc7ef001213fc2b183f502a21eb40b18a570f350c560ff8314862f1fbc006882a8177002406d80ba862b00441d883b906bd070e27b81c28627023427f40f5833e03d2188c161029d0c3e363802502d90c3614282d88617200c3df823b0fd9083e1078010860f0fdc53342ef820203ec33b42cd900a1f6c06187a482f3012c028c05102f20f74042417982f20b9402841798fde05e402883bf07620cac1e182cd026a1e043e088630fb6215c050831b083d0bb6153830c80a320ac176815f020203ec41c87ef001a13fc02842ed90721f040af81a1105502161d88261077209641088361002101462b18050804b0a9c1e183b904e20bb4322815f004a02140118785103a20c43f983450bd10216011815f020203ec07e80ff09d61e1440e87df0f8a1fcc40580050142067c06d858b1446021431c4025804a205a13ac10101fe09d400082850a96167c01641e5800e0792176c26104d205f4176815f05de008c41887c5034220fa177c271009e163a176c179026f0f4c09b417984c209a40bc42e5820203ec170c19900b50b7e1a381ff0021009608080ff00490b6e1be831085af0f441f742c7855a07d2139c3d304e508ce15d897f046627da15dc2b5140e0d644c042b586aa0d4c4c441b1836205620f0c17502ad04fe0b7813f022106561e981e0831306540c442b385660ad41aa835713d90ad64f9835913d50ace4be897706a625d2152c29512c625841a9895e852b29bc1ac83571349090e12189c512d2)) (q (ReplayFast.packedGroup 6 0x1ce0348a0680830d6410082a7008101a6052802301da022c1598073132627a44e489df12222504010820501f222b403489e706520c6c098873f1116066407e406983be1584034408b814a03b41198021031e066430e857d03ba077c096810b02c2022c06381b1033a0c6c44b891d019a03e445b408b927a2534102808a8217268c0c489d680d30db40348563099e28dc085828a831f03b40108233133227fc4e6891501f2066430e81d703ba077c0c740e584520a6a063c00101c901061028041018e02f2076c1990c3a0b2c1fa8063073a03b20d8c037111106ae00280a1076d068e0458a00833b08142ce86fd05820364031418f93fa252445785fb019a223a0c4c9ff1422254c18d846b146e06cc50541619342241c0cc861d03ae24c42fd8241110903e60b080f881cb001409a40df87aa0ae407280df099505f6143805482f7081427b842882f30d4c17a82d3053505ce001805682db0c14163416b86b2081437c4169830e081452240d186b203420b2c3db13e90566217815880ab000402a415987a607f200cc3d10031055e102814a82ab00040f1411b87b623fa056c0ad09fe154408d4153885a06020a8c0070b2905260af818c8237023408c8708815b047c08d80ad062104ee0b189f88273000452a40fb839a03ec1434135835a0bd414182a701ed03ee17a80fa81770f44148826a80bf0b2c02f852e802b0adc05d80148253001c43e400f856e18dc15183d1001e09fa093c00d128104860068236822f0f6c4f3410f87b62832084c00103d503fe0cb862e8043042401081a7022d00ce24b81df02520f9c04f4021804204840848037024e25fc4c382bb110626044638003046e24aa010c1090242045c01b810f08c604ec09c818f03ba012c10e820902ae05dc010803301fd049e090811707f6176208bc96f12ba045c08481df0d3a260a08bc1171302261c090810912fe24ac18d8037056a049c4414117930e25fc08b896e82670d4c098c31b024f00145444117822e260a084c96502420f44084821f021204844c0897f04f625744b782b51312260c0b181e5110604061438101039904864b98023130104462d58a7882170c643034109930e0f6c4b240f580022992022c495085e077c0858277008a03d2013c3430682009a051c32f0716028c2208320820f261c50883571409040615382f50536297c53c40ff800209fa07cc0c300f9039e50382051301036e0248a048027004c2c640d1840a0db45358248818b0f6c4ac40b7840a098a05ac3db12a902b6128855c80af289402b409f85020b6c13f4099841a012a04bc3f50121025611888a68117058c319406b85f603442b9405985fe17ba010c02104b5011619f83248087010c022815f05d9015e04685750e11013e1e9899c807b0abc061803c802b000451e826b0c6e03141a082c9009d00061e88000802716b418e40018026016404b83d3000208544ca89ef002a085c0b18943001206344894015812e00044a1801300b2000404b80671362002c1e98995042a0f1c48981cb12ee288c06d815f04460052000c3cf0026016404b808b013e03fc000806b0012067c2d789e500ae0d5c117408b811603fc04c8001079e004c02c8097015a02540e5897a815b25e40b181a11265025604c801300b2025c0048a2302c625e2045c3cf07a6025c07f899313c6022c4f240578026016404b89e91392294c0c1805680d7025c4a0404d80d608ba009c09700260f4c4c940138206025c0268013128203fc4568001079e26bc4f189e5001a086202cc09711c1015e07f8097078e25044b980db002a264c1eb89e505fe06b44ef84f700b216bc160870d045d005607f801500b2115c28d805705aa025c4d7847f0a5613dc2f385af012e0f6c1e789e505fe072c1178089088a0d3c1a580ac8003025c1e98993013e0f3c07f80970002025403389451276022c4a340958002025c4a140018002005604b89e080030f3c04b89e5013e03fc00a812d0252049c0dd81830002025204fc09712e502661e9809712b5022e17f81cb02c62a1c01f85510a9a14b450f808b016a054200ac1070aa228dc17f80e7002902561e783d301fe025c4f288e10026072c05b817b01f2278404a82ff0dfd000607f80970012036c22b80010a3614c42a5805700ca040409481d70132027c0508635111504061e78097025a041c4f240ff812e244207ec075019a091402d40fb854e0422076c24701d903d61e382f280bf0fdc02f403f85fe00fa079c20902e502ce1fb80b281bf125421783cf08ba08ac11a405580c6017402a80df0c05015602a860481e30abc1a98a3081d30f6c4ea40e1867206aa06fc2e904fd01f6020820500f900fe1e08a86805b0734143829304e606540a3803f005a07e427a40dd855600e202fc19702b200cc02f40cd80ea0872064c38d09c62a0202ac2e305d6017200cc28100320b9c02a409d83ae027205dc2c5054102e6113817c81530adc2974037852600dc14340a787b2045408881c9025a03a406482f5061900ae01584f505b1028e16880a280670ba401940a387160b0a04ac095012627440b488aa812b26744528167131d024e0b18161116501461fa82b700a102360b085b080fb158c2a180bc80f3030c05d4069840a0c9a008c0110311019e00880a880c30044070405580220c22028c011014d) (ReplayFast.packedGroup 6 0x2a402982cb086609f406b839902f900a600880011336266409c89a30052015c4424047801a228201ac011001a24c2015c0111109007e0a38195052600ac0fd82d6802315e4008401386aa02fa008c01100260f5c2198a588023007c00980f307a600d40348011008d00e617f80ce806b004c1fe83d301060f6c081806b00e6041c02a80671419007e009803507a6065400f813f03a2012c10683f70022057201ac3db002600e401a808107a6014411981d9019a16d44fe4051846622c450189f702da245a01ac01307b600e403d805107ee0274119803513c622b44f480f113bd00d61ed803500aa2834033889680a30fdc028408187ee004a03dc01301e6065c380862f041a05bc00f804a80a3281401a89e0808f03cc146808f02de026201cc00101e605d410581f704ce011c0db804b041a07840c9817100f60ed40a6402d87760a3c04f4007800e2222009c3d3005a0244009402d802600e401680510002008c024811680ab097412940398072004c1e98195095a020405c404f801a254a01cc3d3009e004c0248038809f00b40098001004617f404d811502be013c0008113022a173c12a815f0bfa012402a81a103ce0f6c465409b802606f400084ac80ab014c165829f00a902261fa80530a5e0b2c0cd8379084a13741af4081885a05040bf406b8352006a016c01307a6006e1ed80da8027006c4e680130046004c00d89dd13b625c449f82ab03160802009c01b0026272200dc06b004600b40e983d700360452035c02d0026074c1eb811502be049c027815902c9013e0f38972805b00b40118013005a277c040804f1236247c1a980dd1231013e17e804f141e03bc504404f809e282c15a80dc809f0bf4081835301d6086c018811101de019c1ed85a90b4e0aa4005800d023e013c50f85290b06053c277815f014604540e4806b011207bc07040819222279417f89e906a6019c4f1888b018e038a016c01313ee00b448b4069839e050a016ca03140e27841828a01055614140fa800d06b224aa00fc3d3039e0514089401387b2004c4e789cd12de24f400681348027004c00f81d30b7a057c016897f129208f44ff402d83a6069421982bb0b7a0f6404083e7050209fc17a82a714c500a60038100803f004c00f802913f601a4016888e80d324541198066805300b42fe8029123e246c48c83531202081403440298052226450782b500cd00a61ec83530202225444982ff09721b7c1028882803f004c00f891513fe27ec4a482ff001a13dc2d7865312fd007e014801307b217f400f8101026a262200fc895113203f443f401b82be252c07380ec8027006c0168013122d006e4fb801b0052004a00dc89f124e248c0b58902802722444a5800707b609c405085810692115c2b1852b0a22029c0af814f0232047400f801b013606ac19782dd071e004c1444101898e04442cd817881fb0bfc08840cd83ea0b1c066402987b200a2068c9e913be250406889728173051c05c827281db00342e94029828e09cc149822703da00a2075c353045d033615588b281970fd412b40c783920652058c00d038d0276005812881230124074408b809223aa039c049112d01c602488b68057051c149802a80d302c42e1860080730f6c50840158152031a007c015001d00ce4c6800380d2000a00bc8cd002e266a012c2ab0109005e001898b0016005c01c80250066264a012c3f3004900e64d18039012e266201cc90706a6034c2d7859b0dee29e414d899305ea0a9c1ea8282806704244cc84f90abe2674155803305350096012824a802f005c0848999133e002c27b85af0072264c17d803305e100e600b827b0495005e00b899f13460d4c038899300720aac4ce4071802e268c1a9899f00ae22144838067898e16bc117405786a6040200bc0170016267c4cc899307ea070a00bc3db1332005c4d0404587a2087a019c3550041005e1fa80348007000c019801680070114001899a808b000c0118992802f000c46680031336000c4d0800312620f4452a800300ae25744c78017134500de1e884ac8007000c4728003129604e40018037008a281c03389cf02ae2602033ca0703220fdc010814b03fe0572022c009000600dc03389d901d6284a01bc00311ca00dc0018139140e252c004800109fe12b44c08563049900de0018067139d000e0118002802f081418d824e8007000c4708017034e237409e88e6802f23942ef88ed11d622fc463831b04be16bc27b803700e5000e09c801713c2281c03389cf140200dc448800302c6079c4c040178272005c0d3803313d225044e480b712e500ce21b8a67008a10dc53383d103be04ac20c80330909005e09c801713d2279c4a0831b00e203f44b94071881202744b9405783220fdc183812302ba08340e080710195005e01b8057011602440108233016e081406688810006005a048c23301d9022e01b808b00ce27544e6893d02662222045ca1112a62264119813080af00dc03383f5001e024408581250012015c2f1808a824b22040b988a08217275449e89d3063600242f782ff121d03f61ab8009046e02dc4ea40ed942208e44a940cd93fa08e44a440cb824a012a063c3f5001d005e23f8017047d02961fa80ca8117024c51140738012001443e40698272029403489cf01da15f40968069004201cc10281a31335))) (q (q (ReplayFast.packedGroup 5 0x75400a4025800e26d4001c1370005006618d8058802b028404383488017067c46840078016001c074400980120034468401380021c040e283cc800f001c00580151399001e0088297000e008402280130032008c0934019803203dc0d682ab020900661fb81ad12220bfc08689e48027001c00c8025052e00440098020804b01144f04019801a252a009c139140e02141558a00800f04e40058007004a27244eb89d1055600c448740078272002c01289d700ae004c0058025121e04e44eb83530032001c444812f009a274c06f82f5015d006614b81390032001c45589d701e2274200cc3d1039a0a1c14981bf06fa006401682bc804b002c4e74013886e002c0088017004a004c4c783f701fe065c380822514a607fc01580b3041a012c0ed8499090e121418c84cf0076269c15283348057004400b803505962662009c0250022005c21b800b052e004c01b80b301fe065c380802102ee294c0ff820d052a012c0ed8499090e121418c84cf066a268a009c2970022005c01b83f701fe065c3808021044a294c0ff8295006a0b0403f85970a6a004c06c802b00b601dc0c0402b82a200aa01ac1530841009600880170016009401a8991134a0fdc01dc2cb0372017a01ac0250022005c4c889a5032e04241378089043900960088017086e00d44c88197060e25845298995135200944d540378022263a014c07506b20814021400b8052002c01b8041012e00ec0ec804701a60292023c1d9008e0f6c1e583c901aa0b2c045404783b200441fa84ad01aa0b2c037403b815a0f6c03888b3079e058c45a81a10076226a020c01b006f002c0148023006d00a6008800b133600a40208097133d01060088029002e00ee17d80ca805300444cc8931001a13dc2c589070b462672005c03b0016045c00ac0010091002e01d80110052005c020818700160f6c1e8808d002a01c2020c3d107b6022a01dc029027200ec470818701a100ee0088029002e04e400080b1006e010401d88e302d227fa01dc0b1026900a60148139000200ec023801b13d225cc4a08357024201244f34047805200ec0938139056627844f48845122225cc4ef8205010a0f6c51f8111151205ec52282cf05f20bdc0c280c88077000402781390152014c165852f012609f41cc82a700ba018c0328183029e158c28b84ff0076011a00dc0010035013e09c80370082013c4a489ff001a04ec0f3404f800204d409c85fd00ae013a020c011004100de09c823313ee245c4a58981140e03e400684f709fe13e4458859b0ac614fc02040298022264c01b80288087010c06080bd00fa14d40af859701c900de0008109006e) (ReplayFast.packedGroup 4 0x1c000815507ee004c030824311a201e44544009800a000c003800d121a00cc1fb800b002610cc0e28009138605240ad400d801a00140038001043e0fdc00580130866071400b815b02be0f6c492818d1431003e002800312d2004401080050006006c4b44005800a10cc005c00700022962002c023000a002c0038001043e045a005c0050046000c4d74005802a003c00189b9003a0bfc00180070002002c4dd8083136604d407d8005110d002e00180070be616bc1fb801300150076001890a8033005c1fb8012801f0064007800d002a001c0008155043e04d41ed8a170072285200cc00f002a001c000821f001a000409a81ae801f003c00380010106094a007c00f000e000410f810e801f001c1fe800f0022003400a800300020bfc10f80ab002e01b404a4015802a261c0038001043d00564c28015000e00041498287003e00b404f80210176009c1fe80ab005d00564808883000a0062003c003000e26b40038965003a00ac0128007126a242c01489bd06ae00544d9800f006226da014c0f5003b00ac0128007000224d448583f51366005452a89bc802b26dc00e88a7002a221c01480b711a100c645380c302ce01f2015c0250046001c4d7401d86aa00f4157822c802b001400080a108ae03dc28882a704fe0a0c14282f5003a)) (q (ReplayFast.packedGroup 2 0x410f80c48013001c00180050002087c08d80070002087c001800500120f6c49640098012001c1fb800b038a056c0af843300060014000821f06ae00fc1ed8956800700140018934801300140018009002224d2004c019000d00160068009000a006a006c003000a26d2004c003000a0024008890d001e) (ReplayFast.packedGroup 0 0x600140038001043e002c00480b48017000c09c8005000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16586 : (runProg 6 (evenMask 217) (s16586,get4 s16586 0) p16586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h5 h9 h35 h50 h51 h57 h67 h73 h74 h89 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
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
  have good : Claims4 f s16586 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R Z6302 u77 77),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1476,(R (R (R (R Z7777 u35 35) u99 99) u105 105) u118 118),Z1476,Z1476⟩,Z2749,Z3871⟩,⟨⟨Z472,(R (R (R Z6770 u35 35) u75 75) u99 99),Z472,Z472⟩,(R (R Z1762 u66 66) u97 97),Z3044,Z5097⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R (R Z7193 u35 35) u74 74) u77 77) u99 99),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2151,Z3326,Z5453⟩,⟨⟨(R Z1147 u118 118),(R (R (R (R Z7454 u35 35) u77 77) u99 99) u105 105),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2389 112),Z3620,(R (R Z5994 u35 35) u99 99)⟩⟩,⟨⟨⟨Z186,Z6398,Z186,Z186⟩,(R u32 Z1535 32),(R u119 (R Z2836 u115 115) 119),Z4757⟩,⟨⟨Z567,(R (R (R Z6923 u35 35) u75 75) u99 99),Z567,Z567⟩,(R (R Z1920 u69 69) u97 97),Z3109,Z5164⟩,⟨⟨(R Z957 u17 17),(R Z7270 u74 74),(R Z957 u17 17),(R Z957 u17 17)⟩,(R Z2214 u35 35),Z3394,Z5649⟩,⟨⟨(R u32 Z1209 32),(R (R Z7537 u35 35) u99 99),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2458 48),Z3677,Z6054⟩⟩,⟨⟨⟨Z293,(R Z6474 u118 118),Z293,Z293⟩,(R u96 Z1599 96),Z2962,Z4916⟩,⟨⟨Z671,(R Z7060 u75 75),Z671,Z671⟩,Z1977,Z3175,Z5236⟩,⟨⟨(R u116 Z1028 116),(R (R (R Z7353 u35 35) u75 75) u99 99),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u112 Z2279 112),Z3446,Z5741⟩,⟨⟨(R u89 Z1293 89),Z7611,(R u89 Z1293 89),(R u89 Z1293 89)⟩,(R u112 Z2484 112),Z3759,(R (R Z6134 u35 35) u99 99)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z6592 u35 35) u99 99),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1650 96),Z2996,Z5060⟩,⟨⟨Z738,(R (R Z7128 u35 35) u99 99),Z738,Z738⟩,(R u112 Z2058 112),Z3264,Z5272⟩,⟨⟨Z1101,(R (R Z7404 u77 77) u105 105),Z1101,Z1101⟩,(R Z2345 u77 77),Z3522,Z5855⟩,⟨⟨(R Z1411 u75 75),(R (R (R Z7734 u35 35) u99 99) u105 105),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u116 Z2671 116),Z3845,(R (R Z6208 u74 74) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z6318 u77 77),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u89 Z1497 89),(R (R (R Z7788 u35 35) u99 99) u118 118),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R (R Z2756 u50 50) u53 53),Z3877⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6820 u35 35) u99 99),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R (R Z1839 u35 35) u52 52),(R Z3051 u115 115),Z5127⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7212 u74 74),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2176,Z3333,Z5480⟩,⟨⟨(R u119 Z1178 119),(R (R (R Z7460 u35 35) u77 77) u99 99),(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R u48 Z2405 48),Z3639,(R Z6012 u118 118)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6410,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1557 96),(R (R Z2865 u52 52) u55 55),Z4775⟩,⟨⟨Z591,(R Z6964 u105 105),Z591,Z591⟩,Z1925,(R (R Z3131 u53 53) u57 57),Z5184⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7294 u75 75) u77 77),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R (R (R Z2239 u75 75) u99 99) u105 105),Z3412,Z5671⟩,⟨⟨(R u32 Z1219 32),(R (R Z7547 u105 105) u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2472 112),Z3701,(R Z6074 u105 105)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6536 u35 35) u99 99),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1606 96),Z2976,Z4957⟩,⟨⟨Z679,(R (R Z7077 u77 77) u118 118),Z679,Z679⟩,Z2018,Z3184,Z5253⟩,⟨⟨Z1036,(R (R (R Z7362 u35 35) u75 75) u99 99),Z1036,Z1036⟩,Z2300,Z3456,Z5745⟩,⟨⟨Z1307,(R (R Z7643 u35 35) u99 99),Z1307,Z1307⟩,(R u113 Z2508 113),Z3763,Z6158⟩⟩,⟨⟨⟨Z366,(R (R Z6600 u35 35) u99 99),Z366,Z366⟩,(R u96 Z1655 96),(R u51 Z3007 51),Z5065⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R (R Z7142 u35 35) u99 99),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,(R u112 Z2071 112),(R u48 (R u32 Z3284 32) 48),Z5293⟩,⟨⟨Z1114,(R (R Z7416 u77 77) u105 105),Z1114,Z1114⟩,(R u48 Z2351 48),Z3533,Z5864⟩,⟨⟨(R u32 Z1426 32),(R (R Z7740 u35 35) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u116 (R Z2675 u115 115) 116),Z3854,(R Z6240 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z146,(R Z6346 u77 77),Z146,Z146⟩,⟨(R Z1516 u77 77),(R (R Z7796 u35 35) u99 99),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u119 Z2817 119),Z3881⟩,⟨⟨Z519,(R (R (R Z6849 u35 35) u99 99) u105 105),Z519,Z519⟩,(R u116 Z1858 116),(R Z3077 u52 52),Z5141⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R (R Z7248 u35 35) u74 74) u99 99),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R (R Z2185 u74 74) u105 105),Z3352,Z5508⟩,⟨⟨(R u119 Z1187 119),(R Z7505 u105 105),(R u119 Z1187 119),(R u119 Z1187 119)⟩,(R u48 Z2409 48),Z3656,(R Z6034 u74 74)⟩⟩,⟨⟨⟨Z261,(R Z6422 u105 105),Z261,Z261⟩,(R u32 Z1573 32),(R u113 Z2924 113),Z4854⟩,⟨⟨Z621,(R (R (R Z7002 u35 35) u99 99) u105 105),Z621,Z621⟩,Z1943,Z3155,Z5192⟩,⟨⟨(R Z1014 u52 52),(R (R (R Z7311 u35 35) u75 75) u99 99),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u48 Z2249 48),Z3424,Z5704⟩,⟨⟨(R u96 Z1235 96),(R Z7590 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2476 112),Z3708,Z6092⟩⟩,⟨⟨⟨Z309,Z6566,Z309,Z309⟩,(R u32 Z1636 32),Z2985,Z5028⟩,⟨⟨Z697,(R (R Z7098 u35 35) u99 99),Z697,Z697⟩,(R u48 Z2035 48),(R Z3233 u55 55),Z5260⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z7368 u35 35) u75 75) u99 99),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2311,Z3495,Z5785⟩,⟨⟨(R u89 Z1338 89),(R (R (R Z7655 u35 35) u99 99) u118 118),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u116 (R u113 Z2551 113) 116),Z3816,(R (R Z6172 u74 74) u75 75)⟩⟩,⟨⟨⟨Z378,(R (R Z6634 u105 105) u118 118),Z378,Z378⟩,Z1712,(R u51 Z3019 51),Z5069⟩,⟨⟨(R Z775 u75 75),(R Z7147 u118 118),(R Z775 u75 75),(R Z775 u75 75)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u112 (R u96 Z3310 96) 112),Z5305⟩,⟨⟨Z1124,(R (R Z7427 u77 77) u105 105),Z1124,Z1124⟩,(R u48 Z2362 48),Z3589,Z5872⟩,⟨⟨(R u96 Z1444 96),(R Z7751 u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u116 (R Z2679 u115 115) 116),Z3860,(R (R (R Z6260 u35 35) u75 75) u99 99)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6368 u35 35) u99 99),Z159,Z159⟩,⟨(R u32 Z1531 32),(R Z7830 u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u119 Z2828 119),Z3886⟩,⟨⟨(R Z533 u9 9),(R (R Z6855 u35 35) u99 99),(R Z533 u9 9),(R Z533 u9 9)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u116 Z3087 116),Z5145⟩,⟨⟨(R u51 Z943 51),(R (R (R (R Z7260 u35 35) u74 74) u99 99) u118 118),(R u51 Z943 51),(R u51 Z943 51)⟩,Z2189,Z3380,Z5591⟩,⟨⟨(R u119 Z1193 119),(R (R Z7531 u35 35) u99 99),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u112 Z2431 112),Z3668,(R Z6044 u77 77)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z6458 u35 35) u99 99),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u32 Z1578 32),(R u113 (R u89 Z2937 89) 113),Z4904⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z7008 u35 35) u99 99),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z1968,Z3163,Z5213⟩,⟨⟨(R u116 Z1022 116),(R Z7331 u75 75),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u48 Z2259 48),Z3436,Z5727⟩,⟨⟨(R u89 Z1281 89),(R (R Z7602 u35 35) u99 99),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2480 112),Z3721,(R Z6110 u77 77)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R (R Z6575 u35 35) u99 99) u105 105),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1646 96),Z2990,Z5056⟩,⟨⟨Z724,Z7105,Z724,Z724⟩,(R u48 Z2045 48),(R u119 Z3248 119),Z5264⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z7397 u75 75),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,Z2315,Z3512,Z5816⟩,⟨⟨(R Z1383 u25 25),(R Z7660 u105 105),(R Z1383 u25 25),(R Z1383 u25 25)⟩,(R u113 Z2558 113),Z3830,(R Z6196 u74 74)⟩⟩,⟨⟨⟨Z403,(R Z6686 u118 118),Z403,Z403⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3032,Z5077⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7164 u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2143,Z3321,Z5362⟩,⟨⟨(R Z1143 u118 118),(R (R Z7448 u77 77) u118 118),(R Z1143 u118 118),(R Z1143 u118 118)⟩,(R u112 Z2376 112),Z3616,Z5956⟩,⟨⟨(R u96 Z1451 96),(R (R (R Z7771 u35 35) u99 99) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2724 113),Z3864,(R Z6282 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z6310 u77 77),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1482,(R (R (R Z7779 u35 35) u99 99) u105 105),Z1482,Z1482⟩,Z2750,Z3872⟩,⟨⟨Z475,(R (R (R Z6784 u35 35) u77 77) u99 99),Z475,Z475⟩,(R (R Z1763 u66 66) u97 97),(R Z3046 u115 115),Z5103⟩,⟨⟨Z883,(R (R (R Z7195 u74 74) u77 77) u105 105),Z883,Z883⟩,Z2154,Z3327,Z5455⟩,⟨⟨Z1148,(R (R (R (R Z7456 u35 35) u77 77) u99 99) u118 118),Z1148,Z1148⟩,(R u48 Z2402 48),Z3632,Z5998⟩⟩,⟨⟨⟨Z187,Z6400,Z187,Z187⟩,(R u96 Z1546 96),(R u119 (R Z2838 u115 115) 119),Z4763⟩,⟨⟨Z568,(R (R (R Z6937 u35 35) u77 77) u99 99),Z568,Z568⟩,(R (R Z1922 u69 69) u97 97),Z3115,Z5167⟩,⟨⟨Z967,(R (R (R Z7273 u74 74) u105 105) u118 118),Z967,Z967⟩,(R (R Z2236 u99 99) u105 105),Z3395,Z5652⟩,⟨⟨(R u32 Z1215 32),(R (R Z7538 u35 35) u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2461 48),Z3684,Z6062⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6492,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1600 96),Z2965,Z4926⟩,⟨⟨Z676,(R (R Z7063 u75 75) u118 118),Z676,Z676⟩,(R (R Z2002 u35 35) u55 55),Z3176,Z5240⟩,⟨⟨Z1029,(R (R Z7355 u75 75) u105 105),Z1029,Z1029⟩,(R u112 Z2281 112),Z3447,Z5742⟩,⟨⟨(R u89 (R u73 Z1296 73) 89),(R Z7615 u105 105),(R u89 (R u73 Z1296 73) 89),(R u89 (R u73 Z1296 73) 89)⟩,(R u112 Z2485 112),Z3760,Z6138⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6594 u35 35) u99 99),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1651 96),Z2998,Z5062⟩,⟨⟨Z739,(R (R Z7137 u35 35) u99 99),Z739,Z739⟩,(R u112 Z2061 112),(R u48 (R u32 Z3274 32) 48),Z5284⟩,⟨⟨Z1102,(R Z7410 u77 77),Z1102,Z1102⟩,(R (R Z2346 u77 77) u105 105),Z3524,Z5856⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z7736 u35 35) u99 99) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u116 Z2672 116),Z3847,(R (R Z6214 u74 74) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z6322 u77 77) u105 105),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1501,(R (R (R Z7790 u35 35) u99 99) u118 118),Z1501,Z1501⟩,(R (R Z2757 u50 50) u53 53),Z3878⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6839 u35 35) u99 99),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R (R Z1843 u35 35) u52 52),Z3055,Z5133⟩,⟨⟨Z920,(R (R (R Z7218 u35 35) u74 74) u99 99),Z920,Z920⟩,Z2179,Z3335,Z5488⟩,⟨⟨(R u119 Z1181 119),(R (R Z7492 u35 35) u99 99),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u48 Z2406 48),Z3641,Z6020⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6414 u35 35) u99 99),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1558 96),(R Z2866 u52 52),Z4779⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R (R Z6973 u35 35) u99 99),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,Z1930,Z3133,Z5185⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R (R Z7298 u35 35) u75 75) u77 77) u99 99),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R (R Z2240 u75 75) u99 99),Z3417,Z5679⟩,⟨⟨(R u32 Z1221 32),(R Z7551 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2473 112),Z3703,(R Z6076 u105 105)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6538,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1628 32),Z2978,Z5001⟩,⟨⟨Z680,(R Z7080 u77 77),Z680,Z680⟩,(R u119 Z2019 119),(R Z3208 u118 118),Z5257⟩,⟨⟨Z1042,(R (R (R (R Z7363 u35 35) u75 75) u99 99) u105 105),Z1042,Z1042⟩,Z2302,Z3488,Z5746⟩,⟨⟨Z1327,(R Z7645 u105 105),Z1327,Z1327⟩,(R u113 Z2515 113),Z3764,Z6160⟩⟩,⟨⟨⟨Z372,(R Z6602 u105 105),Z372,Z372⟩,(R u96 Z1656 96),Z3009,Z5066⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R (R Z7143 u35 35) u99 99),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,(R u112 Z2074 112),(R u112 (R u96 Z3300 96) 112),Z5298⟩,⟨⟨Z1115,(R Z7421 u77 77),Z1115,Z1115⟩,(R u48 Z2352 48),Z3564,Z5865⟩,⟨⟨(R u32 Z1430 32),(R Z7741 u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u116 (R Z2676 u115 115) 116),Z3855,(R Z6246 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z149,(R Z6348 u77 77),Z149,Z149⟩,⟨(R u32 Z1520 32),(R (R Z7798 u105 105) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u119 Z2821 119),Z3883⟩,⟨⟨Z521,(R (R (R Z6851 u35 35) u99 99) u118 118),Z521,Z521⟩,(R u116 Z1860 116),(R Z3078 u52 52),Z5142⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z7250 u74 74) u105 105),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R (R Z2186 u74 74) u105 105),Z3372,Z5537⟩,⟨⟨Z1188,(R (R Z7522 u35 35) u99 99),Z1188,Z1188⟩,(R u48 Z2410 48),Z3661,(R Z6036 u74 74)⟩⟩,⟨⟨⟨Z262,(R Z6430 u118 118),Z262,Z262⟩,(R u32 Z1574 32),(R u113 (R u89 Z2928 89) 113),Z4875⟩,⟨⟨Z622,(R (R (R Z7004 u35 35) u99 99) u118 118),Z622,Z622⟩,Z1946,Z3156,Z5197⟩,⟨⟨(R Z1015 u52 52),(R Z7322 u75 75),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u48 Z2253 48),Z3427,Z5706⟩,⟨⟨(R u96 Z1238 96),(R (R Z7597 u35 35) u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2477 112),Z3715,Z6098⟩⟩,⟨⟨⟨Z310,(R (R Z6572 u35 35) u99 99),Z310,Z310⟩,(R u32 Z1642 32),Z2987,Z5030⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z7099,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,(R u48 Z2038 48),Z3234,Z5261⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z7369 u35 35) u75 75) u99 99),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2312,Z3496,Z5801⟩,⟨⟨(R u89 Z1342 89),(R (R Z7657 u35 35) u99 99),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u116 (R u113 Z2552 113) 116),Z3823,(R (R Z6174 u74 74) u77 77)⟩⟩,⟨⟨⟨Z379,(R Z6650 u105 105),Z379,Z379⟩,Z1723,(R Z3022 u57 57),Z5070⟩,⟨⟨Z777,Z7149,Z777,Z777⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3317,Z5306⟩,⟨⟨Z1126,(R (R (R Z7444 u35 35) u77 77) u99 99),Z1126,Z1126⟩,(R u48 Z2363 48),Z3613,Z5883⟩,⟨⟨(R u96 Z1445 96),(R Z7753 u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u119 (R u113 Z2718 113) 119),Z3861,(R (R Z6266 u75 75) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z6370,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u32 Z1532 32),(R u119 Z2833 119),Z4736⟩,⟨⟨(R Z536 u9 9),(R (R Z6892 u35 35) u99 99),(R Z536 u9 9),(R Z536 u9 9)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3101,Z5146⟩,⟨⟨(R u51 Z946 51),(R (R (R Z7262 u35 35) u74 74) u99 99),(R u51 Z946 51),(R u51 Z946 51)⟩,Z2205,Z3384,Z5597⟩,⟨⟨(R u119 Z1194 119),(R (R (R Z7532 u35 35) u99 99) u105 105),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R u112 Z2436 112),Z3670,Z6046⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z6460 u35 35) u99 99),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u32 Z1580 32),Z2946,Z4906⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R (R Z7044 u35 35) u74 74) u99 99),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R Z1971 u118 118),Z3164,Z5217⟩,⟨⟨(R u116 Z1024 116),(R Z7333 u75 75),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u48 Z2260 48),Z3437,Z5732⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R (R Z7603 u35 35) u99 99),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,(R u112 Z2481 112),Z3724,Z6114⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z6576 u35 35) u99 99) u105 105),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1647 96),Z2991,Z5057⟩,⟨⟨Z735,Z7106,Z735,Z735⟩,(R u48 Z2047 48),(R u119 Z3254 119),Z5265⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z7401 u77 77),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,Z2335,Z3514,Z5842⟩,⟨⟨(R u89 Z1390 89),(R (R Z7668 u105 105) u118 118),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u51 (R u49 Z2590 49) 51),Z3831,(R (R (R Z6198 u35 35) u74 74) u99 99)⟩⟩,⟨⟨⟨Z404,(R Z6688 u118 118),Z404,Z404⟩,Z1749,Z3035,Z5083⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7166 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2144,Z3322,Z5368⟩,⟨⟨(R Z1144 u118 118),(R Z7450 u77 77),(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R u112 Z2377 112),Z3617,(R Z5962 u74 74)⟩,⟨⟨(R u96 Z1452 96),(R (R Z7773 u35 35) u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2725 113),Z3866,(R Z6288 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),(R (R (R Z6314 u35 35) u77 77) u99 99),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1486,(R (R (R Z7780 u35 35) u99 99) u105 105),Z1486,Z1486⟩,Z2754,Z3874⟩,⟨⟨Z478,(R (R Z6797 u35 35) u99 99),Z478,Z478⟩,Z1818,(R Z3047 u115 115),Z5104⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7205 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2156,Z3328,Z5459⟩,⟨⟨Z1159,(R (R (R Z7458 u35 35) u77 77) u99 99),Z1159,Z1159⟩,(R u48 Z2403 48),Z3635,(R Z6002 u105 105)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6402,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1547 96),(R u119 (R Z2839 u115 115) 119),Z4769⟩,⟨⟨Z588,(R (R Z6950 u35 35) u99 99),Z588,Z588⟩,(R (R Z1923 u69 69) u97 97),Z3121,Z5178⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7276 u74 74) u105 105),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R (R (R Z2237 u75 75) u99 99) u105 105),Z3397,Z5656⟩,⟨⟨(R u32 Z1216 32),(R Z7539 u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2466 48),Z3688,(R (R Z6066 u35 35) u99 99)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6533 u35 35) u99 99),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1601 96),(R (R Z2970 u50 50) u57 57),Z4931⟩,⟨⟨Z677,(R Z7066 u75 75),Z677,Z677⟩,Z2007,Z3181,Z5242⟩,⟨⟨(R u116 Z1030 116),(R (R Z7357 u75 75) u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u112 Z2285 112),Z3452,Z5743⟩,⟨⟨(R u89 (R u73 Z1299 73) 89),(R Z7617 u105 105),(R u89 (R u73 Z1299 73) 89),(R u89 (R u73 Z1299 73) 89)⟩,(R u112 Z2487 112),Z3761,(R Z6142 u105 105)⟩⟩,⟨⟨⟨Z353,(R (R Z6596 u35 35) u99 99),Z353,Z353⟩,(R u96 Z1653 96),Z2999,Z5063⟩,⟨⟨Z740,(R (R (R Z7138 u35 35) u99 99) u105 105),Z740,Z740⟩,(R u112 Z2067 112),(R u48 (R u32 Z3280 32) 48),Z5287⟩,⟨⟨Z1104,(R (R (R Z7414 u35 35) u77 77) u99 99),Z1104,Z1104⟩,(R (R Z2347 u77 77) u105 105),Z3525,Z5859⟩,⟨⟨(R u32 Z1424 32),(R (R Z7738 u35 35) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u116 Z2673 116),Z3848,(R (R Z6216 u74 74) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z6324 u77 77) u105 105),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u89 Z1503 89),(R (R Z7794 u35 35) u99 99),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R (R Z2759 u50 50) u53 53),Z3879⟩,⟨⟨Z517,Z6845,Z517,Z517⟩,(R Z1844 u52 52),Z3056,Z5137⟩,⟨⟨Z922,(R (R Z7220 u74 74) u105 105),Z922,Z922⟩,(R Z2183 u105 105),Z3337,Z5505⟩,⟨⟨(R u119 Z1184 119),(R Z7494 u105 105),(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u48 Z2407 48),Z3652,Z6026⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z6416 u35 35) u99 99),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1559 96),(R u119 (R u116 Z2873 116) 119),Z4808⟩,⟨⟨(R Z616 u75 75),(R (R Z6992 u35 35) u99 99),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1931,Z3152,Z5186⟩,⟨⟨Z989,(R (R Z7305 u75 75) u77 77),Z989,Z989⟩,(R (R (R Z2241 u75 75) u99 99) u105 105),Z3418,Z5687⟩,⟨⟨(R u96 Z1229 96),(R (R Z7569 u35 35) u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2474 112),Z3704,(R Z6082 u118 118)⟩⟩,⟨⟨⟨Z300,(R Z6550 u118 118),Z300,Z300⟩,(R u32 Z1629 32),Z2979,Z5007⟩,⟨⟨Z694,(R (R Z7086 u35 35) u99 99),Z694,Z694⟩,(R Z2025 u99 99),(R Z3210 u118 118),Z5258⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R (R (R Z7365 u35 35) u75 75) u99 99) u118 118),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,Z2305,Z3491,Z5749⟩,⟨⟨Z1333,(R (R Z7652 u35 35) u99 99),Z1333,Z1333⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3810,Z6162⟩⟩,⟨⟨⟨Z375,(R Z6610 u118 118),Z375,Z375⟩,(R u96 Z1657 96),(R u51 Z3016 51),Z5067⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z7144 u35 35) u99 99),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,Z2084,(R u112 (R u96 Z3306 96) 112),Z5303⟩,⟨⟨Z1121,(R Z7422 u77 77),Z1121,Z1121⟩,(R u48 Z2360 48),Z3566,Z5870⟩,⟨⟨(R u32 Z1431 32),Z7747,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u116 (R Z2677 u115 115) 116),Z3858,(R Z6254 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z150,Z6354,Z150,Z150⟩,⟨(R u32 Z1522 32),Z7815,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u119 Z2822 119),Z3884⟩,⟨⟨Z522,(R (R Z6853 u35 35) u99 99),Z522,Z522⟩,(R Z1866 u99 99),(R u116 Z3080 116),Z5143⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R (R Z7257 u35 35) u74 74) u99 99),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R (R Z2187 u74 74) u105 105),Z3375,Z5540⟩,⟨⟨(R u119 Z1189 119),(R Z7524 u105 105),(R u119 Z1189 119),(R u119 Z1189 119)⟩,(R u48 Z2411 48),Z3665,(R Z6040 u75 75)⟩⟩,⟨⟨⟨Z263,Z6446,Z263,Z263⟩,(R u32 Z1575 32),(R u113 Z2930 113),Z4900⟩,⟨⟨Z628,(R (R Z7006 u35 35) u99 99),Z628,Z628⟩,Z1950,Z3157,Z5203⟩,⟨⟨Z1018,(R (R (R Z7323 u35 35) u75 75) u99 99),Z1018,Z1018⟩,(R u48 Z2254 48),Z3433,Z5707⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7598 u35 35) u99 99) u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2478 112),Z3716,Z6100⟩⟩,⟨⟨⟨Z320,(R (R (R Z6573 u35 35) u99 99) u105 105),Z320,Z320⟩,(R u96 Z1643 96),Z2988,Z5042⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z7102 u118 118),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,(R u48 Z2039 48),(R Z3235 u55 55),Z5262⟩,⟨⟨Z1070,(R (R Z7381 u75 75) u105 105),Z1070,Z1070⟩,Z2313,Z3505,Z5813⟩,⟨⟨(R Z1359 u74 74),(R (R Z7658 u35 35) u99 99),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u113 Z2556 113),Z3827,(R Z6178 u74 74)⟩⟩,⟨⟨⟨Z380,(R Z6678 u118 118),Z380,Z380⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3026,Z5071⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7153 u105 105) u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2136,Z3318,Z5309⟩,⟨⟨Z1127,(R Z7445 u77 77),Z1127,Z1127⟩,(R u48 Z2364 48),Z3614,Z5907⟩,⟨⟨(R u96 Z1446 96),Z7768,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u119 (R u113 Z2719 113) 119),Z3862,(R (R Z6274 u75 75) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R Z6374 u105 105),(R Z163 u2 2),(R Z163 u2 2)⟩,(R u32 Z1533 32),(R u119 (R Z2834 u115 115) 119),Z4745⟩,⟨⟨(R Z538 u9 9),(R (R (R Z6908 u35 35) u74 74) u99 99),(R Z538 u9 9),(R Z538 u9 9)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3105,Z5147⟩,⟨⟨(R u51 Z954 51),(R (R (R Z7263 u35 35) u74 74) u99 99),(R u51 Z954 51),(R u51 Z954 51)⟩,(R Z2210 u35 35),Z3385,Z5603⟩,⟨⟨Z1195,(R (R (R Z7534 u35 35) u99 99) u118 118),Z1195,Z1195⟩,(R u112 Z2437 112),Z3672,Z6050⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6462,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u32 Z1581 32),Z2958,Z4910⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7045 u74 74),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R Z1974 u118 118),Z3166,Z5224⟩,⟨⟨(R u116 Z1025 116),(R (R (R Z7334 u35 35) u75 75) u99 99),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u48 Z2261 48),Z3439,Z5733⟩,⟨⟨(R u89 (R u73 Z1290 73) 89),(R (R Z7604 u35 35) u99 99),(R u89 (R u73 Z1290 73) 89),(R u89 (R u73 Z1290 73) 89)⟩,(R u112 Z2482 112),Z3756,Z6122⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z6582 u35 35) u99 99) u118 118),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1648 96),Z2993,Z5058⟩,⟨⟨Z736,(R (R Z7109 u35 35) u99 99),Z736,Z736⟩,(R u48 Z2048 48),(R u119 Z3257 119),Z5266⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R (R Z7402 u35 35) u77 77) u99 99),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,(R (R Z2343 u77 77) u105 105),Z3517,Z5849⟩,⟨⟨(R u89 Z1397 89),(R Z7672 u105 105),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u116 Z2669 116),Z3832,(R Z6202 u74 74)⟩⟩,⟨⟨⟨Z405,(R (R Z6739 u35 35) u99 99),Z405,Z405⟩,Z1750,Z3038,Z5093⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R (R Z7179 u35 35) u74 74) u75 75) u99 99),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2145,Z3323,Z5414⟩,⟨⟨(R Z1145 u118 118),(R Z7452 u77 77),(R Z1145 u118 118),(R Z1145 u118 118)⟩,(R u112 Z2385 112),Z3618,(R Z5964 u74 74)⟩,⟨⟨(R u96 Z1456 96),(R (R Z7774 u35 35) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2726 113),Z3868,(R Z6290 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R (R (R Z6316 u35 35) u77 77) u99 99),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1488 u25 25),(R (R (R Z7781 u35 35) u99 99) u105 105),(R Z1488 u25 25),(R Z1488 u25 25)⟩,(R (R Z2755 u50 50) u53 53),Z3875⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R (R Z6809 u35 35) u99 99),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,Z1831,(R Z3049 u115 115),Z5110⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z7206 u35 35) u74 74) u99 99),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2162,Z3331,Z5474⟩,⟨⟨Z1160,(R (R (R Z7459 u35 35) u77 77) u99 99),Z1160,Z1160⟩,(R u48 Z2404 48),Z3637,(R Z6010 u118 118)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6404,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1556 96),Z2840,Z4773⟩,⟨⟨Z590,(R (R Z6962 u35 35) u99 99),Z590,Z590⟩,Z1924,(R (R Z3130 u53 53) u57 57),Z5183⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7277 u74 74) u105 105),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R (R Z2238 u75 75) u105 105),Z3399,Z5658⟩,⟨⟨(R u32 Z1218 32),Z7545,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2471 48),Z3697,Z6070⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6534 u35 35) u99 99),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1604 96),(R (R Z2971 u50 50) u57 57),Z4932⟩,⟨⟨Z678,(R (R (R Z7073 u35 35) u77 77) u99 99),Z678,Z678⟩,(R u119 Z2017 119),Z3182,Z5247⟩,⟨⟨(R u116 Z1031 116),(R Z7359 u75 75),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2295,Z3454,Z5744⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),Z7632,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R u113 Z2507 113),Z3762,(R Z6150 u118 118)⟩⟩,⟨⟨⟨Z354,(R (R Z6598 u35 35) u99 99),Z354,Z354⟩,(R u96 Z1654 96),(R u51 Z3004 51),Z5064⟩,⟨⟨Z741,(R (R (R Z7140 u35 35) u99 99) u118 118),Z741,Z741⟩,(R u112 Z2070 112),(R u48 (R u32 Z3283 32) 48),Z5292⟩,⟨⟨Z1105,(R Z7415 u77 77),Z1105,Z1105⟩,(R u48 Z2349 48),Z3528,Z5862⟩,⟨⟨(R u32 Z1425 32),(R (R Z7739 u35 35) u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u116 Z2674 116),Z3849,(R Z6224 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6332 u77 77) u118 118),Z141,Z141⟩,⟨(R u89 Z1510 89),(R (R Z7795 u35 35) u99 99),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u119 Z2815 119),Z3880⟩,⟨⟨Z518,(R (R Z6848 u35 35) u99 99),Z518,Z518⟩,(R u116 Z1856 116),Z3075,Z5140⟩,⟨⟨Z927,(R (R (R Z7229 u35 35) u74 74) u99 99),Z927,Z927⟩,(R (R Z2184 u74 74) u105 105),Z3339,Z5507⟩,⟨⟨Z1186,(R (R Z7503 u35 35) u99 99),Z1186,Z1186⟩,(R u48 Z2408 48),Z3654,Z6030⟩⟩,⟨⟨⟨Z247,Z6418,Z247,Z247⟩,(R u96 Z1560 96),(R u113 Z2921 113),Z4848⟩,⟨⟨(R Z617 u74 74),(R (R Z7001 u35 35) u99 99),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1934,Z3153,Z5189⟩,⟨⟨Z992,(R (R Z7306 u75 75) u77 77),Z992,Z992⟩,(R u48 Z2247 48),Z3420,Z5692⟩,⟨⟨(R u96 Z1232 96),(R (R Z7588 u35 35) u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2475 112),Z3706,(R Z6084 u118 118)⟩⟩,⟨⟨⟨Z308,(R Z6552 u118 118),Z308,Z308⟩,(R u32 Z1633 32),Z2984,Z5024⟩,⟨⟨Z695,Z7095,Z695,Z695⟩,(R u48 Z2032 48),Z3211,Z5259⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z7367 u35 35) u75 75) u99 99),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2308,Z3493,Z5760⟩,⟨⟨(R u89 Z1335 89),(R (R (R Z7653 u35 35) u99 99) u105 105),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u116 (R u113 Z2550 113) 116),Z3813,Z6166⟩⟩,⟨⟨⟨Z377,Z6626,Z377,Z377⟩,(R u96 Z1658 96),(R u51 Z3017 51),Z5068⟩,⟨⟨(R Z774 u77 77),(R Z7145 u105 105),(R Z774 u77 77),(R Z774 u77 77)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R u112 (R u96 Z3309 96) 112),Z5304⟩,⟨⟨Z1122,(R (R (R Z7425 u35 35) u77 77) u99 99),Z1122,Z1122⟩,(R u48 Z2361 48),Z3572,Z5871⟩,⟨⟨(R u32 Z1432 32),(R (R Z7749 u105 105) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u116 (R Z2678 u115 115) 116),Z3859,(R (R (R Z6258 u35 35) u75 75) u99 99)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6366 u35 35) u99 99),Z158,Z158⟩,⟨(R u32 Z1523 32),Z7817,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u119 Z2823 119),Z3885⟩,⟨⟨Z531,(R (R Z6854 u35 35) u99 99),Z531,Z531⟩,Z1871,(R u116 Z3086 116),Z5144⟩,⟨⟨Z936,(R (R (R (R Z7258 u35 35) u74 74) u99 99) u105 105),Z936,Z936⟩,(R Z2188 u74 74),Z3378,Z5541⟩,⟨⟨(R u119 Z1190 119),Z7528,(R u119 Z1190 119),(R u119 Z1190 119)⟩,(R u112 Z2429 112),Z3666,(R Z6042 u77 77)⟩⟩,⟨⟨⟨Z267,Z6454,Z267,Z267⟩,(R u32 Z1576 32),(R u113 (R u89 Z2934 89) 113),Z4903⟩,⟨⟨Z634,(R (R Z7007 u35 35) u99 99),Z634,Z634⟩,Z1957,Z3158,Z5211⟩,⟨⟨(R u116 Z1019 116),(R Z7330 u75 75),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2255 48),Z3434,Z5712⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7600 u35 35) u99 99) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2479 112),Z3719,(R Z6102 u74 74)⟩⟩,⟨⟨⟨(R Z321 u5 5),(R (R (R Z6574 u35 35) u99 99) u105 105),(R Z321 u5 5),(R Z321 u5 5)⟩,(R u96 Z1644 96),Z2989,Z5053⟩,⟨⟨(R Z723 u74 74),Z7104,(R Z723 u74 74),(R Z723 u74 74)⟩,(R u48 Z2044 48),(R Z3236 u55 55),Z5263⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z7395 u75 75),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,Z2314,Z3510,Z5815⟩,⟨⟨Z1360,(R (R Z7659 u35 35) u99 99),Z1360,Z1360⟩,(R u113 Z2557 113),Z3829,(R Z6186 u74 74)⟩⟩,⟨⟨⟨Z385,(R Z6680 u118 118),Z385,Z385⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3031,Z5072⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7157 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2140,Z3319,Z5312⟩,⟨⟨Z1129,(R (R Z7446 u77 77) u105 105),Z1129,Z1129⟩,(R u112 Z2375 112),Z3615,Z5951⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z7769 u35 35) u99 99) u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u119 (R u113 Z2720 113) 119),Z3863,(R (R Z6276 u75 75) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),(R Z6384 u118 118),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u32 Z1534 32),(R u119 (R Z2835 u115 115) 119),Z4751⟩,⟨⟨Z565,(R (R Z6910 u74 74) u105 105),Z565,Z565⟩,Z1899,Z3108,Z5152⟩,⟨⟨(R u51 Z955 51),(R (R (R Z7264 u35 35) u74 74) u99 99),(R u51 Z955 51),(R u51 Z955 51)⟩,Z2212,Z3393,Z5624⟩,⟨⟨(R u32 Z1206 32),(R (R Z7536 u35 35) u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2457 48),Z3675,Z6052⟩⟩,⟨⟨⟨Z289,(R Z6466 u105 105),Z289,Z289⟩,(R u32 Z1582 32),Z2959,Z4912⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z7059 u35 35) u75 75) u99 99),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R Z1976 u118 118),Z3167,Z5230⟩,⟨⟨Z1027,(R (R Z7336 u75 75) u105 105),Z1027,Z1027⟩,(R u112 Z2273 112),Z3445,Z5738⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R Z7605 u105 105),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,(R u112 Z2483 112),Z3758,Z6130⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z6584 u35 35) u99 99) u118 118),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1649 96),Z2994,Z5059⟩,⟨⟨Z737,Z7115,Z737,Z737⟩,(R u48 Z2050 48),Z3260,Z5267⟩,⟨⟨Z1095,(R Z7403 u77 77),Z1095,Z1095⟩,(R (R Z2344 u77 77) u105 105),Z3521,Z5852⟩,⟨⟨(R u89 Z1401 89),(R (R Z7733 u35 35) u99 99),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u116 Z2670 116),Z3842,(R (R Z6206 u74 74) u105 105)⟩⟩,⟨⟨⟨Z471,(R (R (R Z6755 u35 35) u74 74) u99 99),Z471,Z471⟩,(R (R Z1761 u66 66) u97 97),Z3041,Z5095⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7186 u74 74) u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2146,Z3325,Z5436⟩,⟨⟨(R Z1146 u118 118),(R (R (R Z7453 u35 35) u77 77) u99 99),(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R u112 Z2386 112),Z3619,Z5982⟩,⟨⟨Z1466,(R (R Z7775 u35 35) u99 99),Z1466,Z1466⟩,Z2748,Z3869,(R Z6296 u77 77)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16586 ok16586)
