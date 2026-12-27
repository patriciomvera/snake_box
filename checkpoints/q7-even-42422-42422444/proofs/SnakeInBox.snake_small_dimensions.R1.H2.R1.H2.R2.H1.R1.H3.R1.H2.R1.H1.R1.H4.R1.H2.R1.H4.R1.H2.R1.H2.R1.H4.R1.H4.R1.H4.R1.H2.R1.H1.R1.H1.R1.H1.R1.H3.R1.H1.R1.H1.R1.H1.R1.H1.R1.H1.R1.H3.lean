import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s20061 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 8657453092) (lf 1204359) (lf 1204359)) (node (lf 65424633258007) (lf 84664811470868) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990887) (lf 1126015363751493674) (lf 1990887) (lf 1990887)) (lf 3375473)) (node (node (lf 10035244966473436856328) (lf 111055640756232) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 4228341807) (lf 82466727821334) (lf 4228341807) (lf 4228341807)) (lf 1974385) (lf 954852741401444376)) (node (node (lf 86441664369572614550798358) (lf 1107962482066096140) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8634004080183119200394) (lf 882790193923768346) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139105067180221) (lf 94568939716652)) (node (node (lf 1433647) (lf 9224065669270903930894) (lf 1433647) (lf 1433647)) (node (lf 14295908548) (lf 1126027458379579428) (lf 14295908548) (lf 14295908548)) (lf 3457327) (lf 963883580894396494))) (node (node (node (lf 10134610055) (lf 891789696731021320) (lf 10134610055) (lf 10134610055)) (node (lf 3825541145) (lf 7382269972) (lf 3825541145) (lf 3825541145)) (node (lf 1621361844068098120) (lf 909835981346619442) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3506553)) (node (node (lf 47832447000599) (lf 3355787272) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 1107967979624382486) (lf 1564861) (lf 1564861)) (lf 66528305913909) (lf 954852741669879836)) (node (node (lf 29140078370853) (lf 1098955282677268492) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906480325) (lf 2818883620) (lf 15906480325) (lf 15906480325)) (lf 3187075) (lf 819754099167117364)) (node (node (lf 3288719405) (lf 1044913185855160334) (lf 3288719405) (lf 3288719405)) (node (lf 135254360342726) (lf 7382384678) (lf 135254360342726) (lf 135254360342726)) (lf 3408193) (lf 138549404876924))) (node (node (node (lf 1155085) (lf 84664140333064) (lf 1155085) (lf 1155085)) (node (lf 67623924883483) (lf 115454224187412) (lf 67623924883483) (lf 67623924883483)) (node (lf 8255266859) (lf 1126029657402867762) (lf 8255266859) (lf 8255266859)) (lf 734172510832263184)) (node (node (lf 1253526) (lf 108859033698312) (lf 1253526) (lf 1253526)) (node (lf 112163609419970) (lf 909809595483504662) (lf 112163609419970) (lf 112163609419970)) (lf 1684412239320891446) (lf 963859941058854942)) (node (node (lf 31338833174537) (lf 1098955282677383180) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165199) (lf 7382319140) (lf 13893165199) (lf 13893165199)) (lf 3457297) (lf 954863187500105782)) (node (node (lf 16174686381) (lf 891790796242960398) (lf 16174686381) (lf 16174686381)) (node (lf 52232909905995) (lf 1126015363751493670) (lf 52232909905995) (lf 52232909905995)) (lf 3342667) (lf 9297870665461944008728))) (node (node (node (lf 43433863553039) (lf 1044917583901540360) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074909) (lf 1107993268392067092) (lf 4094074909) (lf 4094074909)) (node (lf 132507057627309) (lf 1044946171607187530) (lf 132507057627309) (lf 132507057627309)) (lf 89619862372368)) (node (node (lf 8043492070650799079562) (lf 639588115719241740) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57729259987013) (lf 882790193923670042) (lf 57729259987013) (lf 57729259987013)) (lf 69827243499579) (lf 963862690173468712)) (node (node (lf 1417261) (lf 1107962482066833420) (lf 1417261) (lf 1417261)) (node (lf 185823237144659) (lf 1062957271447273508) (lf 185823237144659) (lf 185823237144659)) (lf 3490079) (lf 918844288233209928)) (node (node (lf 64324987412501) (lf 909805197436993550) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820701) (lf 945863679390810154) (lf 6241820701) (lf 6241820701)) (lf 3473761) (lf 927825094578389016)))) (node (node (node (node (lf 1335443) (lf 108860308766756) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123407757334) (lf 909811792090447892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925283) (lf 129749754937386) (lf 1925283) (lf 1925283)) (lf 3506545)) (node (node (lf 14161207443) (lf 7382269960) (lf 14161207443) (lf 14161207443)) (node (lf 4228309023) (lf 1044917583901655062) (lf 4228309023) (lf 4228309023)) (lf 13577380161132188991536) (lf 89620399194136)) (node (node (lf 105014032031895) (lf 8707556834106585333772) (lf 105014032031895) (lf 105014032031895)) (node (lf 59928551710789) (lf 1062934181702942746) (lf 59928551710789) (lf 59928551710789)) (lf 139104597409980) (lf 819750800632234030)) (node (node (lf 25841409253391) (lf 882783596853886990) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254355) (lf 134148204118052) (lf 65426915254355) (lf 65426915254355)) (lf 3309875) (lf 1080980469741125716))) (node (node (node (lf 2751602697) (lf 76973196017672) (lf 2751602697) (lf 2751602697)) (node (lf 12416639145) (lf 2818883604) (lf 12416639145) (lf 12416639145)) (node (lf 131957033582792) (lf 1126008766681628722) (lf 131957033582792) (lf 131957033582792)) (lf 3277179)) (node (node (lf 100615985504407) (lf 7382319112) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548465) (lf 909809593067323414) (lf 1548465) (lf 1548465)) (lf 139104664330421) (lf 756694358199435294)) (node (node (lf 30239724216359) (lf 1062926485121449996) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062962225558880396) (lf 115454224154660) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3350935) (lf 927840490224205876)) (node (node (lf 3288703017) (lf 1125977980355788814) (lf 3288703017) (lf 3288703017)) (node (lf 5973401685) (lf 107759522054182) (lf 5973401685) (lf 5973401685)) (lf 3522881) (lf 7379400274593406222360))) (node (node (node (lf 42334217707533) (lf 3355607048) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001394393243) (lf 134148203560980) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846250187) (lf 1044942873072304196) (lf 16846250187) (lf 16846250187)) (lf 783715955024183312)) (node (node (lf 1269787) (lf 1062977062656868360) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 1125982378402889750) (lf 47834058006599) (lf 47834058006599)) (lf 1112522164304265398) (lf 1134996726899245086)) (node (node (lf 89464347826477860678582280) (lf 9076680866765797359628) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695945) (lf 107756703334436) (lf 1695945) (lf 1695945)) (lf 3408153) (lf 100066497855542)) (node (node (lf 32439284441139) (lf 78072707956750) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626072629275) (lf 134148204118054) (lf 67626072629275) (lf 67626072629275)) (lf 3457359) (lf 7600815246673852039192))) (node (node (node (lf 96217938927759) (lf 84665214124040) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107381) (lf 111058056986644) (lf 12685107381) (lf 12685107381)) (node (lf 1080994218401956012) (lf 1107996566927294538) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 774708756306296856)) (node (node (lf 15944730714125) (lf 639588120282644492) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460469257547055112) (lf 84669777625114) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1135045111048913114) (lf 1134999476013858856)) (node (node (lf 24741897609229) (lf 78068681179150) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 945864778902454308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260711) (lf 981894680869027912)) (node (node (lf 12617973941) (lf 9003056021156922195982) (lf 12617973941) (lf 12617973941)) (node (lf 6376087631) (lf 1107993268392067114) (lf 6376087631) (lf 6376087631)) (lf 3162467) (lf 693632416597884942)))) (node (node (node (node (lf 303113) (lf 108860308766758) (lf 303113) (lf 303113)) (node (lf 135252682399894) (lf 2818867220) (lf 135252682399894) (lf 135252682399894)) (node (lf 16577798375) (lf 1126035154961088554) (lf 16577798375) (lf 16577798375)) (lf 3211639)) (node (node (lf 3556974613) (lf 3355754504) (lf 3556974613) (lf 3556974613)) (node (lf 8523341855) (lf 1125982378402283542) (lf 8523341855) (lf 8523341855)) (lf 16846332147) (lf 774708756574732316)) (node (node (lf 87421510402190) (lf 76969169682444) (lf 87421510402190) (lf 87421510402190)) (node (lf 59928551661581) (lf 9224254827052323602458) (lf 59928551661581) (lf 59928551661581)) (lf 115457138711704186634747966) (lf 927837191689322542)) (node (node (lf 61026049777679) (lf 1062927584633061390) (lf 61026049777679) (lf 61026049777679)) (node (lf 47834326425623) (lf 107756703268902) (lf 47834326425623) (lf 47834326425623)) (lf 3424565) (lf 117658683899990))) (node (node (node (lf 40134926016521) (lf 78067875823624) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416524441) (lf 115454224154644) (lf 12416524441) (lf 12416524441)) (node (lf 7449976939) (lf 1107996566926999602) (lf 7449976939) (lf 7449976939)) (lf 3506557)) (node (node (lf 6715326495144419672198) (lf 127550328553480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1630403) (lf 1125982378402332694) (lf 1630403) (lf 1630403)) (lf 1135041812513849524) (lf 819744752982736926)) (node (node (lf 161631833538599) (lf 882782497342308364) (lf 161631833538599) (lf 161631833538599)) (node (lf 43435743043599) (lf 134148203528228) (lf 43435743043599) (lf 43435743043599)) (lf 3514795) (lf 1080962877555081268)) (node (node (lf 7583703081) (lf 909805195020812302) (lf 7583703081) (lf 7583703081)) (node (lf 5973385289) (lf 108859033698342) (lf 5973385289) (lf 5973385289)) (lf 3293511) (lf 6420178589958019465240))) (node (node (node (lf 774704907479523466) (lf 127550328307720) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 137451571470490) (lf 111055640870932) (lf 137451571470490) (lf 137451571470490)) (node (lf 62129722466349) (lf 1107993268392411204) (lf 62129722466349) (lf 62129722466349)) (lf 900809545336029200)) (node (node (lf 50031738740763) (lf 1126027458379579400) (lf 50031738740763) (lf 50031738740763)) (node (lf 179226167328839) (lf 84665751076890) (lf 179226167328839) (lf 179226167328839)) (lf 66528440295481) (lf 878297596123529256)) (node (node (lf 15570763945) (lf 9076707888363561631756) (lf 15570763945) (lf 15570763945)) (node (lf 1974477) (lf 127550328553508) (lf 1974477) (lf 1974477)) (lf 3293467) (lf 927843788759089210)) (node (node (lf 1482805) (lf 882783599672721422) (lf 1482805) (lf 1482805)) (node (lf 138003407790235) (lf 107756703334442) (lf 138003407790235) (lf 138003407790235)) (lf 3293523) (lf 7379517368183718068248))) (node (node (node (lf 7600770206283894702214) (lf 1044919782924828680) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685058221) (lf 693636808403271702) (lf 12685058221) (lf 12685058221)) (node (lf 69826572574799) (lf 1099005860212752488) (lf 69826572574799) (lf 69826572574799)) (lf 810737553325326360)) (node (node (lf 85837127663781805736230924) (lf 76968230027276) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15638012101) (lf 891797393312661530) (lf 15638012101) (lf 15638012101)) (lf 9298289549712696230074) (lf 819749701120606252)) (node (node (lf 59926403915789) (lf 675618011981463566) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1098987168514752548) (lf 1744981) (lf 1744981)) (lf 3162411) (lf 927853684363739212)) (node (node (lf 1499191) (lf 1107963581578461198) (lf 1499191) (lf 1499191)) (node (lf 6376054815) (lf 1126008766681628714) (lf 6376054815) (lf 6376054815)) (lf 3309923) (lf 2416189460)))) (node (node (node (node (lf 565261) (lf 76968364179464) (lf 565261) (lf 565261)) (node (lf 3825655833) (lf 111055640756244) (lf 3825655833) (lf 3825655833)) (node (lf 66528037642313) (lf 1062957271447273522) (lf 66528037642313) (lf 66528037642313)) (lf 3408249)) (node (node (lf 5704687637) (lf 127550328455176) (lf 5704687637) (lf 5704687637)) (node (lf 12819292335) (lf 909809593067290646) (lf 12819292335) (lf 12819292335)) (lf 16846315731) (lf 837759151358033948)) (node (node (lf 270367) (lf 945832893064970252) (lf 270367) (lf 270367)) (node (lf 13758980237) (lf 9224434971037418749978) (lf 13758980237) (lf 13758980237)) (lf 1056895) (lf 1080959579020197934)) (node (node (lf 11812593806) (lf 882783596853903374) (lf 11812593806) (lf 11812593806)) (node (lf 135804116164807) (lf 107756703334438) (lf 135804116164807) (lf 135804116164807)) (lf 3506491) (lf 1135039058432458864))) (node (node (node (lf 13624254603) (lf 1044913185854963720) (lf 13624254603) (lf 13624254603)) (node (lf 33539064422427) (lf 135247849373716) (lf 33539064422427) (lf 33539064422427)) (node (lf 8255299691) (lf 127550731649074) (lf 8255299691) (lf 8255299691)) (lf 3473791)) (node (node (lf 84628054252200188107210772) (lf 1044942872669356040) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 46734412161093) (lf 1107967979624480790) (lf 46734412161093) (lf 46734412161093)) (lf 66528440148023) (lf 900827138461597726)) (node (node (lf 22542605918217) (lf 1062926485121482764) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920488879339945998) (lf 108856349114404) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3293455) (lf 837769597188259894)) (node (node (lf 11879702673) (lf 78072707891214) (lf 11879702673) (lf 11879702673)) (node (lf 5973286937) (lf 1126010965704917030) (lf 5973286937) (lf 5973286937)) (lf 3195211) (lf 7379409281792660979736))) (node (node (node (lf 918828892453732493) (lf 137447140917256) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094124077) (lf 7382384660) (lf 4094124077) (lf 4094124077)) (node (lf 13429734148749316948012) (lf 1044943972583931974) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 963859940119330832)) (node (node (lf 120407194837147) (lf 137447141654536) (lf 120407194837147) (lf 120407194837147)) (node (lf 8486430125394151096454) (lf 1044919782924910618) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 113643749955257345633878072) (lf 900812295390167080)) (node (node (lf 1342104577880981547) (lf 9076842996352382992396) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1974417) (lf 137447141163044) (lf 1974417) (lf 1974417)) (lf 3473693) (lf 1080966176089964602)) (node (node (lf 33538661834773) (lf 891790798927478798) (lf 33538661834773) (lf 33538661834773)) (node (lf 137453651968154) (lf 129749620244522) (lf 137453651968154) (lf 137453651968154)) (lf 3318163) (lf 7600959361861928157208))) (node (node (node (lf 9346855575561) (lf 2818867208) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091053) (lf 693636813369327638) (lf 16980091053) (lf 16980091053)) (node (lf 69826438094895) (lf 1126035154961088622) (lf 69826438094895) (lf 69826438094895)) (lf 900809545872900120)) (node (node (lf 12617752716) (lf 882782497342128140) (lf 12617752716) (lf 12617752716)) (node (lf 1486246156383649867) (lf 1062934181702877210) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 114852675792889672121417788) (lf 927836092177694764)) (node (node (lf 103365905588364) (lf 693632410356760590) (lf 103365905588364) (lf 103365905588364)) (node (lf 64327135158293) (lf 115456103563300) (lf 64327135158293) (lf 64327135158293)) (lf 3309867) (lf 1080976071694614604)) (node (node (lf 65424767508503) (lf 82466190835732) (lf 65424767508503) (lf 65424767508503)) (node (lf 1056861) (lf 111058056986666) (lf 1056861) (lf 1056861)) (lf 3244397) (lf 84669777584154))))) (node (node (node (node (node (lf 1335431) (lf 107756703219745) (lf 1335431) (lf 1335431)) (node (lf 34638307581975) (lf 84664945688596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892547) (lf 127550731649066) (lf 1892547) (lf 1892547)) (lf 3441009)) (node (node (lf 9731956877) (lf 115454224138248) (lf 9731956877) (lf 9731956877)) (node (lf 4228341791) (lf 882787994900398102) (lf 4228341791) (lf 4228341791)) (lf 62129856946281) (lf 963859940656201752)) (node (node (lf 86441664369572614550798350) (lf 693631310845132812) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8634058123378647646346) (lf 891797393312727066) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 139105000128748) (lf 1135001675037114412)) (node (node (lf 26941189349415) (lf 78067876003854) (lf 26941189349415) (lf 26941189349415)) (node (lf 16376307922) (lf 129749754937380) (lf 16376307922) (lf 16376307922)) (lf 3162419) (lf 1080977171206242382))) (node (node (node (lf 13355835527) (lf 909804095508938760) (lf 13355835527) (lf 13355835527)) (node (lf 8120639529) (lf 134148203511828) (lf 8120639529) (lf 8120639529)) (node (lf 1621361844068098088) (lf 1044943972181000242) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3187075)) (node (node (lf 1252030385236410391) (lf 107756703268872) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1564857) (lf 1125982378402299926) (lf 1564857) (lf 1564857)) (lf 68727329169461) (lf 963859940924637212)) (node (node (lf 3020234789) (lf 1107962482066227212) (lf 3020234789) (lf 3020234789)) (node (lf 13758931085) (lf 3355754532) (lf 13758931085) (lf 13758931085)) (lf 3219847) (lf 837768497676632116)) (node (node (lf 3288719401) (lf 78072707858446) (lf 3288719401) (lf 3288719401)) (node (lf 118211594469526) (lf 135247849472038) (lf 118211594469526) (lf 118211594469526)) (lf 3440961) (lf 6198817656675055681552))) (node (node (node (lf 1946296333) (lf 2416082952) (lf 1946296333) (lf 1946296333)) (node (lf 94905178124558541550665770) (lf 127550328487956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7181262891) (lf 135247849963570) (lf 7181262891) (lf 7181262891)) (lf 734173610343907344)) (node (node (lf 12349284502) (lf 1044946171204288520) (lf 12349284502) (lf 12349284502)) (node (lf 116561655931074) (lf 9224281846451064619030) (lf 116561655931074) (lf 116561655931074)) (lf 1684415537855774774) (lf 981874339568369694)) (node (node (lf 57727112241161) (lf 1125976880844259340) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 134148203560996) (lf 113813078204559) (lf 113813078204559)) (lf 3490065) (lf 963870386754863158)) (node (node (lf 11879653521) (lf 909805195020877838) (lf 11879653521) (lf 11879653521)) (node (lf 67626072694859) (lf 127550731649062) (lf 67626072694859) (lf 67626072694859)) (lf 3457357) (lf 711652312464211992))) (node (node (node (lf 43433863667727) (lf 82470754238472) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107765) (lf 945864778902454292) (lf 8389107765) (lf 8389107765)) (node (lf 139104127393965) (lf 9076843030437243453514) (lf 139104127393965) (lf 139104127393965)) (lf 734172511369134104)) (node (node (lf 8043618171440365453450) (lf 639588116256112652) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 891797393312628762) (lf 40136939708425) (lf 40136939708425)) (lf 13946297033705294348346) (lf 981877088682983464)) (node (node (lf 26941055131685) (lf 9076897039547911536652) (lf 26941055131685) (lf 26941055131685)) (node (lf 185823505580115) (lf 107759522054180) (lf 185823505580115) (lf 185823505580115)) (lf 3178789) (lf 927851485340483656)) (node (node (lf 64324987297813) (lf 945833994456023054) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369933) (lf 1062957271447273514) (lf 8389369933) (lf 8389369933)) (lf 3490145) (lf 92367433433128)))) (node (node (node (node (lf 873787397950750854) (lf 127550328438817) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 104465954168982) (lf 1098962979258581012) (lf 104465954168982) (lf 104465954168982)) (node (lf 1990819) (lf 1126029657402867754) (lf 1990819) (lf 1990819)) (lf 3539313)) (node (node (lf 14161240211) (lf 134148203511816) (lf 14161240211) (lf 14161240211)) (node (lf 8523341879) (lf 1062931982679572502) (lf 8523341879) (lf 8523341879)) (lf 16175177961) (lf 1134996726496591896)) (node (node (lf 105014032031887) (lf 9224065668171392303116) (lf 105014032031887) (lf 105014032031887)) (node (lf 42336231399437) (lf 1098962979258777626) (lf 42336231399437) (lf 42336231399437)) (lf 69827243729007) (lf 837765199141748782)) (node (node (lf 61026049810471) (lf 891790796242845710) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106488855) (lf 135247849963556) (lf 48934106488855) (lf 48934106488855)) (lf 3326259) (lf 116559172272212))) (node (node (node (lf 4899086345) (lf 78066667864072) (lf 4899086345) (lf 4899086345)) (node (lf 12416639129) (lf 3355754516) (lf 12416639129) (lf 12416639129)) (node (lf 131957033582760) (lf 945866977925742642) (lf 131957033582760) (lf 131957033582760)) (lf 3342715)) (node (node (lf 118208171548823) (lf 135247849406472) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515697) (lf 82470754402326) (lf 1515697) (lf 1515697)) (lf 138554908754132) (lf 774708756708950046)) (node (node (lf 1324087980348211239) (lf 76973196230668) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1695823) (lf 127550328455204) (lf 1695823) (lf 1695823)) (lf 3416479) (lf 954862087988478004)) (node (node (lf 3288702993) (lf 78068681359374) (lf 3288702993) (lf 3288702993)) (node (lf 5973401673) (lf 1098986069003108390) (lf 5973401673) (lf 5973401673)) (lf 3547567) (lf 7600761203478323494936))) (node (node (node (lf 42334217805837) (lf 107756703088648) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001528610971) (lf 135247849406484) (lf 138001528610971) (lf 138001528610971)) (node (lf 1941613) (lf 9076843027138708570180) (lf 1941613) (lf 1941613)) (lf 810737552788455440)) (node (node (lf 32437673631771) (lf 127550731649032) (lf 32437673631771) (lf 32437673631771)) (node (lf 1468220762757857351) (lf 9076897045045469675542) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1112522164304265398) (lf 89620801896478)) (node (node (lf 12349472937) (lf 8707754992490189996044) (lf 12349472937) (lf 12349472937)) (node (lf 1974479) (lf 108856349179940) (lf 1974479) (lf 1974479)) (lf 3424537) (lf 100066497904694)) (node (node (lf 168228903354419) (lf 1098956382189010958) (lf 168228903354419) (lf 168228903354419)) (node (lf 104576584825608357357895706) (lf 135247849963558) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195219) (lf 7379481339386699038744))) (node (node (node (lf 113810124972175) (lf 84665750994952) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685107373) (lf 115456103563284) (lf 12685107373) (lf 12685107373)) (node (lf 1135037413930401964) (lf 1126010965705211978) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 878296495538143256)) (node (node (lf 85835946946058649289785356) (lf 9002650696090946486284) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13490512069) (lf 1107970178647638042) (lf 13490512069) (lf 13490512069)) (lf 1135045111048913082) (lf 92369916510248)) (node (node (lf 59926403964965) (lf 78072707710990) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929188018558074372242) (lf 1044943972181000228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3309863) (lf 1080973872671359048)) (node (node (lf 134153036562613) (lf 9076842997451894620174) (lf 134153036562613) (lf 134153036562613)) (node (lf 8523604059) (lf 1126007667169984554) (lf 8523604059) (lf 8523604059)) (lf 3195235) (lf 78073982910478)))) (node (node (node (node (lf 565257) (lf 135247849472033) (lf 565257) (lf 565257)) (node (lf 1515577) (lf 3355738132) (lf 1515577) (lf 1515577)) (node (lf 15638257863) (lf 891820483057057842) (lf 15638257863) (lf 15638257863)) (lf 3252619)) (node (node (lf 5704458261) (lf 107756703236104) (lf 5704458261) (lf 5704458261)) (node (lf 12819325111) (lf 82466190966806) (lf 12819325111) (lf 12819325111)) (lf 16443662547) (lf 783715955829489692)) (node (node (lf 104464276209814) (lf 882782497342259212) (lf 104464276209814) (lf 104464276209814)) (node (lf 12249124504285601103884) (lf 9224263834251578359834) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 115457138711704186634616894) (lf 954858789453594670)) (node (node (lf 91277957943850287122169870) (lf 78072707842062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426781003799) (lf 108856349114406) (lf 65426781003799) (lf 65426781003799)) (lf 3424567) (lf 117658683949142))) (node (node (node (lf 40134926082057) (lf 78068144259080) (lf 40134926082057) (lf 40134926082057)) (node (lf 833265998702641304) (lf 127550328455188) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8255283307) (lf 1126010965704917042) (lf 8255283307) (lf 8255283307)) (lf 3359103)) (node (node (lf 7895918115861830975622) (lf 7382384648) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1663171) (lf 882787994900512790) (lf 1663171) (lf 1663171)) (lf 138554908508340) (lf 837759151492251678)) (node (node (lf 1384489) (lf 891789696731267084) (lf 1384489) (lf 1384489)) (node (lf 61029271330891) (lf 135247849373732) (lf 61029271330891) (lf 61029271330891)) (lf 3547567) (lf 98966986227764)) (node (node (lf 7583703057) (lf 945833992576647182) (lf 7583703057) (lf 7583703057)) (node (lf 8120901717) (lf 1107994367903711270) (lf 8120901717) (lf 8120901717)) (lf 3342663) (lf 6641539518842936737816))) (node (node (node (lf 918820095555379338) (lf 7382138888) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 137451705688218) (lf 115454224252948) (lf 137451705688218) (lf 137451705688218)) (node (lf 68726792233005) (lf 8560199086184591867974) (lf 68726792233005) (lf 68726792233005)) (lf 918823943845543952)) (node (node (lf 1270064576834273307) (lf 129749754937352) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 118210990497927) (lf 882790193923653658) (lf 118210990497927) (lf 118210990497927)) (lf 66528306077785) (lf 810740302842593320)) (node (node (lf 127555698294953) (lf 9076743917160580661260) (lf 127555698294953) (lf 127555698294953)) (node (lf 1679505) (lf 129749620244516) (lf 1679505) (lf 1679505)) (lf 3326235) (lf 954865386523361338)) (node (node (lf 31339638579221) (lf 9076680867865308987406) (lf 31339638579221) (lf 31339638579221)) (node (lf 137453652033738) (lf 108856349179946) (lf 137453652033738) (lf 137453652033738)) (lf 3342675) (lf 7600878297068635340824))) (node (node (node (lf 7600842263877932630150) (lf 84669777526792) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685058205) (lf 693636808537489430) (lf 12685058205) (lf 12685058205)) (node (lf 69826572574767) (lf 1108013059601711208) (lf 69826572574767) (lf 69826572574767)) (lf 819744752580083736)) (node (node (lf 10537353356) (lf 76968364245004) (lf 10537353356) (lf 10537353356)) (node (lf 127556839325892) (lf 909811792090578970) (lf 127556839325892) (lf 127556839325892)) (lf 1130536563082215610) (lf 837764099630121004)) (node (node (lf 90673421238059478307602444) (lf 675618012249899022) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933972369477) (lf 1107994367903711268) (lf 48933972369477) (lf 48933972369477)) (lf 3195179) (lf 954875282128011340)) (node (node (lf 31339772796967) (lf 1125977980356378638) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523604047) (lf 945866977925742634) (lf 8523604047) (lf 8523604047)) (lf 3342691) (lf 8657453076)))) (node (node (node (node (lf 303125) (lf 76968632614920) (lf 303125) (lf 303125)) (node (lf 8120639543) (lf 115454224138260) (lf 8120639543) (lf 8120639543)) (node (lf 66528037642281) (lf 107759522054194) (lf 66528037642281) (lf 66528037642281)) (lf 3424633)) (node (node (lf 1237015) (lf 7382286344) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 1062931982679588886) (lf 12819292319) (lf 12819292319)) (lf 2007157) (lf 900809546141335580)) (node (node (lf 270365) (lf 1044912086343516172) (lf 270365) (lf 270365)) (node (lf 130305886871749) (lf 1098962979259269146) (lf 130305886871749) (lf 130305886871749)) (lf 1056893) (lf 95668451344430)) (node (node (lf 104465417232526) (lf 891790796242862094) (lf 104465417232526) (lf 104465417232526)) (node (lf 118211661586583) (lf 108856349179942) (lf 118211661586583) (lf 118211661586583)) (lf 3522875) (lf 131952335110256))) (node (node (node (lf 10403045515) (lf 78072707661832) (lf 10403045515) (lf 10403045515)) (node (lf 32439015923739) (lf 3355787284) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449960523) (lf 1099005860212703282) (lf 7449960523) (lf 7449960523)) (lf 3506559)) (node (node (lf 84628054252200188107210760) (lf 1062957271447273480) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5167980613) (lf 9076680872263355498518) (lf 5167980613) (lf 5167980613)) (lf 69826975031351) (lf 918823944785068062)) (node (node (lf 57727112241189) (lf 76973196263436) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879339913230) (lf 111055640805412) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3375377) (lf 900819991971561526)) (node (node (lf 16174686383) (lf 1098956382188945422) (lf 16174686383) (lf 16174686383)) (node (lf 8120901657) (lf 115456103563302) (lf 8120901657) (lf 8120901657)) (lf 3244363) (lf 7526983234382605828120))) (node (node (node (lf 1171471) (lf 82465788182536) (lf 1171471) (lf 1171471)) (node (lf 4094124061) (lf 134148203626516) (lf 4094124061) (lf 4094124061)) (node (lf 13429788191944845393964) (lf 9076843028238220197958) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 981874338628845584)) (node (node (lf 120409073885339) (lf 5682236762817187397644) (lf 120409073885339) (lf 120409073885339)) (node (lf 8486466154191170060422) (lf 1062934181702828058) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056315) (lf 918826693899681832)) (node (node (lf 1342130966160048171) (lf 1062926485256241164) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1080977173958426768) (lf 891820483057057828) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3490077) (lf 102265521111098)) (node (node (lf 64325524299827) (lf 9076689875064563744782) (lf 64325524299827) (lf 64325524299827)) (node (lf 1126020317460381850) (lf 7382384682) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375457) (lf 900803496411463704))) (node (node (node (lf 26939175854089) (lf 3355738120) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091037) (lf 9076491721079005593622) (lf 16980091037) (lf 16980091037)) (lf 13503584177088541573166) (lf 900827138058944536)) (node (node (lf 1302559) (lf 1062926485121302540) (lf 1302559) (lf 1302559)) (node (lf 1486246157188956235) (lf 84669777657882) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 114852675792886373586534460) (lf 954857689941966892)) (node (node (lf 129754989985965) (lf 693632410490978318) (lf 129754989985965) (lf 129754989985965)) (node (lf 64327135043605) (lf 1098993765584617508) (lf 64327135043605) (lf 64327135043605)) (lf 3326251) (lf 112161125761100)) (node (node (lf 34638307680295) (lf 82466727706644) (lf 34638307680295) (lf 34638307680295)) (node (lf 12987084340327049003040) (lf 1107996566926999594) (lf 12987084340327049003040) (lf 12987084340327049003040)) (lf 3211631) (lf 2550431777))))) (node (node (node (node (node (lf 1204363) (lf 107760797122596) (lf 1204363) (lf 1204363)) (node (lf 65425170161703) (lf 84665214124052) (lf 65425170161703) (lf 65425170161703)) (node (lf 1892515) (lf 1108013059601661994) (lf 1892515) (lf 1892515)) (lf 3457393)) (node (node (lf 96766755192972) (lf 127550328438792) (lf 96766755192972) (lf 96766755192972)) (node (lf 8523341883) (lf 891795194289356822) (lf 8523341883) (lf 8523341883)) (lf 13577380161132323242032) (lf 981874339165716504)) (node (node (lf 86441664369572614550765582) (lf 693631311247785996) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8634058124478159274122) (lf 909811792090644506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139105000128700) (lf 94568939765804)) (node (node (lf 61026184060971) (lf 78068144439310) (lf 61026184060971) (lf 61026184060971)) (node (lf 16376307908) (lf 1099008059235991588) (lf 16376307908) (lf 16376307908)) (lf 3195187) (lf 113260637388878))) (node (node (node (lf 13355901063) (lf 1044912086343319560) (lf 13355901063) (lf 13355901063)) (node (lf 8120639513) (lf 135247849357332) (lf 8120639513) (lf 8120639513)) (node (lf 1621361843598065704) (lf 108859033698354) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3219847)) (node (node (lf 1252047979033067543) (lf 108856349114376) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564849) (lf 82466727870486) (lf 1564849) (lf 1564849)) (lf 1675405039931916340) (lf 89620667629596)) (node (node (lf 3557105701) (lf 1125976880844144652) (lf 3557105701) (lf 3557105701)) (node (lf 15906480269) (lf 107756703236132) (lf 15906480269) (lf 15906480269)) (lf 3252619) (lf 900818892459933748)) (node (node (lf 3288719377) (lf 1098956382188912654) (lf 3288719377) (lf 3288719377)) (node (lf 135254360342678) (lf 945863679390810150) (lf 135254360342678) (lf 135254360342678)) (lf 3473729) (lf 7527046280379342618640))) (node (node (node (lf 24740957921293) (lf 2550300680) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550665754) (lf 129749620178964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846266603) (lf 1108019656671526962) (lf 16846266603) (lf 16846266603)) (lf 756694357259911184)) (node (node (lf 12349284502) (lf 111058056986632) (lf 12349284502) (lf 12349284502)) (node (lf 116561924366530) (lf 9076743922658138800150) (lf 116561924366530) (lf 116561924366530)) (lf 135805928259798) (lf 1080953531370700830)) (node (node (lf 57727112224777) (lf 8707745985290935238668) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813011087502) (lf 135247849406500) (lf 113813011087502) (lf 113813011087502)) (lf 3211543) (lf 981884785264377910)) (node (node (lf 16174686377) (lf 1044913185855258638) (lf 16174686377) (lf 16174686377)) (node (lf 50033349713947) (lf 1108013059601661990) (lf 50033349713947) (lf 50033349713947)) (lf 3490125) (lf 6420223625954293252120))) (node (node (node (lf 1216014783430656015) (lf 84664811470856) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094009373) (lf 1098987168514752532) (lf 4094009373) (lf 4094009373)) (node (lf 1135039063399416012) (lf 1062960570116702282) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 734173610880778264)) (node (node (lf 8043618172539877081226) (lf 7453124193896525578252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57729259986953) (lf 909811792090546202) (lf 57729259986953) (lf 57729259986953)) (lf 13946306040904549089338) (lf 1080956280485314600)) (node (node (lf 59926672416811) (lf 78067741655054) (lf 59926672416811) (lf 59926672416811)) (node (lf 185823505596499) (lf 1098986069003108388) (lf 185823505596499) (lf 185823505596499)) (lf 3211559) (lf 954873083104755784)) (node (node (lf 93089501971846011145191444) (lf 8707908115977032499214) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241755165) (lf 107759522054186) (lf 6241755165) (lf 6241755165)) (lf 3514795) (lf 76974471086088)))) (node (node (node (node (lf 106505) (lf 7382269985) (lf 106505) (lf 106505)) (node (lf 135252682408119) (lf 1107970178647539732) (lf 135252682408119) (lf 135252682408119)) (node (lf 1597603) (lf 135247849963562) (lf 1597603) (lf 1597603)) (lf 3178869)) (node (node (lf 29139004497941) (lf 135247849357320) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243487) (lf 82470754353174) (lf 4228243487) (lf 4228243487)) (lf 16175177905) (lf 89620399243288)) (node (node (lf 105014031999119) (lf 76968364376076) (lf 105014031999119) (lf 105014031999119)) (node (lf 59929625469003) (lf 1107970178647736346) (lf 59929625469003) (lf 59929625469003)) (lf 69826975227967) (lf 900815593925050414)) (node (node (lf 61027123585067) (lf 909805195020763150) (lf 61027123585067) (lf 61027123585067)) (node (lf 65427317907539) (lf 137447141654564) (lf 65427317907539) (lf 65427317907539)) (lf 3375413) (lf 116559172321364))) (node (node (node (lf 22541666230281) (lf 693632409685573640) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416622761) (lf 107756703236116) (lf 12416622761) (lf 12416622761)) (node (lf 1080992019110232232) (lf 111058056986674) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3391869)) (node (node (lf 118209782161559) (lf 137447141097480) (lf 118209782161559) (lf 118209782161559)) (node (lf 104466222612656) (lf 1098960780235456534) (lf 104466222612656) (lf 104466222612656)) (lf 138554908754100) (lf 783715955963707422)) (node (node (lf 161631296618535) (lf 1107962482066243596) (lf 161631296618535) (lf 161631296618535)) (node (lf 52232104534087) (lf 129749620146212) (lf 52232104534087) (lf 52232104534087)) (lf 3449251) (lf 963869287243235380)) (node (node (lf 7583703085) (lf 882783596853936142) (lf 7583703085) (lf 7583703085)) (node (lf 8120901719) (lf 1107993268392067110) (lf 8120901719) (lf 8120901719)) (lf 3211591) (lf 6198817661073102192664))) (node (node (node (lf 95118293082253) (lf 111055640625160) (lf 95118293082253) (lf 95118293082253)) (node (lf 104466222637210) (lf 137447141097492) (lf 104466222637210) (lf 104466222637210)) (node (lf 68727060930637) (lf 1062957271581818948) (lf 68727060930637) (lf 68727060930637)) (lf 819744752043212816)) (node (node (lf 50029859676187) (lf 1099005860212703240) (lf 50029859676187) (lf 50029859676187)) (node (lf 179225630408775) (lf 84664945770522) (lf 179225630408775) (lf 179225630408775)) (lf 66528440393833) (lf 774711505823563816)) (node (node (lf 127555698294953) (lf 8707773006888699510796) (lf 127555698294953) (lf 127555698294953)) (node (lf 1695889) (lf 111055640870948) (lf 1695889) (lf 1695889)) (lf 3490073) (lf 900822190994817082)) (node (node (lf 168229171789875) (lf 7453367389375915655182) (lf 168229171789875) (lf 168229171789875)) (node (lf 138003407855819) (lf 137447141654566) (lf 138003407855819) (lf 138003407855819)) (lf 3227987) (lf 7600842268271616311320))) (node (node (node (lf 113811198828687) (lf 882790193923571720) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107357) (lf 1099005860212703252) (lf 12685107357) (lf 12685107357)) (node (lf 69826572574827) (lf 9003056058540317540434) (lf 69826572574827) (lf 69826572574827)) (lf 783715955561054232)) (node (node (lf 85837127663781805736280084) (lf 9076437672385918910476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128106595147973) (lf 1125984577425555482) (lf 128106595147973) (lf 128106595147973)) (lf 1135045111048782010) (lf 783720904101576748)) (node (node (lf 59927477723179) (lf 1098956382188765198) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206032956583854226) (lf 1062958370958917668) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3326247) (lf 109962102505544)) (node (node (lf 16376070325) (lf 1062927584767868942) (lf 16376070325) (lf 16376070325)) (node (lf 6376054863) (lf 909835981346619434) (lf 6376054863) (lf 6376054863)) (lf 3228003) (lf 78073983025166)))) (node (node (node (node (lf 172045) (lf 76967156219912) (lf 172045) (lf 172045)) (node (lf 3825655861) (lf 107756703219732) (lf 3825655861) (lf 3825655861)) (node (lf 16577781959) (lf 909834881834975282) (lf 16577781959) (lf 16577781959)) (lf 3277175)) (node (node (lf 46732801155093) (lf 108856349081608) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325103) (lf 882787994900414486) (lf 12819325103) (lf 12819325103)) (lf 16846348531) (lf 810737553593761820)) (node (node (lf 104464276209806) (lf 891789696731217932) (lf 104464276209806) (lf 104464276209806)) (node (lf 13758980293) (lf 9224281848650087874586) (lf 13758980293) (lf 13758980293)) (lf 115457138711704186097745982) (lf 963865988708352046)) (node (node (lf 104465417232526) (lf 1125977980355772430) (lf 104465417232526) (lf 104465417232526)) (node (lf 65426780905495) (lf 111055640805414) (lf 65426780905495) (lf 65426780905495)) (lf 3359035) (lf 1080983768276009050))) (node (node (node (lf 9597722763) (lf 78068681129992) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 7382286356) (lf 1531963) (lf 1531963)) (node (lf 7315742795) (lf 1108000964973576242) (lf 7315742795) (lf 7315742795)) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 134148203626504) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1728707) (lf 909809593067388950) (lf 1728707) (lf 1728707)) (lf 69827109511255) (lf 878304192522305566)) (node (node (lf 26940786663461) (lf 909804095509184524) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197556239) (lf 137447141064740) (lf 61028197556239) (lf 61028197556239)) (lf 3211535) (lf 1135006073083625524)) (node (node (lf 11879702701) (lf 1044913185855193102) (lf 11879702701) (lf 11879702701)) (node (lf 5973385241) (lf 945866977925742630) (lf 5973385241) (lf 5973385241)) (lf 3375433) (lf 6715326495137909162008))) (node (node (node (lf 918828891648401546) (lf 134148203380744) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1548349) (lf 127550328553492) (lf 1548349) (lf 1548349)) (node (lf 13429788193594314408012) (lf 8707773038774536716358) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 927831143100301328)) (node (node (lf 1270064576834289691) (lf 134148204118024) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8486466157489772093634) (lf 891797393312612378) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 113643749955258445950812216) (lf 819747502097350696)) (node (node (lf 32438747504683) (lf 8707908114877520871436) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974473) (lf 7382384676) (lf 1974473) (lf 1974473)) (lf 3391773) (lf 963872585778118714)) (node (node (lf 64325255864371) (lf 8560181040999756775438) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410617757850) (lf 111055640870954) (lf 120410617757850) (lf 120410617757850)) (lf 3424599) (lf 7379535382582227583000))) (node (node (node (lf 7600842271574514024582) (lf 1125984577425457160) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16980091061) (lf 693636808805924886) (lf 16980091061) (lf 16980091061)) (node (lf 62129856700463) (lf 1126029657402884204) (lf 62129856700463) (lf 62129856700463)) (lf 837759151089598488)) (node (node (lf 12617752730) (lf 76968632680460) (lf 12617752730) (lf 12617752730)) (node (lf 1663051) (lf 945840589646413850) (lf 1663051) (lf 1663051)) (lf 2072701) (lf 900814494413422636)) (node (node (lf 130304007577741) (lf 7231799294908138962958) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135158341) (lf 1062960569982205988) (lf 64327135158341) (lf 64327135158341)) (lf 3244331) (lf 963882481382768716)) (node (node (lf 31339772698647) (lf 82465788182548) (lf 31339772698647) (lf 31339772698647)) (node (lf 6375989279) (lf 1044946171204288554) (lf 6375989279) (lf 6375989279)) (lf 3211625) (lf 882787998994300950)))) (node (node (node (node (lf 565269) (lf 76969169485832) (lf 565269) (lf 565269)) (node (lf 3825639449) (lf 127550328438804) (lf 3825639449) (lf 3825639449)) (node (lf 62129453998121) (lf 1107993268392067122) (lf 62129453998121) (lf 62129453998121)) (lf 3449251)) (node (node (lf 30238650343447) (lf 134148203528200) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 82470754369558) (lf 12819226783) (lf 12819226783)) (lf 68727597867093) (lf 918823944650850332)) (node (node (lf 270361) (lf 1062926485121433612) (lf 270361) (lf 270361)) (node (lf 112713566560397) (lf 1107970178648227866) (lf 112713566560397) (lf 112713566560397)) (lf 1056889) (lf 1135002774548742190)) (node (node (lf 12752117902) (lf 909805195020779534) (lf 12752117902) (lf 12752117902)) (node (lf 135804116164759) (lf 111055640870950) (lf 135804116164759) (lf 135804116164759)) (lf 3350935) (lf 138549404860536))) (node (node (node (lf 13624270987) (lf 1107963581577674760) (lf 13624270987) (lf 13624270987)) (node (lf 67623924949035) (lf 107756703268884) (lf 67623924949035) (lf 67623924949035)) (node (lf 7449960491) (lf 1108013059601662002) (lf 7449960491) (lf 7449960491)) (lf 3539327)) (node (node (lf 84628054252200188107194376) (lf 107759522054152) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117111747322053) (lf 9224254824853300346902) (lf 117111747322053) (lf 117111747322053)) (lf 1684415537923154006) (lf 927831144039825438)) (node (node (lf 26940786663433) (lf 1125976880844193804) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 115454224187428) (lf 13893198023) (lf 13893198023)) (lf 3408145) (lf 918834390481076278)) (node (node (lf 11879686313) (lf 1107963581577904142) (lf 11879686313) (lf 11879686313)) (node (lf 1794139) (lf 1098993765584617510) (lf 1794139) (lf 1794139)) (lf 3260747) (lf 7600770210677578252312))) (node (node (node (lf 25840603766799) (lf 82465922400264) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107771) (lf 137447141163028) (lf 8389107771) (lf 8389107771)) (node (lf 139104396091597) (lf 1062958371093446726) (lf 139104396091597) (lf 139104396091597)) (lf 1080953530431176720)) (node (node (lf 120409073901723) (lf 639588115316588556) (lf 120409073901723) (lf 120409073901723)) (node (lf 8486466157489704943750) (lf 84669777608730) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69827377979451) (lf 927833893154439208)) (node (node (lf 1342130966965354539) (lf 9003074034455920082956) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1728595) (lf 945863679390810148) (lf 1728595) (lf 1728595)) (lf 3359007) (lf 102265521160250)) (node (node (lf 29140480991253) (lf 8560199055398266290190) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869901) (lf 134148203626538) (lf 6241869901) (lf 6241869901)) (lf 3408225) (lf 900803496814116888))) (node (node (node (lf 10035244966473436872716) (lf 107756703219720) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1564735) (lf 9224065673668950442006) (lf 1564735) (lf 1564735)) (lf 13503521126143666798638) (lf 918823944382414872)) (node (node (lf 17044242358287) (lf 76973196083212) (lf 17044242358287) (lf 17044242358287)) (node (lf 1486246157188972619) (lf 1107970178647670810) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 139105067245805) (lf 963864889196724268)) (node (node (lf 129754184654988) (lf 693632410759413774) (lf 129754184654988) (lf 129754184654988)) (node (lf 134704470319301) (lf 127550731649060) (lf 134704470319301) (lf 134704470319301)) (lf 3391789) (lf 1135019267223158860)) (node (node (lf 30239992635415) (lf 882787994900283412) (lf 30239992635415) (lf 30239992635415)) (node (lf 2900074) (lf 1126010965704917034) (lf 2900074) (lf 2900074)) (lf 3244399) (lf 8657354788))))) (node (node (node (node (node (lf 1335435) (lf 108856349065249) (lf 1335435) (lf 1335435)) (node (lf 65424633159703) (lf 84665750994964) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990891) (lf 1126027458379579434) (lf 1990891) (lf 1990891)) (lf 3482023)) (node (node (lf 10403111059) (lf 129749620129800) (lf 10403111059) (lf 10403111059)) (node (lf 4228309039) (lf 945838390623109142) (lf 4228309039) (lf 4228309039)) (lf 13577380161132323209264) (lf 1080953530968047640)) (node (node (lf 87421577519247) (lf 693631311784656908) (lf 87421577519247) (lf 87421577519247)) (node (lf 1679437) (lf 945840589646479386) (lf 1679437) (lf 1679437)) (lf 139105000063164) (lf 810743601377476654)) (node (node (lf 34637770743847) (lf 78068681310222) (lf 34637770743847) (lf 34637770743847)) (node (lf 1761367) (lf 1126029657402867748) (lf 1761367) (lf 1761367)) (lf 3277107) (lf 113260637438030))) (node (node (node (lf 1677860873) (lf 1062926485121237000) (lf 1677860873) (lf 1677860873)) (node (lf 12416639157) (lf 137447141048340) (lf 12416639157) (lf 12416639157)) (node (lf 132506789159081) (lf 1107994367903711282) (lf 132506789159081) (lf 132506789159081)) (lf 3244411)) (node (node (lf 1252047979033116695) (lf 127550328487944) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548473) (lf 882787994900447254) (lf 1548473) (lf 1548473)) (lf 1675407238955171892) (lf 1134996726765027356)) (node (node (lf 1315079681447624741) (lf 1044912086343532556) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 130305886822541) (lf 108856349081636) (lf 130305886822541) (lf 130305886822541)) (lf 3285391) (lf 918833290969448500)) (node (node (lf 7583703087) (lf 1107963581577871374) (lf 7583703087) (lf 7583703087)) (node (lf 135254360244374) (lf 1044942872669356070) (lf 135254360244374) (lf 135254360244374)) (lf 3506497) (lf 5829873772398985314328))) (node (node (node (lf 42333143965709) (lf 2818736136) (lf 42333143965709) (lf 42333143965709)) (node (lf 94905178124558541550600218) (lf 7382319124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906726091) (lf 909834884250943556) (lf 15906726091) (lf 15906726091)) (lf 774708755769425936)) (node (node (lf 1507481) (lf 1044950569250865160) (lf 1507481) (lf 1507481)) (node (lf 1630279) (lf 1107967979624972310) (lf 1630279) (lf 1630279)) (lf 135805928259766) (lf 89620801847326)) (node (node (lf 57728185999369) (lf 882782500161093644) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695949) (lf 137447141097508) (lf 1695949) (lf 1695949)) (lf 3277079) (lf 1080963977066709046)) (node (node (lf 16174686353) (lf 1062927584633176078) (lf 16174686353) (lf 16174686353)) (node (lf 67626072694811) (lf 129749754937382) (lf 67626072694811) (lf 67626072694811)) (lf 3359055) (lf 7379454317788934766616))) (node (node (node (lf 1216014783430770703) (lf 84664945688584) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8389107741) (lf 945866977925742612) (lf 8389107741) (lf 8389107741)) (node (lf 1135039063399415980) (lf 9224434997425697816650) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 756694357796782104)) (node (node (lf 1286173) (lf 8707502790911056789516) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 945840589646381082) (lf 57729259970569) (lf 57729259970569)) (lf 139105067032763) (lf 92369916461096)) (node (node (lf 33538124898341) (lf 78068144308238) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953392339) (lf 1107993268392067108) (lf 120410953392339) (lf 120410953392339)) (lf 3227943) (lf 963880282359513160)) (node (node (lf 93091568025198314593337364) (lf 1044913186258354190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369885) (lf 1098986069003108394) (lf 8389369885) (lf 8389369885)) (lf 3539297) (lf 2550407176)))) (node (node (node (node (lf 172041) (lf 135247849357345) (lf 172041) (lf 172041)) (node (lf 135252279746710) (lf 2550431764) (lf 135252279746710) (lf 135252279746710)) (node (lf 1089999768120737954) (lf 137447141654570) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3277173)) (node (node (lf 46731190542357) (lf 137447141048328) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 1107967979624366102) (lf 8523341871) (lf 8523341871)) (lf 16175145137) (lf 756694358065217564)) (node (node (lf 855771350710796430) (lf 76968632811532) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 59928551710733) (lf 9076680874462378754074) (lf 59928551710733) (lf 59928551710733)) (lf 115457138711704186634747998) (lf 918829992434565166)) (node (node (lf 61026049810447) (lf 1044913185855143950) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426781003847) (lf 1126035154961088548) (lf 65426781003847) (lf 65426781003847)) (lf 3391797) (lf 1080981569252753494))) (node (node (node (lf 40133852274697) (lf 78067741605896) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416622745) (lf 108856349081620) (lf 12416622745) (lf 12416622745)) (node (lf 128108541313192) (lf 1098989367538040882) (lf 128108541313192) (lf 128108541313192)) (lf 3416479)) (node (node (lf 118209782210711) (lf 111055640870920) (lf 118209782210711) (lf 118209782210711)) (node (lf 1614019) (lf 1107967979624415254) (lf 1614019) (lf 1614019)) (lf 134706416484532) (lf 810737553727979550)) (node (node (lf 161631833489447) (lf 76969169731596) (lf 161631833489447) (lf 161631833489447)) (node (lf 61028197556295) (lf 7382286372) (lf 61028197556295) (lf 61028197556295)) (lf 3482023) (lf 981883685752750132)) (node (node (lf 3288670225) (lf 891790796242894862) (lf 3288670225) (lf 3288670225)) (node (lf 5973401625) (lf 1044943972181000230) (lf 5973401625) (lf 5973401625)) (lf 3227975) (lf 6346391613663047041048))) (node (node (node (lf 112711552868493) (lf 115454224007176) (lf 112711552868493) (lf 112711552868493)) (node (lf 137451705696443) (lf 107756703334420) (lf 137451705696443) (lf 137451705696443)) (node (lf 68727060930605) (lf 9076861041537218084932) (lf 68727060930605) (lf 68727060930605)) (lf 837759150552727568)) (node (node (lf 50031738724379) (lf 1108013059601661960) (lf 50031738724379) (lf 50031738724379)) (node (lf 179226167279687) (lf 84665214205978) (lf 179226167279687) (lf 179226167279687)) (lf 66528440295513) (lf 783718705078321192)) (node (node (lf 15570698409) (lf 909804097925365772) (lf 15570698409) (lf 15570698409)) (node (lf 1679561) (lf 115454224252964) (lf 1679561) (lf 1679561)) (lf 3522841) (lf 918836589504331834)) (node (node (lf 168229171806259) (lf 8707745986390446866446) (lf 168229171806259) (lf 168229171806259)) (node (lf 138003407855771) (lf 1108019656671526950) (lf 138003407855771) (lf 138003407855771)) (lf 3277139) (lf 7600869289869380583448))) (node (node (node (lf 6420178585566483398790) (lf 909811792090447880) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16980091067) (lf 1099008059235991572) (lf 16980091067) (lf 16980091067)) (node (lf 62129856929839) (lf 1108000964973805650) (lf 62129856929839) (lf 62129856929839)) (lf 878297595049787416)) (node (node (lf 85837127663781805736280076) (lf 693631310173995020) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638012103) (lf 882790193923702810) (lf 15638012103) (lf 15638012103)) (lf 1135045110511911098) (lf 810742501865848876)) (node (node (lf 59926403964941) (lf 675618011847245838) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 108859033698340) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3522857) (lf 109962102554696)) (node (node (lf 16376103093) (lf 1098956382189502478) (lf 16376103093) (lf 16376103093)) (node (lf 8523604055) (lf 1062958370958917674) (lf 8523604055) (lf 8523604055)) (lf 3260771) (lf 1098956383061966862)))) (node (node (node (node (lf 303117) (lf 76968229961736) (lf 303117) (lf 303117)) (node (lf 3825655849) (lf 108856349065236) (lf 3825655849) (lf 3825655849)) (node (lf 1908841) (lf 1044942872669356082) (lf 1908841) (lf 1908841)) (lf 3375481)) (node (node (lf 46732801187861) (lf 111055640772616) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325087) (lf 891795194289373206) (lf 12819325087) (lf 12819325087)) (lf 16577880275) (lf 819744752848519196)) (node (node (lf 104464276177038) (lf 909804095509135372) (lf 104464276177038) (lf 104464276177038)) (node (lf 15906480331) (lf 1044919783328120858) (lf 15906480331) (lf 15906480331)) (lf 115457138711701987074490430) (lf 981880387217866798)) (node (node (lf 12752126127) (lf 78068681326606) (lf 12752126127) (lf 12752126127)) (node (lf 103367511432038939215151126) (lf 7382319142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391803) (lf 131952335061104))) (node (node (node (lf 10403029131) (lf 882783596853706760) (lf 10403029131) (lf 10403029131)) (node (lf 67624059232307) (lf 134148203528212) (lf 67624059232307) (lf 67624059232307)) (node (lf 7315742763) (lf 1126015363751493682) (lf 7315742763) (lf 7315742763)) (lf 3441023)) (node (node (lf 7896026205551422750854) (lf 135247849472008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 1044917583901769750) (lf 1613893) (lf 1613893)) (lf 69827109511223) (lf 900809546275553310)) (node (node (lf 31338833174565) (lf 1044912086343565324) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197523471) (lf 3355787300) (lf 61028197523471) (lf 61028197523471)) (lf 3244303) (lf 98966986276916)) (node (node (lf 11879702697) (lf 1062927584633110542) (lf 11879702697) (lf 11879702697)) (node (lf 8120901705) (lf 111058056986662) (lf 8120901705) (lf 8120901705)) (lf 3457353) (lf 6862900447727854010392))) (node (node (node (lf 918828892453707914) (lf 135247849226248) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094124085) (lf 129749620244500) (lf 4094124085) (lf 4094124085)) (node (lf 13429788193594314407980) (lf 9076707920249398837318) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 954852740864573456)) (node (node (lf 102815008792731) (lf 135247849963528) (lf 102815008792731) (lf 102815008792731)) (node (lf 7896134315035445444742) (lf 945840589646364698) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 113643749955258445145505848) (lf 837761900606865448)) (node (node (lf 58827026571307) (lf 1044912086746726412) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646737) (lf 135247849472036) (lf 1646737) (lf 1646737)) (lf 3440925) (lf 981886984287633466)) (node (node (lf 33538661834789) (lf 8707754993589701623822) (lf 33538661834789) (lf 33538661834789)) (node (lf 137453652033690) (lf 115454224252970) (lf 137453652033690) (lf 137453652033690)) (lf 3391835) (lf 7600896311467144855576))) (node (node (node (lf 1187857) (lf 2550431752) (lf 1187857) (lf 1187857)) (node (lf 12684992669) (lf 7231817313704694988822) (lf 12684992669) (lf 12684992669)) (node (lf 61030076637231) (lf 1108019656671527022) (lf 61030076637231) (lf 61030076637231)) (lf 878304192119652376)) (node (node (lf 103364630364300) (lf 76969169551372) (lf 103364630364300) (lf 103364630364300)) (node (lf 50033081294923) (lf 1044919782924959770) (lf 50033081294923) (lf 50033081294923)) (lf 114852675792889672658288700) (lf 918828892922937388)) (node (node (lf 130304812884109) (lf 675618016813301774) (lf 130304812884109) (lf 130304812884109)) (node (lf 46734814781461) (lf 111058056986660) (lf 46734814781461) (lf 46734814781461)) (lf 3260715) (lf 981896879892283468)) (node (node (lf 65424767508519) (lf 82465922400276) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523603999) (lf 1062960569982205994) (lf 8523603999) (lf 8523603999)) (lf 3178861) (lf 1107967979624341526)))) (node (node (node (node (lf 565285) (lf 882782497342062600) (lf 565285) (lf 565285)) (node (lf 8120639541) (lf 129749620129812) (lf 8120639541) (lf 8120639541)) (node (lf 66527500509225) (lf 1126007667169984562) (lf 66527500509225) (lf 66527500509225)) (lf 3473785)) (node (node (lf 47830836387863) (lf 135247849373704) (lf 47830836387863) (lf 47830836387863)) (node (lf 96718788214909369626001440) (lf 1098960780235423766) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727597867061) (lf 927831143905607708)) (node (node (lf 270353) (lf 76973196214284) (lf 270353) (lf 270353)) (node (lf 130305886871693) (lf 1125984577426145306) (lf 130305886871693) (lf 130305886871693)) (lf 1056881) (lf 95668451393582)) (node (node (lf 1450033) (lf 945833992576614414) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 127550328553510) (lf 135804116066455) (lf 135804116066455)) (lf 3375425) (lf 10939777144))) (node (node (node (lf 13624369291) (lf 82464848642056) (lf 13624369291) (lf 13624369291)) (node (lf 67623924949019) (lf 111055640805396) (lf 67623924949019) (lf 67623924949019)) (node (lf 8255266891) (lf 1099008059235991602) (lf 8255266891) (lf 8255266891)) (lf 734170311808974864)) (node (node (lf 12349284502) (lf 1044943972181000200) (lf 12349284502) (lf 12349284502)) (node (lf 954875284611965122) (lf 9076689879462610255894) (lf 954875284611965122) (lf 954875284611965122)) (lf 1684415537923153974) (lf 954852741804097566)) (node (node (lf 57727649128487) (lf 1062926485121548300) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893197967) (lf 127550328487972) (lf 13893197967) (lf 13893197967)) (lf 3440913) (lf 927841589735833654)) (node (node (lf 11879686289) (lf 1125977980355821582) (lf 11879686289) (lf 11879686289)) (node (lf 51133398278219) (lf 1108000964973576230) (lf 51133398278219) (lf 51133398278219)) (lf 3293515) (lf 7822131139562495524888))) (node (node (node (lf 43432789811215) (lf 82466727706632) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074925) (lf 891820483057057812) (lf 4094074925) (lf 4094074925)) (node (lf 139104396091565) (lf 1107994367904038982) (lf 139104396091565) (lf 139104396091565)) (lf 89619862323216)) (node (node (lf 6862900449933387776138) (lf 639588115450806284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1646665) (lf 1125984577425539098) (lf 1646665) (lf 1646665)) (lf 68727731871803) (lf 954855490918711336)) (node (node (lf 1342130966965370923) (lf 9224434963340837355532) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 50033618231379) (lf 1044942872669356068) (lf 50033618231379) (lf 50033618231379)) (lf 3473695) (lf 918844286085726280)) (node (node (lf 64324987412517) (lf 8707773007988211138574) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820749) (lf 135247849472042) (lf 6241820749) (lf 6241820749)) (lf 3440993) (lf 927825094175735832))) (node (node (node (lf 10035244966473436872712) (lf 108856349065224) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 4228341815) (lf 82465922514966) (lf 4228341815) (lf 4228341815)) (lf 13503584176538449985582) (lf 927831143637172248)) (node (node (lf 34636696838159) (lf 1098955282677137420) (lf 34636696838159) (lf 34636696838159)) (node (lf 120410416455883) (lf 1125984577425588250) (lf 120410416455883) (lf 120410416455883)) (lf 139105067245757) (lf 1080958479508570156)) (node (node (lf 129754989961356) (lf 693632415322816526) (lf 129754989961356) (lf 129754989961356)) (node (lf 134154714497220) (lf 1108013059601661988) (lf 134154714497220) (lf 134154714497220)) (lf 3506477) (lf 112161125810252)) (node (node (lf 65424633258023) (lf 1107967979624251412) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925351) (lf 1098993765584617514) (lf 1925351) (lf 1925351)) (lf 3285391) (lf 3355738145))))))
set_option maxRecDepth 524288 in
private def p20061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ee13184fa8aaf1864251c62f0c590da611e8cce85bb00ec072427d991e17320f2c30b02d201e43d2419b99a204c207fc56d19ca0b3a073c1fd0a4502fe1cd80268057022c01d800a805306f40a5402785620b72002c02b004e15fc002805b0f5230640cd87bd005201741a487ca805330640cd87bd06921ee2002c57f0056009c0148005017e1eb402f87c906921f1a03dc03700a900162bf802b004e003c0098011017e00143dc805f0fb219ec1a382c11429001600287c10022003c03d80270afe001405f811f00b609f407f805f01ce155c1a481b706d21f4c25187df0a3a07943eb826d0559128e14a87e109461f5a2abc3490f9d0da614c87c484fb0044007807b004e15fc05f811f00b61ecc073827d0f89039e04d856880ef0da41ea4005800a039c0078013001a004450088f100ee00dc3dd805305560a9c2e5419b80c2017c3d84005813600ac0138029000a066c06287c6833700142bf809b004e00a406287ad00be026c06287d081d706d40cd40058afe039c015802700f6047c02d800f001a02fc00287b900ba03fc3e580eb0f8900162ab80050b1f0a840f44557817e15fc013807b023e003c00680110b8a001414a82990f4e017c1a48556800b1714008800d001e01dc2c7800500b6178a2abc7ab0f9e1f5c2ab87d28f4f1e9c3da87b70aae1eca2f1c1bd0335171605f857f0136009c2b4c56906921ef22b4c06100be15a22c7c52b0b1e15fc007800d0022178c03b80df0b8a15ce13585728f7b1ef402e87cc8b43168414f47db87fa32240ad40eb852a0a6407547d5890611f23e2c1b70335163e073800f002228021b4c36906d612641ec42c3855e0b0a2bfc09b00b615fc2c747c399ee0a7a3d4c2ab054606522c7c58f0056009c01487c3053a1ea43e387c500c21f461a487c88f531f0c295c2a5029503ae3d487dd0faa1f4428c825b01d6155429585a1053e086c3ed4557842a155a3e1c09b00b6045a3e0c27303d11efe0fe8a388f7700dc02847af892a1312002c0050b89186e29985e68bc700dc47845c580a223c22c7c09b00b602fc2bfc2a3022d14c628c851d0fc514b6665854482e714b430d410f87f6155431785dc81cf026c013805b019203f4073817305460a9c0878c1901ea1e9a0f2c27f03c912ce29885e307f509f614a87b704fa0a643da87c3094714640f2417381fa009c06480e7017e163c3d38173057b09cc07a417380220034009800f00f6009c01580c901fa039c05f858f0f721e9c3d980f504aa09dc13d87af0f8205cc3dd82bd0f7e128c2598a22857b0af450a417387c6114c0b983130afe17942e24203853e080c67bc59f0c6718d43194cf58c4a15122c7c0c90136016c08841e584ae08540e4829f03ca163c31785a0995f08fc5e84c19813603023f9c44508d517de0de827102f102fe04d80be8aaf09842ab45cb82f60c9c50a457d84e207aa2abc1c904fe155c0f240e781ce003c0088a0e8aef09c42b9c1bd055915c6222840e8ad303143d845478b96151229bc5ff0aed149e2dd85cc8a43019c29085ae8a4b019c2b385218c2614da28bc51907de145a1fcc6350b290b5629b85250ace04b211cc2b105a9080e28c851682b318bc2aa412b8a3e121c14f86050c0e1692073c0e701fa009c014815903fa04aa0fac51b0a3e115a0acc00f147504ae05185470a4e15a409740e7805206241fc80e704720562073c029004e03f40c4812b03fa003c00688f70ae2033c1fc8029004e03f40c4812b040607d40fe807b001e003408f80e701e2155429585a10fe60a7a073c0e700ee004c00883e507ce14842b98b4d0886056c65782fa8ae700e4029831d063e30622b8c3f9005206240acc57302b1148621b815b0ae214842fb845a87f300a401380fd031204ac10181f503fa01ec08f800f001a09941fc80f10aaa14ac2d0829f001e1fca1fcc0fd004e00a40c4812b03ea080c1328011001a047c03d83f9053e1684295857d02e610dc679ccd1025916462f583fc8aaf163c2c8852b0a5a16842ab829f07f203c2095c12b014633c62b485ff0a8d16c62ec85b099df06240af45298a5215ea676c44305fa32bc0af4ceb99420b32674c5290ad9339e2b682d119cb14a42d945358c4a14d2291c5230261338e1c782d106ca16b62d685cb8c4a172a2ddc6130b75338621e8c9099bf0acc18e82c499bb07342c4836299b717642e84cd799ae0ff266cc3fd06c6335e2f785cf8bfe173a66ac2ed0851334e11d8cb699a30ff42b286250bd5333e1b281cf0b1317442ec8588999b06440984ccb8c4a1612664c13b025d331e0ff8cb787fa32dc0e745238aca148c2c281ce998b07fc0e74cc38bde0ff265fccbf198332dc1fe4cbf83be073265ecc870b7532ee0f08cb987fa073465bc5ef196b17fc2c34035806a01ca659c307195532a601a8ca8994b329417e4cb187fa0cbc2f88cad05f932be2bc8cad8bb216fa655cca505f515ce2b985230aca04b2654c023001532160c58c8518fd329e21e8c7a994b32342dd4ca385a2328664985b8993f0e642624c9d8476073a64dc0210015326601a800a992f0ff41688c958bd6324e31285ac99230ff4644815e991f184c2ba4c8d8a4a322e2f683fc98f731ec1fe8c898aea321e30985ec990b04c42b98c838c4a1592640c32f05a131fe0c58c7d887a057a63dc18b02bd) (ReplayFast.packedGroup 6 0x322c647815d0b3e16442cd81f50bb90cee0b5833a83eb104c0b5838d0712136c183830d002207d444c87e7090615d4201845709460b7c12e84f7099a108260cc38f0ba221761c9838702d6009c2ee832b07fa322c6568c8f05fa05740ad83bd078a08d40c78c19190e0b74008885c990f00444334c19802220c25b2c023004a25ba3d8c3bf0f6204c22fac0250be92b8e0c48a2f840e04c2408c38f07262c9c0128a7e8b0f07fc2c34801900a200c3ef47e387fa32b417e83c50fc50a7e2b0829e8fff05cc31b47e38b220ff429a8c83195a019c09882fd051207fc10383c1048a04043e5c5610b31050618687b1026204bc0c3814103cd1ec610281f703cd1ea600888368f4f0bb416d47a585ee0d92306c3090afd0afe6568cdb05f20c1c30682be8c5f18bc31ac87700262c92317c01f0c4b00444494623841a08ac059461d85be0dc4161461b803a280219dc33b077a0bea19dc15d08b608d419d4613860e0dc41624611860e183416244a5899a1292307c33119460be22d6c5ad06c118361b8836084970924125460783c2072a125c24b055917fe13d80f88bf3288400788888beb216c0098a828be32d242f6c01d142517ae1ba8379142917a65b283771445179e5ad801d142d17962e682fd070e0cac0134527878a0b6416d832b070e0bf429385cc8bc30f142e685270849153e26685910b96130205ec54f017915065718811078a08ec17d82fd01aa057c186828d0a81177e3de82dd030208d40af45dd8b8e2cba2eccca105f1175e01d87ca8bab0be416f852d860e0b0204cc0990126072c29680a48b930ac42e445d1803628ba2e6c3c506c9172601287a48b8f006c51a454f87e6153a2e1c3b50b9903b61f080ec8b7f14743d3431387be0c4a2cec51b0f6113ee28e84fa8aef08b42bb44d98a3a136226bc51d09ad03be08d80ee8a27146428945158a321452287c5190a1d144628c851089ab147426a4081823e020203ec11f00f902f608e80bc8173047405c40bb823a02ea27bc51b09ed13e628d84f8890b147c24245618bca15822c5c59d0b15154e2ce85528aa317642a845b58c0e17222d5c6070b85160630385808b5318742ea45938c3a164a2d3c62f0bad165e31785968b4b17fc307459f8c2617e22cdc6250be91656311860c87fb17c41fe43fb8bc20fea2c6c5df07f515d62ee83fa853f169c14f45698b4a0a7a2b2c2af1931040608c810082070464081407f823e01fa082c1190209158e08f87a88a8b147c2b440bf804a02fa160c2af05810c061598300858b0abc162436b856a0daa212c44305f50afe15782be85b70ac416d42d785620b5a16cc2b105b10db615a836c86df0ad41b7430585660c12181c2b306050cee27a84f083cf0a7c1fd861b0b51049e09381e7169a006c52841e78fba2dda093c545024e2d4c00d8a56824f049c5a7801b14a5049e09381e702d61f6a0f3c7ff10020ff42f885ed0bb2184c2df85d10aea056c0af816502da066c10281f7053e167c2d486350b5616542f38245078a0d941b182fb071a0e241ef83fa824f061c0c48b5502d60ff42f585f10bda17a431285d90c26188c2b285f50c2216fc2e885750ac605743f181f70252049c00f801b0022295412b833b06ca0f041e282450b3616542d586350c7a16340f384cd084612f428f851486770e341c783890972109417485b50c6a171c2ca833b048a2e4e1e282fc8fc73324097813911611f8616f82cc8fbf167c14f47dd83fe04923ecc29f0b5616a22c3c1cf02be14de29b85868a8b07fc092854516f11f5e08380708a8b0ff42f586250aca07fc663854502aa04c22a2ccc7047608d40ff83fd0bda184c2ba85f10bb217442df85eb0c4a1514092815b030206244c98add0fae0ef416e8a8d072602941b0809314411f5e1b282fd07260cac3de8a8c8bdf2a1456a82dd810e041c16e412587fa17ac2f786250bfe15942c3812f024a072a219c43f088210cc5fb47bd80761ef22fec3fd190e17f20cec191031e2e4a0ccc199054a06723e9c391192d14e62ec85388c2b17fc30a46298bfe18a23e8c43b19611f3e30985fc8f9b10fc1e482fc8c4f1394646862688ff10e428586130bfa11fa3e5c087193515ee2bd84e50b3a18aa3e4ccd706c91f1e668812e8f8b07f465b47bd8042041c03a45fb8c4a17ea3ddcce7026117ce2f983fc8807100c16047b983121f6a2a7c5190a9e16ac2f383fa8f6f00bc0d580450c41122628f81b1083a12223dac27b0a0d121e28f84868f6712a428247b184ce13e2061c0ad0456030a189c2b90625150608c806307f6150408240f18236099402280f081ff03fc09747ad882a125c64f4037811600da2e6c08f07c217323d5c6090a8717942a147a9836601f23d3c11d044a0eec05c860509b1156e31885e50ab51556120815c81db0ecc08d8225011e02f42aa80ec8b9b04742e647a5810e00de01b800a8b470a7c05d85a30a9718742a5467b8b460a7a316c4110851188608e80bd010218662a5861d0a7d043e08780ee8c0b18842a6c5e50a9913ee24f84fa8bb70fec03e852f0bc115062ae85da8a5f14bc2a045e38c02157631a855c8b9b02f42aa80f08b97189430845c5847e32da2c4c3610b12072a2dbcc9507f915fe1fe8cbd05f115562aa862f0a9115be29786048adb181c2db45338a6615ba2b4c1b30911)) (q (ReplayFast.packedGroup 6 0xbe421283bd05ba057c11a81f508e218d42008141070e0e6c261820703fe2a0216ec18b0c6908e601a81870b22320c64587cf191e13b415a848306122c941b9818b02b6114423e832b06660cd411c8b5f0826116c5178a8284730c244018805061e16442cd82c705ba133c21082df05b2101422b4035830e16446418c8b0b76120c01a84ef05f20ba41958239165604c40ff8b508803022c0448a2f071900d60c38c8b0b3e16ec24181810316063c4c184ef05f21004195816f121a020c01a44ef85d614b21e0cc8b07fa16ec1e044ed8906024c59484830126061c0c5859119061302268c41305b1130609881ff169d12f624c84f285fb0cbc17e83bd02820e1c6404483830e322c0b58c8f02b6062c0ce447b991616ec19783fd078316c41e0445b873602fc1a482da88b32b545a582011939115e4898c99131111565698a83040a2d22211c4230026003c50a442390fa0074421440784ea14221c4c38900a5100e17782d887270e4c5ae43f985860d3c16242118e86083e10882a3041d0f062ea82cc877f08ec66243938026220a1b9c08b01122b4c541837316910e365388a8103fe334a1c4c27702f50dce1038cd2861b022c044830d15990cb61008cb6861b29fc59182058402334a0c3c1870bf107e6445800f144507de43b800f141d0676008801b1089061e008801b10a505b600d882a82cb0bb4160414786fa0b120a0c49906dd04f6009882e825f285c007887e824f007c00d8a5e817b14e42bc4093824e024c05e814109b6051c0c582e9025e17842c883fd1916172c6568c8f0b3e0bec17c815b02be0ef40b2816d046a07d428f8471098607fc10281f7048a0fe440087df003a1fc2097c393070e062c1fe8c8b065a32b464785f505f60be40af83bd078a0cac19a8235004e104c0974127817a024c0a08147024e0c24401880503160e241c6813d10f9051e5b1801d144105060b583fd191632b4647859f02ba08d40a082fb08b60ef40ce414182d602f46458c8f02b6062c0088093061222f205ec09309b602f459787fb0ffa2c94184860d0b220ff464583330b9632b466d8c8f0b3e0c3417d8a7f077e0e4c1b0837306ea163425981730c6205042418471098612f40fc84d88283116422a816d09ed02f6049816b017a0ff46458cad191e167c0ad84010612189205ec01f1751024e0a38187012602f40a0812706590cee0dc8196865b062c2c883fd190632b417c832f145e0cb20a0c0bd03160e3c1c98141065b0ff46458cad191e0be417d815f066a0ef41e282350bde262a174c48307fa322c6568c8f0b3e0bec0af8455077a08d40ce4141871e2024403838d0712062c43f813d8b22322c6798c83191e04f40ad816d02810b762c88c8b0b3617ec647859f05d10a06294815a84bb0bac16c40bd817a062c2c883fd1916172c6568cdb191e167c2e6815f046a049c17c82fb06560cd41de81f5090611c4261820716ca04bc11cc41305da0b620fac455033b13d4277840709d904be56c8a8905ba263a093c18b1916323c0ad83fd19b616442fd84510f4a11f205ec4db07260e1c0c5859107fa322c64185fb195a323c0ad815f02ca05b405e841305da0cec11c8b6506561f8a05ec38d071202f428f848308a2202c3d882fa817b11ec25d81308127061c0938b6f071e0ff466d8365071e164464982d10662264c1fe8cdb0b9a2b7419582cf1916323c2e58c8319ea20341de83bf0bbe2a3410380a5098613040978361076a024c01982230179049e0c3835d0b22320c0938023004a264c5718a8c824f0ff465681f5024d061e1ae84db02d616441fe8c8b1926172c66d8c8f0b3e056c0ae818b030e060c1408011078206742e6841711820b3c16882df065a14b422c845b090e0974300863307f2145412281ff09850f060b580110502322c647815b03160e3c460428182d6322c647815b031606241408023057f004441d428187fa32b41ae819d03eb104c17682d9065614b417c419d82d6322c647815b0316049e22582f509b6049a0a3c147033a2cbc40881f5164e16dc64041f5804600944c18a7f10ee0cd40c785910a6a0014032419d82d607d42c88c8b1926323c0ad819d080617720cec38f07262ec40ce8a970042266a0fac0230b8e322c0088c8f1062063c0ad414783ea2cbc0a38b27071e0cbc2c883fd192632b42ea82ca83cf0d1c160414783ea2cbc21182c7056e0ff40a38b2b08260afa0a3cb2f07fa32b41e08cdb1916167c64785910bf6166c3fe87fb09060a0422b81e705d205940b682fb077e051a1e0c3c106660bf222bc4cf08420ec41b04423858e1ff43fd82b7070e0e241c9838d14fe0cec595859107fa322c2cd85fb195a323c2cf82e906190cee20987a685d3120c0f3828102ca05b4174430d85f20bec1958335077a0f144c185df15990ba6186814685030634286847a83cf120c0ae815b08ae1164140818507c609740a3c1e707f613442b684210846051c17441f583ea164464985dd0676100e64085d086770e3c2e841f583ea0ffc42e833a85970cbc16541f583ea0cea15fc2ed05b20cac15f433b82d6322c647815b0b3e0ff465685dd0676100617c847508b10cee1fe8cdb0c2107d60b582af071e0e241c9838d1832100420283fd191615446568c8f0b3e056c19d81f517622a5c0ce899b0bae15045cd41f582d6) (q (ReplayFast.packedGroup 6 0x7845b844a58b0616542524c9f887a319264ec0fd0476063c21e80bc993707842a0455386f62902218c4350861057621b815c863f0f4418f4425884a154c06a4c99854a05ea64bc43b066a329264ac43b08863022647c3d106051f8666d87e098ff08ec63f4431886e10c2646c2990329322e6688c8983fa3332291c1890a452b5e11f8bf0950f062c291415d82d60572538c01f182927f600d89fc81172a1c045808914e12a1e56b8087150d2a0e541808715a529662218a58886310c45fc4c878f86181405d42cf8b620b3a00cc01f0031320600b801b11f130fe0f18c3e989b251400e88fa921f243c00a8a108033006400e88f08c170ddc626453383ba23fa0a4c1490a66182a524c1df03ba2922626c375149121b64368ad2946f078451b45218a420b32073c18901cd307e1e8830497d7007c00d8a4e96232fac588823b183d30b66168be3087a3132616c431086e2f92436c01110d9308e21b8a5882bb08ec0ae4c1993ea021c500425b84b6170a60bc2e111092b76546808715b92d965a88143164518ae2c5862a909b006c008884c969f003c4fa484f8036213a441c00f11052626008801f13112c9e00889898036212a41fc011107d1ea614e8112859f0e44167413d827a1ea44c4403980720c6419e830095c707040e3805495c301441a9805695b309c40bd4a9784d207aa544c2930559297e13680f494b308ec65f49cb9396278421e89b0946f08ec0e649cb8876110c4dc44b387c612ca4e1c05304ee01524b6c32f13bd25a621883fc8fcf1f9c4b681dd139505de135805882eb05dc0ba82ac8fcf077c0f189688a8f0f1411d8cdc814b151c052459d879a1f9c2ce4811878610fc66c413d803e04f22f5c11d0bd50b2e21d82ca8ba310c42e845a3823a168a087c3e5021d15ee220857a8ad309fc2b445a184ae16820adc43502b51ede1dc87b68bb30d1c2ec44878366270a0d3c1a7090d1f0e1dd881082a31044215414f82a20aac0a7462587761f0a2e6c0890b99185e11586168b3b112431243e787ce1672403c29b100d277619b81910f75275615282ab0415270e03e87ab088d27061db841909ad15a612b82150ad1121e23a848690bb27544f3832f13b920ae15582a903d1204611284d68b470eec11285a28ab708ec0ff87388a1b00e41814497887a1432242c49707320dba223c1b3090903be2ad80ee863f111c01c831f060515662ac8080901f0f0c65545fd87ee17f22c6c58d0b520e5a406c52f0ad117ae04e8219053e041222dc18b08b5171e18e85c70bb30d2416042cb865e0b0c16282df060e176416545e98bd617a2405c81303be203a404c0d901ed201e0578112900b0b6c1a48026900709c40f4480184f206d40bc47f186061f9e1a383048fc705f437b47e1887a0ff2141c283048e1f2c08147db8fc20b023ebc3f70522040a0bfc03b020e021c07c80de82fb05f4154817e897b10ec25e47d58366121a30cc225077602ec30c807e8f87089426a47b3878e0d8a3d8c2750f651e9e3d387b1066a0cdc61047b1985a0cc461247a79392270419789c28aa7154c2e047a598460b8c60b4635879a0502318c29b015e045a2b6c4410ad918961e683028c3f0d9c1d245a184fe08542d0461781520312129c4050855094619382c083df0944150825283db07bc15381ec8c2b08f465c46118dd21b9422786cc8c1b0de466c45fd852214522fac08b079e038201ac435006917be1b383d48ab314bc2ac45e7844a0eec26b85e1890e15bc30f45df828604b22eac03b0fad17462fe87d48b9b0e6c1b745cb99a2333207fc13901fd02f60af80bd00cd171e01c831d060114b6198852c8237185c3198512821f046c132804b021d0be61b383d283eb110c0fa82f88b5b16b4168457b8af6057a2cfc191025915fe185857e8b371b9437584730d9d161e38f84710e31158e2a287ab0ac515b611e8cb6897f12fc30a8cc28a8333040e54535856e007c211446d88da0ff2296cceb05f114360c587da89ef111c01c831f0601116621e845889df0a7408a415b866a063c0ad44ed89320f3c045836c899f0b7c216415b9916323c2dd87cf02b5130e14c84c18456083225ec32f05f1120e00e89f688b708ec2c34459831633ca16ec4a30b41056e16e815a88ab115460d4457852e093222ac01d14b1108652c800f116510061e7808b02810e36134824c839f08040e74037856a00da015c2b500550dce448801317310cce0ff81ca861b0dd451b42fd95c2007450142e993a200744b54281871e0b3a11cc7c30a29061e41d8093801e25aa01ac0350002120c0c3809319160ff42c88c8f0b761f3c2d88c8304720bf4174815b05ba0cd4140898b00422c9c5178a8485030a045178b6485d3062c0c78b270503008c4c142399652062c26041f58502170201ac239030e322c2dd8035090607d417c832f0bcd07d60c3823907fa16c464585bb006a13b4241830903ea0bf45ad42dd85f2114423e4239830e330c65a85911906322c3e785bb191e00d427684830472056c0af816f046a0b7417c8425065e0cd41de898b122a2c9c174808b011211641c642e98aca102425e42dd88a211f41978b27026207fc5a54239830e0ff42d88c8b0b7600d4276848303162c9c18682fc83eb022c0448454806b13b424181871916164464785bb0b3e320c2e580350472) (ReplayFast.packedGroup 6 0x193244ec891113a077c43b48d5911222cc0ef88d49a4b0d341a48d238c8a348601786d89a3f1b6c3728645000e102402a86cd08d2012422888269a3b1d8c1ab8654973f050c0ff8b7e96cb2d9409c8145173d346e01886789a33283c0a18a1c8efb0c1c003840902c20484024845300aa11ac48e44dd8dee13743be4d178276220268ac02f0c89224e09d889305c22252689c13b1089305e43f8c1710f9304e689887a915b08fc11d88ac96971b7436c82c90dc100ce01680330ca11e965a587a51a250ed61da83b90ec9096e36987250d2a1cac019825a8f4b1e9417282e718252d2e43d8b4b05ca2d42689c891027622c2688c6cf02421bb2687c1fd03fe27fa686c6d500661cea685c6f905921bf2350c6a10e86027436046a1813e0284358469f8d361a8c164869e812b025404686a09a130aac683c2a3032d341633381290cd9096e338825b0e45340e28f81b10fbd34061f883f70f2533fe250821f09a933f60598cfb8526130245bcb57002222da621c18b18852aee0fe870889f313e45474a4b90562ef40cb48ab97d2004c455453d968a006c52544c38012000c05984c3016d13e600f8aba884f109c0a744a387c601f427c84a30a7933e60c4818b090d025e04b80950cc533de003840906320c041a6805297c32f843774cb9881607b41178cb8819b002400180070eae033435a4cf1880a0d3c1a8842899cb283c50a8843143a0b9c0a186d899a30bcc61f8ce510fa21fc1708cd099cb30fc0a18b2505ce33463b6841b0ed530fe37286e708321b625c2c78505921db2337c66f02292d4e5a98b8503c2287a61dc75d08f21c2a56dcadb1205302e50f816f11e12dee6728c0a8bd317a45ae8b7b06f6286a605cb59190a2b7a5f3cbdb13911f8e2258171061e1f8a505c3c914152f8637d80970d21282e12087568aa7154c5f083791479182e3058be692bb282c0ee8b0a81a715e42a880d2928b001c1628057128a25741bd88fa980306f4536c26b02f12956230817c8aaf155c0ee81e31875155e53681df14a913ee118814a893f0edc10f84fb093e155a22fc27908be29be0e0817a94af295c0ee8c3e94af295c0ef8a6e97ef06d40cb4af5831204e43674adb80822b6c5f1816f159d257e6688c0092872bcc1e18af49263241c4a1823b1215241e120823d120d244e489816b12620c2449a491392260c2448b4939927e08ec49c44dd8e9e1dfc26e895f17ee05c40b78b4692bf257c6058b8697ef24940b5893c92bf257c49f823d12712b6e56d8be397c605c40b48af897c724240b589048ee71dcc047867c87d3011402386f687970fa41e54b6196c205a45fb830b17c52d865b0830b16e9302e0b48c0a8d4f1a9c229869c871b0a5c1c64a23829e1b3433487010df6102c37784af0942025442a8a23028a29b264ac899119e07fc4584525836601fa07ec0fd0a49307e0598c1f016d029e0fe813119e2029a2e5c4390b9522d613d80f490ab215443d888b03c2210a42ac855116a078c424485583be077442a48cd919a22140ef88b098cf0d1c17882c08ec30f641b7449986fa0fe215ac2b5093215c2219cc950866319c21a8bfc8ebf1d7c3b0840e87330bac18a82c0870310541c083991009307e11580c6886310c460f4cf383121bb25c9c43b17250b5627e84ac80cb0b540324ceb83160cbc0fa4ce7933a268c197899a99cb09045e0c23d15a12ef6151858e8cdf0a6c05a811084070fcc28c81b308e2080a2d3c113022a008405a457585820e021e5c2f707ba15d42d383ca8cd719dc335800b0cd20554336466b8cd6055433746778cea19dc00546b9837e05e235bc6b70d72002a35ac6b30d6a002a2abc55709b12ed613980f895cf0a340814a89844e2a22572cbcd15d20f245db4ac395862f0457383c917692b0e56183c707862b92561cac315d92eae17f83d8974b2ba407e8a9c861b0c345d28bab06f228b2186cbbd061a28c25dec37b06ee2ef266ec49306d9336e06380b099af1df43f1844f0ef1334e13481e896432c8400d8a28998b05c437a4c9f863a0b025c8cbe503222e425ddc189031e2eea2a9c3750aa52f6e0c4819117b521d611e887481ff0b8c07f45eb851217aa60fcc1f193d1676224859c8aab11042aa4c95886e331260fc435192900fe01f8c1e95ab00fc56a419b831610f40cd4cc9845e07aa654c2b119511fce135824c825b332409644cf89fa1fca096cc9319060b34267812c991f08ec6534c1f8892323a56ac449183d2a1656a80871509028e08c811d014518a600e8a3a89c7007452341d1996a18a40e681d109c533461e28bfc8bcb13f423245c1878a174c2e085e4999b00744fc462b887a1104564457b8a1615ea272c62b09c9133e09984ce999708a41064cb1887a32c2664c48108f9148e11d852288b710f422d452383fe148a64fcc9f17ed31d65fe843917f1319e633843f087631d2633cc6708723192662c4410886319a660c23f18152a1e0fe823d150d2ee60c58cec95870f145dc4ac1958610fc21c8ac095872b0c21d8ac8997b10f42218ac089eb080427a4cb9895609d40f44cb18b22320c0c58a2e8fc31f841b2430588920c12655ca91010e2b7a17dc3c905f5328e1c084ae994308f45764039889200e227aca7b03fa2baa0e8c4f503a1321611d823f168d07460e884b08b2b08ec0fe8c848b07)))) (q (q (ReplayFast.packedGroup 6 0xa8415283bd043e1bf422f817b02f21e3c27b8473067e2f9c5d0421f84b205541218bd70b32338c2b088a484231e4c0e5c20f0e8612dc3c84105839606640e587930306028468087af09b61c5410f82911356265c0c585fd0c761584082809b040e084210fc0a103961c541638063068a1e020e5c1830f5e1e4c001800719fe1d9c0e5832b00e20d4c1ac82c10eea1e3c15d84711835072e001800719fe1d9c3c082d1068e0d342d982c10eea01bc67482bb0302130c5598a2f1731060e3d78141144a003c44641418022006c42b40a18f5e136c36086cb0396083c358828b09761ffc31b854b043e05040c186650d420ebc10c80a101762a84547813903ba1aa4357822d19a5060e3d786cb0396087c0a086c109b6083c358828b0ffe18f425d85190b3e1abc1af820f0d6208543fb8aa1151e075c3ec8aaf0306058c09a86ad0d561aa4118857286bf1b0410786b1097607f459981dd0f7d050611a86c109b6083c358828b0ffe18ec25d851907de00244098ab917be0dac613839107161274200863502822c3461883bd09ce109425986c8843f1b0426d86cb0f5e072c10786b105161ffc31e84bb06be1afc28c840b0012000c003840909d61ad410f86a10cca167c3578257042a07244098ba316ae1f640cf813509f61aa21b5c0031781087e004800700061ad410786b11572072435784a903d9072e1af86cb0a321b041f787af0816002400180070812136c04d84c3016e02cc35681f104560a3c51884f30d6a0ef436384b5075a241c31b863d02e616a41cb81cb1746310c5ef41cb86c6174c2c581cb043e095c26a880b03be1f64599818316890d7e36586c10f5e102c004800308120dc41b583b3075213cc361835f093a33f4107449d8d82002400180b70d6212ec61a8bbf03fa2b121d9c6cb0f5e102c20484eb0d920dc4360840b0012000c25586c7093a12d41d9862519f602da312cc45179e083c56581fd0d610ece00480030166199410786a115950ea6004840b06e20dac36083a90d961ebc001800709b6139c35a82850d8e12d4483863702e6152c1d986af16d602cc332820f0d4218941128ac506f202e25b5c37119711ebe20287ae96a70cfc0cc4b258572103a06dc0db1649114e22884530f31295e52b8b528efb1df438745879a66161c23c84750f351df636787070dda19243be871c96bf27b4474831113a11f6e003840904960d2c18083d48f1b1bac3c687050fb61cda592c26d0499033606680cf01961b0a28fc51f0a3a1e5a207c851081e051409c8ba6881f299c45c4313881e05e436d86dd0dbe1b643758041062529ae14a84ea94cf224c60b4a63852e037408a496b88ea01844b54a33825211d44d147a38232047c3d14a3185260832074c82501d221c2452c06302091f0e418889b066e22522d5c5ab14663462302c05d13cd124627e84910955145e25d88a50a2d16de5188a4114d6298c2db8a6689cb1f0c1dd86050171073e27281ce94b723740b789908f9f14cc0f081df11e1167e11780c48907120c54a447d866e167c0c885670f9e11f2529c2ed17e5293e27e82c106aa11923d4c0710f5201ca519c139028a28ca28bc4bb0a2d01a603484ee93ef050c43c48ef802e23ba4a6c0330b552506046808f0e550c4e28c83f3062521464288c1705ce0b8c5b5485190fa2d7c0a18b248b572144689884287f70aa407c43df8a6a22e21d8c817104a04ec40c42398a3208e2189c3df07620fec2d58312926b04e409d88a69243182c694889a8c1704e409d88ca8aa7154c3058bfe86eb294c52d8375149d245e2ab814510a9145e1458516914b27dc1cb41218242215448d814312191f6e09085e88a67248429989408b6324d44a6816b122d12f619785b1195a12f418387da85e711242e342b7914a0adc43c8b21114e053c179813b05c21b622e8c1910ba133761be8cdc89af06ac26b4d0f862a00fa67fc34906ae01c2423c01b108d319e19f830097e7319c16c4565804215925f1c02517831014402452d886a14b202cc05908d601ec45a484b86a611a2307c443196d006600c860f1096003447c460f802a003c40f45a1878e0f245f94597861e183a122c257039216842cb824495130c3409c85e88143086405080b88ae70a542b944a584d22a22199c1e1094a0cca070c0e501c209b407c4adf8bb213da4fbc5a90c6d03fe0ff80fe92970aa415581ea9217009416c452d861214b2483c3ef17c51ffe1f7894a8ab302a408b4513838a08a415644d781e201142ac4149891200c420e814887d70fac14584b70a261ffc26b4905805e08641dc80ba8f7f343c3df89f68faf2414483890a8fab119440084688bc71f5c2f187d48c432b7c5e08ace843b0ee4017821d011a18823d5c7d50f5614922bac3670ae92f8e25a851295b72f8c56d43b3876633fa5f7c297022d05de1368176929712ec28949339a36252c5f781711265346e5b6891502de2ce24a5c16b02d2252a5dcc191031626fa2dbc32f17710a062db828098e312ec38a4c398066346c31f47bf84021efa5e4cbc9027631c40ef8c3897932f240ef8ba0835306c40d486fe9a671c443c184730f0d34c63d381c9187519ae0048003000e19aa682cd050ce534be0cb80729a5b19b401686489a57260c65f89a49a532f0c0a28b2e9a1b19cc686802d06ae1932693c7470ac6) (ReplayFast.packedGroup 6 0x54c5b38b73168a0b840c5870c8237101421482430816131461e8c0503161c7c38a871b0e321c2438683ef043607ec08d89c082a7101421482c1000e102409d8c3f0462054c0de805508d214fc00f8c4f17d205bc4a4453f8e0a1bfc23986ec89ab2e2c26a828b068e0d24160801f18a113565e58b8b053a06645fb813500b6094c639813b0c8a1b9461f86cd069e16a436d428b8006001c039828a89830a6c260428b880a000c4028007081227c46068c5f1796062438a871105920cc438684d518d1090e14582430f210dae3c887850e662e141b587a6896b0d3419d8587096a08c427344b586a60d5c16084050852000c40281b1096914ae6308c03189231644f3895708860cc42bf44b5880a10a420584c5096901fe202840b098a000c40280a100fe0d5c1a9834d08520b040a7833b0b0e06c425ac6eb0dce1b8461f84b518e50cee14e833a836324846688b7c80ff101420584c501420024001807f036202d409a853f0a1f045c1c7c2a30a550a2e1458793096e1d0a0d8c29b199504d614e857280ff101420584c500062014003840909b601fc1a4834f0602186409a86eb0c8a1b9437086dd0db60fbc0d984b508e2143c62f8c690c720cc419c413580fe0d2430c8253080a102c26281350f361e3c32e8687096a06bc016838f111a04ec44f413580fe0d2430c840505be094c20584c50362106c32c838f0d1a04d4341867e871f00b41c746598cc2196468e84b50d0711c4639461984a61e7c3cb865f0d121b9c3c2802d08e2152a03fc70300fe0e561ca8797083a1db21cac41b083e1daa03fc7031872094c202840b098a233c03f81358d061a3425a868880ff221444c8135114e10140018805117e102c26288cf192a02841c787910cbe1d241ca829b041a01fc684818904210e3e467838f0cc212d432c438f914e22644678c9501420e3c3a1829b041e083404d8d090c32062438a438f880a000c40288bf01420a2c1ca838f05361864463805b08020452381c253080a102c26286eb0dce19143708667187e1b6425a802f119d139611284e48dfb30e42a5860b065e225445f813b10fd182e4618d17112d152e444860b113514fe0018007080a01cc1a483ad8852053a03fc221035e01fc30c853f0f22152c1d680ba8dc70d1c6928d1e888f1a0c33c84470cd10f2e37386450cce1b6c37183bb07951b260cc85ab0c8a1b94367896b0db917fe2ff859e8d7f053c204846900961a8435185ab0d7e1b0634886ef011a19a235fc409000e0c0456d86570b62114417b87828d471b9422886cc8d4324241f489390dad012e2cc804b0d211a7e4ef89cf0616239a30bc617029e0ddc32286d90da6199c01788548caf1ddc3ab879508a224e22ccc657008a166232bc64100921a72321c01d128d18f6605816902d623ea31dc64d0392193a1e5c11f079518de1a287830e8e1d6439881c90f4d18d616286530ca22c9432b462585c604e45d7459f8816102406c859e8b33012c329445388a616621f4c929123a04e4413404b87d2012c32345e18b620cbc4ad45d38c8e00bc334456f8d221a7c49944d9800e0d641a5800300e60d441aa82c108120c04202880508162b8c0e0848d038a123c26c85b5056e1bd43af87630ade1c3215bc031081e214444983b1056e248445f88c91132230c0b8831119d516d637086cd0dba111c36c45b38376065a2d4c04908a2121a2cfc0d709e1166637f844d0e0515be02480611226239a26cc6590c8e19543288447859224ca1f6c5e109b1091613f8244821f1b8436e86db0d1e1b341f6810e867314bc2da856f00fa0ce418784468b1f07ec406458382721eaa2b9c1b7032d15864b98971031625da273c1c30295130e26186ad00c2190a26ac34f0601130e031805f0c9112ce001800700de0d3403a43ad875a0eac3b6449d88120d1c1a58464837306e40ca442585c61b621bdc003000e065c0cc81b900e10dde20584af05860ddc2f488510ec90dde2d5840b095e0b0c1bb89170e490dde20584af0f4a103c0ee872b0e660dec1bb841f18d90b1e16185530eca1cac36f885114921e92148c93510f2050c59f4247880a10bc1aa8252828b091c0a181451305095e0c4818f1785091e4c781391341060e1238183132d091e0c4818f1741072e5908bdb1355060e0c589c8820b2c840ff8aae820329cc0ff8a7a81431ebc0c182c70f26072c12380a1058e1e4c14881051a021ebc20580090006102426d809b098602dc0598715045628c427587550476055408086fd0ac2117c31d878f08e61452123c0a1058e1e4c1488183020a34043d780090006136c59081ff0e86083c04d80b3045628c41068755054210943968257048e032406580f50d451096115858f0419091e08087cb048d0ece3ae84b50eb50b1e3d782c70716083a1d4c01f159d0b1e163818286d70dac0ee81df14c90dae2c18a16843f0c8416041058306041410f838b06d50e5e59b801b14750e2e0018009183d0dae1ca835f9502006c4fd421f820a060c3d7821f041e0b1e121828b896a12e43a542438f3e12ec3a4421f820a060c3d784c306d6087c108c71f096a1c6a082c1830f5e041410884c30e2a0dac10fcbd31736062c612410581421e4c14881831a021ebc20580090006102426d81050c6a084404d84c3016e02cc38a822b1462083427584f30eaa)) (q (ReplayFast.packedGroup 6 0xe0c16282c707010eee2048007069e0d5402983bb0d0611921ddc007069e015402982770692182c0bd81bf01b204521d3c6f90dfe11c438243a582fa0d3c1aa83490006001c057861700e6161c1d1804b01b209ec07b43a382fa23a449d859919e624aa0f4c1e9000e0d2400183a3149601ca1d1cbbd022907a605a8107021210240038349069e0c041aa80a103da20ac26a819515b201545da804b080a102c263858712c224ec4a7803512b5035e0be86690cce19f4194863e816b02d415482ab03d2035a04ac09507030eec34a40ed8b56179436640d7800e0d3c05a8349054a045c0df8055000601cc09a811305560aa406b80f901d90ca6024891307d103b601980c5048e001c1a780550192102c004800301c60f3c1d183a505d60e046518a23061a03b206bc033016a0aac0628349054a045c003800300e604d412383550a3e0d3c0df8055081211a408980c90142102c20284db01ba035c087804b0b560fa43608599098e10240038349069e0c041aa83a705d6244c3bf877108e21de2087c3cb0db902d6019834f06aa0d242058003000e102405780730222045c5f780d90b0e0a842798053079e05e41d1804b05d6190c47e40af853a065a050c0330006001c057863105362754050834906ae34ba050c033100e02bc06c829b041608ac1138229021e0a9c06489d50c62001c20284db085e0f841d1859d079e13b426c849b02360df40bd832900ae02841a5834d03ca012c03b40a1880a10bc2898359067602d40504513800e015c202842f009601dc36e853107950ca6003835300a20ca226cc385043e14221f0c003080a0d0416c40f18f161a9432f870107c203c226bc4050296053c0e2842889a72d5c00f8c1c89831cfc38484790e95023e34b86f10e761d04326808f07c200bc26b44a18cc619a4022863e889f047c08e863e837f000c00381bf036a01ca223c40b0812117c0e0824b09d5101e0c8818f16410fb6369861114ad0eee04a89410ce10dfe1b5837798721914690866686d7101421788550e661b4c39287231826107c453823b10e103b639986710da61bbc395869515120994076430d812a16ac37386df0c8a1a3c250804511fd0b560ee8b88858f094c16386df0f161c4c3c4841b0aae2cac59f8189131d0b1e2f48553061a155c3f3813b03121b3a145c405085e199c36986d9187e191401788cc8237102c16a40b58b0e06c2050c2130cce1b7436686e70dca30fc0d683bb07da0aac1518475032e1b3a04bc6a30db5025604b80950d0101fe00380510dde1a5436987310e6a192c022844f07d100ce050840b0012001c03f834b06a20d641aa82c1016a046c01982a3054e043c537850900aa15fc025828b0a2608b42d3840119450a2e0018405100a091c2da807798720ec2019c00300fe0d641aa811b051602d41a882c10812001c1a58301080a2014050814b00ee0b1c22f8055088e15fc2da803300960fa440d8823103e208440c8817105205ac1848cea80ef01fc14583550236052c05a835105821024003834b06021034205800906d613ac274824b070a01da1b5c00306b20d541a882c106961014402800708be1424203805504aa09ec22385b5009615bc11080330b860e1442a872a858f01fc1ac834b0c2e028208dc11b018d0a2e0dd84d8823702d403f835506b20d441a5840500062014050840b000e0aac153822b046205ec2628243048e01542da810f0a1215fc0258923125a04ec4ac410f854e0a8c205840909d613a406e824c816b01fc1a8835505821024003834b06020d642028003100a0284205848b091a185c22f84fd0a02015405a84c50982090c664828b054608c40cb8073022a046c064840101b20dfc3c6804b06d60ddc28c896309a6043a145c07f01420d2c1ac8617016a101420584c50982090c1a8800708be0154280848d08120c0400182ad052e0a7406284f300e60a2c08483bd01ee012c4a88c9711d902d6050807f06960d6430b850109fa12340048003000e0b1c0f582a3044e065c05a8073022d185e205840909d60a5c32c42c780fe122c001835906aa053c246835105820d2c20288050142002400384fd058e0a8c0cb823300e619bc200837f0c2d0b1e03f8351000e0d6422f80550a0213f4245800306aa053c24682c108120d2c20288050142102c00482ad098a0a6c14b829d048602d42798073051604441de88090802012c1bf82c712c6254c480843d0c19111e223867e8e0704cc371c42d0dc324842a58b2f02862df2341c0d9116919662058003000e102427584e901ba298c22b80730552065a30cc40b0812118c27584e9052e03743f941f593ce31846018c590662095c0fa460b854232622ccc91f127605ac4ad404b8b32012c37b45e58c7a23d22bfc40b0812036407b84ff04da13aa2b9c0d901e9135620485e481b3102c20480d901ae13ca25ac349081211a40038055029e079461c860b110a20943f188c883cb0d3437186668237001c02a8c0516fe233c4ac8c6313d60794625407f8142101420584c500fe130412184db096a135408d8587053a065c29fc2ab018d086e3c2841b0f05046e202840b098a130412184b509aa000c40283470692046c0fdc06d0331046e20284290582090c20584c502362f145d68bb305c2054e3b7876b08e61c3208dc2c10486101420584c50236) (q (ReplayFast.packedGroup 6 0xc16c84290b0e053c0d886d50dce30fc37584b718e502e6021835706a6020c1608018816b19ac59040a7880a10a40a783e9187e2552021c033008602ac06040518c96158c398404380a2010c1398572810316ac1ca801d1171014602180d900a101fe202842906b6053c0f283950969014602188b5008601fc205859f00a212b42cf80f3070a01de19182c080a3102c25880f514be0aa4153814b06fd010e03f80a10816001c021805300ee014404084b106a2025405a408188160c8c256838480a3001c021805102c2014c183800300fe101422f827908c605ec0de81b5085a0c64191834705b206fc2c381b1187e07d203bc00700860144029832510562b62021c08103da01dc040838d00fe029c02181610142001c20480bb017212a406b82c306a2012c1a585e50d420c0448987730d3902e6019804302c202ec03b8081071a01fc050840b000e102427880d7095617bc047c34b06a20c02040c04300fe0284040808f012a02d424885e50c7a29140b88a10816b1014214808d029e08ca047c08100fe0284047838505820c8406b408f8102010c0b0807f014202ec06b408180ee01fc019840b000e1024040834b06a20c0416085ef070a12b427f80ce8103102c257808100860584050807f011e086404a8173016a102c20480b905420a8c14b814b09d6142422e804b0f9e096a05cc0770226026c02181610102028403f808f012a101405c8133085e253205cc09504320ed405c854902b2058407881730586038c0a78417026e283c00f8a2c81c7101421780dd861a1b4a05ac0770006001c1528115016a06ec1a58072816b0aa4155804302c201fc05080d7081202ec23384d9012a023620284d7085e16ac145404380ee01fc021817d011a0a940e08115037e0d1c05a404380ee01fc37a86470d22174c06e80a70d9a1bd42028043085e1c0420f80e881bb1a4436080438086205205dc40909fa133c1a88466811b020403b807f02fa02340bc8a6d054e052c08d836b1872348a040c07700fe113c05084db0ce619e431f8663010219a40be844b011a19c410a8261017605e453682a70a0219d40a5868b04fe199c28d83e7035e0b7205dc19f037a06d40e086671a0a0524343408d84e220ac0bc40818c7e198c2278045011a029c3338c39042e0202053c22d1056052a046c63f0cc601140d58161089e19c40468c390cce029c0a582a3054e045422b868900b619d428e807d0a5e15a2053c2a9036e115c3358675039224ba040c7e501010236087881703ba205203bc0c900fe028426d8077014e038c26b814f038a0a9c116841702f203b405d876d0cf21cec34d86510e4a01140468173026e23ca05dc0a100fe136c0648077014e038c26b822d029e105c0e282a702f203b406e86890cbe1a9405d87330356087206ec0a100fe136c0648077014e038c26b8213045a053c20b81c5054e05e40768121089e14741db80ef035218fc33881ab048a19d406e868507d61a320d4c02f0c82192c0468173026e2c844798169141d05ce47b8a1302d228ea09bc1fd03fe1392090c6730c9a1a5c390808d0f6d03be090810f076e147422780ef0c7e02043314121964221dc0b48818821f21ec4508169103903be0fe81ff190d03b637887010dea1b0437786690ba6210c422884903be07f42df40e3889e1b9c36a86d90cce1914347851d044a00bc04086cd01c605f2040c2650356011404088190b1e2072071c44b08be118437486db07c6099c1f3804701dd029e03b807f081610242028133187210bc1d880a70176107c34d8651008e01143af8a550de902ee32f86a5008e01143bd8a550e01029e03f8405026610bc61c83b100ee0284453888502d2029c32686970de2011c52a873c814f01fc2028133085e30e4050840b098e325203bc07f014200cc07d8387080a10a403b80d70896038c61c839518260ec444c88a7110a04dc0b480ed0176122405386030d1219cc0b981ff138102ee30c86f4814f0ee424480a70c1219342a681fd017503b630c86fe814f0ee424486090a86153429280bb0312029a071c4050852053c36a86d90cce191461f86e5005e151444c88b10c1207f42a6890481af1014214814f02fa035c36c86670d9a191461f868f005e011441240d782fa10142148c390352304c1d884a1072a226445388c902de1c0437f86f103fe179c0b7849680ef1014214814f007e0b0405a817d01ae012c03b86d91a2a347a05ac4050852053c204846509aa11a4280817912960a2c2d584d9012901fe0508033081600240038409080a136c1a48355069e02d4055851f07760b1c1d2807f0192038c07684690faa30042638587048e043c2a589211a5234345cf8b6481db02d403f8107074a0eec1a4834f06aa05f402580ed0b0e0e8a076c0b500fe041c0cc407f874a0b1c1dd803303d202d40558409081601fc067c45709e501fe1a783550692102c001800708120a8415482a7022a01cc0a587d5048e05f402580ed0d82033c13784ad00fe04841f640cf95b605f402586bf0cae1a74067874e874b0eec2ff80f287030d9c1c142c7877607a4019834f06aa0d24050840b081210142638617058e11a41d282a90a1212bc1b38ca305d60e82163c03306920d5430b83bb03d202d4055834f02fa09e40bc88010236202415281bd037e091c08a86c9079e) (ReplayFast.packedGroup 6 0x72438381b912fa032c15e869283730a2408c8259047625ec4bc87e9020607cc0b1829e836306c411d818b12f506c64c2801b12cd067e385875108ee34ac0c589bb197e2612074c051000e010c001807501d2067a0abc97f1372264c4f7823b03be0734379870b196a055c66141af839207b4383419f881610142c384c712fe27244dc89a30ab627c2074c40500a2010c0878357009a10a40a78405085202e404080e901eb07b40ba40e981d2101c12b8c0281d31c2c68881c916a10146021804d00a203d4074819f0b0d06a60d480ef0e0d067e003800300ea297c02b8359021e012c47188eb11ba238446d8a5911c903a6074805081eb001c204830101d30d442c34051800e010c001807500a203a41a98317021e27b44bf89c91372264c61189ee81d30144202800301ea0b64003804300ea013c0748353021d05d6383872900c61aba074c0e912fd01460018007008601d4026840902ea067c284846914be015c1ac8050833f001c021800300ea03d42048301080a0b640ba824d054601342358a5f0582001c20280570746012c2738359085a02042954175809a001c20482a904de09b423580570746021402540f5809a010c07a826d02e903d6021804d01ea05d61a78007000601d402b835700a3043c02588e8809b01441ab804c81b307fc1008a9c81731ac439f80630e11013e3d380e30e21013606c8051009a020c0cc404d81b2014402782c10086000c20280b906b201340ba842d069a0b640cf870d0e321b3c428841d081e18941ef419f880e1b840c1c6dd00c61aa205cc0430965013602782c1009a000c2028359069a33dc16c82e902a21c343888ce702ea1b3c21680b90286299a0bac40507590546202800305b205240a8815905c626640b9c18b135905664cd818b135d05463b584750ec50526419818b106105164538189107102061ca8c3e80a726140c5898280a3014c22f8081080a01441a4842881d726ec0c589a481c7060c0e540518102105c029827908be010c001800700e2066408785871326268c4e480510c1605ec15581bd02a208344f881ff0c9a1d1c2c186d480a3010c003800300e20664087805308be161c4e489930102105c06c8041089613f44f781df03da0142040c14f00a6117c06c80410066102c204840501d60204151860b089613f4231857d028a0d241ca80e3052a0a640cc84f3098e016c1a080511a4e0e84466836716ca18d40e485630eb1038e02180e2828b010c076408181d6014c22f804317ee0204076411b8c96347431d87a68103010c001800700de0d24370834701020514203864900621c32040c2c1010103c62fe85110d8e12dc35840eb80a609e422f80d90082191407881b501d605ea078c6e50366010c35484db0d9e017403e853b0c66166c2fe86ea81df26844f3818b136903ae029845f0dca191402186a901b201040018007089603bc367819900b601c4075856281df1b94322805d0ac6121c23a86dd01d70d2461f405381b2001c075835100a603bc15180da81db001c001807103321b840768145017220bc09d883081df03ac06c800706a2014c13b834b15c605ec2458355000603640038ae3029a014c13b817b02ea010c038819908120c04019840b080a13a42758447052617bc26380ef0dc203b40a280f1106a20f4419845b106103be06c800700a609dc0bd844b008610342058409080a1e8c18940eb81b2010c00180070236182c077834f068e01c4075834719e2053c09040ef81b2046c0208043000e136c029827702f6067c15581bd036a1f0407740db8816102427480db09d503be0ac8003000e01bc2058253095a03bc0b981af02921dec393841b035106be28f86c50f2e1974398879902320a34111807d04c620320a4c40b095a052439a8733089a106c4f241498352106c32f81490f3906a64e2898f03be27a20b9c7070e321c7432481490e1d03be20584ad098603bc076840706921c1c38c871d0e1e1c6c386839507c6113424f40ef84a602841a480ee82b31aa432286cf0dd21b6c37286d300ba0526131844d0945046e204832508c9036606c8353023603641a38148823717dc08d4149800e010c0018071033203640be834f08c20486050800304a6001c03780ed02421b3c37284750db904de3678121872a02e208dc11b01b205f423181210a7e29b208dc0d902fa0d3c230835302361014214814f05160ddc1ca83b1002e221206cc0d908be070453681218812102c275410f89861af432a805d0e2103ce359864f00ba1c2a078c97b105a04e44bc40ed8986101c38840e993de27844dc8a59132503660be84d50812119413c8179129606f40cf80430faa036426d80e30692161c07680e881df1ca410d8bc916f903b612386e081d3161c35486450dba1b3c37586db0dca0fdc2fe8063067218e2071c003000e01bc202842d0142166c1ca80b9080e1c1c38686490062233205cc14510710286202842d01420e544908b7c814310142168003000e01bc35486450d9e30fc302406982fa0364232404381c6010c1a9835705820d6405080b900d2033a05cc04301c61014001803306ae0b6405c80a108160f3c26383a081c70d3402140b980860d3420480b90086028420584f3052e06e41ab835306b20b0406740b59a0a02d206cc2790d71035e0b983750df5033e2058405098e))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c388810f05b202144c9898d065e262a042c085135e05ac4eb4085810a05ac4dc832f136102164b689ec80ff1924376800700aa1c3c03e82c105e2053a03ec04912263132037c119023a199202cc34d068e0d2c03f40578e5211e4383404580ae0aac1518197008a08ac11482a700de01340218409048e12cc02c850900a201f4234835506960ddc08780ed105e1b4c07886ce80fb11741a7834702410166021805705560a8c0cb84b3008a08a4123822b054e01bc026840b000e102406d84eb15c2093404285f50706025451185ab01b9015e019804500de07c40268043070e102c003840900b20a9415489d5041a02b41ce839f00fa08d4126808d0a12036c27483bd07a20e0c04a80b50b6e015c1628ccf01ad02361528409091a0144234834f19e2023203ec059054a0aa402680430816102420284eb0a121234028807d08d210a4046c347029e0dec090407d869e0d542344059811a10242058045055a0a4c275850909e60a640378033009a010c26d807d01f20c94234835900b102860f082d480fb030c2028381012a02841a7845d058610a40a6807c8143030c04a840908d2001c02b805106960d5408780f6811b011403780330086102c004800708120a84105820d015a0e74050826f04f613cc06f83d50706025405a830106920d341a5808c81430114150820d0066082c1ce80ad00de102c20480db09d213ac124838307aa025405080b586a60d3c1a8808c81430114106803304160e74056806f000e102418087db06920d34046406f881610244a58227094a07ac13a84ea808b01340038045016a01bc1a6805480df136c0268045016a01bc050819900b60d340258349058210240f680f7070a04a41a58b530e5611a44a2872712262f82094c7cf0a66078c48840f783da012c16088f511ee23fc47e88f111f210f43e78cc30dde192c39286950e4e1694132816b02c60ae425184a6814f101c46f818b11c1028603780b5008a013402180f706960d24204840508d210b4040834d0096028448d8937124e029c081c16b092d03de07b804481eb101407a814e80df011403780f7829e0d2420280f5869610a2075c1b71a0e052a074cb4103122cba065c17102d2302205cc6ab00ba191a037c045069a02d41a4804d0086000c0038405085e0fec065806f017209cc13d877d069602040508407035102e605a80450692013402180f7007e02e2065c0b5008a013420584090696065c23482a10a1229aa05cc405085e000c003840900de0d2c03f8469010202840b985090352101c3be40b5868e011602680430816000c0038409008a06641bd8071054229ac028850880fb16ac67280810aae1b4a028c3591095011602680430006001c03a8051019202e406580b50dda1ab438887090c92046414483f50356040c2af855d0a5e01f4022869301d205cc383825f042a1f7c3f787ed03be1faa074c7090d5a002400180b10cda04a404e816912e502d605c805115aa010c02684db016a08d4003800300ea064c02940b5800e000c03a805301e203ac07180c90012037c07a80e904e607ac1168173016a02c42b0817503fa027459081550d5503a639187290d5e03a4377417384e63322065c0b900a22b540038043000601d40048405019603941de835705b2013c0d0817300a5068638481af0e1505ce202800306ae0b644e5817319ce32944ce417386ae0d4c160801f02cf05cc4e840f58d621bc439f873901d30fd412c81550505032e0038043000601d40288ad50172032400482350492032c10980f501d23324058812902ce064e0758175800e000c03a80e3139632fa0b3c0070086000c03a8009016204a402686ed0d5a1c4438481ad0e3619b41fa851d013a17ac0b389728253260c4c38053157625ba07ac235000e010c001807500a22b5405c89cb01ea26140298c9081eb032c05c80070086000c03a804d01e21bb435687110e1206b438d8d1104be0fd428e82310bd619b2078c0e303be03aa074c0070086000c03a804d0e0e1ca435787210dde1ccc029811905120fd40d0851d15ce157c2ae85810fbe059c0c984790e6d032e05c80510192001c021800300ea013454b824b0386071c06580e901d6014c0ef87310e521c8451986d280a7014c4c940eb81d627ba074c6ed0d5a1c4438487070d9e1c6408c828907ea085412f8d030aba040a065c98701c6344438340b980a22b540038043000601d4202810f0172067c02740b9808602e406581c901e9032e02180b9021e014402680cb0d5a1c443858289025206b407880e90426085454b8174835b013437681ad06b21c62094c0430e22043c56a8003080a0cdc19a835705b233845f640f18dda097c07a40e980861ab41fa811909b608e438f40cb808602e4087805115aa01340018405080e0a1c06580e90d7a1aac0d080f10d5204a45db83311762067e1ab82d881e3013402186ab021e136c0e1824b042608c411686c70cca05d428e811d04be1f7c31980f10d9503a620380430172043c202806306b203a40a7815786ae10a2074c4050dba10ac094821b1785032e06586b280a3010c074805106b2043a065c0630ea1014607480070086000c03a804d080a01444c380e313561bb40b58169138e238c27b804f06aa0b62028c051000e010c0018075009a055c0cf81b10dda1ab4388870907ea) (ReplayFast.packedGroup 6 0x8760af803303de2b4459b8a0b1699086e0af803303de281c5058a3a82bf00cc0af8b58816719bc0594217842e086c6608af8843708f411d8b18842f2f646208241161106d6520801b1679065e0da8197054205ea10ac02507360bac16b4213842606440c78b94842726740c589b084170d64039420382f6270c0be4021804217520e7c50b039d07d60fa8bd315ae2bc20fac20303ea09046144203960608f458941f5847e08ec5f8419f807a008c0cf87a883e70bac16141eb8066104c15a41e9807a319a0f2c37d0921077e593887c801b005400b800d1085072e58881c7838e090411e8b00838f32bc57740e7847a039a0e1c857002228920ddca0d003a2c3a06ec8a1106a06244484085810a238406e898483730d3c48541b78792189a0d8c4370b2103f60c880fc835f1b44367800a835b0cd40c78cec8357133425f41a985d6327a0d0c00f102d05ce0b98a16832700544864183801e21ea0bac00f110105ce00a891482df003c4474167801e21920b1c01b1091057e00d8a5c82bb14e4236415582aa30dc1e48c2a82ab0f141e38c3281fb03f4644414d98fe14dc51b41378886155429485c0825307f40cd411d8036298208cc01b147904060808167133104065c88189031e2ea207bc9310fae24bc11f893c81e3176412e40ef823e080a02cc34900b1013e1a2804e811b023408040d787de145a069c379066502e621f880e811b026c27a407d85361562031c0870165017e0be81bd071101362098a52808b103c3128850808708ec069815e80670114026804300660e1c00180070812101403e80b900c602340778301099e0d641aa805505b20b0407b893301ae017c5b085b107d20cc436e405f8ee21aec02f865281af24cc2048007060203c40b8816f01ae2cea07bc6ab0df2017c32340f18812001c1808933122616c4198877081df0d4404640bb882e1b82046c08d00c702e402d806300fa0114026800701760d341a5834700aa066436786ed0e1e1c64324845100920fa206bc4350b2d02e6031807d008a013405c8349017610141a5842d01ae066409b40d7868e0b04202834b085a0d340038055067e0d0406b86cd0dea0adc32340d7880a10b40038055126603bc06b86e50db2191436d8d1f05ca01242b140d785820fa45b080d681df0b04202842d000e015404b80d70652114432e40d78582102c20484050ebe0adc32940b981720236031807d008a01340218003000e101405d808d069e0d4c216807101da0664367408d8006001c202808d00e233fc1f08083085a035c36683a70dc1035e1608409000e0c0406b86dd0f061dc422880db96c20fa206bc405085a0b0406b86db0ef21dfc23886e081af24cc202842d01ae1a8c22889130ed60c4420740d796c21782046c409000e0c04001840503321bb4388870f0e321144046825d05b20d5c03f40b980c601f4022804d0086000c003840901760d641aa835100e20b04180819900fd021652d816902d6239a03fc00700aa1b3c376870f06521922031c00700860604001807f00ea018c029807d008a013420280bb01720d441a78353085a0b6407686cd0dba1b9406e808508ea0c6447440b9800e102418080b900aa0d5c1ac82c102a20ba205cc0530302036c008814880ff018c0c0807d008610141a484b3069610b404080ee80c701fc0c480e9080e0114026804301762f1c0b586ab0172018c1a686f880ff03a4203805b030201f4022804d0086001c05d807f069a0d1c02a80b901960e8a03fcb2101d2101c0c08405021e060c1ab8359027610b4601407d80fe0604022804d008600cc1c38007081202ec25980e300fa035c2ce87f1077a0f4407b805301e211bc08c87c9136504660c587e1133d03c64f689b913c603c44bf40f7800e1674071818100660e1c20380e901ee005c00f83a305e62f9207bc18917762ba45e380f186ca09f40ae40e9880e03a206bc04300fe06042598045009a02ec00380d706920d341a38055058203c405c84070b32032c5c1816f168103c60c0805301b6029c06e86f70d3e0c3c18889cc81bb05a40b889b681af01f4021807f030212cc022804d0176001c06b82df06ae0d3c087805500a6036c05384750df23474024877081b727b44f087e30745035e03e814f090202d62028428811f0b8c17087aa80fb010c03f81810966011402680bb0006001c202808f016a035c213834b06b20b0416c810f00aa014c03e86f70df21a7c5af8ce7014e062c3f189b080fb02143b8807d0ca9035e0c084b3000e1b1437f877901ae0d241a682c100aa01f432e40d7800610143c1806300a6021416c82ef029d02d60c084b3000610141a38351069e0d4c3c186ff05b2043c0428052811f011402680bb00fe010c0198003000e10142ce808f06a20d1c05a408f830212cc003840906020d241a6834b0582015436286ff0cba1de402e8049014e2d7a03fc045009a00cc003840901d601fc2ce80bb01ae023c38c40d7800e1bb406b871106920d1c1a682c10e1e192402a84510092313206bc4810006001c204840506560c0405ac34f05b20e84316814e80ff013407586ed008a010c0018405017612cc03f835706a60d641a6870f0e321c4416c8451011b023405a8c5d066a315205ac3370662319204acb8316ea0cbc5b6408d810a264203fc4b30dda000c202807f068e)) (q (ReplayFast.packedGroup 6 0x57c1a4834705820d2c1a6824b01ee00cc0f7840b00120d1402e85cd090a083c03e8067011a1ce438480cd83ba034203ec15f06960d14004824b00ba121420585cd041e01641a680f7006607bc59080d7049201f40fe8aff019a1d1206bc70b01e61d743ac8473137101f6590815f065603dc019823f0482092407e89be80bb0164023815f069a0d2412580f7006607bc03e823300ba1d5c34287690cb600bc456407d83da01640af8349068e0b041a5834d049600cc0f78067044a095a033c24b01ee00cc0f7823b0eb21d5c06b874e80b3000c023815f069a0d241a5824b0066102c2028111022a0a8c152834502961734216837700b202040b088c3118e2344453813710e1011e0af8217022202ac5f18345042e102c0af81110156101403e84cb09de03ec023824d04a60cac019800708120d2c3f883bd00ce2ba457680d115d6101c2bd4067806607bc0c4870b0e32019c38f815d0481093610b840b022202ac202807d099613bc02380f7164225f457e81ff049a1c22129c04701ee00cc0f7898112f608f412f870a842f011c01981ef0332085c385825b04a625ec12fc18b12fd094e0cc803303de085c129815e84b700cc0f7815f042e0664023897d04a70d34079421782be011c0198349068e0b040e583a902be00cc1a483470582085c0e5422580660b040e5821700bb092c4be82330d861c5c02e865a842f007c5bd41dd847a06244c040d181ee00cc6508b20819b03dc019840b001208f427084df159e08cc3d0836d0f62097c39b4047806607bc02380f7047603340af824b0eae0d341a5875906920d1c160874f01a2035e327803303321c2c079810104260c2c18483c919f226a2068c15f019a04440558be30689033607b80470476057c01981ef014e0d740f18bab06960d245a982c10e9e1d643a6870b02020ae43a983670eaa0eac06880cd08e61d72068c0f7008e08ec01981ef02be0d240f18bab05822d4c3858101069a03cc00f8052819b03dc023823b006607bc088807d0eba026c06b404782be011c066824b044a00cc0f7875706920d1c3b482c10eee0aec0e540cd808e029e019800708120f5c3f8404782be03dc01981ef06960d241a382c1019a0ef41ec8b53014e1d64385804701a203a44c240d183ba0984523843908e6189a053c0f700660344642404782be2d4c1a3834d006607bc327874f0e461c2c15e869919ee011c053893a81a300cc12d40cd82be102c0048347006607bc00384090fe20db412980cd04ca098c06887b1057a08bc401849d0d321a44353821681a31c8c35780d10e5d099607b803303de32145a38b3b07921d5a131c0f7006607bc0ee8261047e1d5c1e48a3e84c300cc526425f83ba281212dc01f0395091612289be8423084423c821a8427084c4f042578e16062c12b42538816002408880ab06dd057e01981ef02be066412987510e1630ec125875715ca095c6078bf907922bea12bc03303de06244bf89e1141627ca129c15f048203dc01982571642096c11f8bfd137e2ee4129425b95e625f4203825284af03dc019823b047a2c5457689810316094e19a8710848303dc0198241047608f458f40d781ae1ce2126c40715f5092607b8033049208ec11f8ab0849303dc0198a75047a29f2122c23f12f9090607b803315f608fc607423593aa3232119c033044a250c57f42258b4200cc4af41ed80660f6c07b81ef15862c843ab823b1941071e2c3810f1075057e204800706020c5418c801882ab131410740f781ee06040f681550006001c0af82ff038e088e1a98072838f038c07b415f82aa057c07b4171880a10a40a7808106ee22c20afc40903d2038a07bc0f7006607bc0038155081205c4180834f0e9a1d6c18b831906a233c40be87590de610640af8b5082e300cc0f780f704461c2a0afc15f17b205c4497415f82d605a449f40f782aa001c20481c702be03dc18042118f260b243b7415f8446071c38a815f081610142628211161a09045ef422396a605520e3c03303da09240af83d706ce0fe40e3421d8e1e1c4c15c870c838f007c0e340f78066000c20281ed100a07d4124815505fe0d3c18b8319043a085c07b817d02e2342a10ec033062e0c6410b80f702fa331210dc7110e2a0b2438642078816101426241ed82aa078e00384090fe105560af803303de078c0f681550496081c5818a0b17a5081e1a080e303321c7c38b84e10e1505560f6803302aa0f6410341ed83c600cc1a483d9043a0d1c1608a7103c6102c004803303da1d841a483d9068e0b0410e83870656057c16885af0b761f3400f8b0083db057c0aa823303c60cac0f68ca482ab00cc1ed81ef160a086c0aa8756840f00cc0f7840b00122e74610821b0b9a121455a820f1862081c39c41e38496078c00f821c8437057c582824117a907b6220843f17a9078e0f1815f006607bc5808c15046a2f420f1c03303c62d341ec822283c7091401981e307b6004410e41e382be00cc1fc837d03da092c10e821b03c60894397872909be0bdc39a87270642140a125c03307b109260198b7b166d09160af803303de21ac45088af046b0f64505423387860f2458341e38436057c01981ef03c62f74505895c844b057c01981ef0eae1c8c1e481e31615088e0af803303de00245828bd504821d5c0aa8cdd14a207b461781e30e45) (q (ReplayFast.packedGroup 6 0x41638f8c710e1103fe46b8c0d15ea2e2a07cc04b0006101401380070812161c260840706aa0d4438f87110e2a086c18083350976315a07bc04b000610140138007081203dc2c384c106aa0d44180804f03fe276c4de818b043503de41d89f11326272409c81ff0da903d60be840708fa24cc37640f38012010c00380d781ca01ac06340d5815a012c14a80af06f502b601980ac81a3012c4c98053131a262c1978710819b1b7c36c82b90db5030600f8b8a817b1c7c38d84b70e1102de07f89d0808b0b9c1718c59008a166a053c405085a1b640a986e08137192c37780490e4d01f608086e100aa20ec17386d880c70b0c0048003000e1c340d7821d081d015637088cb1892109462c404b8692026c19580430816000c202804b01f6041c1a58347069a0b0402a80ab01520b6c264824300c608c404d84050692010c025834b065603ec083834d00aa0d1c160800301560b6c20580a90992090c0538063880a10a40408b7f178a312c62d88cf0272109202ac405085200cc0b8814f01020ddc44c88d1114e20e40a28441047a02f2025c3490136010c019840b0012000c003804b05560a9c03580df01ca0d1c1a5834d01ea018c115822f016e03e42ba84af00aa141424e817a80970d2404d804b068e0d2c1a680a7018e018e0018081080a10a416080090086001c07283bd0066018c058817106ee0e1c0f888d1114e22e41b4823d118e1d343a7836700f9029e1a484d680970d2404d80090006029c1a58347069a012c66d40ad854a0aa4127404b880a10a401980ad0526093c0a7826d04d605dc040837700962092053c09b081600240018405014e02da05dc03304d2093a053c4c51461027e1488b2081370d2407a834d03ce03041bb853503bd0236204846908a6335a017c70d0cda00bc324406f81020ddc0198899116223444538861150e232a035c03305460a9c127404380d6004402180f7006601b6642862080d7010c07b8033115a21d443440678dca1bac23886dc80af015c39b40598006001c1a5820a8087010c01981ef0012000c20280590eaa01bc0338751004e027c3ae806b00ea1ce405b84bb158e2afc23882c90eb20d543a6406b806607bc02c8755076603ec04f803300ce07bc3a8804301ee01ac086806d163a31e45c58c0d0882007c1fe8cbf18a2154463b849901aa0f1c637406d8eba30ec23885b30eb101ae04f803303de019c3a8806f158e044c14e8c3a80cf01642058405098a00cc0f7806b0eb601643aa87390972010c0048003011a02dc036870b067e016401981ef08160024125876103da019c3ab408d806607bc02c875500d61ce425c806f01ee04145508ac70c5631ea035c06f006607bc02c8755008603dc0048003000e026c036806b05360234385864f015206943ae86770a320a3c04f820d1996089c36b875b07661c8c01685a303ae223204fc059040d026e02c840b080a026c26280090006188c107409b80860a64259406f806607bc02c80f70816101404d806f03fa055439c408d840e083a03ac003000e01d414c837a80df026c0218003000e1024037808d013b0c041a987a8811b01bc19f804280df00cc02c840b00121d840f64059806607bc02c870b080a1d740378751011a0d641ab875901d611c437186d6811b00cc0f7806f0ea20164385875d0086016c0048003000e1ea4038864f021a04d405585b30dae19dc3ac802d08e202ec3d5406f806607bc02c870b0eba1464021805b0012000c003833f06920d341a5834703f60f643a6864f0eb21d3c35a8757023e06cc1ee83f700de176c1db875a80df1d3c204804100921f540cb86f280b3010c0c08059100e12ca02cc03303de1ce40c0804301ee102c202804700b20f640ff8757098e019e01980670a7a062c63c83c91639019e5fd818b18d101765d6801f1665016601981ef0eba0604021804707b21d5c5728c3b08e61d441a58758808f000c003840903d20cfc1114043806607bc0048003000e011c033811100de19dc35a80430e7202740cc870b0ac2101c02e8ba4808701bc01981ef00ce08d4385815f00860d243a68059000e10241a3830305821d3c1eb8367020201f615c875280df010c1c3806700b2057c19580f700660924037823b011a03440fe87bb00f901be033824900860e1c02c815f01ee00cc59081fd00de09044ee807d867a07d2037c0f70066091202ec1891555010e0338059008e057c07b803303de002400180070cde01bc03e835d03c60ef45d583490582027c33b87550d6a1d3c02e874d075e0fc406682bb157a29dc54a89750fea11040c480430a46029a066c06705762a9a053c3e50b19027e02c815f00120d2401981e317560b0400180470cde001c0e580a7013e1aec15d86b6813f00cc0af805903c62eac16081cb00ce0924023809f0cfa0aec33c40a780b2057c1a4803303c62eac16081cb0eea0aec3b3408d81ee00cc11d80cc80bb0024001800700ba19da03ec0a700b1019e0238009000602cc02c815f067a011c0af806706920e1c02c832b080a0d341a580a706ee10b41ce8081113222fc0a28c950f75019e00180470012019c058838f0229019e0af8349070e0164023832b069a0d2c19e80a7073a019c114814b054a332a033c1f1080a10b41bb8081113222fc0a287ba80b3066402c405d8eaa027c35a405980b2) (ReplayFast.packedGroup 6 0x3540218003000e1024202830100f611a4020850704ba023426e83e9009205a404a8654808f012c2c34041800e012c2048301004e010c019807b08d201fc05780d505520e9c2838046805b053c013804b008600cc004800708120d5c1a98301058202b4041804100a200b42c38067074e0cec06a80df0f6a011e04680db09b900b6204814f004e0d5c003804b06a60c040568083008201441608092804f012c001800708120604013805900e6020c023858706ae0d4c02082c100a200b4029814f00d1014e01380070302012c001807300b2017a016c027000e0604025800300e60d5c02c8587080a1c0a013c1810042012c019802701c6011402b802900c2014c074806306ae0154087813917de2c845e6823d0059018e02280210096018c035850f021d01ae20283590851018e202842d06b20dda02ac0210096001c2048357069e043c1808117071e0152029c05700a501860258003080a100a02bc04b0302161c203804b000e10241aa835106020b0403e4045804203141188246805b012c3a880610c9d009e0228357030200b4013804b0b0e02da022c181005a009c0a78021009601141a98377018a0a8c08b8120808b1014001804b05b206040168027029e0b040808045014d009e0a780210086102c0048007080a0d541ac835106ee0b0406282a300d608ac08b80e5098e009c30f8062805b037403a8029804200cc41d889b1152236407388628043001c025840900520d44180804306b20084001808f06aa0b0420282d9033200b402b837700ea1c4436786fd0916123c101807e80eb101c0a44057805a012c021802906b20084003840906a20c04202800306aa0b640cc804f038a052c114822d00d6130402b81c91a621d42016c04b008600a41ac8021000e10241a88301080a000c1aa82d90332013c1608033081601d403d802d038a053c0a58229045a122c153806b0746141c26e809b095a2d7c31d807911a900b6025804300520d640108199000e10241a883010006023c1aa840505b20ddc41d88c1118a00b4198865480eb012c021802906b200840cc800708120d441808003011e0d5420282d90382061c03a82a71386052c0be802d09161b843224075808600a41ac804b00420664001808f06aa101416c8351000e10241808187038205ec245814f0dc2015601686448053012c001840500520d5c1a982d90582017c03a8587029e020402a40758052023c02580090006066419d80750161024e37080698db61b3404b8b610b31017e202815680830d4c20480688053023c02580430066001c204844f004206642c380b7082e02d41a782ef0602013c0148187021e00b408486550c8a1924330863f0cba069c0d183f3051e0884300812b0c66095428a824f046e193a016c04b005a1c443678d2d11820cc4462402d8096018433f86dd005a226c0c488a88053012c0218021011e06642c38093016e02d4177800708120d3c180804f05be102c0048003080a00a41c78577037a017c153806b0452112c0bc80b10c6e131c08d804101f602ac24385dd017a07fc030873e816f066402580090006001c0a786e10c8a1b740d7806100a70afc02940938096010c01081990b0e02dc049814f080a10a4025800708120b7c1a782ef05e20c0423488c1117a20ec462852d11a5024e0258043004206642c380930096010c01081990b0e02dc0a7808f017633c407481990086102403d8469002e0e8a05dc199008610240178649069e01e403d8469074502de025804300420664047840901760ddc05b834f00f611a404285870b32032c03c80e90c9102ee02580430042066405d8109038d02ee0cc804b0066161c41d889b111222cc45488d9047a06243858d1101761c1a05bc6690c8e00b436640ad83321014216800300960b6438887190e1a1b3c20e80a990ba02a4630833118b102a619b833518a5023e054804b008600cc0048007081203e40478351060202b41ce83d301ad018e0258003000e01c4160840505b203b403180cd020102b6003804b08120d4418080ad06b20d54061800700961024180800300e20b0420282d9070e0664027810f01a202dc003804b08120c04202800305b2066402782c1098201f4388821d19ce07fc4e9407d880a000c02582d9042601f40a480f7020102b601982f901e5023e05480430012001c067808f062a0c8c05f80e0811f03fc0cc80a90096033c1a9810f080a06e41a780430012001c05680e5017e0c6418b817d010a1bb437a86470dfe054403e808f020102b60cc804b080a02b427d8587085a029c41d804513a1033e054804b0086002400384090602035c05fc0ff033203e406183870152012c019840507a602fc1b3839d009e0fe42c380cf021e034405bc9a31076276405b89f0819f012c1ab80ce81ff02a402580430f7a00841bd80d501060a840bf40f981520e2a07bc32f05c61d8a03ec15913b1009e025810f0006001c0388405004e002407681af1696056403e40a98a7e02a2055c007009610241a7830105be2f2c4f88c0d18be31a40c483310a4102a620280ab0152102c26480430212041c0ca84fb0096000c20280ab004e02a401980f701f2269c4d189a91336142c2c3878706aa084207cc043020e02a405584fb0212065407b80f90bb903de07b80f901fe04145ed818901d207fc45481390da9)))) (q (q (ReplayFast.packedGroup 6 0x8ec307403d804a00f41a183cd06090176012802300de00ac02e408b811a022a02ec08f00ba02462ca81ba811f32c421e820505f902361ff8025004600f41a1809c811700941a1819e810b2bf460881fd0b89016e221805a810701ac5548aa5155e2ac411f850b036d01de10085f30a82162c5248a110c0e2d0a035c43b00b5006601280490031016e02d8c75087a31aa012c07507320094006807507320094426405b888231d201fc535188d00de0608c50805b138c5f240258f5a009400dc01b10920044509401b8036060a012c02d004a00dc01f801b001e216a01fc83f13e900de01b803980b601aa01bc02d00ea01fc01b8031007e00e40e14037880200dc1698076807f01fc018803f0073006c0078889007221da01fc0830a4600fa041ca3514520cd464e402d8f5a00b2037c53500dd01d64c48422805b00b403a813d005a01d40168019008a00c43178087010a01bc291808280df01bc4514085803e004c446852310f100b6016807f80fe05b4417407f8022003c4b2407b999a2a9a033c891001e28aa030c89f001e28e2016c02d06be01840338069969e216a033c2f51582006c3ee89fe80c301a453f402d810a019c0308b5516b22d5c19a8191005a28ba030c06100cf019c03d807f19162e3203fc1fd01ce01fc007887880ff172c510406780fe019a042c08516460214030408797d617c2042c1f70c5e0214008801b10b102160088141087e080424c889d0a81020e08e8b66810308f4653407f888610ec21f8c0e80f710ec21f8b8c80eb176410a402587360224200802480df003c51e4053887e0bea028c3c9039d00ce0ff8541196e153c0d587c703b6075414283ef027e08e2000c02f000e00045bb8b3b00e22202006c17514310006037802f001a14d40198a15144210ec0008a2503fe105c2d587c6806700bc0198422809b0cd42e84033801e01bc026802f00660f140188087005e21e4444812910b500ce019807e809b00bc023c88314350036017807500a2003450b8c19009a2882006c02f00ea01bc028800d0a6a014c5ad804d16c500360068a8500aa2b72006c3c5006601ec0068047065e16e42de8c930b9e0b3430e8362801b00345c18059171202841bc8547168101fe007806b1112221c21d80590c1a222a03dc17316de2db421d80590c1a2dc2028c0750a6a01bc017807b142e2854510839100a101ee0fe802f00f60e445b7802f03362ce203dc0990b120d8404880a480eb01bc0178a1b16d200745ae807501162de425e857918fe06d203ac02f143600745ae8b6900de07f45bc84bd0ad604c40c581b480e7060c509406f805e284c017818280d3006c41f4059888a0162033c1fd0249017e01d800a805f00bc008801b00be214a005c2b10046002a031c41300c5017e02f845880c70bb429340618022058a026c3c50fa1011e1978b92804b00941cd80b3183e019c0634043882633541a88164807f291c01cc33501f900ce21a804c805f00444234017866e06440194009892a10540174007800e01bc0318449079a00e42864007800e018c00484490b8e0e4a004c00700c601ca003c009000e005c01f8039863a108a004c007002e00fc18e8ad506560c7c15980390012011c00f8c2d0fa627f2004c03f063a0c7c00f8119002220dc00488ba8073001c00b803f063a00e40934017800e01a422480170086171c569404380d2186c00bc0070892171c0348042800f001c56a8347007d001e00b8069000d014e29a8a82802f01a40308053007e0c6c00b80111036209c081882880d3018c21182f300d2018c03a823b00f501f65458595170501ee653800c80f3116c547406980c6112403480790b8e2d22034c06300d10036006891e80f3018c2f6407580c6243a039c00d123101c60a1845880df018c035c00d034223c2034c00d1221019e151811480c7016c22485c71311018600f8c8080bf048c24b405b8022006c00b8814801305ac0044059864e293a02bc1cb198d0156197843b0781014e00d88ee80a30cbc2d68371059501360268cd8809f003c501404d86e232cc162404b80460132001c0030ac901260018ca8806f000c01b402b800600aa023c0030bad011600185c88017000c0054043803e21b2019c5fb025900c60198030808302e430988108067004400d88408063059c500402f80060abc2b8402d88fe159a014c2cf12d1000620a800101e1009e1be81f2804321bc0078a08801310dc3dc40079402005448140038012091c0148009082e03ac001835700d5000e01387190042012c02180c90006001c1c7864900e6045c356810f0b0e178c38f40298012011403080270096010c0198003000e1024240835506b20d44245848f005a0b0418084330e2201cc017804f00521f0c018807f00f61bb409980f5010900c600382028013009c0258003000e1024202814f00120d541ac835105b20b04180802d0e221924367870d00e600c453380a8805b0d6402580430006001c0cc85b3021601c2004c14f004e008402580430012000c003802d00821b840d786450dba1b940cc80d500b601c408586d70dd602bc5fb82850556275436680c50daa16a412c86670db608641a780ef06ee03644594041829e012c033802d029e008402580ed013e011c05782ab018a01041a7806e8083012c0238199015e06fc01983a70552) (ReplayFast.packedGroup 5 0x640128b3505e6064a012c43d047a15b46618cb5039a07640e9843d0be614a459687fd0ff631f40c681850cf6164c00a890d063a327c0a382df16520a040148208803b007401c82f1193d007600c8007004a2e04003801c804b01cc0408018802f006400b8b2f004e2d5200bc1f70032009400d801715be00e200bc007087a07e40408a27170e05340f081b10a8200540fe81ff124a2a446558b8f0006104400b8994804b01cc00c8025165e009e51080a1000e007c30a8b8c804b10f40398025141e2cc465d823d04762cd46878acc804b001c040801d170100860b78a26803f007c5c6843d168d007e220843916810076038888e803321e40078a108023004c0238011109e004e00c80250026022400e40198026022400c401d800600e2009c7ad002600740218086803b004c00f801d008613e200ec01f003a004c0108043004a008c01b802b00860242010c02d1155007e0128023005600cc00e8013004e00840168035003e016c0368cc6806b016c02b4021806600740098027008600d4010845b007d00d60f5802f006200d403e4033802601bc016c04b0049007600e8012804f0094011834305de134200ec0430c5d004e00984210026007421e80670316009c55b85911906177c42f4027802600740338cb1116d00761cb8013804a008c015803300260e640278051004e016c00e8ac718f207f42b6401d81b20072013c0130066013c028802f004e2e2c1cc80d9007a136c02980210ff22c5c0168b1a80a700bc26d83bf0b0a33d40518b77171200b45be4051948e003c454404f8066013c01780310b2a01e2027c013073200cc027806b00a601440424053810629d2028c06b00a62fd46038af7047e0142029c06b03fe0cb43e3813b00d9013e0198013005e013c5a2839903fe014c5548aad08760172029c02f07322cec21d8076809f0e640f284310a7a00bc0278a43001e229a027c1ff13ee1f1a019c025004600ac009803317962e5c57480d904760e643078bb68067004c0198a7315262a8411d843d00c22a7c249837d01162a640278aa3079207440a385bd060e014a030c23b197e29fa027c1e5006a2a6a019cb2100c210f4102804f10cd004e009835f0026115403d8033002632c4269407b802618a45e8403386e6004e0128023002600cc5558a9d158e00ac01ec1ff14f215b411d8ac9198e00f465e4033804a008c015803280bb326c4fc4033802600cc53d8aa1191e2aba019c48303fe066c03d401380ba004a016c4430065004e0128023005600dc045802d01b2004c046401d8ada331c11d8b1e802700bc5b18013003a21cc11d8cc7088629a2046cae9176e)) (q (ReplayFast.packedGroup 3 0x541cc803100220034031823b0016329c43b400b80720084024400180ea00ec00f8015004a21dc02588850002002a012c01f002a012c02f8021801e07dc0008a1c8027004c097401d803a006200ac075003e004401080150082003200ac0030029007e001812e803b06b403f40178006003400ac075007206a4097400790ee20bc4408887009a2212001c0750bf2000c00380551675001e003843d08f5001e00680038032005c00e8b2f16aa001c00f8007171a08f466185f30f8a173c2948a8d19de264c5108015123e0c7466f8003028e0dc456e87b316f1007600e8025141e2b7c0c94025803a283c00e8b23002e) (q (ReplayFast.packedGroup 2 0x6c03a80170002007c00a8019001600440038005006208ec1e2801c800f004417a8843000e21dc4428009111a034c01c80591115001601c800f00fe07dc02285ab066a063c034800500c9002e00c82ed001620bc0ad821f110d002e1768039001e01fc128815b143d000600d801900ea10f4000801f0046) (ReplayFast.packedGroup 0 0x40ce81f6800300bc2fc80030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20061 : (runProg 6 (evenMask 217) (s20061,get4 s20061 0) p20061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h74 h82 h83 h85 h89 h104 h110 h111 h114 h119 h124 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20061 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6359 u82 82) u89 89),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1376,(R (R Z7188 u74 74) u82 82),Z1376,Z1376⟩,⟨(R u113 Z2512 113),(R Z7672 u85 85),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3826⟩,⟨⟨(R Z379 u40 40),(R (R Z6798 u68 68) u82 82),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u32 Z1574 32),(R (R Z7309 u82 82) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2840,Z4094⟩,⟨⟨Z747,(R Z6915 u74 74),Z747,Z747⟩,⟨Z1920,(R Z7434 u89 89),Z1920,Z1920⟩,Z3193,(R Z4358 u124 124)⟩,⟨⟨Z1148,Z7081,Z1148,Z1148⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z7556 u82 82),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,Z3540,Z4626⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6722 u68 68),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1430 32),(R (R (R Z7211 u74 74) u82 82) u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7697 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3863⟩,⟨⟨Z522,(R (R (R Z6818 u68 68) u85 85) u89 89),Z522,Z522⟩,⟨(R u96 Z1643 96),(R Z7330 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2962,Z4162⟩,⟨⟨Z894,(R Z6956 u82 82),Z894,Z894⟩,⟨(R u104 Z1962 104),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3318,Z4422⟩,⟨⟨(R u32 Z1203 32),(R Z7101 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R (R Z7584 u83 83) u89 89) u119 119),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3615,(R Z4730 u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z6749 u68 68) u74 74),Z247,Z247⟩,⟨Z1486,(R (R Z7231 u74 74) u85 85),Z1486,Z1486⟩,⟨(R u49 Z2699 49),(R Z7726 u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3978⟩,⟨⟨(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R (R Z6852 u68 68) u119 119),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7373 u119 119),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R (R Z3023 u51 51) u57 57),Z4230⟩,⟨⟨Z997,(R Z6989 u89 89),Z997,Z997⟩,⟨(R u104 Z2010 104),(R (R (R Z7508 u82 82) u85 85) u119 119),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3395,Z4486⟩,⟨⟨(R u96 Z1242 96),(R Z7119 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2306,(R Z7617 u83 83),Z2306,Z2306⟩,Z3670,Z4935⟩⟩,⟨⟨⟨Z310,(R Z6773 u68 68),Z310,Z310⟩,⟨(R u32 Z1531 32),(R Z7255 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2776,(R Z7804 u119 119),Z2776,Z2776⟩,(R Z4046 u127 127)⟩,⟨⟨Z666,(R Z6889 u85 85),Z666,Z666⟩,⟨Z1821,(R Z7413 u83 83),Z1821,Z1821⟩,Z3121,Z4290⟩,⟨⟨Z1095,(R Z7032 u119 119),Z1095,Z1095⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7526 u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3465,Z4556⟩,⟨⟨Z1317,(R Z7148 u119 119),Z1317,Z1317⟩,⟨(R u48 Z2361 48),(R Z7645 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3761,(R Z5035 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6367 u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1385,(R Z7194 u74 74),Z1385,Z1385⟩,⟨(R u113 Z2517 113),(R (R Z7678 u85 85) u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3831⟩,⟨⟨(R u65 Z447 65),(R (R (R Z6802 u68 68) u82 82) u119 119),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1578 32),(R Z7314 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2866 u40 40),(R Z4110 u124 124)⟩,⟨⟨Z762,Z6941,Z762,Z762⟩,⟨Z1930,(R Z7439 u89 89),Z1930,Z1930⟩,(R (R Z3210 u110 110) u128 128),Z4374⟩,⟨⟨Z1160,(R Z7085 u82 82),Z1160,Z1160⟩,⟨Z2192,(R (R Z7561 u82 82) u119 119),Z2192,Z2192⟩,Z3560,Z4658⟩⟩,⟨⟨⟨(R u2 Z153 2),(R (R Z6727 u68 68) u119 119),(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u96 Z1444 96),(R (R (R Z7215 u74 74) u83 83) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2675 u114 114) u124 124),(R Z7704 u89 89),(R (R Z2675 u114 114) u124 124),(R (R Z2675 u114 114) u124 124)⟩,Z3870⟩,⟨⟨Z544,(R (R (R Z6825 u68 68) u85 85) u119 119),Z544,Z544⟩,⟨(R u96 Z1649 96),(R Z7335 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2991,Z4190⟩,⟨⟨Z941,(R Z6966 u83 83),Z941,Z941⟩,⟨(R Z1975 u110 110),(R (R Z7494 u82 82) u83 83),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3328,Z4438⟩,⟨⟨(R u32 Z1212 32),(R Z7106 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2243 48),(R (R Z7593 u83 83) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3619,Z4911⟩⟩,⟨⟨⟨Z263,(R (R (R Z6753 u68 68) u74 74) u89 89),Z263,Z263⟩,⟨Z1502,(R (R Z7235 u74 74) u85 85),Z1502,Z1502⟩,⟨(R u113 Z2724 113),(R Z7755 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3994⟩,⟨⟨Z618,(R Z6869 u68 68),Z618,Z618⟩,⟨Z1770,(R Z7394 u119 119),Z1770,Z1770⟩,(R Z3049 u124 124),Z4246⟩,⟨⟨Z1014,Z6999,Z1014,Z1014⟩,⟨(R u112 (R u104 Z2061 104) 112),(R (R Z7512 u82 82) u89 89),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3433,(R Z4502 u124 124)⟩,⟨⟨Z1255,(R (R Z7124 u89 89) u119 119),Z1255,Z1255⟩,⟨Z2315,(R (R Z7627 u83 83) u119 119),Z2315,Z2315⟩,Z3684,Z4944⟩⟩,⟨⟨⟨Z334,(R (R Z6781 u68 68) u85 85),Z334,Z334⟩,⟨(R u96 Z1546 96),(R (R Z7268 u74 74) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2783 u114 114),(R Z7813 u119 119),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4062⟩,⟨⟨Z676,(R Z6897 u119 119),Z676,Z676⟩,⟨(R Z1840 u40 40),(R (R Z7419 u83 83) u119 119),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R Z3152 u127 127),Z4306⟩,⟨⟨Z1101,(R (R Z7042 u74 74) u89 89),Z1101,Z1101⟩,⟨Z2131,(R Z7532 u82 82),Z2131,Z2131⟩,Z3503,Z4570⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z7160,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2403 48),(R Z7650 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3765,Z6111⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z6415 u83 83),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R (R Z7203 u74 74) u82 82) u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u113 Z2603 113),(R Z7687 u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3852⟩,⟨⟨(R u2 Z473 2),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1582 32),(R Z7319 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2924 113),Z4130⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z6948 u82 82) u89 89),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1943,Z7452,Z1943,Z1943⟩,Z3233,Z4390⟩,⟨⟨Z1167,(R Z7090 u82 82),Z1167,Z1167⟩,⟨Z2204,(R (R Z7568 u83 83) u85 85),Z2204,Z2204⟩,Z3566,(R Z4682 u124 124)⟩⟩,⟨⟨⟨Z160,(R (R Z6735 u68 68) u83 83),Z160,Z160⟩,⟨(R u96 Z1456 96),(R (R Z7220 u74 74) u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u49 Z2682 49),(R Z7710 u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3878⟩,⟨⟨Z559,(R (R Z6833 u68 68) u89 89),Z559,Z559⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7342 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2997 u114 114),Z4206⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6972 u85 85),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1990,(R (R Z7498 u82 82) u83 83),Z1990,Z1990⟩,Z3337,Z4454⟩,⟨⟨(R u32 Z1219 32),(R Z7110 u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2253 48),(R (R Z7601 u83 83) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3649,Z4923⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z6758 u68 68) u74 74),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7240 u74 74) u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2750,(R Z7764 u119 119),Z2750,Z2750⟩,Z4010⟩,⟨⟨Z634,(R Z6873 u68 68),Z634,Z634⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7400 u82 82) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3061,Z4260⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z7014,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R (R Z7516 u82 82) u89 89),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3447,Z4522⟩,⟨⟨Z1307,(R Z7133 u119 119),Z1307,Z1307⟩,⟨Z2341,(R (R Z7633 u85 85) u89 89),Z2341,Z2341⟩,Z3704,Z4992⟩⟩,⟨⟨⟨Z348,(R Z6787 u68 68),Z348,Z348⟩,⟨(R u96 Z1556 96),(R Z7293 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2795,(R Z7837 u119 119),Z2795,Z2795⟩,Z4070⟩,⟨⟨Z697,(R (R Z6903 u74 74) u82 82),Z697,Z697⟩,⟨(R u104 Z1856 104),(R Z7425 u85 85),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3156,Z4322⟩,⟨⟨Z1114,(R Z7055 u83 83),Z1114,Z1114⟩,⟨Z2136,(R Z7536 u82 82),Z2136,Z2136⟩,Z3517,Z4590⟩,⟨⟨Z1360,(R Z7168 u119 119),Z1360,Z1360⟩,⟨(R u48 Z2408 48),(R Z7659 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3773,(R (R Z6177 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R Z6718 u68 68) u83 83),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1419 32),(R (R Z7207 u74 74) u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2645,(R Z7692 u89 89),Z2645,Z2645⟩,Z3859⟩,⟨⟨(R u2 Z479 2),(R (R Z6812 u68 68) u83 83),(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1603 96),(R Z7324 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2936 113),Z4146⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6952 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u104 Z1954 104),Z7482,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u48 (R u32 Z3274 32) 48),Z4406⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z7097 u83 83),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2229,(R (R Z7578 u83 83) u89 89),Z2229,Z2229⟩,Z3595,Z4714⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6742 u68 68),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1474,(R (R Z7225 u74 74) u83 83),Z1474,Z1474⟩,⟨(R u49 Z2692 49),(R (R Z7719 u89 89) u119 119),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3884⟩,⟨⟨Z588,(R Z6842 u68 68),Z588,Z588⟩,⟨Z1723,(R Z7351 u89 89),Z1723,Z1723⟩,Z3009,Z4216⟩,⟨⟨Z992,(R Z6977 u85 85),Z992,Z992⟩,⟨(R Z2001 u40 40),(R (R Z7503 u82 82) u85 85),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3388,Z4470⟩,⟨⟨(R u96 Z1235 96),(R (R Z7114 u85 85) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2260 48),(R Z7611 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3663,Z4927⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6763 u68 68) u74 74),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1521 32),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2757 u50 50),(R Z7783 u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z4026⟩,⟨⟨Z648,(R (R Z6880 u68 68) u119 119),Z648,Z648⟩,⟨Z1814,(R Z7405 u82 82),Z1814,Z1814⟩,Z3078,Z4274⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z7025,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R Z7521 u82 82) u89 89),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3455,Z4538⟩,⟨⟨Z1313,(R Z7141 u119 119),Z1313,Z1313⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7638 u85 85) u89 89),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3756,Z5013⟩⟩,⟨⟨⟨Z354,(R (R (R Z6794 u68 68) u82 82) u85 85),Z354,Z354⟩,⟨(R u96 Z1560 96),(R Z7303 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2807,(R Z7851 u119 119),Z2807,Z2807⟩,Z4082⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z6907 u74 74),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7429 u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z3182,Z4338⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7068 u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2146,(R (R Z7548 u82 82) u119 119),Z2146,Z2146⟩,Z3524,Z4606⟩,⟨⟨Z1370,(R (R Z7176 u74 74) u85 85),Z1370,Z1370⟩,⟨(R u48 Z2463 48),(R (R Z7663 u85 85) u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3813,(R Z6333 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z6361 u82 82),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1377,(R (R Z7189 u74 74) u83 83),Z1377,Z1377⟩,⟨(R u113 Z2513 113),(R (R Z7674 u85 85) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3828⟩,⟨⟨(R u104 Z383 104),(R (R Z6799 u68 68) u82 82),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1575 32),(R Z7310 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2841,Z4098⟩,⟨⟨Z748,(R Z6932 u82 82),Z748,Z748⟩,⟨Z1922,(R Z7435 u89 89),Z1922,Z1922⟩,(R (R Z3205 u110 110) u128 128),Z4362⟩,⟨⟨Z1149,(R (R Z7082 u82 82) u83 83),Z1149,Z1149⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R Z7557 u82 82) u119 119),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3553,Z4634⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6723 u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1431 32),(R (R Z7212 u74 74) u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7699 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3866⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z6819 u68 68) u85 85),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1644 96),(R Z7331 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2965,Z4166⟩,⟨⟨(R u2 Z895 2),(R Z6957 u82 82),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u104 Z1963 104),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3320,Z4426⟩,⟨⟨(R u32 Z1206 32),(R (R Z7103 u83 83) u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7586 u83 83) u89 89),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3616,Z4768⟩⟩,⟨⟨⟨(R u2 Z258 2),(R (R (R Z6750 u68 68) u74 74) u82 82),(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1488,(R (R Z7232 u74 74) u85 85),Z1488,Z1488⟩,⟨(R u49 Z2700 49),(R (R Z7728 u89 89) u119 119),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3982⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z6857 u68 68),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7376,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R (R Z3025 u51 51) u57 57),Z4234⟩,⟨⟨Z999,(R Z6991 u89 89),Z999,Z999⟩,⟨Z2016,(R (R Z7509 u82 82) u85 85),Z2016,Z2016⟩,Z3397,Z4490⟩,⟨⟨(R u96 Z1244 96),(R Z7120 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2312,(R (R Z7619 u83 83) u119 119),Z2312,Z2312⟩,Z3675,(R Z4936 u127 127)⟩⟩,⟨⟨⟨Z320,(R (R Z6775 u68 68) u119 119),Z320,Z320⟩,⟨(R u32 Z1532 32),(R Z7258 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2780,Z7806,Z2780,Z2780⟩,Z4050⟩,⟨⟨Z669,(R Z6890 u89 89),Z669,Z669⟩,⟨Z1822,(R Z7414 u83 83),Z1822,Z1822⟩,(R Z3130 u57 57),Z4294⟩,⟨⟨Z1096,Z7034,Z1096,Z1096⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7527 u82 82) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3488,Z4558⟩,⟨⟨Z1327,(R Z7154 u119 119),Z1327,Z1327⟩,⟨(R u48 Z2362 48),(R Z7647 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3762,(R (R Z5416 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z6377 u82 82),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7199 u74 74),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u113 Z2519 113),(R Z7681 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3832⟩,⟨⟨(R u65 Z450 65),(R (R Z6803 u68 68) u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1579 32),(R Z7315 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u104 Z2878 104),Z4114⟩,⟨⟨Z764,Z6945,Z764,Z764⟩,⟨Z1931,(R Z7441 u89 89),Z1931,Z1931⟩,Z3222,Z4378⟩,⟨⟨Z1161,(R Z7086 u82 82),Z1161,Z1161⟩,⟨Z2198,(R (R Z7562 u82 82) u119 119),Z2198,Z2198⟩,Z3561,(R Z4662 u124 124)⟩⟩,⟨⟨⟨(R u2 Z154 2),(R (R Z6731 u68 68) u74 74),(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u96 Z1445 96),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2676 u114 114) u124 124),(R Z7705 u89 89),(R (R Z2676 u114 114) u124 124),(R (R Z2676 u114 114) u124 124)⟩,Z3872⟩,⟨⟨Z545,(R (R Z6827 u68 68) u85 85),Z545,Z545⟩,⟨(R u96 Z1652 96),(R (R Z7339 u85 85) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2993 u114 114) u124 124),Z4194⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6967 u83 83) u119 119),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1977,(R (R Z7495 u82 82) u83 83),Z1977,Z1977⟩,Z3331,Z4442⟩,⟨⟨(R u32 Z1215 32),(R (R Z7107 u85 85) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2247 48),(R Z7594 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3620,Z4913⟩⟩,⟨⟨⟨Z267,(R (R Z6754 u68 68) u74 74),Z267,Z267⟩,⟨Z1508,(R (R Z7236 u74 74) u85 85),Z1508,Z1508⟩,⟨Z2734,Z7757,Z2734,Z2734⟩,Z3998⟩,⟨⟨Z621,(R (R Z6870 u68 68) u119 119),Z621,Z621⟩,⟨(R (R Z1787 u3 3) u33 33),Z7395,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R Z3051 u127 127),(R Z4250 u127 127)⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z7004,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R Z7513 u82 82) u89 89),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3434,(R Z4510 u127 127)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7125 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2319,(R (R Z7628 u83 83) u119 119),Z2319,Z2319⟩,Z3699,Z4969⟩⟩,⟨⟨⟨Z335,(R (R Z6782 u68 68) u89 89),Z335,Z335⟩,⟨(R u96 Z1547 96),(R (R Z7274 u74 74) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2785 u114 114),(R Z7814 u119 119),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z4064⟩,⟨⟨Z692,Z6898,Z692,Z692⟩,⟨(R u104 Z1845 104),(R Z7421 u83 83),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z3153 u127 127),(R Z4310 u127 127)⟩,⟨⟨Z1102,(R (R Z7049 u74 74) u119 119),Z1102,Z1102⟩,⟨Z2133,(R Z7533 u82 82),Z2133,Z2133⟩,Z3505,Z4574⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z7161,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2404 48),(R Z7651 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3767,(R Z6115 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z6525 u89 89),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1413,(R (R (R Z7204 u74 74) u82 82) u89 89),Z1413,Z1413⟩,⟨(R u113 Z2604 113),(R Z7688 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3854⟩,⟨⟨(R u2 Z474 2),(R (R Z6808 u68 68) u83 83),(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u96 Z1599 96),(R (R Z7320 u83 83) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2927 113),Z4134⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6949 u82 82),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1950 u40 40),Z7460,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3234,Z4394⟩,⟨⟨Z1172,(R (R Z7091 u82 82) u119 119),Z1172,Z1172⟩,⟨Z2205,(R (R Z7569 u83 83) u85 85),Z2205,Z2205⟩,Z3575,(R Z4690 u127 127)⟩⟩,⟨⟨⟨Z161,(R (R Z6736 u68 68) u85 85),Z161,Z161⟩,⟨(R Z1463 u124 124),(R (R Z7221 u74 74) u83 83),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2686 49),(R Z7711 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3880⟩,⟨⟨Z560,(R (R (R Z6835 u68 68) u89 89) u119 119),Z560,Z560⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7343 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2998 u114 114) u124 124),Z4210⟩,⟨⟨Z989,(R Z6973 u85 85),Z989,Z989⟩,⟨Z1991,(R (R Z7499 u82 82) u83 83),Z1991,Z1991⟩,Z3339,(R Z4458 u124 124)⟩,⟨⟨(R u32 Z1221 32),(R Z7111 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2254 48),(R Z7603 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3651,Z4924⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R (R Z6760 u68 68) u74 74) u119 119),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7241 u74 74) u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2754,Z7770,Z2754,Z2754⟩,Z4014⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6874 u68 68) u119 119),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1800,(R Z7401 u82 82),Z1800,Z1800⟩,Z3066,Z4262⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z7020,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R (R Z7517 u82 82) u89 89),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3449,Z4526⟩,⟨⟨Z1310,Z7135,Z1310,Z1310⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7634 u85 85) u89 89),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3706,Z4994⟩⟩,⟨⟨⟨Z349,(R (R Z6789 u68 68) u119 119),Z349,Z349⟩,⟨(R u96 Z1557 96),(R Z7294 u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2796,(R Z7838 u119 119),Z2796,Z2796⟩,Z4074⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R (R Z6904 u74 74) u83 83),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z7426 u85 85),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R Z3157 u127 127),Z4326⟩,⟨⟨Z1121,(R Z7056 u85 85),Z1121,Z1121⟩,⟨Z2138,(R Z7537 u82 82),Z2138,Z2138⟩,Z3519,Z4594⟩,⟨⟨Z1362,(R Z7169 u119 119),Z1362,Z1362⟩,⟨(R u48 Z2409 48),(R Z7660 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3774,(R (R Z6191 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R (R Z6719 u68 68) u85 85),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1420 32),(R (R Z7208 u74 74) u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2646,(R (R Z7693 u89 89) u119 119),Z2646,Z2646⟩,Z3860⟩,⟨⟨Z512,(R (R (R Z6814 u68 68) u83 83) u119 119),Z512,Z512⟩,⟨(R u96 Z1604 96),(R Z7327 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2946,Z4150⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6953 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1956,(R Z7483 u119 119),Z1956,Z1956⟩,(R u48 (R u32 Z3280 32) 48),(R Z4410 u124 124)⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7098 u83 83),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2230,(R (R Z7579 u83 83) u89 89),Z2230,Z2230⟩,Z3596,(R Z4718 u127 127)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6744 u68 68) u119 119),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1483,(R (R (R Z7227 u74 74) u85 85) u89 89),Z1483,Z1483⟩,⟨(R u49 Z2693 49),(R Z7720 u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3885⟩,⟨⟨Z590,(R Z6843 u68 68),Z590,Z590⟩,⟨(R u2 Z1725 2),Z7360,(R u2 Z1725 2),(R u2 Z1725 2)⟩,Z3018,Z4218⟩,⟨⟨Z993,(R (R Z6978 u85 85) u119 119),Z993,Z993⟩,⟨(R Z2002 u40 40),(R (R Z7504 u82 82) u85 85),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3392,Z4474⟩,⟨⟨(R u96 Z1236 96),(R Z7115 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2261 48),(R (R Z7614 u83 83) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3665,Z4928⟩⟩,⟨⟨⟨Z300,(R (R Z6765 u68 68) u82 82),Z300,Z300⟩,⟨(R u32 Z1522 32),(R (R Z7245 u74 74) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2759 u50 50),Z7785,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z4030⟩,⟨⟨Z654,Z6886,Z654,Z654⟩,⟨Z1815,(R Z7406 u82 82),Z1815,Z1815⟩,Z3105,Z4278⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7027 u119 119),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u104 Z2079 104),(R Z7522 u82 82),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3456,(R Z4542 u124 124)⟩,⟨⟨Z1314,Z7143,Z1314,Z1314⟩,⟨(R Z2347 u111 111),(R (R (R Z7639 u85 85) u89 89) u119 119),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3758,(R Z5018 u124 124)⟩⟩,⟨⟨⟨Z359,(R (R (R Z6795 u68 68) u82 82) u89 89),Z359,Z359⟩,⟨(R u96 Z1561 96),Z7305,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2809 u51 51),Z4084⟩,⟨⟨Z724,(R Z6912 u74 74),Z724,Z724⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7430 u85 85) u119 119),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z3184,Z4342⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7069 u83 83),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2156,(R Z7549 u82 82),Z2156,Z2156⟩,Z3525,(R Z4610 u124 124)⟩,⟨⟨Z1371,(R (R Z7177 u74 74) u89 89),Z1371,Z1371⟩,⟨(R u48 (R Z2471 u40 40) 48),(R Z7665 u85 85),(R u48 (R Z2471 u40 40) 48),(R u48 (R Z2471 u40 40) 48)⟩,Z3820,(R (R Z6349 u82 82) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6363 u82 82),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1378,(R (R Z7190 u74 74) u85 85),Z1378,Z1378⟩,⟨(R u113 Z2514 113),(R Z7676 u85 85),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3829⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R (R Z6800 u68 68) u82 82),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨(R u32 Z1576 32),(R Z7311 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2864 u40 40),Z4102⟩,⟨⟨Z749,(R Z6934 u85 85),Z749,Z749⟩,⟨Z1923,(R Z7436 u89 89),Z1923,Z1923⟩,(R (R Z3207 u110 110) u128 128),(R Z4366 u127 127)⟩,⟨⟨Z1152,(R (R Z7083 u82 82) u85 85),Z1152,Z1152⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z7558 u82 82),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3555,(R Z4638 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6725 u68 68),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1432 32),(R (R Z7213 u74 74) u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7701 u89 89) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3868⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6820 u68 68) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1645 96),(R (R Z7332 u85 85) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2970 u50 50) u57 57),(R Z4178 u124 124)⟩,⟨⟨(R u2 Z897 2),(R Z6958 u82 82),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u104 Z1966 104),(R (R Z7491 u82 82) u83 83),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3322,Z4430⟩,⟨⟨(R u32 Z1209 32),(R Z7104 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7590 u83 83),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3617,Z4804⟩⟩,⟨⟨⟨Z261,(R (R (R Z6751 u68 68) u74 74) u83 83),Z261,Z261⟩,⟨Z1489,(R (R Z7233 u74 74) u85 85),Z1489,Z1489⟩,⟨(R u113 Z2712 113),(R Z7730 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3986⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z6859 u68 68) u119 119),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7381,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R (R Z3046 u124 124) u127 127),Z4238⟩,⟨⟨Z1005,Z6996,Z1005,Z1005⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R Z7510 u82 82) u85 85),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3424,Z4494⟩,⟨⟨(R u96 Z1245 96),(R Z7122 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2313,(R Z7621 u83 83),Z2313,Z2313⟩,Z3677,Z4938⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6779 u68 68) u82 82),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1533 32),(R Z7262 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2781 u114 114),(R Z7808 u119 119),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4054⟩,⟨⟨Z670,Z6893,Z670,Z670⟩,⟨Z1828,(R Z7415 u83 83),Z1828,Z1828⟩,(R Z3131 u57 57),Z4298⟩,⟨⟨Z1099,(R (R Z7039 u74 74) u82 82),Z1099,Z1099⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7528 u82 82),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3500,Z4562⟩,⟨⟨Z1328,Z7158,Z1328,Z1328⟩,⟨(R u48 Z2363 48),(R (R Z7648 u85 85) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3763,(R Z5955 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R (R Z6385 u82 82) u119 119),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7200 u74 74),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u113 Z2520 113),(R (R Z7683 u85 85) u119 119),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3842⟩,⟨⟨Z471,(R (R Z6804 u68 68) u82 82),Z471,Z471⟩,⟨(R u32 Z1580 32),(R (R Z7316 u82 82) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u104 Z2882 104),(R Z4118 u127 127)⟩,⟨⟨Z767,(R (R Z6946 u82 82) u83 83),Z767,Z767⟩,⟨Z1932,(R Z7442 u89 89),Z1932,Z1932⟩,Z3229,Z4382⟩,⟨⟨Z1163,(R Z7087 u82 82),Z1163,Z1163⟩,⟨Z2201,(R (R Z7563 u82 82) u119 119),Z2201,Z2201⟩,Z3563,(R Z4670 u127 127)⟩⟩,⟨⟨⟨Z158,(R Z6733 u68 68),Z158,Z158⟩,⟨(R u96 Z1450 96),(R (R Z7217 u74 74) u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2677 u114 114),(R (R Z7708 u89 89) u119 119),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3874⟩,⟨⟨Z548,(R (R Z6828 u68 68) u85 85),Z548,Z548⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7340 u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R (R Z2994 u114 114) u124 124),Z4198⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6969 u83 83),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1988,(R (R Z7496 u82 82) u83 83),Z1988,Z1988⟩,Z3333,Z4446⟩,⟨⟨(R u32 Z1216 32),(R Z7108 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2248 48),(R Z7595 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3644,Z4921⟩⟩,⟨⟨⟨Z287,(R (R Z6756 u68 68) u74 74),Z287,Z287⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7237 u74 74) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2748,(R Z7759 u119 119),Z2748,Z2748⟩,Z4002⟩,⟨⟨Z622,(R Z6871 u68 68),Z622,Z622⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7398 u82 82) u83 83),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3054,Z4254⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z7011,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R Z7514 u82 82) u89 89),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3437,Z4514⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7129,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2338,(R (R Z7629 u83 83) u119 119),Z2338,Z2338⟩,Z3701,Z4971⟩⟩,⟨⟨⟨Z346,(R Z6783 u68 68),Z346,Z346⟩,⟨(R u96 Z1548 96),(R Z7280 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2789,Z7820,Z2789,Z2789⟩,Z4066⟩,⟨⟨Z694,Z6899,Z694,Z694⟩,⟨Z1847,(R Z7422 u83 83),Z1847,Z1847⟩,(R Z3154 u127 127),Z4314⟩,⟨⟨Z1104,(R Z7050 u74 74),Z1104,Z1104⟩,⟨Z2134,(R Z7534 u82 82),Z2134,Z2134⟩,Z3506,(R Z4578 u124 124)⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z7163 u119 119),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2406 48),(R Z7652 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3769,(R Z6127 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R (R Z6714 u68 68) u74 74),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1414 32),(R (R Z7205 u74 74) u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u113 Z2615 113),(R Z7689 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3855⟩,⟨⟨Z475,(R (R Z6809 u68 68) u83 83),Z475,Z475⟩,⟨(R u96 Z1600 96),(R Z7322 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2930 113),Z4138⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z6950 u82 82),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u104 Z1951 104),Z7467,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3235,Z4398⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7094 u82 82),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2209,(R (R Z7570 u83 83) u85 85),Z2209,Z2209⟩,Z3589,Z4694⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6737 u68 68) u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1466,(R (R (R Z7223 u74 74) u83 83) u119 119),Z1466,Z1466⟩,⟨(R u49 Z2687 49),(R Z7716 u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3881⟩,⟨⟨Z562,(R (R Z6836 u68 68) u89 89),Z562,Z562⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7345 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3005,Z4212⟩,⟨⟨Z990,(R Z6974 u85 85),Z990,Z990⟩,⟨Z1993,(R (R Z7500 u82 82) u83 83),Z1993,Z1993⟩,Z3384,Z4462⟩,⟨⟨(R u96 Z1229 96),(R Z7112 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2255 48),(R Z7605 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3652,Z4925⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z6761 u68 68) u74 74),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1519,(R (R Z7242 u74 74) u89 89),Z1519,Z1519⟩,⟨(R Z2755 u50 50),Z7771,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z4018⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6878 u68 68) u119 119),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1812,(R Z7402 u82 82),Z1812,Z1812⟩,Z3075,Z4266⟩,⟨⟨Z1044,Z7022,Z1044,Z1044⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R (R Z7518 u82 82) u89 89) u119 119),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,Z3452,Z4530⟩,⟨⟨Z1311,Z7139,Z1311,Z1311⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z7635 u85 85) u89 89),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3719,Z5002⟩⟩,⟨⟨⟨Z352,(R Z6792 u68 68),Z352,Z352⟩,⟨(R u96 Z1558 96),(R Z7295 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2797,(R Z7845 u119 119),Z2797,Z2797⟩,Z4078⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R (R Z6905 u74 74) u85 85),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨Z1871,(R Z7427 u85 85),Z1871,Z1871⟩,Z3158,Z4330⟩,⟨⟨Z1137,Z7058,Z1137,Z1137⟩,⟨Z2144,(R Z7541 u82 82),Z2144,Z2144⟩,Z3521,Z4598⟩,⟨⟨Z1368,(R (R Z7174 u74 74) u82 82),Z1368,Z1368⟩,⟨(R u48 Z2410 48),(R Z7661 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3794,Z6255⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R (R Z6720 u68 68) u89 89),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1425 32),(R (R Z7209 u74 74) u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2647,(R Z7695 u89 89),Z2647,Z2647⟩,Z3861⟩,⟨⟨Z518,(R (R Z6815 u68 68) u83 83),Z518,Z518⟩,⟨(R u96 Z1606 96),(R (R Z7328 u83 83) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2958,Z4154⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6954 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1957,(R Z7484 u119 119),Z1957,Z1957⟩,(R u48 (R u32 Z3283 32) 48),Z4414⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z7099 u83 83),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2231,(R (R Z7580 u83 83) u89 89),Z2231,Z2231⟩,Z3613,(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6746 u68 68),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1484,(R (R Z7228 u74 74) u85 85),Z1484,Z1484⟩,⟨(R u49 Z2694 49),(R Z7721 u89 89),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3886⟩,⟨⟨Z591,(R (R Z6844 u68 68) u119 119),Z591,Z591⟩,⟨Z1749,Z7361,Z1749,Z1749⟩,(R (R Z3020 u51 51) u57 57),Z4222⟩,⟨⟨Z995,(R Z6981 u85 85),Z995,Z995⟩,⟨(R u104 Z2004 104),(R (R Z7505 u82 82) u85 85),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3393,Z4478⟩,⟨⟨(R u96 Z1238 96),(R Z7116 u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2295,(R Z7615 u83 83),Z2295,Z2295⟩,Z3666,Z4929⟩⟩,⟨⟨⟨Z308,(R (R Z6766 u68 68) u83 83),Z308,Z308⟩,⟨(R u32 Z1523 32),(R (R Z7247 u74 74) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2774,(R Z7787 u119 119),Z2774,Z2774⟩,Z4034⟩,⟨⟨Z660,(R Z6887 u82 82),Z660,Z660⟩,⟨Z1817,(R (R Z7407 u82 82) u119 119),Z1817,Z1817⟩,Z3109,Z4282⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z7028,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2083,(R Z7524 u82 82),Z2083,Z2083⟩,Z3460,(R Z4550 u127 127)⟩,⟨⟨Z1315,Z7146,Z1315,Z1315⟩,⟨(R u48 Z2350 48),(R (R Z7640 u85 85) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3759,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R Z377 u40 40),(R (R Z6796 u68 68) u82 82),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1572,Z7306,Z1572,Z1572⟩,(R Z2810 u51 51),Z4086⟩,⟨⟨Z735,(R (R Z6913 u74 74) u119 119),Z735,Z735⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7432 u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3189,Z4346⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z7070 u85 85),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2170,(R (R Z7553 u82 82) u119 119),Z2170,Z2170⟩,Z3528,Z4614⟩,⟨⟨Z1374,(R Z7178 u74 74),Z1374,Z1374⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7666 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3821,(R (R Z6351 u82 82) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z6365 u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1380,(R (R Z7191 u74 74) u89 89),Z1380,Z1380⟩,⟨(R u113 Z2515 113),(R Z7677 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3830⟩,⟨⟨(R u65 Z443 65),(R (R Z6801 u68 68) u82 82),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1577 32),(R Z7313 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2865 u40 40),Z4106⟩,⟨⟨Z761,(R Z6935 u89 89),Z761,Z761⟩,⟨Z1924,(R Z7437 u89 89),Z1924,Z1924⟩,(R (R Z3208 u110 110) u128 128),Z4370⟩,⟨⟨Z1159,(R (R Z7084 u82 82) u89 89),Z1159,Z1159⟩,⟨Z2189,(R Z7560 u82 82),Z2189,Z2189⟩,Z3559,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u2 Z152 2),(R Z6726 u68 68),(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u96 Z1440 96),(R (R Z7214 u74 74) u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2673,(R Z7703 u89 89),Z2673,Z2673⟩,Z3869⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6823 u68 68) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1648 96),(R Z7333 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2971 u50 50) u57 57),Z4182⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6965 u83 83),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1969,(R (R Z7492 u82 82) u83 83),Z1969,Z1969⟩,Z3324,Z4434⟩,⟨⟨(R u32 Z1210 32),(R Z7105 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7591 u83 83),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3618,Z4904⟩⟩,⟨⟨⟨Z262,(R (R (R Z6752 u68 68) u74 74) u85 85),Z262,Z262⟩,⟨Z1490,(R (R (R Z7234 u74 74) u85 85) u119 119),Z1490,Z1490⟩,⟨(R u113 Z2713 113),(R Z7744 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3990⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R Z6863 u68 68),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108)⟩,⟨Z1765,(R Z7393 u119 119),Z1765,Z1765⟩,(R (R Z3047 u124 124) u127 127),(R Z4242 u124 124)⟩,⟨⟨Z1009,(R Z6997 u119 119),Z1009,Z1009⟩,⟨(R u112 (R u104 Z2058 104) 112),(R (R Z7511 u82 82) u85 85),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3427,Z4498⟩,⟨⟨(R u96 Z1247 96),(R Z7123 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2314,(R (R Z7623 u83 83) u119 119),Z2314,Z2314⟩,Z3680,Z4942⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6780 u68 68) u83 83),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1535 32),(R Z7265 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2782 u114 114),Z7811,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z4058⟩,⟨⟨Z671,Z6896,Z671,Z671⟩,⟨Z1834,(R Z7416 u83 83),Z1834,Z1834⟩,Z3141,(R Z4302 u124 124)⟩,⟨⟨Z1100,(R (R Z7041 u74 74) u85 85),Z1100,Z1100⟩,⟨Z2110,(R Z7529 u82 82),Z2110,Z2110⟩,Z3501,Z4566⟩,⟨⟨Z1330,(R Z7159 u119 119),Z1330,Z1330⟩,⟨(R u48 Z2364 48),(R Z7649 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3764,(R (R Z5977 u68 68) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R Z6393 u82 82),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R (R Z7202 u74 74) u82 82) u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R (R u113 Z2521 113) u114 114),(R (R Z7684 u85 85) u119 119),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3847⟩,⟨⟨Z472,(R (R Z6805 u68 68) u82 82),Z472,Z472⟩,⟨(R u32 Z1581 32),(R Z7318 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u104 Z2885 104),Z4126⟩,⟨⟨(R Z771 u80 80),(R (R Z6947 u82 82) u85 85),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1934,Z7451,Z1934,Z1934⟩,Z3232,Z4386⟩,⟨⟨Z1164,(R Z7089 u82 82),Z1164,Z1164⟩,⟨Z2203,(R Z7566 u82 82),Z2203,Z2203⟩,Z3564,Z4678⟩⟩,⟨⟨⟨Z159,(R (R Z6734 u68 68) u82 82),Z159,Z159⟩,⟨(R u96 Z1451 96),(R (R Z7218 u74 74) u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2678 u114 114) u124 124),(R Z7709 u89 89),(R (R Z2678 u114 114) u124 124),(R (R Z2678 u114 114) u124 124)⟩,Z3875⟩,⟨⟨Z557,(R (R Z6831 u68 68) u89 89),Z557,Z557⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7341 u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2996 u114 114) u124 124),Z4202⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6971 u85 85) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1989,(R (R (R Z7497 u82 82) u83 83) u119 119),Z1989,Z1989⟩,Z3335,Z4450⟩,⟨⟨(R u32 Z1218 32),(R Z7109 u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2249 48),(R Z7599 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3645,Z4922⟩⟩,⟨⟨⟨Z289,(R (R Z6757 u68 68) u74 74),Z289,Z289⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7238 u74 74) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2749,Z7761,Z2749,Z2749⟩,Z4006⟩,⟨⟨Z628,(R Z6872 u68 68),Z628,Z628⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7399 u82 82) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3060,Z4258⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),(R Z7012 u119 119),(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨(R u112 (R u104 Z2067 104) 112),(R (R Z7515 u82 82) u89 89),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,Z3439,Z4518⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7132,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2340,(R Z7630 u83 83),Z2340,Z2340⟩,Z3703,Z4983⟩⟩,⟨⟨⟨Z347,(R Z6785 u68 68),Z347,Z347⟩,⟨(R u96 Z1549 96),(R Z7284 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2791,(R Z7828 u119 119),Z2791,Z2791⟩,Z4068⟩,⟨⟨Z695,(R Z6902 u74 74),Z695,Z695⟩,⟨(R u104 Z1850 104),(R Z7424 u85 85),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R Z3155 u127 127),Z4318⟩,⟨⟨Z1105,(R Z7054 u82 82),Z1105,Z1105⟩,⟨Z2135,(R (R Z7535 u82 82) u119 119),Z2135,Z2135⟩,Z3515,(R Z4586 u127 127)⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z7167 u119 119),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2407 48),(R Z7655 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3771,Z6159⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R (R Z6717 u68 68) u82 82),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1418 32),(R (R Z7206 u74 74) u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2628,(R Z7691 u89 89),Z2628,Z2628⟩,Z3858⟩,⟨⟨Z478,(R (R Z6810 u68 68) u83 83),Z478,Z478⟩,⟨(R u96 Z1601 96),(R Z7323 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2933 113),Z4142⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z6951 u82 82),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u104 Z1953 104),(R Z7475 u119 119),(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3236,Z4402⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z7096 u83 83) u89 89),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2212,(R (R (R Z7574 u83 83) u85 85) u119 119),Z2212,Z2212⟩,Z3591,(R Z4710 u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6738 u68 68),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1473,(R (R Z7224 u74 74) u83 83),Z1473,Z1473⟩,⟨(R u49 Z2688 49),(R Z7717 u89 89),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3883⟩,⟨⟨Z564,(R (R Z6837 u68 68) u89 89),Z564,Z564⟩,⟨Z1712,(R Z7347 u89 89),Z1712,Z1712⟩,Z3006,Z4214⟩,⟨⟨Z991,(R Z6976 u85 85),Z991,Z991⟩,⟨Z1996,(R (R (R Z7501 u82 82) u85 85) u89 89),Z1996,Z1996⟩,Z3385,(R Z4466 u127 127)⟩,⟨⟨(R u96 Z1232 96),(R Z7113 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2259 48),(R (R Z7608 u83 83) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3656,Z4926⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z6762 u68 68) u74 74),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1520 32),(R (R Z7243 u74 74) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2756 u50 50),Z7774,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z4022⟩,⟨⟨Z647,(R (R Z6879 u68 68) u119 119),Z647,Z647⟩,⟨Z1813,(R Z7404 u82 82),Z1813,Z1813⟩,Z3077,Z4270⟩,⟨⟨Z1046,(R Z7023 u119 119),Z1046,Z1046⟩,⟨(R u112 (R u104 Z2074 104) 112),(R (R Z7520 u82 82) u89 89),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,Z3454,Z4534⟩,⟨⟨Z1312,Z7140,Z1312,Z1312⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7636 u85 85) u89 89),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3735,Z5004⟩⟩,⟨⟨⟨Z353,(R (R (R Z6793 u68 68) u82 82) u83 83),Z353,Z353⟩,⟨(R u96 Z1559 96),Z7297,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2803,(R Z7849 u119 119),Z2803,Z2803⟩,Z4080⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z6906 u74 74) u89 89),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1873,(R Z7428 u85 85),Z1873,Z1873⟩,Z3181,Z4334⟩,⟨⟨Z1141,(R Z7064 u119 119),Z1141,Z1141⟩,⟨Z2145,(R (R Z7542 u82 82) u119 119),Z2145,Z2145⟩,Z3522,Z4602⟩,⟨⟨Z1369,(R (R Z7175 u74 74) u83 83),Z1369,Z1369⟩,⟨(R u48 Z2411 48),(R Z7662 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3810,Z6285⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z6721 u68 68),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1426 32),(R (R Z7210 u74 74) u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2648,(R Z7696 u89 89),Z2648,Z2648⟩,Z3862⟩,⟨⟨Z519,(R (R Z6816 u68 68) u83 83),Z519,Z519⟩,⟨(R u32 Z1642 32),(R Z7329 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2959,Z4158⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6955 u82 82) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1960,(R Z7485 u119 119),Z1960,Z1960⟩,(R u48 (R u32 Z3284 32) 48),(R Z4418 u127 127)⟩,⟨⟨Z1201,(R Z7100 u83 83),Z1201,Z1201⟩,⟨Z2235,(R (R Z7582 u83 83) u89 89),Z2235,Z2235⟩,Z3614,(R (R Z4726 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6748 u68 68) u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1485,(R (R Z7230 u74 74) u85 85),Z1485,Z1485⟩,⟨(R u49 Z2698 49),(R Z7724 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3974⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),(R Z6850 u68 68),(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨(R Z1759 u114 114),Z7368,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R (R Z3021 u51 51) u57 57),Z4226⟩,⟨⟨Z996,(R Z6987 u89 89),Z996,Z996⟩,⟨(R u104 Z2007 104),(R (R Z7506 u82 82) u85 85),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3394,Z4482⟩,⟨⟨(R u96 Z1241 96),(R Z7117 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2300,(R Z7616 u83 83),Z2300,Z2300⟩,Z3668,Z4930⟩⟩,⟨⟨⟨Z309,(R (R Z6768 u68 68) u89 89),Z309,Z309⟩,⟨(R u32 Z1530 32),(R Z7248 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2775,(R Z7792 u119 119),Z2775,Z2775⟩,(R Z4038 u124 124)⟩,⟨⟨Z665,(R Z6888 u83 83),Z665,Z665⟩,⟨Z1818,(R Z7410 u82 82),Z1818,Z1818⟩,Z3115,Z4286⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z7030,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2084,(R Z7525 u82 82),Z2084,Z2084⟩,Z3464,Z4554⟩,⟨⟨Z1316,Z7147,Z1316,Z1316⟩,⟨(R u48 Z2359 48),(R (R Z7641 u85 85) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3760,(R Z5033 u124 124)⟩⟩,⟨⟨⟨(R Z378 u40 40),(R (R Z6797 u68 68) u82 82),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u32 Z1573 32),(R (R Z7307 u82 82) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2813 u51 51),Z4090⟩,⟨⟨Z741,(R Z6914 u74 74),Z741,Z741⟩,⟨Z1899,(R Z7433 u85 85),Z1899,Z1899⟩,Z3191,Z4354⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7078 u119 119),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7555 u82 82),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3533,(R Z4618 u127 127)⟩,⟨⟨Z1375,(R Z7186 u74 74),Z1375,Z1375⟩,⟨(R u113 Z2511 113),(R Z7670 u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3823,(R (R Z6357 u82 82) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20061 ok20061)
