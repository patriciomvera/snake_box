import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s15365 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 891797394118197274) (lf 2113540) (lf 2113540)) (lf 12819325103) (lf 1974385) (lf 7527046286976412385308)) (node (lf 7674638256168252850316) (lf 8560262142083443769540) (lf 3293443) (lf 9298140884738121613342)) (node (lf 121506572181645) (lf 1522266157846528083) (lf 3227973) (lf 10804936740)) (node (lf 3288702993) (lf 14967038111) (lf 878297595452440606) (lf 1071933684510507020))) (node (node (node (lf 40133852274697) (lf 127550328815652) (lf 40133852274697) (lf 40133852274697)) (lf 1614019) (lf 16913465524) (lf 9297996768450533867548)) (node (lf 954848893111279762) (lf 59928551710789) (lf 3244303) (lf 8855419042361449857082)) (node (lf 270365) (lf 14564384967) (lf 3277139) (lf 1044946175029739594)) (node (lf 1499191) (lf 2105561) (lf 8043483056850111528976) (lf 78070828908558))) (node (node (node (lf 24740957921293) (lf 111057922768946) (lf 24740957921293) (lf 24740957921293)) (lf 1630279) (lf 17114833131) (lf 9297933719155262193694)) (node (lf 1253401) (lf 61028197556295) (lf 3326235) (lf 88520081571852)) (node (lf 10920940896786848227336) (lf 1794139) (lf 3309929) (lf 74770146426888)) (node (lf 12416524441) (lf 136355549880520) (lf 7527055287578597376016) (lf 909808493555761172))) (node (node (node (lf 1216014783430656015) (lf 1071965570347974726) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 57730333745221) (lf 2089183) (lf 7896044219945569435678)) (node (lf 1270064576834289691) (lf 5436465169) (lf 3244331) (lf 88520618819604)) (node (lf 103365905588364) (lf 6241755165) (lf 3506553) (lf 74774039117832)) (node (lf 4094009373) (lf 69826572574799) (lf 8043618169236979400728) (lf 909809593067388950)))) (node (node (node (node (lf 1409359877) (lf 1071941381092163610) (lf 1409359877) (lf 1409359877)) (lf 516153) (lf 62129856913489) (lf 7600842270470639566876)) (node (lf 10403111059) (lf 181424653697099) (lf 3416479) (lf 8043618178033072422952)) (node (lf 52228882915351) (lf 12544200349672429731860) (lf 3211591) (lf 108856349179937)) (node (lf 11879702697) (lf 761945) (lf 1080971123556745246) (lf 76973062373388))) (node (node (node (lf 9740205152083120300036) (lf 909834881834975282) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 46734412161093) (lf 17114800311) (lf 8043699236229295472668)) (node (lf 1237015) (lf 121509793849541) (lf 3490065) (lf 88520216551438)) (node (lf 1319069) (lf 999917878962077846) (lf 3359067) (lf 8657928274)) (node (lf 12819292311) (lf 1925315) (lf 8043492064049366286352) (lf 882783597793673230))) (node (node (node (lf 9887797121270329483268) (lf 130849266352178) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 179226167279687) (lf 139654889947322) (lf 8043564129339985739806)) (node (lf 84122774184073) (lf 131405666967751) (lf 3490077) (lf 88520081948684)) (node (lf 15637881001) (lf 52232909840411) (lf 3342701) (lf 882780298319118344)) (node (lf 3959840795) (lf 1958123) (lf 5829873772398985314328) (lf 1071938082557018132))) (node (node (node (lf 95668115996815) (lf 127550597431378) (lf 95668115996815) (lf 95668115996815)) (lf 128106595147973) (lf 1056881) (lf 9297996769550045495326)) (node (lf 981886983818403986) (lf 14027448525) (lf 3359031) (lf 1157552657650221078)) (node (lf 12617883788) (lf 14832804045) (lf 3391869) (lf 666609714020384780)) (node (lf 12685058221) (lf 1648379043718479918) (lf 6862900449926877265948) (lf 82470620512278)))) (node (node (node (node (lf 2483134469) (lf 5503336484) (lf 2483134469) (lf 2483134469)) (lf 1564833) (lf 9445818464106941382832) (lf 6863008536317934354460)) (node (lf 46731190542357) (lf 129207314800843) (lf 3547567) (lf 7600977387255553949740)) (node (lf 86441664369572614550798350) (lf 14832804037) (lf 3162443) (lf 10805411890)) (node (lf 16174686381) (lf 1827033) (lf 7526956208386795044880) (lf 675618012786769934))) (node (node (node (lf 110512261243017) (lf 1071964470836232242) (lf 110512261243017) (lf 110512261243017)) (lf 1459212463857270853) (lf 17047683254) (lf 9298140883638609985564)) (node (lf 1252047979033067543) (lf 990906280989769924) (lf 3211543) (lf 909815644542287880)) (node (lf 1315079681179164676) (lf 5973286937) (lf 3375457) (lf 630578717978099720)) (node (lf 3825639465) (lf 66528037642281) (lf 6420241635954756255760) (lf 1071934784022396942))) (node (node (node (lf 112161729937549) (lf 891820483862380612) (lf 112161729937549) (lf 112161729937549)) (lf 117661167575234) (lf 1711438235534327868) (lf 9371729702649489375262)) (node (lf 7969822190145161576596) (lf 113813078204559) (lf 3178789) (lf 725164211931660302)) (node (lf 19998818348) (lf 14967070875) (lf 3285391) (lf 1044909887320375304)) (node (lf 104466222637210) (lf 68727060930605) (lf 8043483061248158040088) (lf 1044916484390404116))) (node (node (lf 1187857) (lf 128107668906183) (lf 2105585) (lf 8043699237328807100446)) (node (lf 51129237069845) (lf 14027432137) (lf 3408193) (lf 88521021210650)) (node (lf 11879702671) (lf 8523604059) (lf 3359103) (lf 693631313932140556)) (node (lf 4228341815) (lf 140203907735759) (lf 7895918118056491204636) (lf 882790193923768346)))) (node (node (node (node (lf 4630814725) (lf 107757643005988) (lf 4630814725) (lf 4630814725)) (lf 1515681) (lf 16980582581) (lf 7822257242551085383708)) (node (lf 117108257235091) (lf 1053962173398212802) (lf 3326217) (lf 8043618184630142189620)) (node (lf 8191210140627843104910) (lf 990910679573102740) (lf 3293515) (lf 107762944720964)) (node (lf 1482805) (lf 1810641) (lf 6420169578360718196752) (lf 78070828793870))) (node (node (node (lf 109962438312073) (lf 108858899480626) (lf 109962438312073) (lf 109962438312073)) (lf 117111747322053) (lf 13872528070709319761976) (lf 6641602572536254922782)) (node (lf 963857191877664914) (lf 990906280989720716) (lf 3424537) (lf 725157614727577612)) (node (lf 1491118) (lf 14564368585) (lf 3514795) (lf 666607514997129224)) (node (lf 12416639157) (lf 136905372803273) (lf 7600833256674315042832) (lf 81367216193556))) (node (node (node (lf 25840603766799) (lf 1071964470836346948) (lf 25840603766799) (lf 25840603766799)) (lf 40136939708425) (lf 1720445434923434046) (lf 8043600158137004769310)) (node (lf 32437673631771) (lf 8781650092566125297862) (lf 3326245) (lf 88520216379406)) (node (lf 3020201997) (lf 6241869901) (lf 3375481) (lf 882780299258789896)) (node (lf 4094124061) (lf 1639378441600868396) (lf 7527046284777389129752) (lf 82466727821334))) (node (node (lf 82209907429036952849055752) (lf 114912455598217) (lf 3219847) (lf 8043735266125826129950)) (node (lf 85837127663781805736230924) (lf 16174948497) (lf 3522881) (lf 141297579606042)) (node (lf 16040452239) (lf 14967070935) (lf 878288798419763216) (lf 891789696731332620)) (node (lf 4228309023) (lf 140203773255855) (lf 9297870667660967264284) (lf 1044919782925025306))))) (node (node (node (node (node (lf 1597587) (lf 909811792627712026) (lf 1597587) (lf 1597587)) (lf 12819292319) (lf 62129856946281) (lf 7600833263271384809500)) (node (lf 7674638256168252850312) (lf 8560262142083443753096) (lf 3318163) (lf 9371927861033094037534)) (node (lf 1302559) (lf 1744981) (lf 3293509) (lf 111061479538724)) (node (lf 3288670225) (lf 17114587343) (lf 878304192522305566) (lf 882782498282045452))) (node (node (node (lf 40134926016521) (lf 7248429092) (lf 40134926016521) (lf 40134926016521)) (lf 1630403) (lf 16644735156) (lf 9371783744745506291740)) (node (lf 954862087250813074) (lf 42336231399437) (lf 3293455) (lf 9150566947541339553850)) (node (lf 270361) (lf 14967038151) (lf 3342675) (lf 111061479817290)) (node (lf 11437260579666835947542) (lf 1777825) (lf 6346391609265000529936) (lf 1044913185855258638))) (node (node (node (lf 42333143965709) (lf 1071967769371164722) (lf 42333143965709) (lf 42333143965709)) (lf 47834058006599) (lf 16980467931) (lf 9371720695450234617886)) (node (lf 13745439023113) (lf 43435743043599) (lf 3375389) (lf 88520081686540)) (node (lf 11879653513) (lf 51133398278219) (lf 3178861) (lf 909801896485879816)) (node (lf 1531963) (lf 136355549880488) (lf 8043618164838932889616) (lf 81369363791892))) (node (node (node (lf 1216014783430770703) (lf 1044946171204354122) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 57729259970569) (lf 1056895) (lf 8043618172535514284062)) (node (lf 837756402579759250) (lf 5436448841) (lf 3309867) (lf 88520752775190)) (node (lf 12617908397) (lf 8389369885) (lf 3539321) (lf 1071931485487513608)) (node (lf 8389107741) (lf 69826572574767) (lf 6346391615862070296604) (lf 82470620250134)))) (node (node (node (node (lf 2483101701) (lf 107756703334436) (lf 2483101701) (lf 2483101701)) (lf 96718788214909369626001440) (lf 1153054011731804368) (lf 8043564128240474112028)) (node (lf 84672462880915) (lf 181425459003467) (lf 3449251) (lf 7527055302971760164908)) (node (lf 34636696870927) (lf 12544200349672429617172) (lf 3227975) (lf 108862456250418)) (node (lf 11879702673) (lf 1056857) (lf 981891933633462330) (lf 1071933684510769164))) (node (node (node (lf 9740205152083657170948) (lf 107757643006002) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 42336097181701) (lf 16711868599) (lf 8043735265026314502172)) (node (lf 30238650343447) (lf 112713566560397) (lf 3522833) (lf 88520619204628)) (node (lf 1319065) (lf 5973401673) (lf 3391835) (lf 130849266352161)) (node (lf 1564855) (lf 1917122) (lf 8855148803294062952464) (lf 891790797048430606))) (node (node (node (lf 9887797121271134789636) (lf 127550597431346) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 179226167328839) (lf 138554170359994) (lf 8855220868584682405918)) (node (lf 101715094446217) (lf 114912858267791) (lf 3522845) (lf 141296640081932)) (node (lf 15637749897) (lf 50033349713947) (lf 3162479) (lf 891787497708077064)) (node (lf 11584834534455804051482) (lf 16040943819) (lf 6346382606463792283672) (lf 882786896328556564))) (node (node (node (lf 113260302041231) (lf 130849266565202) (lf 113260302041231) (lf 113260302041231)) (lf 110514274869385) (lf 2105599) (lf 9371783745845017919518)) (node (lf 981886983952621714) (lf 14027448521) (lf 3359035) (lf 88520753250326)) (node (lf 103365905588364) (lf 14832803997) (lf 3416479) (lf 666609716167868428)) (node (lf 12685058205) (lf 13503584177088541343790) (lf 7526983236581629083676) (lf 1071939182068908054)))) (node (node (node (node (lf 4630618117) (lf 127550328553508) (lf 4630618117) (lf 4630618117)) (lf 1548465) (lf 1153054011328954544) (lf 8043600157037493141532)) (node (lf 46732801155093) (lf 981897982156300482) (lf 3383707) (lf 8043699245025388494892)) (node (lf 87421577519247) (lf 121510330671253) (lf 3195211) (lf 8657928242)) (node (lf 16174686377) (lf 1827025) (lf 8043465042451602014224) (lf 693632411296284686))) (node (node (node (lf 92369178460297) (lf 909835981346619442) (lf 92369178460297) (lf 92369178460297)) (lf 1459208065542299652) (lf 16644751542) (lf 9371927859933582409756)) (node (lf 1252047979033116695) (lf 936861435992506508) (lf 3277079) (lf 74772293885960)) (node (lf 1315079681447600132) (lf 8120901657) (lf 3408225) (lf 630578720125583368)) (node (lf 3825639449) (lf 1621361844068098120) (lf 6641602564839673528336) (lf 675621311321653268))) (node (node (node (lf 112161730035853) (lf 909834882371895364) (lf 112161730035853) (lf 112161730035853)) (lf 117661570228418) (lf 2072797) (lf 6862999530218191224862)) (node (lf 7969822190145161576584) (lf 131406606491847) (lf 3195173) (lf 88520215904270)) (node (lf 19998916652) (lf 14698504347) (lf 3309935) (lf 74774038855688)) (node (lf 1548349) (lf 62129722466349) (lf 6420178589958019465240) (lf 81371108884500))) (node (node (lf 9346855575561) (lf 119310502125705) (lf 3162371) (lf 8043708244528061857822)) (node (lf 51129237069837) (lf 16174948557) (lf 3440961) (lf 882794047985975322)) (node (lf 16040468655) (lf 6376087583) (lf 3383707) (lf 76969169682444)) (node (lf 4228341807) (lf 140203907735727) (lf 8043492070646436053020) (lf 891797393312727066)))) (node (node (node (node (lf 1122313) (lf 1071964470836232228) (lf 1122313) (lf 1122313)) (lf 2105529) (lf 16711852213) (lf 8043618171436002656284)) (node (lf 99516339626131) (lf 1679437) (lf 3178765) (lf 8043618185729653817398)) (node (lf 8191210140627843072142) (lf 1761367) (lf 3342667) (lf 108862456348742)) (node (lf 29140480991253) (lf 2105565) (lf 6862891436130552741904) (lf 882783596854001678))) (node (node (node (lf 900812294652559497) (lf 1071965570347876402) (lf 900812294652559497) (lf 900812294652559497)) (lf 112163609419970) (lf 13872528070709319761976) (lf 6862963501421172195358)) (node (lf 963870386017198226) (lf 1695823) (lf 3490073) (lf 725160913262510092)) (node (lf 1384489) (lf 14564368537) (lf 3539297) (lf 666607517144612872)) (node (lf 12416639145) (lf 136905372803241) (lf 7822194185559232315408) (lf 81369363677204))) (node (node (node (lf 43432789811215) (lf 909835981883523142) (lf 43432789811215) (lf 43432789811215)) (lf 44535120453641) (lf 1720445434923302974) (lf 7379535385880762466334)) (node (lf 50029859676187) (lf 8191291231262545068174) (lf 3424553) (lf 725164212334313492)) (node (lf 7315234853) (lf 8389369947) (lf 3408249) (lf 891787498513547272)) (node (lf 8389107771) (lf 1639371844329504812) (lf 8043555118842196099096) (lf 82468875304982))) (node (node (lf 79724190736521) (lf 128107668906181) (lf 3227907) (lf 8043744273325080887326)) (node (lf 86322065875085) (lf 5839167571) (lf 3547567) (lf 1044923634571608090)) (node (lf 1071961176731410574) (lf 14967070927) (lf 878288799225069596) (lf 909804095509250060)) (node (lf 8523341879) (lf 1144046262788374702) (lf 9371657643955939688476) (lf 84669643505690))))) (node (node (node (node (node (lf 1589394) (lf 1044919782925287450) (lf 1589394) (lf 1589394)) (lf 17114325175) (lf 62129856946257) (lf 8043555121041219354652)) (node (lf 10134659219) (lf 1663051) (lf 3326211) (lf 9298239963929923944478)) (node (lf 17044242358287) (lf 46734814781461) (lf 3342661) (lf 10805198884)) (node (lf 7583703057) (lf 14966972575) (lf 927848736225869854) (lf 891789697536802828))) (node (node (node (lf 9740061028098951421956) (lf 130849266352164) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1663171) (lf 16913170612) (lf 8043681221830785957916)) (node (lf 954862087519248530) (lf 59928551710733) (lf 3440913) (lf 9298140900131284402234)) (node (lf 270353) (lf 14967038103) (lf 3391829) (lf 127554154201170)) (node (lf 12416639127) (lf 1712289) (lf 6862900443329807499280) (lf 78072573739022))) (node (node (node (lf 42334217707533) (lf 127550328815666) (lf 42334217707533) (lf 42334217707533)) (lf 1468220762757857351) (lf 139654890078426) (lf 6641611579735509680158)) (node (lf 84628054252200188107210772) (lf 61028197556239) (lf 3391773) (lf 891801246301208588)) (node (lf 15637815465) (lf 51133398212635) (lf 3244397) (lf 74772293910536)) (node (lf 4094124059) (lf 131957033337000) (lf 7600977371862391160848) (lf 1044916484390141972))) (node (node (node (lf 113811198713999) (lf 111057922834506) (lf 113811198713999) (lf 113811198713999)) (lf 114912455614661) (lf 1056893) (lf 8855274911780210950174)) (node (lf 981871590655615122) (lf 5436416017) (lf 3326251) (lf 88520753037334)) (node (lf 11812577420) (lf 14832853205) (lf 3187075) (lf 639588116256112652)) (node (lf 12685107381) (lf 69826438094895) (lf 6420178592157042720796) (lf 1071939182068645910)))) (node (node (node (node (lf 4630585349) (lf 108856349179940) (lf 4630585349) (lf 4630585349)) (lf 1564861) (lf 1153054011731804336) (lf 6862999529118679597084)) (node (lf 1220629) (lf 181425459019851) (lf 3482023) (lf 8043618180232095678508)) (node (lf 52228882915343) (lf 14564368581) (lf 3293511) (lf 108860308766770)) (node (lf 16174686383) (lf 729121) (lf 5756068777307456864272) (lf 666610813532012558))) (node (node (node (lf 92919001391241) (lf 1044942872669356082) (lf 92919001391241) (lf 92919001391241)) (lf 46734143692805) (lf 17114521783) (lf 8855419025868775440412)) (node (lf 47830836387863) (lf 114912724033677) (lf 3178773) (lf 88521021857818)) (node (lf 1319057) (lf 5973401625) (lf 3539291) (lf 130850541650002)) (node (lf 1499287) (lf 1908841) (lf 9297870661063897497616) (lf 909805195557945358))) (node (node (node (lf 94568470151309) (lf 1071984262045827122) (lf 94568470151309) (lf 94568470151309)) (lf 118211393167559) (lf 139653681987770) (lf 9150368773764572102686)) (node (lf 6789122479188201341064) (lf 122609439695047) (lf 3359007) (lf 88520082161676)) (node (lf 1044936280432255112) (lf 12765570287955625000986) (lf 3211631) (lf 909801896485994504)) (node (lf 12685107355) (lf 1925323) (lf 6862891440528599253016) (lf 891794095583313940))) (node (node (lf 113261375783055) (lf 128107132035271) (lf 2105597) (lf 8043681222930297585694)) (node (lf 1286173) (lf 16174948559) (lf 3350935) (lf 1071945232067444758)) (node (lf 1433647) (lf 14832738461) (lf 3506557) (lf 675616913275142156)) (node (lf 16980091061) (lf 1648386740299874350) (lf 7600770212876601507868) (lf 84665751076890)))) (node (node (node (node (lf 2483200005) (lf 7248166948) (lf 2483200005) (lf 2483200005)) (lf 1548449) (lf 679987) (lf 7379535384781250838556)) (node (lf 10182836931263069331460) (lf 1053955576194228418) (lf 3178761) (lf 8855355984270085161004)) (node (lf 122606218076303) (lf 14832803989) (lf 3244363) (lf 130849266090017)) (node (lf 3959857203) (lf 2105567) (lf 5829873768000938803216) (lf 693632413443768334))) (node (node (node (lf 109961364504713) (lf 108857154650162) (lf 109961364504713) (lf 109961364504713)) (lf 1459212463588810756) (lf 2039929) (lf 6862945487022662680606)) (node (lf 100615582834835) (lf 990906280989769868) (lf 3326231) (lf 88519813513224)) (node (lf 1425576) (lf 14564384981) (lf 3440993) (lf 639585917232857096)) (node (lf 3825541145) (lf 1621357445551554600) (lf 6862963493724590800912) (lf 693635709831168020))) (node (node (node (lf 918828892453732493) (lf 1044942872669470788) (lf 918828892453732493) (lf 918828892453732493)) (lf 1646665) (lf 2072765) (lf 8043591150937750011934)) (node (lf 7969822190145161560200) (lf 122609439662223) (lf 3227941) (lf 909815644944941070)) (node (lf 19998916654) (lf 999920078253801626) (lf 3342703) (lf 1071931485487251464)) (node (lf 4094124085) (lf 68726792233005) (lf 6862900447727854010392) (lf 1071938082557280276))) (node (node (lf 82209907429036952849072140) (lf 128106595147913) (lf 3187075) (lf 8855364983772758523934)) (node (lf 85837127663781805736280084) (lf 16174948553) (lf 3473729) (lf 909815645750247450)) (node (lf 12819226767) (lf 8523604055) (lf 3506559) (lf 76971317166092)) (node (lf 4228341791) (lf 132507191861423) (lf 8855148809891132719132) (lf 909811792090644506)))) (node (node (node (node (lf 13745036271621) (lf 108857154650148) (lf 13745036271621) (lf 13745036271621)) (lf 1450145) (lf 16980287669) (lf 8855274910680699322396)) (node (lf 117108525670547) (lf 44535388921925) (lf 3293453) (lf 8043699252721969889338)) (node (lf 1318945) (lf 48934106488855) (lf 3195219) (lf 108862456561734)) (node (lf 12685058197) (lf 1810593) (lf 7600761199080276983824) (lf 891790796242960398))) (node (node (node (lf 1155085) (lf 111056177938482) (lf 1155085) (lf 1155085)) (lf 116561655931074) (lf 2040041) (lf 7527046288075924013086)) (node (lf 963870386419859607) (lf 44535523139655) (lf 3522841) (lf 725162012774154252)) (node (lf 57728185999397) (lf 14564270233) (lf 3211625) (lf 693629112761401352)) (node (lf 12416639129) (lf 132506789159081) (lf 7895981161854204739600) (lf 882786895388885012))) (node (node (node (lf 43433863553039) (lf 1044943972181098566) (lf 43433863553039) (lf 43433863553039)) (lf 48933166964745) (lf 14093889002892771967038) (lf 7527109338470707314718)) (node (lf 50031738724379) (lf 8781650092566125297806) (lf 3162411) (lf 88520618557460)) (node (lf 7315234829) (lf 6241869853) (lf 3424633) (lf 909801897023062024)) (node (lf 4094074909) (lf 1639378441399271468) (lf 8855211858086892765208) (lf 882787994900512790))) (node (node (lf 97316511015053) (lf 128106595131529) (lf 3252619) (lf 8855419026968287068190)) (node (lf 103914386186381) (lf 6107603027) (lf 3178821) (lf 88521021685786)) (node (lf 3288719401) (lf 14967070879) (lf 878304192388087836) (lf 76971317280780)) (node (lf 8523341855) (lf 1144046262788145326) (lf 8043537106642709839900) (lf 1071941381091901466))))) (node (node (node (node (node (lf 872488965) (lf 84669643767834) (lf 872488965) (lf 872488965)) (lf 12819226783) (lf 62129856946225) (lf 7527055294175667142684)) (node (lf 10403094675) (lf 1486237360290627659) (lf 3350935) (lf 9372026940224896368670)) (node (lf 34636696870935) (lf 48933972254741) (lf 3162439) (lf 107762944606258)) (node (lf 11879702701) (lf 778321) (lf 981891931754414110) (lf 909804096046317580))) (node (node (node (lf 9740205143287027277828) (lf 891820483057057842) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1613893) (lf 17114800343) (lf 7600977378459460927516)) (node (lf 954862087519273109) (lf 59928551661581) (lf 3457297) (lf 9371927876426256826426)) (node (lf 1319071) (lf 14430036119) (lf 3539285) (lf 10805411922)) (node (lf 1515703) (lf 9445732885817342951584) (lf 7526983229984559317008) (lf 1071934784022134798))) (node (node (node (lf 42334217805837) (lf 7248429106) (lf 42334217805837) (lf 42334217805837)) (lf 179225630408775) (lf 139654890078394) (lf 6862972508620426952734)) (node (lf 84628054252200188107194376) (lf 61028197523471) (lf 3473693) (lf 909815644810723340)) (node (lf 12416524425) (lf 52232909905947) (lf 3309933) (lf 1071931485487136776)) (node (lf 4228341787) (lf 136355079848104) (lf 7896125277042280857616) (lf 81371108622356))) (node (node (node (lf 113811198828687) (lf 1071967769371230282) (lf 113811198828687) (lf 113811198828687)) (lf 119310502125765) (lf 1056889) (lf 9150422816960100646942)) (node (lf 981886983952629915) (lf 7583965201) (lf 3309875) (lf 1044923634303172630)) (node (lf 103365905588364) (lf 14832853197) (lf 3219847) (lf 639588118403596300)) (node (lf 16980091067) (lf 1648386740367253582) (lf 6641539521041959993372) (lf 909809593604456470)))) (node (node (node (node (lf 1409392645) (lf 111055640870948) (lf 1409392645) (lf 1409392645)) (lf 1564857) (lf 1153054011731607728) (lf 8043591149838238384156)) (node (lf 29139004497941) (lf 120410416455883) (lf 3514795) (lf 8855274919476792344620)) (node (lf 52231030431771) (lf 119311307415701) (lf 3342663) (lf 111061479538738)) (node (lf 11879686289) (lf 106390194915959185433296928) (lf 6346364587667236257808) (lf 666610815679496206))) (node (node (node (lf 110512261177481) (lf 107759387836466) (lf 110512261177481) (lf 110512261177481)) (lf 46734412128261) (lf 17047683286) (lf 9150566931048665137180)) (node (lf 1252047977422454807) (lf 121509793800333) (lf 3277077) (lf 88519813251080)) (node (lf 1315075283132653572) (lf 5973385241) (lf 3318163) (lf 130852689133676)) (node (lf 3825655833) (lf 66528037642313) (lf 9371657637358869921808) (lf 78072574001166))) (node (node (node (lf 112160656195725) (lf 130849266565170) (lf 112160656195725) (lf 112160656195725)) (lf 113263121064130) (lf 2072701) (lf 9297942726354516951070)) (node (lf 7969714099905612644488) (lf 131405532717255) (lf 3408159) (lf 1071945231396356108)) (node (lf 3959808045) (lf 12765570287955624935450) (lf 3244399) (lf 74772294025224)) (node (lf 12819325083) (lf 68727060930637) (lf 7526974227183351070744) (lf 909808494092828692))) (node (node (lf 927837191354318991) (lf 114912455614601) (lf 2105593) (lf 7600977379558972555294)) (node (lf 15944730714125) (lf 14027448465) (lf 3375425) (lf 88521021095962)) (node (lf 7449468943) (lf 6376087639) (lf 3539325) (lf 693631311784656908)) (node (lf 12684992669) (lf 132507192090799) (lf 7822131141761518780444) (lf 84667898560538)))) (node (node (node (node (lf 4630683653) (lf 130849266090020) (lf 4630683653) (lf 4630683653)) (lf 2105533) (lf 16980582613) (lf 7527109337371195686940)) (node (lf 10182981059645284720644) (lf 1053962173263995074) (lf 3211529) (lf 8855392013067104190508)) (node (lf 8191210140627843104918) (lf 14295802005) (lf 3260747) (lf 130850541649970)) (node (lf 1378133375436881971) (lf 1826977) (lf 6346382602065745772560) (lf 78068681310222))) (node (node (node (lf 109962438246537) (lf 1044943972181000242) (lf 109962438246537) (lf 109962438246537)) (lf 1459212463857246212) (lf 1693423836756377656) (lf 8043537107742221467678)) (node (lf 819742003801809042) (lf 990904631520952460) (lf 3408153) (lf 74775448403976)) (node (lf 1491112) (lf 14564384969) (lf 3490145) (lf 639585919380340744)) (node (lf 8120639513) (lf 1621361843598065704) (lf 7527046280379342618640) (lf 693635711978651668))) (node (node (node (lf 1171471) (lf 107759387951172) (lf 1171471) (lf 1171471)) (lf 57729259987013) (lf 2089087) (lf 6863008537417445982238)) (node (lf 1269787) (lf 131405532684431) (lf 3309861) (lf 88520216166414)) (node (lf 1417261) (lf 6241869909) (lf 3252619) (lf 7453367386077380771848)) (node (lf 4094124077) (lf 1639378441600868428) (lf 8043492068447412797464) (lf 693636809342795798))) (node (node (lf 82209907429036952849072136) (lf 128107132035269) (lf 3195139) (lf 9298086841542593069086)) (node (lf 85837127663781805736280076) (lf 14027399313) (lf 3506497) (lf 88521021472794)) (node (lf 16040583343) (lf 8523603999) (lf 3539327) (lf 882782497342373900)) (node (lf 8523341883) (lf 131407411798191) (lf 9150296715071022415900) (lf 84667898675226)))) (node (node (node (node (lf 22541666230281) (lf 111056177938468) (lf 22541666230281) (lf 22541666230281)) (lf 9445588753034933305504) (lf 16913465556) (lf 9150422815860589019164)) (node (lf 117110136283283) (lf 51132458688581) (lf 3211535) (lf 8043735281518988918842)) (node (lf 270367) (lf 47834326425623) (lf 3227987) (lf 111061479604298)) (node (lf 103366442524820) (lf 1777873) (lf 7895909104260166680592) (lf 909805195020877838))) (node (node (node (lf 15944059559941) (lf 1044946171204288562) (lf 15944059559941) (lf 15944059559941)) (lf 116561924366530) (lf 16712016089) (lf 8043555122140730982430)) (node (lf 963870386419851410) (lf 52232104534087) (lf 3277083) (lf 725164211797442572)) (node (lf 57727112224777) (lf 16711884953) (lf 3228009) (lf 693629114908885000)) (node (lf 12416622761) (lf 136904835670185) (lf 8043555114444149587984) (lf 891794094777843732))) (node (node (node (lf 43433863667727) (lf 108858899578950) (lf 43433863667727) (lf 43433863667727)) (lf 57729259986953) (lf 2089199) (lf 7822257243650597011486)) (node (lf 50031738740763) (lf 8781650092566125265038) (lf 3195179) (lf 909815645347594260)) (node (lf 59926403915789) (lf 6241820701) (lf 3449251) (lf 1044909887320637448)) (node (lf 8389107765) (lf 1957999) (lf 8043564126041450856472) (lf 891795194289471510))) (node (node (lf 114908697043081) (lf 128107132035209) (lf 3260675) (lf 9150566932148176764958)) (node (lf 121506572230797) (lf 6107619411) (lf 3195205) (lf 1071945232335880218)) (node (lf 3288719377) (lf 14967038159) (lf 981891931620196380) (lf 76973062111244)) (node (lf 12819325111) (lf 1144045712696787118) (lf 6862963500321660567580) (lf 882790194863439898))))))
set_option maxRecDepth 524288 in
private def p15365 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x644207494f8f36096439a48bd917a0d324a6c2ed049d252e28a828a9293005c489888080930574024494784aa0c6c1284945853608fa491c9230a35250e21a841e87a70a241e983e89283121c2aa493f801a11ea49ec47b126614542a8426d84da093a2a2c2c30a8a091a49dc0170f71061e027818703de058a49cc303126f244c11b455184aa154249ac15d0ee524ce4898232926303f4071492f801211fa496c3c90acd0ed620183b4925705cc0a2c145026924a625184e2924f09f446b492584a6094415d8255112322441444923890e0542490c265049d247e134824e923b05bc0a842458582091248dc00b090124661348250922f235c11d833506d20e9a48ac8830511244e27e80009223003c240490f82b604ca486c1a1121704ec09b49098186002405884b308fd241e0e681cf043d24162b28450855f0abc11f411b8406046a481c009090124060ad88fa91ff0bb447f45518aa2093a47fc19311b522061508305110123f609d812e91f704fc005812e91bf068409c48d58636234e15d8252918315ac097463382f204d223ec139026e05b409d847d02a115ce0a8856b827605b409a456784420eaa2afc44f08020f5a2abc15d054a0f722a8c2bb05111516144853d84aa14ee14d823a8a6b11c443982488a67088c46f4531854a0a22297c2c3049514ae18b823e89f707dc46a448988ca1222276c1211181116e19786328873119c21c40f7824203da07ac12101e903e609080f888b3118c22d443788c61162092c467086d01e60928078818f048c06340c582460312228c46508a1132e27d84ca88ef13b423b44c189da130225ac4ed096912662768498893b14bc24e45298ad614aa27cc5730a5112fe2a884be895f154425744f78aae151227ac5670a79125e2b38496871f14ec1c744f38a6a0e3a26dc533071d1216298838e841713dc105447389ea082a000c473000111de242800088e311dc0004111823e044203bc12500ed01d60928074810704b4041423b844208ea040c12d01010a5611282948237049c08d4117824e045a208c4710821103e238840e881b11c4206440b88e2102a128c22304a1093e111824e8533089414c40d582560352067c12b019d034609580d0852708941494297844a0a5a08cc127023105060a0820b09e6157c26d44ef889e112a275c20b071e234c27c436d86da0ac20e5c20b039613ac27748f989de082a47bc20b09f613e247ac11300d523ce03d805091e321cc26948ef910e0a3223fc47f000123b600c8234894714bc25148eb90e6137a474c24b07d2142c2a7c5570a9d239e18f88e291cb022408980be91c7092c284c0010a12159c23b454d8ace1532470c2a502ba22e645c81528b8317042e2805f0b4d226e02d805d0c911a9e08280630943000444d84a08c67048404881b5018d188e1f48289075314642a940cb8196028a1b3c2f106ce0e9a11ec3a904790d86092804306c203e229cc2ab009d12a629c84a880eb06141738074847b0c5c11e4569844609ac11d44c98a72132204fc09f000915762ae86330c46037c2fd455d8aba19ac06d86a6847308e415c455d81ba036434144e984d600d2244c1e306c6114424485688973157c25c44cd810e001225dc4f3041512ae2b984e8894f14e425d448d891a129a21dc573099908fe110823e8437032404280ba842f0e3c21d85710a69067e10d8217062e067a248c4910955122e10584f30916157421b48df8112001246ec249046a236627e85068acb15ac2b445038a5e140a25ec4910979148600085210aa211fa24ac001005611cc2b2849484a7088c12948d588c60d5c249437b877e05320f2c1e503a10a3e11082eb06f6236446a83a7051e0ce411f441388e20bd420948db88e2104a46cc36506ce08fa278c4f1041522b620183e889cb1394456824691ab0bac46a83a691af088411e48d584ce0b6a469c4910a7515c6245855c8a6f0f2c1d545258ad61492247c48f0a6e0e3a249c38f0a62124c2b8845a8ab715cc2b844b18ace12c2244c4890ab610da468c3170141233e11c83ab079a0ac20f4c1e902c5033609580cc919b0894465c3cd075523261118004918f0884002488f8512223c0a940d38256034a24fc49f0ace144a462c557094111e6123850908f2144c14444eb8ae613aa461c3c907551176231845c918311941b1820b01f213c4262c56b098922fe232846907b122f61c785290ae614c245dc4dd0a8715942a148b9911e0a2a23ac15109ba11d42a183dc916f11d42a183d689671544259450d8a5e143245ac89d051922ce241815488f711ec0004487890e1392241c4e309030004241848091630a34457c88f02a922b6243850e9157159c24f45158aae1452270c019026511f6270812f08fa135226cc48709b122a611282ab047d229e0ad88a58266228e26884dc90f7000443d8132895b159425648a18aa21482268c56509a1126e2b2849a913f0a2c44ec0010a2a226e2ab847a913301ec0364897803204ba44ac5190519224e1508019051622464418232911f138c28cc52f0a312236150828a91170b04444c28d0496221e4398512910b0a2c11b88838a2213f62b284fc9103005c11b487f84720ac243ec00110f713442b2847290f30ea40024877854208da43ac4e302a921ce2b3850890e3155c270486f8582092a436c2c10519) (q (ReplayFast.packedGroup 6 0x12a403c838705ce117433e83df081d03e6093818101b204b42d48473023a04a40d180f9041206bc0db81b30cb219fc32a83bb0cfa0b9c214855d085619ec1ba84590aea123c20c848c81f3060406c81270b0e04a407c81f103ee19642ae81910d02049c21484890cfd05fe1d2821d07e6103a07cc18101b204b409385a9074a087407c817f030a192433e83ef081e0fcc22640f98302036409380f90caa11cc09685a9023a068c0ec84bb0972082c2548021099223dc293856f0ab2107433c835f003903e608e818101b2068c0ec84bb097211cc04780f9018d007604880c706c20c2c00e89328ab306040ec80d9024e1234233c4510d0110de1d2821d077a236a010c02105ca031c1bdc0ef00f1068e093846908ce19f41dd867e81f3049c0c080d90b0e0e9410e80f908d2063c33e40f98302049c06c8473025a16a4010866d011e161c0ec811d02520e941ce88f70416149c26483610c5203e4467867881f30e941ce835f01f200f415c8227061506062398219025a049c08e8129043a04ac2f985a103ea060431881a30832105c30780a70c5607540d98093065e1aac0eb85fd077618b40c284bb0972031c00d802106f618920ebc01f0306266406341a38252049c2f981f508e60e9410e862f036e0ccc0d188db0c5a10dc0eb86050917085410e8162886f04a409685a1030a0ccc0db8467023a23dc2b1894c834704a43178467042a049c2f981f5025a16842bf811d074a08741d688c30872103c2b1862d030a23dc0eb81630c09064622083aa8303049c09485f303ea11cc0ed81a30c5e06dc1998465025204b42d08127023a0e9424583ad087215642b1855b11ee06040bf81850c0a182c316819107e60f7c21b855c89171194094812d0b4204741d2821d11b6122c31641a3889e068c22444ab8792112a0d1c1db08ca049c09485f303ea04b42d08473023a0e9410e84290c2602ac0d7845f081e18b40c281c911f212ac0d1461f823a25ba2eac12d024e16940c286648b9b049c094866701b6187a092c1270252261a085c127025204ac2e680db0ba9041e0f181b7066606140928491097a23dc0858107138301d407780c48917061424541258ac60492246c0d906c61a02239c127025204ac2eb80d90ba1085e23381b70666085a1ddc3a5043a0eec46d407780ee12342394987930e19a24dfc6f50d7e0a9437e4099813203424dec2ab08da0a5c208828f047526ee2878246867f04dc01c83c7037a0cfa4d9c159025d0a0e4d98282815f048c08f831f015d0fa60b783e893730c3418883a6936f094c19b824e936b06b41cc49b384a20bac12948a5914a054a4d8c29705d20a624d7c4f509a526b61358250931b00344c649ab858a22d24d4c2ab0525269e13483c4934b0e941ce82b1134704b4094804e93431054385499f825a049c035499d825a049c4cdc2d100d5266625c84ba8ae3078c22844a5887215c42524997860606640534995887a0f1a4c9c49708e10bbe0de813680cb0bbc03241b9837e06e409b416984ea093a0b2c165042605a24c8c2c311c525360db8124885b0ce419a8250840705d4034820302711046168829487fb094c21683fc85eb0bd44a684108827104c4a688da931f06a409c440b85da102a251c4a30aa50a0e1418250810302040c5c18b058a0b1c419418b90860b0c41d40818f4e1e74160879e80cb062c0328080866f0de419b491588060f6a1c0c381023108de1518915046d1306260851a85eb0bd4208439982f204e215bc84f0f4a0b1442042b3856e0e641594499893214124c6c25904650d9e061802a866f0cdc1b3498b858a0a3224fc2c5051a127c03148ff8a1a150225ac2f508150ffe059824b096a143a1fdc3fb07fe23fc09a498985420a224acc3cd052d0e361c4838b071a07dc4ac4917866e0cf405d433f867e03421f7c3ef081d063e461840e8107014c027818f0105235645584b100c6235405941498292069c09b409f813e245a483c09f120d0d9e04f8366851f027c14743a7813e0e9a10fc09f043d261e06d8620930b13440974979835a04da34ec32704a5124e1bb81fd092519c61f083e3124518a6314867101b21a7231fc9790c0118ee2f1863f01ba18ea4c1c05b00b2248a01ac07b0069131e07b8075091a131a4c0c2c108f125fe005847c92fb0c5c46b497b801621f2352c6a501b218c24bcc0db0c7925de2a1851092eb034401a4973854a1a524b8c019046513ce2b884f292df123c2b08124814b066407d80870149128e2518062920b0414237c1551252018a236c2ab052911ae0b7892287ab0b0c23c43a187aa05421cdc32704a10e5648284da833f0f241fd409f88d611bc2178431013e0e841ca81ad0651027e237846d083e067c237822308da027c210419f88de11b421083a10736067c18c48af915e0a22491c923051125b611183aa92d714641454895912a138a4b4c1ad0271259e0e1844692cb2364123496380ce04620c6c18d081d25860bd8189026d04661038118806300c40e080d492bf099c46b495d8a12091a46fc16d11bd256e16082888dd30b04471438387060b62373c6e90dce087a4acc4510a9f159427843d38a9e145443882c502de0f4c0a844838906054a365c6cb0d92087a37cc6f90dee087a4abc41d08952556241815092a70a94150877692a3000427e88768323) (ReplayFast.packedGroup 6 0x8400e81270252039c1cb812d074a087420786750156113c22583cd00d20b72055c6fd0dfe049c09683a5043a103c2d5845702520f9c2a5854307ae0f6414d804302ae015435f4093803e0074093812901ce113422483cd089e1bd437e812d0252024c053c29b009e26fa049c289116e144200fc01d024e04a407383a5043a084415d801f0126036420786ff0d0e0f94325899f02f5024e15d812d024e0e9410e8093081e05fc03786d1025a049c053805d0af2230a053c5811185024e09386850882049c03bc5890755007e15d801d024e04a4073844f003e1bfc22583cd014e1bd2010c12702520e9410e857b0042063c2fa4021824e04a4073801d0dfa008437f80770bf20f3c1e8844b079a1bd404982bb014f0b144cf86d081270e5c096812702520e942f6892305ba01e60b6806880ef049c09480e7003a04b42ca82e7030a15ec09585c90be617a4356811d032217ec0fb837100ea179c20c841d0bee17bc19984fa80eb07540d98195039500861e48129024e15ec1d5401f889e12aa00ec01d01b2117c00ec0210252007c00e80df025a049c06e859500ee17d4173818508d204ac2e4811d00ea17e41ad81db08a215b4247832f065a0ccc2f785f10bee106c21385e70aba06cc1c64075804204a400f801d01be04b409380dd0b2a01dc2fa82e7030a11a42bd812b0b92047403a8419083a17dc2f783ab036e0ccc1ab8441091e15740fb81c5041501d61ce8215004204a400f801d01be04b409380dd0b2a01dc2fa818508d204ac2e4811d074a087410885e703aa06cc03c855d089a07dc1e6820b11ee12a42bb845d07c617940bd805700ea00f415a81670bd6011431d40798252049c2bd81908043007c00e80df0252049c06e857b06920d1c0104077803a049c00f80df01ba04a42bd8078803b04b409383a5043a01dc2c185a5003a0b9c0c78664803b007c085801d0b9a0ccc0db80a7024e04a403b85e906ba04744b7801f00ee0d241a381270b060086465871e803b029c0938077003e04a40498021003a0dbc1b88661084e1572053c12700ee160c094846308ca15740c886688043049c03b81290bd2007c085832f065a0cc432f86610cb6109c2ae80210baa029c20d842b082e194c32b812503be023c0d981fb09d9029e093812d0b4a04a42f483a5073a00f402182390cb900861d2821d0041024e093812d0b4a0e9410e82e705ca199432d80218772236a00ec01f024e04a403b85e906ba04b42d2810b023a0e9410e848f09b60e3c2b684c50a4a124425e801d0cca236c1dd83b90c6a196c0c181b50041007600f8127025201dc2f4835d025a16940858185024e04b42d281290bd215c433484170832197c32981b303ba008400e4077803e042c0968127023a04a409580db06e6166c03b855d08c6031430e82e701e211341e680ab0b9a105c20c86190c1a029c1ab832f0126136c36f852506960c22055c39d00ee11341e6812d0252007c06d859b018a187417381270aba118c1b9810b074a06dc19980f9020e0ebc30a80f30252007c06d80c501561872083c11d0e4210e41a284f281f310d409681290b361874173811d074a0e741d683c10872158424780f386b20d5c30b887f0c3103c603b844881b30f2422640c58252007c06d857d00f30e9410e818e80ef04a400f80db0afa0e9410e8077031e187203bc45f003e036c09480790b9a02ac1ad8621088201da055c01f02160ccc0db812d0252036c2cd82e708d20dcc30f4079842204a406d810b0432049c10a821d025610a42138611017a02ac37586ed080610f43734077825215f41d5401f80ee162c1d2821d003e063c350401f825601dc2f0801f0d460ccc0db80790252186c09685c3024e198c08e8215043a041c35280d9018a07840b1868c81b3162c0938663025207f40c8855c818b0364173818509d6082c07880f30952129c03a8105018903660c2810f021a042410584a9094e270200fc07900ee04ac2f08129025a170c093866302d6007c0da81af03661a2434d8699077610a4350855d05ce0ddc09585e10252186c0938663023a106c20c869f0d4a0d7c197839480f301dc2c581270cc604a423184650aba0644352401f80ee06040b5807902561784094861b025a170c0938663023a082c27884a70aca03e4344801f08b6036434f40f980ee06040b58079025a170c1dd80f905ce1a820c0c1270cc604a40fe81f90aba10a434d416b825201dc30d81270cc607740f1869908321a9207cc12b0bc204a430d81270cc6047410584f1094e159406c869f06be0cbc04884eb0212031206cc4170d4a0d8c2284079825a170c0c181850d120eec3504077825a049c08e8473030203640ec85a900ee0e2c1c4832f06620ccc33c866d0cfe01e407c816b11ee060c0c28637086e19f20b5c1270366106c32a40f9824e15bc20b846680f3049c09481f103ee1964214855c80ef049c0c080d9025a16a40ec8473023a04a407c8637003e060c0da81a30aba01dc33e846905ce075c0f88659085219fc1d8816b094a01e20b5c1270252085410e803d008205ac31d41d7836a060c00f820b03ae12a41bd4077825a049c2d4811d074a087420783f102fe19cc037864905c2226c0f986a900ed068e23981b5025a049c06c85a90306007c0ec811d074a087423181f703ae23dc10580ef0aee))) (q (ReplayFast.packedGroup 6 0x93a190c4bf01c109ce190827304a10ede0b781548763056c00c800108f61344438824a84e309c41d7c32104a10e361a5888c84030e3410043ad854a03ca1d0c7e1010a1f021c7c7e101121fd21c6c087010a1f5a1c5c2c3011d0e2647781b6870f0b0c44443838fea021c3e0437b8fde02243ed4377882a214a091c805010e1f42090c121024602521bac7cf010e200a1b9c7bb010a1f6a1b8c0870f750d8e3e98087100d0d8628d895a86bb105440f40778a0601da1adc15d02a50d5e008815910f50d3e0088159069312041a3c87b067b138c0cac19502a50cee1c28116866f05b40494333835a11f2198c7fb01121f8a197c2a7126d063e182818e815715cc055432d802a1f2a185c15700990c2600c893a85d70b1c0b7890485330d4c14c42e7802a066c09842e58392120a0fac25903e90496227812483ab002c0ea42e1833621ea158c15b09ae138c125c573112d090e2a18506847b05b44b44239886a0eda10bc0150336243a059c1050165082e20a82098f7202143ec42018f6602243da41ff82b607f60e4815282d706b40b540b3915612c405941f183e21fb2059c06311be02ca0fdc7fd01121f920fcc7e5010a1f220fbc7c7010a1f8a0fac965131907c604487d883c704d409c81bb0299078612388ff0769047e08f83da83bf1054406418584b20c140c2403580f600d20eec259048d023e1a588b4806b00d40478036830f01ec0c388f2819b033401941d988ee09644dd41d784ae259403b41d590fa2402015c305003204fc06182630122126401541cb802a097c09f8366836f0c7c12541b5922602420d9c07b113201ac1038116835f0d2c44082a1129614020d1c34b0a420c020c8c5090305063e00b8185846a23640c1c31f04910346182831f04ae005c46e40cd819a034419e803683030a8449e417f82b621ea0b5c15b08f9049609983dd023f13dc26a411d91e2091a088c25712b9043e12c8932821b0a84079407f829601fc13f8036821707fc10081388213117c2224107828e04da07cc34b051503de0a5803881eb0b3c14c89b705290306137824e8147030405140f38696227a078c2a10f49037e121828c81b70cdc14c40d981da031e0ab8052803f0cbc00f40c5823e124a01fc2e9007d02ae00889b2814f0214002409986760262049c15d02a100c619e8030812300341318234811f0704068407784ae25c201fc2eb0475007e04880c70616149425b401d8252007c09380e7003a029c37e401f891601dc01e803f003a049c09480e7003e04b402a85b50b7e165c14d81f506e60d740ec80f7098610ec27c8111069e02ac37f807988be036203bc03f003a049c09480e70dfa04b410a83a5073a087435f816702ba01dc15a89bf0b6d01de093812901ce007401f821d042a059c37e86bf02ba04b42da85bf0b2e07641ae801f06e604ac2c78285079a0d3c29684cb01ea023c04885b312ae16ea01fc01d024e04a4073803f00ee1bd414d895880ef0a6c0968129042a08741428076807f049c09480e7003a1bf4053801d024e04a4073801f025a00fc37a898301b500fe10e821502c6049c09480e7003a007c06e86bf00f2024c0a985ff09c600fc240407981ba1afc0948605007e031403c8954818b04a4302803f01890376096812900990316368805912a9024e00f837303ea0a14093812901ce007437e80930da204442678529018a11d403cc12d024e01e2062c35b069d024e00e81270252039c00f86fd00b2054426e854307ba0f342774075913a0a2202bc43d0781008621e83c2803f01d4010801f044a064200fc075003e049c09480e7003a117c20086fd0dfe100c37d843d0782024c02b80a782b61bba049c12d0252029a03bc9bf02c6015202bc6ff0dea0e9405580c50da2267c4d2826907050086010807703b2007c093812901ce007437e812d09561bfc22583cd0dea024c02b83cf0156036e368899f057601e449140c5824e08541d2839d043a0ad40b3863c81570b142354057872e04b40938215074a087434085ad0c820d740b3803d098e015c16282dd0ced024e0ec812d024e087410883d1029e057434085ad0c9e0d74263805702f501de03a845f0042049c331835d025a16942c18075003e04a4073801d0dfa0e941ce86ff07560f3422086f50cd2078c1e783d10cba223c15a82c5007a131a03ac01f00420074093812901ce036422684490dfe0f3403a866b07c6024c3234075824e04a4073801d003e036410a844d079a1124010812d043a08440ec807706ba01d42d780ab02f6015c263803d0082059c32140ab824e085410e8651029e058c321407586ba1bf437f8403080e10143568127023a04ac0fb837107c6024c2e980750c8a106410b864c81270874108817b133e087437e86ff08061bec10a8401072e049c1d282d9012609a41e0823d08321b6c37781630de2066c0ad863881271bd437e812d024e0e941ce86f30562269415085a70d7e010433840778dfa1bfc20186fb0dea101c22784010d5a0e5c093811d074a04ac2eb868303ee0f84339828d00ea0b6428886550a8610642ab83c10d7e09a44d2401f8042049c09480e7003a1bf400f809308ae01dc0b6817f0cea0fe437f80ab089e0fac22585530aaa0f3428c84870dea0e8414440778126007c09380c5079201dc09383f10b0a230a062c093003e) (q (ReplayFast.packedGroup 6 0x4361e683d081e70f3414c40af88920f34057801901e60c7c20a880f045608b41178183110e03e2079c0af0032026c0ef40af821a11241e6841501e602bc0c8825504ae096441f8743028310f40a583c681e70c7c07981a304520642057c415021a112423b847f000211ec0c8854909661344438825704b202bc130815b02fe054c0a888bf112e07140e3817d03620502086c449079a026c20a826f021a20ca137c415013620e2033c40300ce0eca115c34b0602147428f88730a2a092411580f884db1fcc04487de840706ac0ba8138836b10f4208831906720e7c0d9c057032f0f1c0c9840e830f004c23b4101887a107a07fc39f05f225d2063c2c1011d03161a582c107110276162808e8137006c0598187015203140a780d7011602cc04d80191029026e05980030756113c427871104c2053c1a580d7080e1e941f7809b06060c5421683e107e20e9c060875281370fbc05987110136212c138843d083e114c136409b850a000c1d580b3044e205404d877f02ca0acc1518159013a1a4c0cc84430849026e1f780b30e2202a404d875304e601ec0d9820307e20b542298101032d026e1318439027e014c14d85410136031a062c187060a005c04680b30036113c11380c5109609c418c845b033210143a940c5803602cc00183ab089e213c389871101520234045801704c20a140da875304e62054137877f01fe1e9415b816f08ee0312137c017011a089c1518159013a249423e81990856113207fc3ef04e609bc03d803505360bc449283a7049a03fc22983691132065e026842502e207a20c3c01b030e035c0cb808d0116065c1828017030e02cc00183ab04c21a741cd82bb04aa08e4441823484c30f34420423986960a320cbc0b303ed061e059833080cb04d40328036829f1fec04387c6825f115c4b340d986aa007200dc3bb0166105400d8864818b11ec49e85050aaa0fb4462829f053a09840628062813b056415183e48037006c05984151046066c00b808d025e02a404e8869067e1d84061892f06ae21ec49e84af0f120a6c06c8094813b006c00b80b3082a208c24084d705ce2434097801b002e1054059882307ce1d8424084e704e6000c461886b0336065c0598729002e0234054822709ae154c0998307029e1ebc23b82c507d211c449e850507da102446a829f04c2031203ec45d0ded014e00684808037000c465801b003210540598822803708e40e4812f0152035c04584150166000c39388651046230c435807d0f12101c3d7805300361d82029c27307de014a03ec2a302b20db419e4053830e06cc03d829b0615006e05981c9025e000c461886b104602a406b808b003624fc49e887105360a8c0fe81550f12055c0b6816f0136014c02887af013a01f420881e2847310540598362818f08e4211409b8332026c063887a825f00c420a80b30fd100c604280890061047e08f812e86e70dac23e406780ce0f5a059c3b101650dae0d6808a8643141428d83fc863310f418c841081b7093c06d825284630414190847e824b0664092420b8f92021c3fe408386d6020a059c3bb08de0dcc059820b01660dcc00b83050462041c23340b386e602cc232846a8463118c1b940b381ae02a41b98415101e0a841a5838d0896144c288851709fa150c450823105f610743cb82c5016510761ef874108b6204c201841d126a0f6a208c43d0845036e4ce82d101b61042137c3ef04e609ba197c013065d11be237844f102d11be20a837288d71054234c7ed010e1ee2233c41503e111961b98415060a005c4a8880e88c71054407445d810e1b821b9c3bb103e0dcc410844b0e8a0f160b482750296116c09a83f50789116e13a814b026a0f1401b82f9031911663ea80850fd5113e00188c288970a84225444d88460c66210845306310cfe13a814b067d112e006893c885310f421743fd854210a208cc2d702f20ff41cc4067889e250a018c03112d2019c34e8385023103d61e580f48893000c1d544298aa208ca1b9c3730777000c46543739022112440f82a100060dcc1b880a90fde230c4128403085205743ba893d001a1d1420e8799020a0eea203c2c5080d112600b8181103d069620a87f2820f0d2c150888480cf1a74018806712d102f60d28106806306b4193839b026e00c405e443b80261dd2185c2bb07e2223c080830a8873098c4994437890205bc43a441d87de1072214c1fd084f22ec1ed441d80f606cc10182bb05aa05b4311441b820a072423743f387e60ac2202c0c3080a24ba20cc15b02a10f8e4c4888310ed02ae0ac82a306da135c27180aa84df01ec01a804f04de0f8a20bc809010e1f5216ac07b113201a416a8116880f05bc3534405895e025a200c9af07690fe609f82e687e70a841b643f185aa0b2c1d3433d867a22921f7c32305aa094a1f5c2c510c109b61d382cb04d90f9e48d813f09ae0b9a1f2c13309ae0db628185190aa225c2183c15702b21e2401a807b11e609bc1b6426184c20c1c11a40e18516130407043e381fe0e9a1f0c34b127e068c28a831b11a60a320c3c07b030e080c034833b11310f6619182d304a50f461a9829686db0db402643cf82b6092a118c231128e0c021ddc2c507750ee61dc87f2877705bc1dd43c380f6013a1e0c16f12a90eee25188ac8773021c3df402f85ae05e4319806d005e) (ReplayFast.packedGroup 6 0x1334176404186360e5c1d2826f0082059c16e80ff03c60fdc0e841e3825600ec09684e9043a078a07fc91900750106137831b043a084407f817b0082059c14881d082cf0c6c1294041807604a40968539024e085410e812b0b26175c2e885df02ce016402085da84df04b4093806b0576267407184770a3609ba06ec28d0d8d01f613880d901ba00ec0968331025613a403e829505320a2c061833d010e0c5214ac03b025204b429c86c28517267403e86d300e604b4095828b01b101f601d8129025a14e44ce812b09d2036406b8331082a0cf414c86d70d9201f403980c305170d4c2c940dd81c604b409380dd08ee146c03582bb04df09bc20a828d0e3d09be146870e81bb037418a803b01b2021c095812911a1037613882d5091603740718331025600ec09684e908e2125c23b851b0532030c48481a104de1b24039890b004909be20a870f0d860c3c145404180821ae2136c35b0e390866161828883a3159c01d4161863e1ba2077c92d0075038e094812d01c60396245804c81c70a7400880a18d861054364403b8076122c1d2839d01ba0ae204ac0c3125e12bc04a406f808e163a01ec12d025204ac11885cb008a163201dc03b066a1c1a01dc03b0032004c4d186c080770cc410a821d014200f401d806f020a05840c3406f80de0434108821504320874136403b80de0f34096812b052a0aec07186d7133a1c6c23b850f048e095412c82570d6a1c940a5803a81c701bc20a835506621054071831f0e15038e03783cd052a0aec47189a0814301bc18583310432085410e821101421ae44ce899f0d8a0aec47386ca8143043415b8959068209ba037c12d025203bc03780a1060e1afa050c0a100de08640968129042a0874108848b00aa1b1c35d86cb12921b32050c06f025a04a409580870916015436380a1060604b4094805512a21b32037c06f05460a9c391406f81de04b409381d108ee11ec28d887101c61bd414482bb0dfa0cdc03740e3824e04a4197809b082a038c072432f933e0aec144871e830f061c1b24231825204ac11885ce862b1b8420a86dc83a30744245847b10e2000424d83150e4605740a8804900b20d9218ac48b08ee146c144828b05760d0402e801d02da070c459426d86761bc20e8c1d10da908c6096812b0bb201042c841d188ee146c14583410db200740ae81d08347057436c4187825a049c09481870bd601042d34187825a049c0948047008a1652077c231091603bc0c3851b024e04a413682a303460d2c31f81590e0909b6094812b0e461c0c197899706ad03be245812904da1b7c39180ef054e0574300426d830e146c06b82150422068c1a0826c846304b4094831509160154363847b10e205540b684770a3604b40948055024e08c435c806f057626243664231866208c41a586c8862b070c18a801c86cb04b409381290c7a178c02185a286bf04b409485c50d2201043134355933a1b4a19fc4a100c10cf6093812906a60392198c2b706621b8a19dc4150df10cd620a8718866310543724319882a1c6a18ac397073a035c1aa4313858a08e2173c59f0b7a011c2e3405d825a049c09482e70b82017434580410c0d017602c805d0cdd0c3e152871081c70c2c38786c30682049c09480e303862384388430b89160372183c48b00a9036646680d8856f0c1c46682b6860f049c09581ad016d0c061cb812d024e0e9416d83f700d10b9e096812705ce0c0418380470b46017c2d84307825a049c094859900be1652180c1270252011402d80430bc50b9e17c804305cd0be609681290b72011c2ce42ed8d62030c36f42e7824e04a430480590bd90b5636b84150da503661088397042a0e7406c42b7872e08541ce82110112036214fc89502a107460e1848281b3074406c429d8e0a105438042998d6a1054357427193421c6a137c6c30d7a1afc0e4823084db074400e422f845a0abc4af83a6845b0c3c18983a68457089c09c8207043d089e09b81890271077e0a181710269071e0bb898e838b109c0a841bf85da0fd40c641b580d20cec03640978186002404b4109879204220d7c365066a0de41d341a385460a2a074c0e306fa03a20c7c2ab0475007e1af801e830b00241b3416980f600da0a7c0fb01c5040e0318341038603ae08180ea820f064c20940ff859e094a06fc14b026d036e16880da80cb05a413a814b00c902be11280048137037c057841504020c1404d826d07760e3c10080170006230c0fd82c107c60cc206fc41501be0eec07f808d002e0c14083880f01ae056c1b940ff882a02bc07f83bb082a02bc0a783bb01be1054057809b01a206bc41940df882a02bc13781f7030a005c06f41858006060e13083aa81bf244c182834b046a11dc291851b01be0c020a7c00307420d2c23b88c30a3621b40fc40ff8032005c10440d18fbe02143df40af882a034400b80af07760e0c04d83b9063e000c461820b10de142c28a895b0542053a068c0af082a0eec0c1831f08920f240c280d1015e10541dd8183063e11241e48185060a03fa0c2c3830dd2082a07fc3bb082a02bc0d180ff107e254442540ff8306063c12a8185011a11241e4831f07761054054822701fe238c4a482c1109d03fe3a6843d00ae06d41e38193081e06fc07f41a3870625440a7418387761054057809b077220cc18289511071)))) (q (q (ReplayFast.packedGroup 6 0x76c39e414582da1dbc10181b4820301dc14080bf12d205b40d6892d04fa040420a8801100e202420c81530582137c39f854d004a22b440241018ff6056c1998015014e1ed205fc969035a00c434e80bf070a258a03bc1e5042205140b881e50502040420a87fb00ee1fe20b8c14503ca06941408415003206043fd4145830a079208cc1710289041e0be8119020e18ca0f2c7ff0fde07944028281051e20044038077854201dc158428f8fde0fcc40341e5850202ec403410b821607920ebc2c103ad09fe13f8020851721cc0ee40678536019a0f9c54303e50a1e3fd84030ff90a0e11083ab085e11842208047083d094646b830d0069078616081e0832b056c26c8487032a13820dfc16d0369040620a87fb0177056c00c82a11272040205bc0b7070202ea09ac91f026a06fc4d340a78442029a021c04304a10a0640184150fe9063612c88ec804304d40c68020818306b406f40a18076028406040f784ae03da13ec1850fdd09c620a87aa82b3056c0ac877e8167026c059801b108d09be20c88a3120102fe19380be8427084c3c481591045084e0ae821284db256c443886e84d70c7c1c34107877a041a127c0190875092e20a882e8453066c1ab412582b21364243824a809f01ec02741018822049408040ed88aa108204bc35d101d025620a886480ab04141ff40278536006443d8097012a055c11480ed004e01c402a402d805a02da06cc9690346044c4984083813e04d200ec24f003a0942022c2ab1152063c02282930ad210b413282d1059a020c01d4045808a0a4406c4267882a202a129c3cd0acd09364948060846f002c00887308467099c1d741c183820bba107c16f08350536107814c846312d4205824e845f02f4014422d858a0c4c115c3a911590896460841883c7056c0f1420d858a078a0dec97b0379025e49784af012d07ce150887704660c0c12a820c834705c40d581a283db06b405f41db935a09ac021c03f0086093a01fc03f124106f609f800b0261043e006810e836300c446441af844a14da0cbc013046d05f616b824e81c70ce4071415382b625fa061c43d083e07b42084027802e030c013413380320a840ad888510ee0d0c280850510e213dc26c815302a20f7444b813303e605f40ed84510362153a02bc23b035e015c21e8393032d01760de805c830b10543f640b18186125c2588185121a02c210fc1c91165087620a882481d31154074421585862572109c15b0ee9084620a87f0841b04042af8056840b0e6c0d68979077e08120d5c1ab034e00a2103c259058225720dac07b03690016111801b000902560048094840b0c9c219409984d202620f7c4810561078e0b7891d128222b2074c1cd088d000e00180e883a3202c20a8818837b0e4c1cf83288377099401d41af91ae015c1798046813309441278099008506a606480b6804f264c01340a185a602820d1c203044e00a20cfc019001a02b20bac175131d05de0bb83fb040a04e20c9c737082a1cd20c3c50d0a32151206cc253124203620b3c029008224c2021c37f00850096110827d124e0094002415f9232247c134801d86fe0072096c91d058e1392095c2a71319047612f811d11f5007611d88d705d20072094c3cd12d9049e48b8282823f263c0d48207016d03fe01c803305ee0a0207bc2a107a903d60c981bb005103be22f819e81cb0834109817a81ab035401d81bd06fe02fa071c36905e200ea027c8f303de013a06ec01102be0a94201811e81b7100c1da83db09ee14fa06cc8a900ba26a205ac13f08022402056c741082a1d12050c2c90075027e0a18147005102661748277047501f611d82ad008501be1e680da803b0074116405f803a08ba02ec01d035d016e00e822a80b3007407a4047803a26e2022c01d1379010e00e809e80830074483403d803a0a3a01dc01d074d00a600e821e804b037c07b80b5037a026200ec129025a0394012801d073a0e9415a401d81b200a40e18353003900a6071848109c6028401d802901c60cc423b850f01b203cc15d81b680770d6c3934029804a0e941ce82b501c61204271812702520364020834101ce070c050826d01b203cc050812d024e266c16780e30902138c0a981a301c6120427188b302a605bc0ae872e804b011416a802501c60cc401486c50d920c7c03e89910d8d00a6012804501b2043415b83a3072e0e9424582db030e010c02d83290662061c01480ad025a04a4173402581b2038c0938129048201041a080e703860374012803d116601f4245818701c60cc423b851b0902138c0b6805900be017401480ad082a049c09480d9048201041a080e70386054c387803b025a04a414480470b3e093411d403d81c6049c09480d9048201041a080e7038622cc0b780ef0d9d0096364802501b900a6096812b046201bc01e4025848201041a081270252036407381c3025600ec09684e901c60cc435a8073132622cc0b681350276009401480c304aa25f437040dd85aa0116093812901b20114096806902da039c0e180e31165011603e834101ba0102021c12906be0be402280430c050376120803b072e04b409383a500d60b64180856680fb043406c404180fa0104385807d0632010618d8331008202b44668253057604ac01d812d09d2036407182210662122c18584770a3603740c3829b050e) (q (ReplayFast.packedGroup 6 0xb4072805b03da0c6c20a830913221e5a016c0d512f2051c4b481ad05820a1412081a302262394016832511ea0b64174804f082a1ee4026877281ab03240d6896912f2050c08f80d5022605ea006c00901fa206c412800d0e8e0964081c2350a6903f604b808f015b081c0564097815e025a071c4150571038614d81f4811f00240e8400f869609aa004c093001e233407188c70012023c03b881103ca0b042898873036e1f640128102811f0b0406b81f110220c7c012829504da204c2a9829b0476038440a400981fa01dc40882c103ca144c43981b704121d04004808e81fb022407e88108207204c4b4816d00d701ac40a40fd85821f6447381530569038e00782b881a711dc287851b048d01ce0038073067d010e14d826c801f233420a8823103e0b0406980251042100c02187990582054c00740438582061c2a983e8801f0b043dd800f0eea0094410840300860a54128855301c30954456856b03c1003e152800f00e9010e4b480bd02da068c021862301421dd2069c74502a61eec00480b192ba14f403a40ab83920d2c45840a18536013a049c21d102d01461cf827b087e06ca021c91109c6024a01fc255008500c60388050804f00c41cd8327035a049a00fc4150009007604388c6800b007c14280050e8a007411184cd0f76002407088c7013200fc238801f0f760a140028745003a035c1bd89030a82208411188c30086209412a80b106360a0c21a882308060eca00fc01d003e009c11184cd0132246c06940278016009c07180ab0141038e3c183f30f110376005891b068d009e0058223099a03740cd8027120606a2013c00b10ae06c401387e881bb1f2c1f987d281a7002c26b81a90fa60fe4434406580ca06a205fc1d5037a066c1b1404b93160b140b78103076d007e00e8285000a02fc3b083f302b606a43ac847d093a24b404c8233035a1d8c118875f01a6100c1068737056e0fbc023803b055e1ccc0b282a501ba177434b804b027a007a05fc223002a133439d401d850a01dc070801d039224b404c8233017e208c412823110421f6c201820f0f320adc1f780470076114c157842502ca084c085868e803b0384463828500ee00140a280e3017e022c00e826501fa056c10987af07de017a0a2c0990ec21d7c0ff815b125a02fc26e87630116150c18b8117928a245207ec1fd1236138a071c00b0446246c0d48227118621aa070c8c90036206414280050eb2002c050c2d110ad00be01a802f107a232404d81db105101361828196805f076c026802f00ee232401a809b1016021c3de8015090206a4417404d806a20ac01a8117102100d60ed8415014200160ed8415000a00bc03b8223103209cc4b683c9078a216442a88570462100c0ad820d0f520fbc0ef82030a660b4c22a80e1099a03f4027807b009a00d407181e90849038640c885702b61e0c159816512e500be0ed80e1005e203c070802f1052006424082b11081038620a81db005e20f4050c00510a5019628c8530805f076c050802f00ca038404d88c881c303844088065022f0fcc423406b845608e2032c0a100d609d40a5816900c901ae05081df01c2202c418882b0696035c41682f507de080c05f8117105e056c201810500f606d40c7806a820b254c0b282b30d29038620a80a1000a077c10182d3078a00bc40c885510ae216420181ff02b613742a183db05360a9402787828143051406b8223017e0604050841506961e5c3ec8105059a0582050c2730fb620443cc810510460a840e480e10682083c41283d90142114c0844181828a088c0c088c30696105400c82d5082a0fcc3d242d588ee26ac190884e8303051411188c30032035c05f818110d61fa420387ae828b07441e28223028a1054416879b105e230c16a8830828b088c3d48857028a0f1442a82d5858a078a169c1ab013e04da013c02712790b4648d81a881a707040694227839210da0a6c227026e05344b0400d903600343a342b5856a1ce400587b8856b005415a42cf8f2e00643cd420f858a083a067c0cf003200343a040cf9016002c3a440b9819e02e20b9c16f04dd020e014817301050b360b7849e844b0a8444841a982b6135c271822481b3022406c414f810e053a06ac0850351033e06a80ce840f0034103423588ee141417d8234859703dc41142c988f20a8441142b9919a203a15bc2cb12410ad6004874080db01c403642ad882a1e62153c8110136202a14ec1d50ea90a66496883a852b143428c82478582256c29e8246852710543ae429181f60f0a052c30301490a3e24084e303fe2192144c01100321e0a143c4150f510a06170878e84d3229c20c4211882a1eb20f2c2c10471040608087a8834b0b14144418f82da0aec14f41318262228c0aa41858442054c46182c10f6105f6496886a807b00f40c74171803200443bb41619186205a0a2c8c310b1040620a879a80fb0b0445a82ff11c501de0a28415028a0a0403b827d020201f44008567125a20241608153011621e20a9c31712fa08fc12a829b08f101f6403807d100a07540ed873e80fb2464134815f064601f43db82290ee10516140807704fa04043fb87d70ff6056c0a987f3063e05843fc81d50e7a24b43fd87fd050e0b04106826d11d21e4c152814482c30884012873d1186002c0b087fc82a71fec04c87f903aa) (ReplayFast.packedGroup 6 0xb0402e81530fa501760ff829509c5015e46688650f9e07fc065831712fa137c26e8863047e095427a854300cd0146466820300ee0dd41b1808700520b040ad8065024604743b582950e76151c0ef807b122a0284019404d919a00540278077009a038c07782c101ea04140888856809f066c00a808d01ae07241b58137027204ec0b68130809b00544668077011200a4069820310ca1f9c431815b042e035426984d5092e13dc0e58915012e1d7201dc043089e00ea024c11505b100ee20a8043007620e441d809b104e03640ad83bb1066080c02480d701fa1de402680a90116032c18b8837047e100c0ea829b0e9606fc0e2404d81a21f7c00a8332809320cc0ad809b104e01dc1dc8087011200540d4847d1236069c3a5802503be20dc0d5840300821de40358251009e04ec12a829b01b501060d4849d02b60a9403281c500920aec0b6806c8077105406c804301360eec01d882f106220a40ad82c101d6080c032806103be1ddc416807b006603fc027403b8086105406c83bb0076035c02080a90116080c0268843109e02b40ad80e500161d5403d81df036a00cc0b6804f02a20a6c06684e2809b0c7c026884102b6032c18b897d107e08fc12a829b0492090c48a4041808207e442787e5002a05aa020c0d700820e840fb82c10696056c14f816d0272054c1b5404181ae023400a836b08fa056c0698840807701dc043808900760c7c02087c104161f1c160826d01a6019414d82b502161da2020c015008203944274041802a0c7c06980151082056c014883f090214d42a382550a76245201dc7e103f6024c100402984060464028814900fe015c21e802900820c4413b80ed007607ac1a8811501cd010e02e80428187002c3ac40438086233404780c30086023c466810f10c2216c463885110be02ee0ad82a10176065442e85491229043e4668043011e231c071810f023721ac1d88858821f043c089c857003204461608111040e21a40308760821f03bc16080f502b603e40828077039207fc44784dd0536134410b87cb0196012c085c8f303be013c0b14105858203e40ad80e5001601cc3ac80cb0522215407fc29b122a25dc4ad40f58f0603e43c440ef802203bc072886a81df0b040328857024a0a8c1b040e390ca0ec442940d58f0e0044172822900ee00743e740c58d661adc24240c3909220d441e88470582231c07c882a80cb00440324043808601761e48633073205e410189b501de117c07a83fb00ba11542224043882a036446680d5008601dc0618839118e031441340c3918e030c418884f018b00641c685190351030e46382c1018a0794289851b0a32153424380e3105e1f8c10389690ea605b443c80c302aa0fb422a812e81c70ac40718418815b02b4427878101fb004415280cd035102b60ac834b058203140f2829f0a3205b405689690fc502b64b481a900221db2021c41501b2233406a80430e1a1c2441c88c7015a209a021c41501b2233406a88c700861c5c38a8831109e02b6099801905420bf44b581a880870b044638043105e006410388e70ea61f8c0d680ad02b211f2021c2c1118e056c02180f9931214641584043840603ac03081df105a10342018105015a01ec3ee8033063e010c02740eb819e01f2072c4810351038e11e87dc81b3002440640d5901e210446383b11051033628c80f88197080c08c8149087a00a40ce80ec8187077c0ba822e815b077c08980bd02ea059a055c01900161d5a04fc2a1021d012e42c87590096215204bc29b00f6077c027803281270054069405b80b62042047c009103900e60e081b9028e00e4065833901fd00ce04f803280bb01fc02e842880ff080c08c8149018600a2039c019065901ae03d80cc80a7014c1584061829609fc4ca404b84be02d200bc3df002e012c466802e806700cc0e08028809701ac03f8811056a1e5c030880b013611dc238847b0a3622ac43888cd101e027402587ec80c301ac03f82b500631e5c3a0816f08ee11c423d851b115621c448e8157011e0b140d2807300c20a6c0188772811f094c407407f802e1054466805a80d7005c037806b10221ee415a880f00fe202c182881512a2202a03fc01700de203c3a087b9056e0264409881500fe011c3b9407f8806057415283db1206151a035c01700de018e20a805a808f0fbc016c0470059005e004801680b7001440f402d91ae257c15783ef0375005e406800d882a2072004c00d001200b4004800d054e0024006808f0136016c05488cd103e0b0405680170fde072417587990406208c1508075115e06fc1274017815a0b0404d8371002e01aa02dc09b0fb60214044805a809b0d2c445402d9036026c412402181d6018a006c093001a00240168819009a0b04035824f0042208412b82c88043052c03f802080d704444ae882104aa0502026c8cd103d00b60168009012e074420a87d9063e09b415088148007000c08d402d805a0034408804d119a207c3f781c90012206402d81ad12d2030410d816d10420c6c0aa825711d6091202dc7ef10321eec00b896902da087a026c02d015e207c006800901aa0b0440c87bb002e25a44bc80c1028e06244108257042a22443cc82a3008203643ba402d81c60b04142800d12d203040b6802d00ee02ac0358812805b023c4b48979001a051c0d680e301aa))) (q (q (ReplayFast.packedGroup 6 0x1063a7807d0ea900fe4238023109100e60008039000900ee15d80f3031500e6496856704a609843a680231085005e0b587e4800300e400080050076005c20a87a9082a027c3d7403b80720004002892d082a1ec416087af02a6056c1404039800200be46682108003001400d8039082a035c00082c300ea22d41ac84770a1e264410a836f06560b8c1a684f9018a077406e815b10ad00061618075053611ec496852b00021f541e987d280030b0c03a88b506b20004256848109ae066c10b812110d61d84394802e8073001400d8039082a11dc24084d70a0a233442988650eba04ac0ad8217031a1e1c43d80a50f9d00e620a8481125a00e446688668073138c0b78419119a2192017c47110e621bc10a836f04ba096c45e402b925606aa00dc005003600ac06782b5046e002c18b897d047e22a412a829b0e9a26044968754805700ac46680768057006c002802b005e1e7c3d080c70f4e24b4018c94f02061e6a017c01b0056001439a848108ee135c2828253129e1e6c47683030f4a05fc480819908221e8a015c00500362334072802a805b0b0c12c8224805721041c588468047056c48e812d004e13740118984804f0b1c0b7824d1239006e00d800b0056009c00b402b8036002c01f4027803600140138021001600b4161802b0392056c0ff888f09c60a6c28c823f04720c5c019402d80160a4a015c4150ec1009e12980208037009c00d802708f621c40ff84150f5d009e00288cd00ee00ac24084e303fe11dc287809505860e2c0ee80268057120427181ff044e00ac1c5817d10ad00ae1138415009a214a013c1ff0ec1008620a803a803710543ca4017882a1cda006c3cb0079001e0648969035a02da002c005001a2034003880b119a00bc0678815101e0a8449e880e800f0034002880d0446001c0af801702c1001e0068005102a00340028813101a001c407881104461e5c00d892d102d006e00b816f099a08b413e400783b61d0402c8045102e1dcc0038030801b0014006801b10720ec4413401b800a00343ce801b107200943a5800b02b6088446183c11075006e0068005107200340028253106620dc3ce815b041a0a62006c005001a1e9400d879b07e623343cf401b8f4a076c39a809903aa1e8a006c223000a003400d88cd11860084423882b07e620f2010c3c5019e009c015882f109e026c0b7809d00ee10dc0e1802080570f1406780e4804f21040f7882880370014006801b108e20ac1f980b3015e20f200dc005001a006c142802f019e009c240847709ae06a4282802d10961d4c3f18091013606f4131813f00560c0c0cc849501461f1a00dc223030604a40178829019e07ba006c099125a076c002800d0e9e211c4248173108900360ed892d009606840028253001a088c0d6801b0ea6213c3f1800b013a26ac03b82ff099a24243e3401b82b6006c3a8884d00160f0200dc15b041a0a72006c84110861d340ad816f0016247413784dd107e134447e8134800b001400d800c806b00e40bb8082803700141388005082a006c02080250069010620a80050eb6010c42f401b800a105400d892d006b21441d8885e8037001420a801b082a2334002885a803f0734041401b90ba218442f804703c500160948005009e04a40318129003e006c20a8040803f04a401a8099089e007c20a875d10ce218c0b98864800b105400287ac809f231c0948035082a0014020805b015607bc432404d925a219a025c14d027101263d0809b0f3500f623682ab007a0a5a010c47b118a26ac16283410041011e1f587aa807f105439f4027840a009a016c82f0e9224044164029807e00a4037802d10ca0014423402d805201bc016803f0082016c01783f300a61d72020c853000a20aa01fc02d008200fc04d824a808300a4037802d008200fc04d802f082a033c1688748808300b401f809b04cd00fe4648028805b00a4037802d007e0104002802f108e1d3c021c00b05a1010601f802d005201bc432802f0eba01240ea8862807f00b4014806f00b500b60148043013200fc00f83ef03b60adc020884b0ea6246c26b88fb005a0562020c03f0052010c04c8107003e076c02382370352012c0ea87550e62100c020404b92361d42023c029056e011a01fc02903b60264021810700de105442088430e9a20fc01f80b480930264014404380520adc083806f082a231c0ed83ef102e1d044078815002e023402f84690ee6001c1d6403b8032030a019c01500161cea014c043089e00ec01488351022010c4248203119a211c41e815b058203e4032882b0efa01343e18087010a02c414a800b09c61d3c0df81508053010c227803b0086023c0198861119a217c42d815b01762144014804f03fe1f3426e80cb062e150c08b885c8053023c43088cd10b6217c05d885100ee021c04480290f9a217400a819b080602fc13480410eb605b43c2825100f622640348279009100ce466820300961cb4395886710d6046c0ad8051082e11643ea81c903fe03941a7831712fa137c26e815300161e2c11f825510e6150c15f82bd0ec60a6c12481df00f622e41ee831d00660d140e9839480a321ac026c01501c9012e466804d00a2038c07782c101ea015c08980d70582080c07c81ff0f96137c04280cb0a9a215402581bf1159015e4668077020a0d8a028c05100ae) (ReplayFast.packedGroup 5 0x4012800d001600440028241002e007449680810035005e129877a801b0014000800b119a005c00680190482007c161841510ae01cc01083c908be113c001807703fe137c27188730a3214bc146831b068210a403c810903ce00d2010c85710b201840f188548007000c266401f80320dda001c0fb0042037c0a480c1003e000c0a7402188be00da00bc92d000223340058005004a005420a80170586054c3e987d503c61f42006c4150511002e010800b001a01243d08033005a00040028023079200e406f892b08be03a40d54039804200340198001000a00b43d0800b0092008c1e487a304ae06443c881c7017a020c22f80e8804709043d380af0f3e020401c87a30182008a01cc0f103ad00de1e480e90069007e0e7801e806700b40108001000a0034466803304aa095c0a087a280671e843c9879f0696224c3d2400d80420032016c02100160402013c83102b6078c013812d105a01c412a814b006d0086005800500422334016882b108e20f416180f8805b008400288cd005a120426b84e3079e2104018c2c3116a0bfc4c8402d8042001400588cd105220bc161803a804300140058001119a105424084770a36008401683b110c900b610a821904aa095c150814110d100860d488568017001400580210f4a1e84120892d04a602040ad83330047239c3c84021925a002c00080050482094c0408253004a11dc287851b0a8a006e41f884103c6210a005c00b001b105407287ae8017001400584770a36143c2a2400b8016003420a801d0f5900360058415069e1d9a005c0010442001400d800b11861054012801705560432005c01b082a002c006828f00ed002e00d8415001600761e6803c803710541098348802f218c4328867058e078a005c077044e219a000c0010016064c000801b002e033c00e82b4802f005c0108000802f001400b82c3000210540a98032802f000400582530525000600b8001000a1e84018892d0002005c3d08023002e00043d3807d0009008e00080170f3e006c00287350046000400b879f125a0014000801700361cd40168023929e008c3cd402d8002005c3d0801b000a09041e6835301e604344d882bb05be0aa41c8838506fe239c3c88089014e02e2011c0f3021a0aec14d8971051613fa00bc017000a000401182c3007200b40ec882e805b0b0c016882b0077056c19988e70fb900e63a4875301ee0a843a882190a2213f40f94023802e0004011874d1052014c4204023835e005c000801b000a090401d80390046210c41880e10219008e00288cd0046210201cc8cd0e99005e4968005000200e4020803f058601f44738017109d)) (q (ReplayFast.packedGroup 3 0x460188810801b003400082ac801b00140008009001a233420a881f08be0b0c21e8011085210c403b831b034206b402a87da8023117c1e4843d01d200ac218400d80160014000841503a2003441082cb103d00360d7800880170014000892d00110006002800b00220054000800d059e1d943c68241003a1e7c0a9892d01010036000800b00320a1c000800b002a00140068415030a1e3a006c02f0003002c00a8019001a005c3de817100020014120882b119a20a400d844f003e000c03b401f81ae003c00387dc803720a41618027105d005e000800d0016005400280170586054c01287c5125a1f240f187c6802f) (ReplayFast.packedGroup 1 0x14800d0002233440788110016202c04d8797000a002412080110612067c0098773000601dc00780070fb1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15365 : (runProg 6 (evenMask 217) (s15365,get4 s15365 0) p15365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h69 h82 h83 h85 h89 h105 h114 h115 h118 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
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
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s15365 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z7454 u105 105),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R u96 Z1600 96),Z2840,Z5093⟩,⟨Z403,Z1865,Z3325,Z5305⟩,⟨Z715,(R (R Z2105 u9 9) u33 33),Z3635,(R (R Z6358 u82 82) u89 89)⟩,⟨(R u32 Z1215 32),(R u112 Z2434 112),Z4200,(R Z6988 u89 89)⟩⟩,⟨⟨⟨Z159,(R (R Z7546 u82 82) u105 105),Z159,Z159⟩,(R u113 (R u65 Z1695 65) 113),(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5146⟩,⟨(R Z507 u66 66),Z1930,Z3385,Z5743⟩,⟨(R u48 (R u32 Z793 32) 48),(R u123 Z2223 123),Z3703,Z6606⟩,⟨Z1360,(R u112 Z2482 112),Z4763,(R (R Z7121 u89 89) u105 105)⟩⟩,⟨⟨⟨Z261,(R (R Z7707 u89 89) u118 118),Z261,Z261⟩,Z1765,(R u125 Z3133 125),Z5220⟩,⟨Z565,Z1989,Z3449,(R Z6046 u82 82)⟩,⟨(R Z1014 u19 19),Z2295,Z3799,(R (R Z6795 u82 82) u89 89)⟩,⟨(R u96 Z1456 96),(R (R Z2675 u114 114) u115 115),Z4817,(R Z7240 u89 89)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z7778 u105 105),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z1832,(R u125 (R u123 Z3249 123) 125),Z5262⟩,⟨(R (R Z644 u5 5) u9 9),(R u48 Z2039 48),Z3521,(R Z6206 u105 105)⟩,⟨(R (R Z1142 u82 82) u85 85),(R u48 Z2363 48),Z3863,(R (R Z6864 u105 105) u118 118)⟩,⟨(R u32 Z1533 32),Z2795,Z5007,(R Z7345 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7470 u105 105),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1628 32),Z2846,Z5107⟩,⟨(R u65 Z443 65),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3331,Z5368⟩,⟨Z737,(R Z2159 u58 58),Z3644,(R Z6497 u89 89)⟩,⟨(R u96 Z1232 96),(R u48 Z2461 48),Z4240,(R (R Z7017 u105 105) u118 118)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z7689 u89 89),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1723,(R u123 Z3032 123),Z5160⟩,⟨Z512,Z1955,Z3397,Z5883⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z2237 u105 105),Z3733,(R (R Z6635 u105 105) u118 118)⟩,⟨(R u83 Z1403 83),(R u113 Z2516 113),Z4779,(R Z7130 u105 105)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z7714 u89 89) u105 105),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u125 (R Z3154 u121 121) 125),Z5230⟩,⟨Z593,Z2009,Z3456,(R Z6074 u105 105)⟩,⟨(R u83 Z1024 83),Z2310,Z3817,(R Z6829 u89 89)⟩,⟨(R u21 Z1483 21),(R u125 (R u113 Z2718 113) 125),Z4904,(R Z7244 u89 89)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7818 u105 105) u118 118),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1847,(R u48 (R u32 Z3284 32) 48),Z5266⟩,⟨(R Z669 u69 69),(R u112 Z2058 112),Z3572,Z6272⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R u112 Z2385 112),Z3874,(R Z6906 u89 89)⟩,⟨(R u96 Z1556 96),(R (R Z2810 u51 51) u53 53),Z5062,(R (R Z7378 u105 105) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z7515 u82 82) u89 89) u105 105),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1646 96),Z2891,Z5127⟩,⟨Z472,Z1911,Z3339,Z5473⟩,⟨Z748,(R u122 Z2179 122),Z3661,(R (R Z6514 u89 89) u118 118)⟩,⟨(R u96 Z1242 96),(R u112 Z2473 112),Z4742,(R Z7057 u89 89)⟩⟩,⟨⟨⟨Z187,(R Z7693 u89 89),Z187,Z187⟩,(R (R Z1733 u33 33) u50 50),(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5185⟩,⟨(R (R Z536 u3 3) u9 9),(R Z1971 u118 118),Z3424,Z5998⟩,⟨(R (R Z907 u17 17) u50 50),(R u48 Z2260 48),Z3758,(R Z6720 u89 89)⟩,⟨(R u32 Z1424 32),Z2646,Z4799,(R Z7154 u105 105)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7734 u105 105),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1815 u67 67) u115 115),(R (R Z3181 u58 58) u61 61),Z5234⟩,⟨Z614,Z2016,Z3488,Z6110⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R u125 Z2337 125),Z3823,(R Z6833 u89 89)⟩,⟨(R (R Z1513 u85 85) u89 89),Z2749,Z4916,(R Z7272 u105 105)⟩⟩,⟨⟨Z353,Z1852,(R u112 (R u96 Z3310 96) 112),Z5280⟩,⟨Z678,(R u112 Z2067 112),Z3615,(R Z6306 u89 89)⟩,⟨(R u83 Z1180 83),(R u48 Z2404 48),Z3880,(R Z6939 u105 105)⟩,⟨(R u32 Z1573 32),Z2821,Z5067,(R Z7434 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7524 u82 82) u105 105),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1653 96),(R u122 Z2985 122),Z5141⟩,⟨Z489,(R Z1923 u69 69),Z3359,Z5603⟩,⟨Z774,(R Z2184 u105 105),Z3668,(R Z6542 u105 105)⟩,⟨Z1307,(R u112 Z2478 112),Z4754,(R (R Z7088 u82 82) u105 105)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z7700 u89 89) u118 118),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1749,(R Z3077 u59 59),Z5209⟩,⟨(R Z560 u67 67),(R Z1976 u118 118),Z3434,Z6030⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u112 Z2279 112),Z3763,(R Z6753 u89 89)⟩,⟨(R u96 Z1440 96),Z2671,Z4805,(R (R Z7204 u82 82) u89 89)⟩⟩,⟨⟨⟨Z308,(R Z7750 u105 105),Z308,Z308⟩,Z1822,(R (R Z3233 u59 59) u61 61),Z5253⟩,⟨Z621,Z2024,Z3496,(R Z6150 u118 118)⟩,⟨(R u21 Z1101 21),(R u48 Z2350 48),Z3858,(R Z6841 u105 105)⟩,⟨(R u32 Z1522 32),(R (R Z2756 u50 50) u53 53),Z4957,(R (R Z7309 u82 82) u89 89)⟩⟩,⟨⟨Z379,Z1857,Z3320,Z5293⟩,⟨Z697,(R u112 Z2076 112),Z3619,(R Z6324 u105 105)⟩,⟨(R u83 Z1193 83),(R u112 Z2428 112),Z3984,(R Z6983 u89 89)⟩,⟨(R u32 Z1578 32),Z2833,Z5071,(R Z7438 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z7461 u105 105),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1604 96),Z2841,Z5094⟩,⟨Z404,Z1870,Z3326,Z5306⟩,⟨Z724,Z2136,Z3639,(R Z6370 u82 82)⟩,⟨(R u32 Z1218 32),(R u112 Z2435 112),Z4212,(R Z6994 u105 105)⟩⟩,⟨⟨⟨Z160,(R (R (R Z7547 u82 82) u105 105) u118 118),Z160,Z160⟩,(R u113 (R u65 Z1701 65) 113),(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5147⟩,⟨(R Z509 u66 66),Z1931,Z3388,Z5744⟩,⟨(R u48 (R u32 Z796 32) 48),(R u123 Z2232 123),Z3706,(R Z6610 u118 118)⟩,⟨(R Z1383 u59 59),(R u112 Z2483 112),Z4769,(R Z7122 u89 89)⟩⟩,⟨⟨⟨Z262,(R Z7708 u89 89),Z262,Z262⟩,Z1770,(R u125 Z3139 125),Z5221⟩,⟨Z567,Z1990,Z3451,(R Z6058 u89 89)⟩,⟨(R u83 Z1021 83),Z2300,Z3810,(R Z6798 u82 82)⟩,⟨Z1466,(R (R Z2676 u114 114) u115 115),Z4854,(R (R Z7241 u89 89) u105 105)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7797 u105 105),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1834,(R u48 (R u32 Z3274 32) 48),Z5263⟩,⟨(R Z665 u69 69),(R u48 Z2041 48),Z3524,(R Z6250 u89 89)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R u48 Z2364 48),Z3864,(R Z6865 u105 105)⟩,⟨(R u32 Z1535 32),Z2796,Z5058,(R (R Z7348 u89 89) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7512 u82 82) u89 89),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1642 32),(R Z2887 u118 118),Z5110⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3333,Z5422⟩,⟨Z738,(R Z2162 u58 58),Z3645,(R Z6498 u89 89)⟩,⟨(R u96 Z1235 96),(R u48 Z2466 48),Z4536,(R Z7018 u105 105)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z7690 u89 89) u105 105),(R Z165 u3 3),(R Z165 u3 3)⟩,Z1725,(R u123 Z3035 123),Z5173⟩,⟨Z518,Z1957,Z3399,Z5887⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2247 48),Z3735,(R Z6637 u105 105)⟩,⟨(R u123 (R u83 Z1404 83) 123),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),Z4780,(R Z7138 u105 105)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z7718 u89 89) u118 118),(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u125 (R Z3156 u121 121) 125),Z5231⟩,⟨Z605,Z2010,Z3458,(R Z6076 u105 105)⟩,⟨(R u83 Z1025 83),Z2313,Z3818,(R Z6830 u89 89)⟩,⟨(R Z1489 u61 61),(R u113 Z2719 113),Z4906,(R Z7250 u105 105)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7823 u105 105) u118 118),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1848,(R u112 (R u96 Z3300 96) 112),Z5267⟩,⟨(R Z670 u69 69),(R u112 Z2061 112),Z3589,(R Z6274 u118 118)⟩,⟨(R (R Z1147 u82 82) u118 118),(R u112 Z2387 112),Z3875,(R Z6910 u105 105)⟩,⟨(R u96 Z1557 96),(R Z2811 u53 53),Z5064,(R Z7379 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7516 u82 82) u89 89),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1649 96),(R Z2892 u118 118),Z5133⟩,⟨Z475,(R Z1919 u69 69),Z3341,Z5476⟩,⟨Z761,Z2180,Z3663,(R (R Z6515 u89 89) u118 118)⟩,⟨(R u96 Z1245 96),(R u112 Z2474 112),Z4746,(R Z7071 u89 89)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7697 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R (R Z1735 u33 33) u50 50),(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5186⟩,⟨(R (R Z538 u3 3) u9 9),(R Z1973 u118 118),Z3427,(R Z6001 u105 105)⟩,⟨(R (R Z908 u17 17) u50 50),(R u48 Z2261 48),Z3759,(R Z6724 u105 105)⟩,⟨(R u32 Z1425 32),(R (R Z2649 u50 50) u51 51),Z4800,(R Z7177 u89 89)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7741 u105 105),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1817 u67 67) u115 115),(R u125 (R u122 Z3190 122) 125),Z5236⟩,⟨Z616,Z2020,Z3489,(R Z6126 u89 89)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R u125 Z2341 125),Z3824,(R (R Z6834 u89 89) u118 118)⟩,⟨Z1519,Z2750,Z4923,(R (R Z7273 u105 105) u118 118)⟩⟩,⟨⟨Z354,Z1853,Z3317,Z5287⟩,⟨Z680,(R u112 Z2070 112),Z3616,Z6310⟩,⟨(R u83 Z1181 83),(R u48 Z2405 48),Z3881,(R (R Z6948 u82 82) u89 89)⟩,⟨(R u32 Z1574 32),Z2822,Z5068,(R Z7435 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z7527 u82 82),Z141,Z141⟩,(R u96 Z1654 96),(R u122 Z2988 122),Z5143⟩,⟨Z491,Z1924,Z3372,Z5658⟩,⟨Z775,Z2189,Z3670,(R Z6574 u105 105)⟩,⟨Z1315,(R u112 Z2479 112),Z4757,(R Z7118 u89 89)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z7701 u89 89),(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1761 u66 66) u114 114),(R Z3078 u58 58),Z5211⟩,⟨(R Z562 u67 67),Z1977,Z3437,Z6034⟩,⟨Z989,(R u112 Z2281 112),Z3764,(R Z6757 u105 105)⟩,⟨(R u96 Z1444 96),Z2672,Z4806,(R (R Z7208 u82 82) u105 105)⟩⟩,⟨⟨⟨Z309,(R Z7769 u105 105),Z309,Z309⟩,Z1825,(R (R Z3234 u59 59) u61 61),Z5258⟩,⟨Z622,Z2025,Z3510,Z6174⟩,⟨(R u21 Z1102 21),(R u48 Z2351 48),Z3859,(R Z6849 u105 105)⟩,⟨(R u32 Z1523 32),(R (R Z2757 u50 50) u53 53),Z4961,(R (R Z7313 u82 82) u105 105)⟩⟩,⟨⟨Z380,Z1858,Z3321,Z5298⟩,⟨Z702,(R u57 Z2086 57),Z3620,Z6326⟩,⟨(R Z1198 u85 85),(R u112 Z2429 112),Z4124,(R Z6984 u89 89)⟩,⟨(R u32 Z1579 32),(R Z2835 u115 115),Z5072,(R (R Z7439 u89 89) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R Z7468 u105 105),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,(R u96 Z1605 96),Z2843,Z5097⟩,⟨(R u65 Z434 65),Z1871,Z3327,Z5308⟩,⟨Z735,Z2145,Z3641,(R (R Z6374 u82 82) u105 105)⟩,⟨(R u32 Z1221 32),(R u112 Z2436 112),Z4224,(R Z7002 u105 105)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z7548 u82 82) u105 105),(R Z162 u3 3),(R Z162 u3 3)⟩,(R u113 (R u65 Z1704 65) 113),(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5152⟩,⟨(R Z510 u66 66),Z1934,Z3394,Z5745⟩,⟨(R u48 (R u32 Z797 32) 48),(R u123 Z2234 123),Z3708,(R Z6630 u105 105)⟩,⟨(R u83 Z1394 83),(R u112 Z2485 112),Z4773,(R (R Z7123 u89 89) u118 118)⟩⟩,⟨⟨⟨Z263,(R (R Z7712 u89 89) u105 105),Z263,Z263⟩,(R (R Z1786 u33 33) u51 51),(R u125 (R Z3152 u121 121) 125),Z5222⟩,⟨Z588,Z1993,Z3452,Z6066⟩,⟨(R u83 Z1022 83),Z2304,Z3813,(R (R Z6799 u82 82) u105 105)⟩,⟨(R u21 Z1474 21),(R (R Z2677 u114 114) u115 115),Z4868,(R Z7242 u89 89)⟩⟩,⟨⟨⟨Z336,(R (R Z7798 u105 105) u118 118),Z336,Z336⟩,Z1845,(R u48 (R u32 Z3280 32) 48),Z5264⟩,⟨(R Z666 u69 69),(R u48 Z2048 48),Z3525,(R Z6266 u105 105)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R u112 Z2375 112),Z3866,(R Z6890 u89 89)⟩,⟨(R u96 Z1546 96),Z2807,Z5059,(R Z7349 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7513 u82 82) u89 89),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1643 96),(R Z2888 u118 118),Z5116⟩,⟨Z459,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3335,Z5459⟩,⟨Z739,(R u122 Z2176 122),Z3649,(R Z6499 u89 89)⟩,⟨(R u96 Z1236 96),(R u48 Z2467 48),Z4733,(R Z7042 u89 89)⟩⟩,⟨⟨⟨Z184,(R Z7691 u89 89),Z184,Z184⟩,Z1727,(R u123 Z3044 123),Z5183⟩,⟨Z519,Z1963,Z3412,Z5895⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2249 48),Z3741,(R Z6639 u105 105)⟩,⟨(R u123 (R u83 Z1406 83) 123),Z2628,Z4782,(R Z7145 u105 105)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z7719 u89 89),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1796,(R u125 (R Z3157 u121 121) 125),Z5232⟩,⟨Z612,Z2014,Z3460,(R Z6082 u118 118)⟩,⟨(R Z1041 u82 82),(R Z2318 u61 61),Z3820,(R Z6831 u89 89)⟩,⟨(R u125 Z1502 125),(R u125 (R u113 Z2724 113) 125),Z4910,(R Z7258 u105 105)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1850,(R u112 (R u96 Z3306 96) 112),Z5272⟩,⟨Z671,(R u112 Z2064 112),Z3613,Z6278⟩,⟨Z1148,(R u112 Z2389 112),Z3878,(R Z6921 u89 89)⟩,⟨(R u96 Z1558 96),(R (R Z2813 u51 51) u53 53),Z5065,(R (R Z7400 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z7517 u82 82) u89 89) u118 118),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1650 96),(R u57 (R u49 Z2913 49) 57),Z5138⟩,⟨(R Z480 u9 9),(R Z1920 u69 69),Z3351,Z5477⟩,⟨Z765,(R u122 Z2181 122),Z3665,(R Z6517 u89 89)⟩,⟨(R u57 Z1261 57),(R u112 Z2475 112),Z4751,(R Z7075 u105 105)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z7698 u89 89) u105 105),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1736 u33 33) u50 50),Z3052,Z5197⟩,⟨Z541,(R Z1974 u118 118),Z3430,(R Z6002 u105 105)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u112 Z2269 112),Z3760,(R Z6737 u89 89)⟩,⟨(R u32 Z1430 32),(R (R Z2651 u50 50) u51 51),Z4802,(R Z7191 u89 89)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7748 u105 105),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1818,(R u125 (R u122 Z3191 122) 125),Z5242⟩,⟨Z617,Z2021,Z3491,Z6138⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z2343 u105 105),Z3825,(R Z6835 u89 89)⟩,⟨(R u32 Z1520 32),Z2754,Z4926,(R Z7274 u105 105)⟩⟩,⟨⟨Z377,Z1854,Z3318,Z5288⟩,⟨Z694,(R u112 Z2073 112),Z3617,Z6318⟩,⟨(R u83 Z1191 83),(R u48 Z2407 48),Z3885,(R (R Z6952 u82 82) u105 105)⟩,⟨(R u32 Z1575 32),Z2823,Z5069,(R Z7436 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z152,(R (R Z7532 u82 82) u105 105),Z152,Z152⟩,(R u96 Z1655 96),(R u122 Z2991 122),Z5144⟩,⟨Z492,Z1925,Z3378,Z5720⟩,⟨Z777,Z2198,Z3699,(R Z6582 u118 118)⟩,⟨(R u122 Z1352 122),(R u112 Z2480 112),Z4760,(R Z7119 u89 89)⟩⟩,⟨⟨⟨Z247,(R (R Z7705 u89 89) u105 105),Z247,Z247⟩,(R (R Z1762 u66 66) u114 114),(R u123 (R u122 Z3080 122) 123),Z5213⟩,⟨(R Z563 u67 67),Z1978,Z3439,Z6038⟩,⟨Z1004,(R u112 Z2286 112),Z3794,(R Z6782 u89 89)⟩,⟨(R u96 Z1445 96),Z2673,Z4807,(R Z7238 u89 89)⟩⟩,⟨⟨⟨Z310,(R Z7776 u105 105),Z310,Z310⟩,Z1827,(R Z3236 u59 59),Z5259⟩,⟨Z628,Z2027,Z3517,(R Z6190 u89 89)⟩,⟨(R u21 Z1105 21),(R u48 Z2352 48),Z3860,(R Z6856 u105 105)⟩,⟨(R u32 Z1531 32),(R (R Z2759 u50 50) u53 53),Z4962,(R Z7343 u89 89)⟩⟩,⟨⟨Z382,Z1860,Z3322,Z5303⟩,⟨Z705,(R u57 Z2089 57),Z3632,(R Z6330 u118 118)⟩,⟨(R u32 Z1206 32),(R u112 Z2431 112),Z4148,(R (R Z6985 u89 89) u105 105)⟩,⟨(R u32 Z1582 32),(R Z2838 u115 115),Z5083,(R Z7440 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7469 u105 105) u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1606 96),Z2844,Z5106⟩,⟨(R u65 Z437 65),(R (R Z1893 u5 5) u33 33),Z3328,Z5309⟩,⟨Z736,Z2151,Z3642,(R Z6494 u89 89)⟩,⟨(R u96 Z1229 96),(R u48 Z2458 48),Z4236,(R Z7009 u105 105)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z7688 u89 89),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1712,(R u123 Z3031 123),Z5157⟩,⟨(R Z511 u66 66),Z1943,Z3395,Z5746⟩,⟨(R u112 (R u96 Z813 96) 112),(R u123 Z2235 123),Z3715,(R (R Z6634 u105 105) u118 118)⟩,⟨(R u123 (R u83 Z1395 83) 123),(R u112 Z2487 112),Z4775,(R Z7124 u89 89)⟩⟩,⟨⟨⟨Z267,(R (R (R Z7713 u89 89) u105 105) u118 118),Z267,Z267⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u125 (R Z3153 u121 121) 125),Z5224⟩,⟨Z591,Z1996,Z3455,Z6070⟩,⟨(R u83 Z1023 83),Z2308,Z3816,(R Z6802 u82 82)⟩,⟨(R u21 Z1480 21),(R (R Z2678 u114 114) u115 115),Z4870,(R (R Z7243 u89 89) u118 118)⟩⟩,⟨⟨⟨Z346,(R Z7799 u105 105),Z346,Z346⟩,Z1846,(R u48 (R u32 Z3283 32) 48),Z5265⟩,⟨(R Z668 u69 69),(R u48 Z2050 48),Z3560,Z6270⟩,⟨(R (R Z1145 u85 85) u118 118),(R u112 Z2376 112),Z3868,(R Z6894 u105 105)⟩,⟨(R u96 Z1549 96),(R (R Z2808 u51 51) u53 53),Z5060,(R Z7370 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7514 u82 82) u89 89),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1644 96),(R Z2890 u118 118),Z5122⟩,⟨Z471,Z1899,Z3337,Z5460⟩,⟨Z740,Z2177,Z3651,(R Z6502 u89 89)⟩,⟨(R u96 Z1241 96),(R u48 Z2471 48),Z4736,(R Z7046 u105 105)⟩⟩,⟨⟨⟨Z186,(R (R Z7692 u89 89) u118 118),Z186,Z186⟩,Z1730,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5184⟩,⟨(R (R Z534 u3 3) u9 9),Z1968,Z3417,(R Z5986 u89 89)⟩,⟨(R (R Z906 u17 17) u50 50),(R u48 Z2255 48),Z3756,(R Z6674 u118 118)⟩,⟨(R u32 Z1419 32),Z2645,Z4783,(R (R Z7153 u105 105) u118 118)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z7723 u89 89) u118 118),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1814 u67 67) u115 115),Z3158,Z5233⟩,⟨Z613,Z2015,Z3462,Z6086⟩,⟨(R u21 Z1044 21),(R Z2319 u61 61),Z3821,(R (R Z6832 u89 89) u105 105)⟩,⟨(R u125 Z1508 125),Z2748,Z4912,(R Z7265 u105 105)⟩⟩,⟨⟨(R Z351 u67 67),Z1851,(R u112 (R u96 Z3309 96) 112),Z5277⟩,⟨Z676,(R u112 Z2065 112),Z3614,(R Z6294 u82 82)⟩,⟨(R u21 Z1164 21),(R u48 Z2402 48),Z3879,(R Z6935 u89 89)⟩,⟨(R u96 Z1559 96),Z2817,Z5066,(R (R Z7404 u82 82) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7518 u82 82) u89 89),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1651 96),(R u122 Z2984 122),Z5139⟩,⟨(R Z483 u9 9),(R Z1922 u69 69),Z3352,Z5490⟩,⟨Z773,(R u122 Z2182 122),Z3666,(R Z6519 u89 89)⟩,⟨(R (R Z1275 u9 9) u17 17),(R u112 Z2476 112),Z4753,(R (R Z7084 u82 82) u89 89)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z7699 u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1737 u33 33) u50 50),(R (R Z3075 u58 58) u59 59),Z5203⟩,⟨(R Z559 u67 67),(R Z1975 u118 118),Z3433,(R Z6003 u105 105)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u112 Z2273 112),Z3762,(R Z6741 u105 105)⟩,⟨(R u32 Z1432 32),(R (R Z2652 u50 50) u51 51),Z4804,(R Z7195 u105 105)⟩⟩,⟨⟨⟨Z300,(R (R Z7749 u105 105) u118 118),Z300,Z300⟩,Z1821,Z3211,Z5247⟩,⟨Z618,Z2022,Z3495,(R Z6142 u105 105)⟩,⟨Z1095,(R u48 Z2349 48),Z3854,Z6840⟩,⟨(R u32 Z1521 32),(R (R Z2755 u50 50) u53 53),Z4932,(R Z7296 u89 89)⟩⟩,⟨⟨Z378,Z1856,Z3319,Z5290⟩,⟨Z695,(R u112 Z2074 112),Z3618,(R Z6322 u105 105)⟩,⟨(R u83 Z1192 83),(R u48 Z2411 48),Z3886,(R Z6982 u89 89)⟩,⟨(R u32 Z1576 32),Z2829,Z5070,(R (R Z7437 u89 89) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z7539 u82 82) u105 105),Z158,Z158⟩,(R u96 Z1658 96),(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5145⟩,⟨Z495,Z1929,Z3384,Z5733⟩,⟨(R u48 (R u32 Z787 32) 48),Z2204,Z3701,(R Z6602 u105 105)⟩,⟨(R (R Z1354 u82 82) u89 89),(R u112 Z2481 112),Z4762,(R Z7120 u89 89)⟩⟩,⟨⟨⟨Z258,(R Z7706 u89 89),Z258,Z258⟩,(R (R Z1763 u66 66) u114 114),(R u122 Z3092 122),Z5217⟩,⟨(R Z564 u67 67),Z1988,Z3446,Z6042⟩,⟨Z1005,(R u112 Z2287 112),Z3795,(R Z6786 u105 105)⟩,⟨(R u96 Z1450 96),Z2674,Z4808,(R Z7239 u89 89)⟩⟩,⟨⟨⟨Z320,(R (R Z7777 u105 105) u118 118),Z320,Z320⟩,Z1828,(R u125 (R u123 Z3248 123) 125),Z5261⟩,⟨Z634,Z2028,Z3519,Z6202⟩,⟨Z1114,(R u48 Z2361 48),Z3861,(R Z6863 u105 105)⟩,⟨(R u32 Z1532 32),Z2787,Z4974,(R Z7344 u89 89)⟩⟩,⟨⟨Z392,Z1863,Z3323,Z5304⟩,⟨Z706,(R u57 Z2095 57),Z3633,Z6334⟩,⟨(R u32 Z1209 32),(R u112 Z2432 112),Z4172,(R (R Z6987 u89 89) u118 118)⟩,⟨(R u96 Z1599 96),(R Z2839 u115 115),Z5091,(R Z7446 u105 105)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15365 ok15365)
