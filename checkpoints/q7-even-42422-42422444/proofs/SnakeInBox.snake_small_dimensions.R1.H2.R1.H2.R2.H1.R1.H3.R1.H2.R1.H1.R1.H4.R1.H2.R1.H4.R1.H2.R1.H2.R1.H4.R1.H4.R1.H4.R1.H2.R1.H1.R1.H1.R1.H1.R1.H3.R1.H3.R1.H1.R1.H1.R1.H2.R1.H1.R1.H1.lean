import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s36103 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3227987) (lf 91269531746326) (lf 1204363)) (node (lf 128105521160359) (lf 918844286085726280) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 9298077834343338311710) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355549880488) (lf 17248632906) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1216014783430656015) (lf 3539325) (lf 13288128554) (lf 1216014783430656015)) (node (lf 16174686377) (lf 963849493550907408) (lf 16174686377) (lf 16174686377)) (node (lf 14966972619) (lf 9150548930943806783542) (lf 14966972619) (lf 14966972619)) (node (lf 139104933028021) (lf 945864784204152902) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782161559) (lf 756694358065217564) (lf 7453376409769309945894) (lf 118209782161559)) (node (lf 16711622837) (lf 9297942723055982067736) (lf 16711622837) (lf 16711622837)) (node (lf 14295908548) (lf 9127075848) (lf 14295908548) (lf 14295908548)) (node (lf 1720445434923302974) (lf 7231871349203642138632) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 103364831715482) (lf 819749701120606252) (lf 103364831715482) (lf 103364831715482)) (node (lf 1056825) (lf 8043564128240474112028) (lf 1056825) (lf 1056825)) (node (lf 6241869853) (lf 107756703195156) (lf 6241869853) (lf 6241869853)) (node (lf 3375401) (lf 8707745985290935238668) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4899086345) (lf 3375457) (lf 8707610882799672016918) (lf 4899086345)) (node (lf 1342130966965370923) (lf 981896882039767116) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120410282221707) (lf 900812292907139112) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091597) (lf 141298384584742) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9346855575561) (lf 810737552788455440) (lf 111063828348996) (lf 9346855575561)) (node (lf 16376070325) (lf 8043483061248158040088) (lf 16376070325) (lf 16376070325)) (node (lf 7583965257) (lf 8043735281518988918842) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537855774774) (lf 1157554860700041298) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 828750302635278472) (lf 89620667678748) (lf 9076861025044543668262) (lf 828750302635278472)) (node (lf 12819325083) (lf 819738703521300504) (lf 12819325083) (lf 12819325083)) (node (lf 65426780905495) (lf 1107974028146950152) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375365) (lf 9076707886164538376200) (lf 3375365) (lf 3375365))) (node (node (lf 86441664369572614550798350) (lf 900827139535339566) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105521) (lf 837755301054070812) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 1157516373765963798) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 129751902421006) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624254603) (lf 3342697) (lf 9076743922658138800150) (lf 13624254603)) (node (lf 26941189349391) (lf 117658683949142) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114897932) (lf 8043699245025388494892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695761) (lf 115459526115370) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697043081) (lf 734173610880778264) (lf 135253487173706) (lf 114908697043081)) (node (lf 65425170161687) (lf 9150296712871999160344) (lf 65425170161687) (lf 65425170161687)) (node (lf 185823237144659) (lf 1080976069211586636) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775554793) (lf 7231754255613330292744) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120407194837147) (lf 954870333990141982) (lf 891820483057057842) (lf 120407194837147)) (node (lf 16980091067) (lf 9150512885654113337368) (lf 16980091067) (lf 16980091067)) (node (lf 1108003719927611542) (lf 1157540562351046668) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522833) (lf 84671790792716) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 954862087988478004) (lf 1318945) (lf 1318945)) (node (lf 116561655931074) (lf 6715371534432717832222) (lf 116561655931074) (lf 116561655931074)) (node (lf 761889) (lf 882794047985975322) (lf 761889) (lf 761889)) (node (lf 3408193) (lf 84665214124052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95118293082253) (lf 3309943) (lf 882790193923702810) (lf 95118293082253)) (node (lf 3288719377) (lf 5829873768000938803216) (lf 3288719377) (lf 3288719377)) (node (lf 44535523139655) (lf 7896026217641687826484) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023667) (lf 141303753916466) (lf 2023667) (lf 2023667))) (node (node (lf 46732801187861) (lf 918823944382414872) (lf 1044926379994726438) (lf 46732801187861)) (node (lf 3825655861) (lf 9297915701458217795608) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 1135026961321525338) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 84671522357256) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 900827139132686376) (lf 9076897073632771997770) (lf 8043618171440365453450)) (node (lf 8523341871) (lf 7526983236581629083676) (lf 8523341871) (lf 8523341871)) (node (lf 52232909905947) (lf 1157532865903755278) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326235) (lf 134149814779916) (lf 3326235) (lf 3326235))) (node (node (lf 161631833538599) (lf 963877534855512118) (lf 161631833538599) (lf 161631833538599)) (node (lf 40136939708425) (lf 9297978755151535980574) (lf 40136939708425) (lf 40136939708425)) (node (lf 1597603) (lf 1318954) (lf 1597603) (lf 1597603)) (node (lf 3490121) (lf 909818389160312852) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 108861718052886) (lf 1597587)) (node (lf 828759099802173576) (lf 954873085252239432) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 936859236700815496) (lf 8043744273325080887326) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742795) (lf 15570108449) (lf 7315742795) (lf 7315742795))) (node (node (lf 113809185431691) (lf 3441023) (lf 15838576682) (lf 113809185431691)) (node (lf 168229171789875) (lf 5829873772398985314328) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609439662223) (lf 1080963974583681078) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135043461982863540) (lf 1157554859894734918) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 819742003801809042) (lf 819744752848519196) (lf 9002902911963730853926) (lf 819742003801809042)) (node (lf 9150418326558640242840) (lf 7600869289869380583448) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1761367) (lf 882794046778015752) (lf 1761367) (lf 1761367)) (node (lf 1056893) (lf 8560036922513145774088) (lf 1056893) (lf 1056893))) (node (node (lf 17044242358287) (lf 918828892922937388) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 810733703289798684) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 115454224113684) (lf 8389369933) (lf 8389369933)) (node (lf 3522857) (lf 9076861010750892507148) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 891795194289405974) (lf 40134926082057)) (node (lf 59926403964941) (lf 112161125810252) (lf 59926403964941) (lf 59926403964941)) (node (lf 981896882577490058) (lf 1116985075021316136) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 138554573168844) (lf 1157536166049300518) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 44531361898505) (lf 900827137522073616) (lf 134153572876356) (lf 44531361898505)) (node (lf 31339772796951) (lf 6346391613663047041048) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448521) (lf 981886981804605498) (lf 14027448521) (lf 14027448521)) (node (lf 136356019716310) (lf 1157560358258262098) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 101165808427144) (lf 783715955963707422) (lf 115454224252970) (lf 101165808427144)) (node (lf 4094124077) (lf 8043618169236979400728) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068499) (lf 141296639574028) (lf 135804653068499) (lf 135804653068499)) (node (lf 3514795) (lf 78074720927756) (lf 3514795) (lf 3514795))) (node (node (lf 122606218076311) (lf 963865988708352046) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630403) (lf 8855355975473992138780) (lf 1630403) (lf 1630403)) (node (lf 14967070879) (lf 891795194289332246) (lf 14967070879) (lf 14967070879)) (node (lf 3277107) (lf 1107963581577969678) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1155085) (lf 3375473) (lf 10335174682) (lf 1155085)) (node (lf 11142112670088899641358) (lf 131954482593904) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 112713566560397) (lf 918828890439909420) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161131920359472) (lf 134151224066090) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7674638256168252833928) (lf 774708756306296856) (lf 135254024044626) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 6420223625954293252120) (lf 135802102669479) (lf 135802102669479)) (node (lf 133605092925651) (lf 1135020364251758670) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153058410315284712) (lf 6124958618387998687240) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120407060603019) (lf 1116982328389730334) (lf 1062957271447273522) (lf 120407060603019)) (node (lf 12684992669) (lf 9298122867041077215256) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 1157560353560641548) (lf 8120901719) (lf 8120901719)) (node (lf 3293463) (lf 8559982881516640485388) (lf 3293463) (lf 3293463))) (node (node (lf 270353) (lf 1080962877555081268) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 7527046288075924013086) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056849) (lf 1157536165243994138) (lf 1056849) (lf 1056849)) (node (lf 3522881) (lf 13153894420) (lf 3522881) (lf 3522881)))) (node (node (node (lf 774704907479523466) (lf 3449251) (lf 11140415526) (lf 774704907479523466)) (node (lf 7583703085) (lf 6198817656675055681552) (lf 7583703085) (lf 7583703085)) (node (lf 52232104534031) (lf 8043618184630142189620) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727597867093) (lf 945863679390810145) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47830836387863) (lf 954852741401444376) (lf 882796790993535014) (lf 47830836387863)) (node (lf 3825639465) (lf 7527046284777389129752) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 1135043453995942008) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025498824900668) (lf 9127149576) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 33537051025429) (lf 954855490918711336) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325087) (lf 8855148809891132719132) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 1062927584633036814) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473693) (lf 7231871351402665394188) (lf 3473693) (lf 3473693))) (node (node (lf 100067236438178) (lf 1135007172595253302) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729796874309) (lf 7600896314765679738910) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 1318962) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260747) (lf 107756703268884) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 565257) (lf 3424599) (lf 129752439291926) (lf 565257)) (node (lf 8560118009301034123400) (lf 1080973872671359048) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1663051) (lf 9298140884738121613342) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 15838576673) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911371) (lf 734170311808974864) (lf 13288128562) (lf 96217938911371)) (node (lf 64324987412501) (lf 6641530511643681980440) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 7600959380553625829434) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 945866977925742625) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851410) (lf 927831143905607708) (lf 8707773021182350671910) (lf 963870386419851410)) (node (lf 33539064422427) (lf 9150395792063801491480) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106488855) (lf 1157536164036034568) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105593) (lf 1044909887320309768) (lf 2105593) (lf 2105593))) (node (node (lf 52228882915343) (lf 1080958479508570156) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 819740902544556060) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 141303082745876) (lf 6376087639) (lf 6376087639)) (node (lf 3260715) (lf 91268994875406) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261243017) (lf 3195235) (lf 891795194289471510) (lf 110512261243017)) (node (lf 103365905588364) (lf 113260637438030) (lf 103365905588364) (lf 103365905588364)) (node (lf 59928820162635) (lf 8855256905078282829868) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135039063399170220) (lf 1157559255793827878) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849072136) (lf 963859940119330832) (lf 127556637229126) (lf 82209907429036952849072136)) (node (lf 34638307680295) (lf 6862900447727854010392) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948557) (lf 9298077857433082495048) (lf 16174948557) (lf 16174948557)) (node (lf 2039929) (lf 1157559260491448428) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 819744752982736926) (lf 945863679390810154) (lf 50031738724379)) (node (lf 4094074909) (lf 7600959361861928157208) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164759) (lf 10805673996) (lf 135804116164759) (lf 135804116164759)) (node (lf 3244303) (lf 76969169551372) (lf 3244303) (lf 3244303))) (node (node (lf 122606218043535) (lf 95668451393582) (lf 122606218043535) (lf 122606218043535)) (node (lf 46734412161093) (lf 954848891365916700) (lf 46734412161093) (lf 46734412161093)) (node (lf 1004422578034032798) (lf 1157554856673509398) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424565) (lf 10066509844) (lf 3424565) (lf 3424565)))) (node (node (node (lf 42333143965709) (lf 3482023) (lf 115459056353306) (lf 42333143965709)) (node (lf 105015105872015) (lf 5756068777307456864272) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 963864886713696300) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177905) (lf 141300532297778) (lf 16175177905) (lf 16175177905))) (node (node (lf 115459056910483) (lf 810737553325326360) (lf 134156257230956) (lf 115459056910483)) (node (lf 135801968320663) (lf 7379454317788934766616) (lf 135801968320663) (lf 135801968320663)) (node (lf 133605361377491) (lf 1080980467258097748) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980533467) (lf 74769609424904) (lf 16980533467) (lf 16980533467))) (node (node (lf 102815008776331) (lf 783718705078321192) (lf 1107996566926999602) (lf 102815008776331)) (node (lf 4228341815) (lf 1116976278928293912) (lf 4228341815) (lf 4228341815)) (node (lf 5973385241) (lf 1157509776159227918) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 9395585036) (lf 3424537) (lf 3424537))) (node (node (lf 1319057) (lf 107214464335924) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 7379481342685233922078) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 1157554856941944858) (lf 2105567) (lf 2105567)) (node (lf 3211591) (lf 15570108436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 918828892453732493) (lf 3187075) (lf 111061815083046) (lf 918828892453732493)) (node (lf 11879702701) (lf 8855193839290336739344) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 1080962875072053300) (lf 14027448523) (lf 14027448523)) (node (lf 1675407239156768852) (lf 1062957271447273505) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1252047977422454807) (lf 981891931351760920) (lf 1044926379994791974) (lf 1252047977422454807)) (node (lf 8120639529) (lf 6715398552731947221016) (lf 8120639529) (lf 8120639529)) (node (lf 64327135158293) (lf 141302814277665) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549869) (lf 111059801817096) (lf 16980549869) (lf 16980549869))) (node (node (lf 51131384569877) (lf 1080956280485314600) (lf 51131384569877) (lf 51131384569877)) (node (lf 516145) (lf 6862945485923151052828) (lf 516145) (lf 516145)) (node (lf 14967070875) (lf 141297579147284) (lf 14967070875) (lf 14967070875)) (node (lf 3440927) (lf 9076545758776975998988) (lf 3440927) (lf 3440927))) (node (node (lf 57727649128457) (lf 900827140340645946) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 9150422816960100646942) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361844068098088) (lf 13154394180) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457357) (lf 134148203560980) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1170973287853948936) (lf 3440987) (lf 747680004871340054) (lf 1170973287853948936)) (node (lf 58827831877675) (lf 109964250038344) (lf 58827831877675) (lf 58827831877675)) (node (lf 1486246157188956235) (lf 8855211866882985787432) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13429788193594314408012) (lf 17248977012) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 927837190414786698) (lf 878288798419763216) (lf 15838576690) (lf 927837190414786698)) (node (lf 11363716799950966136852) (lf 7526974227183351070744) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436465169) (lf 8043699252721969889338) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 1157554860163170378) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84628054252200188107210772) (lf 981891931620196380) (lf 8707809049979369701414) (lf 84628054252200188107210772)) (node (lf 11584834534455804051498) (lf 7600878297068635340824) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 47834326425623) (lf 1157552656710696968) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 8560172030501967134728) (lf 3252619) (lf 3252619))) (node (node (lf 52231030431767) (lf 810743601377476654) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515697) (lf 8043618171436002656284) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 135250735710228) (lf 6376054863) (lf 6376054863)) (node (lf 3457325) (lf 108861181181966) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109962438312073) (lf 3342691) (lf 1107967979624480790) (lf 109962438312073)) (node (lf 129754989961356) (lf 1135023665269669972) (lf 129754989961356) (lf 129754989961356)) (node (lf 59929625469003) (lf 8043618180232095678508) (lf 59929625469003) (lf 59929625469003)) (node (lf 16107815086) (lf 107762944606250) (lf 16107815086) (lf 16107815086))) (node (node (lf 97316511015049) (lf 1134996725959720976) (lf 115462277578826) (lf 97316511015049)) (node (lf 65424633258023) (lf 7822131139562495524888) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948497) (lf 1135017065716875336) (lf 16174948497) (lf 16174948497)) (node (lf 66528305946681) (lf 630578715964833800) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1270064576834289691) (lf 900827138461597726) (lf 945866977925742634) (lf 1270064576834289691)) (node (lf 8389107741) (lf 9150485864056349065240) (lf 8389107741) (lf 8389107741)) (node (lf 135804116066455) (lf 882794047046451212) (lf 135804116066455) (lf 135804116066455)) (node (lf 3408145) (lf 945832893064839180) (lf 3408145) (lf 3408145))) (node (node (lf 8191075032088930599054) (lf 900827139937992756) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459212463857270853) (lf 981870489130188828) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778273) (lf 10805788698) (lf 778273) (lf 778273)) (node (lf 3391803) (lf 945838390622994452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 95117487743115) (lf 3277173) (lf 135250265948186) (lf 95117487743115)) (node (lf 855780697969049742) (lf 6420151563962208682000) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062963875027697804) (lf 1080958477025542188) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445818463007429755056) (lf 141302814277682) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3556974613) (lf 837759151089598488) (lf 882796790993469478) (lf 3556974613)) (node (lf 1107986675685179542) (lf 7895963151853741735960) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8043744303020015894674) (lf 9298276023513268551766) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16913416378) (lf 82472499068936) (lf 16913416378) (lf 16913416378))) (node (node (lf 6862900449933387776138) (lf 878301994170105896) (lf 8707755023276515573828) (lf 6862900449933387776138)) (node (lf 4228309039) (lf 6420178592157042720796) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 17248141326) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 111060070252556) (lf 3195163) (lf 3195163))) (node (node (lf 1324087980348211239) (lf 918834390481076278) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117661570228418) (lf 8043591150937750011934) (lf 117661570228418) (lf 117661570228418)) (node (lf 140752388227232) (lf 11141390374) (lf 140752388227232) (lf 140752388227232)) (node (lf 3342663) (lf 91262283989012) (lf 3342663) (lf 3342663)))) (node (node (node (lf 43433863553039) (lf 3416479) (lf 134151559610406) (lf 43433863553039)) (node (lf 11879686313) (lf 819734305474789392) (lf 11879686313) (lf 11879686313)) (node (lf 14027448463) (lf 900819989488533558) (lf 14027448463) (lf 14027448463)) (node (lf 139104933028083) (lf 1157559257807093828) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 100615582834835) (lf 1135014318682636312) (lf 7748515307749944885286) (lf 100615582834835)) (node (lf 12416639129) (lf 7822203197156533583896) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632852) (lf 630578723279699976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153060609204256956) (lf 134149546344456) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 85837127663781805736280076) (lf 107213659029544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 8043555121041219354652) (lf 499761) (lf 499761)) (node (lf 999919527894007962) (lf 91268122460180) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211559) (lf 1098955282677317644) (lf 3211559) (lf 3211559))) (node (node (lf 10920940896786848227336) (lf 981886984287633466) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 128107132035271) (lf 8043681222930297585694) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 13288611910) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440975) (lf 1107993268392067092) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 1335435) (lf 3277139) (lf 10066673686) (lf 1335435)) (node (lf 128104447402121) (lf 918844288233209928) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 7896161313535881281566) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033337000) (lf 14093533217) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1216014783430770703) (lf 3359103) (lf 13556596778) (lf 1216014783430770703)) (node (lf 16174686353) (lf 9298239956233342550032) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 9298122883533751631926) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905641074869) (lf 1157540566243360838) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100615985488019) (lf 774708756574732316) (lf 7748524314949199642662) (lf 100615985488019)) (node (lf 12416524441) (lf 783709906502271000) (lf 12416524441) (lf 12416524441)) (node (lf 16376307922) (lf 10805641224) (lf 16376307922) (lf 16376307922)) (node (lf 14093889002893308837950) (lf 7305658325498614562824) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 846764701413228684) (lf 837764099630121004) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 401441) (lf 6862999529118679597084) (lf 401441) (lf 401441)) (node (lf 6241820749) (lf 107762944606228) (lf 6241820749) (lf 6241820749)) (node (lf 3408169) (lf 9076707888363561631756) (lf 3408169) (lf 3408169)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 9076545764274534137878) (lf 22541666230281)) (node (lf 1417261) (lf 1080976071694614604) (lf 1417261) (lf 1417261)) (node (lf 981897982156300482) (lf 9298239969427482083368) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 139104396091565) (lf 141298384650278) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854093) (lf 819744752043212816) (lf 115461874925636) (lf 26939175854093)) (node (lf 16376103093) (lf 9297861658262689251352) (lf 16376103093) (lf 16376103093)) (node (lf 5436416017) (lf 8855419042361449857082) (lf 5436416017) (lf 5436416017)) (node (lf 136905775538359) (lf 1098993765584617505) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 87971199107208) (lf 756694358199435294) (lf 9076897053841562697766) (lf 87971199107208)) (node (lf 104466222637210) (lf 7379535382582227583000) (lf 104466222637210) (lf 104466222637210)) (node (lf 103367511432038939215151126) (lf 1157503178955145228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3416479) (lf 8707908112678497615880) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550765582) (lf 918829992434565166) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 8043681221830785957916) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 141297310842902) (lf 8523603999) (lf 8523603999)) (node (lf 3162419) (lf 134149948997646) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10403045515) (lf 3178861) (lf 9076897045045469675542) (lf 10403045515)) (node (lf 34637770743847) (lf 119857707204698) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082885) (lf 8855355984270085161004) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722499121) (lf 141301337702442) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844559501) (lf 878288798956634136) (lf 127557442535506) (lf 114910844559501)) (node (lf 65424633159703) (lf 9297870665461944008728) (lf 65424633159703) (lf 65424633159703)) (node (lf 185823505580115) (lf 9298276018015710412876) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775554745) (lf 8559919828922833928200) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 102814874558611) (lf 963859941058854942) (lf 909834881834975282) (lf 102814874558611)) (node (lf 12685058221) (lf 9298086838244058185752) (lf 12685058221) (lf 12685058221)) (node (lf 1108007568553853078) (lf 1157554856002420748) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211543) (lf 6125012663782550487052) (lf 3211543) (lf 3211543))) (node (node (lf 270367) (lf 954870335466537012) (lf 270367) (lf 270367)) (node (lf 116561924366530) (lf 6862945487022662680606) (lf 116561924366530) (lf 116561924366530)) (node (lf 729169) (lf 891797393312587802) (lf 729169) (lf 729169)) (node (lf 3440961) (lf 11140382740) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112710479126669) (lf 3342711) (lf 1107970178647736346) (lf 112710479126669)) (node (lf 7583703087) (lf 6862891436130552741904) (lf 7583703087) (lf 7583703087)) (node (lf 44535523139599) (lf 819754096684089396) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577880275) (lf 891820489163980868) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704687637) (lf 918841536568459288) (lf 1062940778772643878) (lf 5704687637)) (node (lf 3825655849) (lf 756688308737998872) (lf 3825655849) (lf 3825655849)) (node (lf 48933972369477) (lf 9298276037806919712880) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329366109) (lf 6125012661583527231496) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618172539877081226) (lf 918826693899681832) (lf 9076861061328427384936) (lf 8043618172539877081226)) (node (lf 8523341855) (lf 7600770212876601507868) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 891790796242821134) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 135249326424076) (lf 3375389) (lf 3375389))) (node (node (lf 100617059377319) (lf 981884785264377910) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874311) (lf 819742002056183838) (lf 57729796874311) (lf 57729796874311)) (node (lf 16241934498) (lf 1056810) (lf 16241934498) (lf 16241934498)) (node (lf 3539273) (lf 945847186716147732) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 106663500726410) (lf 3391829) (lf 111060741341206) (lf 106663500726410)) (node (lf 1044936280432255142) (lf 963880282359513160) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8560226109437932765320) (lf 9298122870339612098590) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 15570575464) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938927759) (lf 3473791) (lf 16375513130) (lf 96217938927759)) (node (lf 168229171806259) (lf 6198808653873847435288) (lf 168229171806259) (lf 168229171806259)) (node (lf 13893165199) (lf 9298276005921082507318) (lf 13893165199) (lf 13893165199)) (node (lf 1117027414004367540) (lf 1098987171535028294) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 963857191877664914) (lf 837759151358033948) (lf 9076689888258703278118) (lf 963857191877664914)) (node (lf 1531963) (lf 7822230218754297856024) (lf 1531963) (lf 1531963)) (node (lf 65426915254355) (lf 1157532865501102088) (lf 65426915254355) (lf 65426915254355)) (node (lf 1056889) (lf 8707610875103090622472) (lf 1056889) (lf 1056889))) (node (node (lf 34636696870935) (lf 927836092177694764) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 6863008536317934354460) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 115459526115348) (lf 6241755165) (lf 6241755165)) (node (lf 3162411) (lf 9529622542) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 945838390623158294) (lf 92919001391241)) (node (lf 11068532865974057410572) (lf 963883580894396494) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 981897982089117834) (lf 1134999473530830888) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573168812) (lf 945847192018108454) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 44531361882121) (lf 918823943845543952) (lf 135253084520516) (lf 44531361882121)) (node (lf 65424767508531) (lf 6420178589958019465240) (lf 65424767508531) (lf 65424767508531)) (node (lf 16174948559) (lf 1080966173606936634) (lf 16174948559) (lf 16174948559)) (node (lf 136356019716278) (lf 1157554862176436328) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 1269787) (lf 878297595452440606) (lf 127550328553514) (lf 1269787)) (node (lf 4094124061) (lf 9150422813661565763608) (lf 4094124061) (lf 4094124061)) (node (lf 122609976631447) (lf 1157507577001721868) (lf 122609976631447) (lf 122609976631447)) (node (lf 3547567) (lf 9395404812) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031887) (lf 1080959579020197934) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663171) (lf 9298077833243826683932) (lf 1663171) (lf 1663171)) (node (lf 14967038159) (lf 909809593067249686) (lf 14967038159) (lf 14967038159)) (node (lf 3309875) (lf 9002893891570336563214) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1946296333) (lf 3408241) (lf 107762474844186) (lf 1946296333)) (node (lf 97318524477583) (lf 136350381621368) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871693) (lf 927836089694666796) (lf 130305886871693) (lf 130305886871693)) (node (lf 111225898279994892218925104) (lf 141303619682346) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10403111059) (lf 878296495538143256) (lf 129757942218856) (lf 10403111059)) (node (lf 105015642742935) (lf 6641584554839210524696) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211795902611) (lf 9150548947436481200212) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410315284664) (lf 7231763262812585050120) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120409073885339) (lf 1134996726899245086) (lf 945864778902454322) (lf 120409073885339)) (node (lf 16980091053) (lf 963853891597418520) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 141296773791758) (lf 5973401625) (lf 5973401625)) (node (lf 3326231) (lf 9002704739286475030540) (lf 3326231) (lf 3326231))) (node (node (lf 1319071) (lf 1116991674574110772) (lf 1319071) (lf 1319071)) (node (lf 179225630408775) (lf 8043555122140730982430) (lf 179225630408775) (lf 179225630408775)) (node (lf 663585) (lf 945844442769276954) (lf 663585) (lf 663585)) (node (lf 3547567) (lf 13288128532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 918820095555379338) (lf 3473785) (lf 11140481062) (lf 918820095555379338)) (node (lf 3288670225) (lf 6862900443329807499280) (lf 3288670225) (lf 3288670225)) (node (lf 52232104501263) (lf 7896161325630509187124) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727597867061) (lf 945863684692525124) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832447000599) (lf 963859940656201752) (lf 891803990382493734) (lf 47832447000599)) (node (lf 3825639449) (lf 8855211858086892765208) (lf 3825639449) (lf 3825639449)) (node (lf 64327672045651) (lf 88520082333708) (lf 64327672045651) (lf 64327672045651)) (node (lf 14020102025498824769596) (lf 9127215112) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51129237069845) (lf 954870334661230632) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292335) (lf 9150296715071022415900) (lf 12819292335) (lf 12819292335)) (node (lf 14967070931) (lf 1157559254183215118) (lf 14967070931) (lf 14967070931)) (node (lf 3490077) (lf 7748380185467472363532) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 100066497904694) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 7896044219945569435678) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1056818) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293515) (lf 108856349114388) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 172045) (lf 3490135) (lf 134150485868566) (lf 172045)) (node (lf 1044936280432255112) (lf 1117002669690388552) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 50033081294923) (lf 981871588641816606) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 17248911468) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 878285499884830736) (lf 13556596786) (lf 113811198828687)) (node (lf 11363464596172608782356) (lf 6715317487938654404632) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5436465229) (lf 7822320309438543102010) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511255) (lf 1157540566511796298) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1253401) (lf 954852741669879836) (lf 9002920926362240368678) (lf 1253401)) (node (lf 34638576115755) (lf 810731504266543128) (lf 34638576115755) (lf 34638576115755)) (node (lf 65427317907539) (lf 945844441561317384) (lf 65427317907539) (lf 65427317907539)) (node (lf 2105585) (lf 1098953083654062088) (lf 2105585) (lf 2105585))) (node (node (lf 52231030431771) (lf 1116987276527599660) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 7379535384781250838556) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 134148203487252) (lf 6376087631) (lf 6376087631)) (node (lf 3309867) (lf 9529802766) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92369178460297) (lf 3228003) (lf 909809593067388950) (lf 92369178460297)) (node (lf 129754989985965) (lf 963886879429279828) (lf 129754989985965) (lf 129754989985965)) (node (lf 51132458688581) (lf 9150404810258172526636) (lf 51132458688581) (lf 51132458688581)) (node (lf 16174932143) (lf 1157560355305472038) (lf 16174932143) (lf 16174932143))) (node (node (lf 82209907429036952849055752) (lf 981874338628845584) (lf 129755660517446) (lf 82209907429036952849055752)) (node (lf 34638307680279) (lf 7379409281792660979736) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027432081) (lf 9150539933640156676168) (lf 14027432081) (lf 14027432081)) (node (lf 66528440393833) (lf 1157560360003092588) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738740763) (lf 837759151492251678) (lf 1098986069003108394) (lf 50031738740763)) (node (lf 8389107765) (lf 7896107267041817853976) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068487) (lf 17248124940) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260687) (lf 882782497342128140) (lf 3260687) (lf 3260687))) (node (node (lf 122608365592727) (lf 819754099167117364) (lf 122608365592727) (lf 122608365592727)) (node (lf 5167980613) (lf 8855419025868775440412) (lf 5167980613) (lf 5167980613)) (node (lf 778333) (lf 1157559254720086038) (lf 778333) (lf 778333)) (node (lf 3359031) (lf 747680004065902612) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42334217707533) (lf 3506545) (lf 127553684439066) (lf 42334217707533)) (node (lf 12819226791) (lf 5829855753602429288464) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 8855419034664868462636) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145169) (lf 111055640870945) (lf 16175145169) (lf 16175145169))) (node (node (lf 1946361877) (lf 878300893584719896) (lf 135255768875116) (lf 1946361877)) (node (lf 855785096552431766) (lf 7527028270378879615000) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 120410953375891) (lf 1135023662786642004) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980533435) (lf 74770146295816) (lf 16980533435) (lf 16980533435))) (node (node (lf 120407194820747) (lf 810740302842593320) (lf 1108000964973576242) (lf 120407194820747)) (node (lf 4228341807) (lf 1134990677437808664) (lf 4228341807) (lf 4228341807)) (node (lf 8120901705) (lf 9529729038) (lf 8120901705) (lf 8120901705)) (node (lf 3473689) (lf 9395650572) (lf 3473689) (lf 3473689))) (node (node (lf 1368227) (lf 837769597188259894) (lf 1368227) (lf 1368227)) (node (lf 963883583378350274) (lf 7527055295275178770462) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1826977) (lf 1098966830100152346) (lf 1826977) (lf 1826977)) (node (lf 3227975) (lf 15838576660) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1171471) (lf 3219847) (lf 115459861659686) (lf 1171471)) (node (lf 11879702697) (lf 7527046280379342618640) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 1135006070600597556) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407239156768820) (lf 1157554859760517188) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1252047979033067543) (lf 1080953530968047640) (lf 1107976775717503014) (lf 1252047979033067543)) (node (lf 8120639513) (lf 6862972505321892069400) (lf 8120639513) (lf 8120639513)) (node (lf 64327672045589) (lf 141303082745889) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549821) (lf 115457848393736) (lf 16980549821) (lf 16980549821))) (node (node (lf 85835946946058649289785356) (lf 1116985077504344104) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516129) (lf 8043537106642709839900) (lf 516129) (lf 516129)) (node (lf 14698569931) (lf 270356) (lf 14698569931) (lf 14698569931)) (node (lf 3473695) (lf 76969169731596) (lf 3473695) (lf 3473695))) (node (node (lf 10920724719606218145800) (lf 918836589504331834) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455614661) (lf 9297996769550045495326) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551554600) (lf 17248583748) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490125) (lf 135247849406484) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1122313) (lf 3490139) (lf 7231871356900223533078) (lf 1122313)) (node (lf 1342104577880981547) (lf 927853684363739212) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486246157188972619) (lf 7896026211044618059816) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13429788193594314407980) (lf 16509747233) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927837191354318991) (lf 756694357259911184) (lf 16375513138) (lf 927837191354318991)) (node (lf 12617973941) (lf 7600761203478323494936) (lf 12617973941) (lf 12617973941)) (node (lf 5436448841) (lf 8855355991966666555450) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537923154006) (lf 1157559258209747018) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 84628054252200188107210760) (lf 1080953531236483100) (lf 9002956955159259398182) (lf 84628054252200188107210760)) (node (lf 11584834534455804051482) (lf 7896026202248525037592) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 65426781003799) (lf 1157554855733985288) (lf 65426781003799) (lf 65426781003799)) (node (lf 3285391) (lf 8560181037701221892104) (lf 3285391) (lf 3285391))) (node (node (lf 86440483642843358226989070) (lf 819750800632234030) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1515681) (lf 8855274910680699322396) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 135248588226580) (lf 8523604055) (lf 8523604055)) (node (lf 3506477) (lf 111060204470286) (lf 3506477) (lf 3506477)))) (node (node (node (lf 900812294652559497) (lf 3178857) (lf 7305793441184017317910) (lf 900812294652559497)) (node (lf 1062952877965025420) (lf 116559172321364) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 51132458688525) (lf 7527172396562072010796) (lf 51132458688525) (lf 51132458688525)) (node (lf 16107815086) (lf 141300398063658) (lf 16107815086) (lf 16107815086))) (node (node (lf 114908697059465) (lf 89619862372368) (lf 127556905664586) (lf 114908697059465)) (node (lf 65424633258007) (lf 7895918115857467949080) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728595) (lf 8855419052257054507084) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 76974940848136) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87421711769747) (lf 918823944785068062) (lf 1098993765584617514) (lf 87421711769747)) (node (lf 12685107381) (lf 9298059816646293913624) (lf 12685107381) (lf 12685107381)) (node (lf 1108007568553951430) (lf 1157532865769537548) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3440913) (lf 1044912086343385100) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627843104918) (lf 918833290969448500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 1080949680932519964) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 10335821850) (lf 761945) (lf 761945)) (node (lf 3506491) (lf 1107967979624251412) (lf 3506491) (lf 3506491)))) (node (node (node (lf 112709673787531) (lf 3211639) (lf 7231871359099246788634) (lf 112709673787531)) (node (lf 1450033) (lf 6862873421732043227152) (lf 1450033) (lf 1450033)) (node (lf 1062962225558880396) (lf 1135001672554086444) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 141303082745906) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704458261) (lf 878304192119652376) (lf 891803990382428198) (lf 5704458261)) (node (lf 9076653869361651826838) (lf 8043537104443686584344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929188018558074372242) (lf 1135024762298269782) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16913219770) (lf 6124994647185017716744) (lf 16913219770) (lf 16913219770))) (node (node (lf 8043492070650799079562) (lf 837761900606865448) (lf 8707908145663846449220) (lf 8043492070650799079562)) (node (lf 4228309023) (lf 6715326497336932417564) (lf 4228309023) (lf 4228309023)) (node (lf 51133398278219) (lf 1157516373229092878) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244315) (lf 115458116829196) (lf 3244315) (lf 3244315))) (node (node (lf 1324087980348211239) (lf 927841589735833654) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 6863008537417445982238) (lf 1646665) (lf 1646665)) (node (lf 2900074) (lf 11141128230) (lf 2900074) (lf 2900074)) (node (lf 3408201) (lf 91262820859924) (lf 3408201) (lf 3408201)))) (node (node (node (lf 43433863667727) (lf 3441021) (lf 135251071254566) (lf 43433863667727)) (node (lf 11879686289) (lf 7379535378184181071888) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 918834387998048310) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664576213) (lf 1157560357318737988) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118207768879251) (lf 89620399243288) (lf 8707745999584586399782) (lf 118207768879251)) (node (lf 16711622839) (lf 7895990173451506008088) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400518164) (lf 1157502079175065608) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1720445434923499614) (lf 135249057988616) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 85837127663781805736230924) (lf 783720904101576748) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499745) (lf 8855211860285916020764) (lf 499745) (lf 499745)) (node (lf 6241869909) (lf 17247322132) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 1107962482066276364) (lf 3260711) (lf 3260711))) (node (node (lf 97318121824393) (lf 981891933633462330) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614601) (lf 900806795349000222) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 17248600134) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457359) (lf 1062958370958917652) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1597579) (lf 3293523) (lf 10066739222) (lf 1597579)) (node (lf 128104984289417) (lf 927851485340483656) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 8043735266125826129950) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355079848104) (lf 14094180434) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 87420906365067) (lf 3383707) (lf 14093533226) (lf 87420906365067)) (node (lf 32439284441139) (lf 1080943083862753296) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893197967) (lf 963870384271835190) (lf 13893197967) (lf 13893197967)) (node (lf 139104664330421) (lf 1044943976006484038) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 783715955829489692) (lf 8560181054193896308774) (lf 118208171532435)) (node (lf 16711622825) (lf 6715425574329711493144) (lf 16711622825) (lf 16711622825)) (node (lf 134154714497220) (lf 17248092168) (lf 134154714497220) (lf 134154714497220)) (node (lf 2105473) (lf 7453232278088559411208) (lf 2105473) (lf 2105473))) (node (node (lf 103364831715468) (lf 900814494413422636) (lf 103364831715468) (lf 103364831715468)) (node (lf 96718788214909369626001440) (lf 7822230220953321111580) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 141300398063636) (lf 8389369941) (lf 8389369941)) (node (lf 3424553) (lf 8707809035685718540300) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 82466727870486) (lf 40133852274697)) (node (lf 59926672416811) (lf 1117004868713644108) (lf 59926672416811) (lf 59926672416811)) (node (lf 8043708269824413548682) (lf 1080956278002286632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057627309) (lf 891803990382395425) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898509) (lf 837759150552727568) (lf 127556503011396) (lf 44531361898509)) (node (lf 134153036562613) (lf 702645113209454616) (lf 134153036562613) (lf 134153036562613)) (node (lf 7583965201) (lf 9150566947541339553850) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 1098993768604794962) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 101165808427158) (lf 774708756708950046) (lf 107756703334442) (lf 101165808427158)) (node (lf 1548349) (lf 7600896311467144855576) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215052822) (lf 88520081440780) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3449251) (lf 9076842994153359736840) (lf 3449251) (lf 3449251))) (node (node (lf 87421577519247) (lf 927837191689322542) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445588753034933305504) (lf 900805695837372444) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 141297310908438) (lf 14967070935) (lf 14967070935)) (node (lf 3195187) (lf 135249460641806) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13624270987) (lf 3244397) (lf 91269800181786) (lf 13624270987)) (node (lf 25841409253391) (lf 1117024659922944112) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 9150503889449974857772) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161132188991536) (lf 141302814277674) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 7674638256168252850316) (lf 756694357796782104) (lf 129756465823826) (lf 7674638256168252850316)) (node (lf 93696104730989123407757334) (lf 711652312464211992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 185823505596499) (lf 1135019264740130892) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775456441) (lf 8707493781512778776584) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407060603027) (lf 981874339568369694) (lf 945863679390810162) (lf 120407060603027)) (node (lf 12685058205) (lf 927825094578389016) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 1098966829160628236) (lf 5973401685) (lf 5973401685)) (node (lf 3227927) (lf 693631311247785996) (lf 3227927) (lf 3227927))) (node (node (lf 270365) (lf 963869287243235380) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 8043537107742221467678) (lf 1630279) (lf 1630279)) (node (lf 1056857) (lf 1157533966220705818) (lf 1056857) (lf 1056857)) (node (lf 3473729) (lf 344084) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112711552868493) (lf 3408249) (lf 9076689881661633511450) (lf 112711552868493)) (node (lf 3288703017) (lf 8043483056850111528976) (lf 3288703017) (lf 3288703017)) (node (lf 44535523106831) (lf 7379535397975390371892) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990867) (lf 1157533969039278148) (lf 1990867) (lf 1990867))) (node (node (lf 1237015) (lf 927831143637172248) (lf 1098969576328478758) (lf 1237015)) (node (lf 3825655833) (lf 6420241640352802766872) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610195) (lf 1117024657439916144) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329366077) (lf 8559982879317617229832) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 918841537642201128) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 7895918118056491204636) (lf 12819325111) (lf 12819325111)) (node (lf 12765570287955625000986) (lf 909805195020738574) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3391773) (lf 747674506776330252) (lf 3391773) (lf 3391773))) (node (node (lf 95668787273890) (lf 1080963977066709046) (lf 95668787273890) (lf 95668787273890)) (node (lf 57730333745223) (lf 7379535385880762466334) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 2105386) (lf 1908841) (lf 1908841)) (node (lf 3195211) (lf 1062940778772611092) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 106505) (lf 3424597) (lf 115458787917846) (lf 106505)) (node (lf 1044931881915957384) (lf 963880284506996808) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1044949476249747592) (lf 8855419026968287068190) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7181262891) (lf 15570313320) (lf 7181262891) (lf 7181262891))) (node (node (lf 113810124972175) (lf 3506559) (lf 16509747242) (lf 113810124972175)) (node (lf 1482805) (lf 6346382606463792283672) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 1116992771602710582) (lf 14966972559) (lf 14966972559)) (node (lf 1135041812513849524) (lf 1157559257941311558) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963870386017198226) (lf 900809546141335580) (lf 7748542329347709157414) (lf 963870386017198226)) (node (lf 33539064487979) (lf 7896017195049270280216) (lf 33539064487979) (lf 33539064487979)) (node (lf 48934106587159) (lf 891801246032773128) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056881) (lf 9002758780282980319240) (lf 1056881) (lf 1056881))) (node (node (lf 52228882915351) (lf 954857689941966892) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 7896026204447548293148) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 141301337702420) (lf 8389369885) (lf 8389369885)) (node (lf 3195179) (lf 675618012786769934) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110511187435657) (lf 3539297) (lf 1107967979624415254) (lf 110511187435657)) (node (lf 130304007577741) (lf 1080977171206242382) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 6862999537914772619308) (lf 1679437) (lf 1679437)) (node (lf 131957301805228) (lf 1062940778772611105) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 82208726765350394861289480) (lf 918841536031588368) (lf 111063962566726) (lf 82208726765350394861289480)) (node (lf 31339772698647) (lf 6641539518842936737816) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027448465) (lf 1135009369135480890) (lf 14027448465) (lf 14027448465)) (node (lf 136356019486902) (lf 1157559260223012968) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 32437673631771) (lf 810737553727979550) (lf 135247849472042) (lf 32437673631771)) (node (lf 8389107771) (lf 9297996766251510611992) (lf 8389107771) (lf 8389107771)) (node (lf 135804116164807) (lf 693631310643806220) (lf 135804116164807) (lf 135804116164807)) (node (lf 3383707) (lf 747674506507747340) (lf 3383707) (lf 3383707))) (node (node (lf 122606218076303) (lf 1116988376039227438) (lf 122606218076303) (lf 122606218076303)) (node (lf 1728707) (lf 8043708243428550230044) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 1157536164975558678) (lf 14967038111) (lf 14967038111)) (node (lf 3326259) (lf 9076689875064563744782) (lf 3326259) (lf 3326259)))) (node (node (node (lf 3020038157) (lf 3441009) (lf 108861986488346) (lf 3020038157)) (node (lf 11879702695) (lf 138549404876924) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323589) (lf 954857687458938924) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177961) (lf 141303753916458) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161207443) (lf 783715955561054232) (lf 134155988795496) (lf 14161207443)) (node (lf 135802505322663) (lf 6715371531134182948888) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410819158163) (lf 981901275455766612) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153058410315186360) (lf 9126969352) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 102815008776339) (lf 89620801896478) (lf 1044943972181000242) (lf 102815008776339)) (node (lf 16980091037) (lf 981868290106933272) (lf 16980091037) (lf 16980091037)) (node (lf 5973385289) (lf 675618011645919246) (lf 5973385289) (lf 5973385289)) (node (lf 3375385) (lf 9076491715581447454732) (lf 3375385) (lf 3375385))) (node (node (lf 1319069) (lf 1135006073083625524) (lf 1319069) (lf 1319069)) (node (lf 179226167279687) (lf 774706005782396958) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 1157540563290570778) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178821) (lf 13556596756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 918828891648401546) (lf 3506553) (lf 107763280150566) (lf 918828891648401546)) (node (lf 7583703081) (lf 8043492064049366286352) (lf 7583703081) (lf 7583703081)) (node (lf 12322848423588720623630) (lf 9150539922645040398388) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 66528305913909) (lf 1044942876494856260) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447049751) (lf 963877532842246168) (lf 909818389160411174) (lf 47832447049751)) (node (lf 8120639541) (lf 774702707247513624) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158341) (lf 141300398063649) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025498287898684) (lf 107761266884616) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 33537051025421) (lf 963862690173468712) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292319) (lf 9297870667660967264284) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 141297310679060) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359007) (lf 8560036924712169029644) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174537) (lf 107214598553654) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 8043618172535514284062) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 13153894433) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342667) (lf 115454224187412) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 565261) (lf 3359067) (lf 135249997512726) (lf 565261)) (node (lf 32438747504683) (lf 1135017068199903304) (lf 32438747504683) (lf 32438747504683)) (node (lf 1486237360290627659) (lf 1080950780444147742) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129722466349) (lf 16375513121) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908618) (lf 734172510832263184) (lf 14093533234) (lf 783713206245908618)) (node (lf 11363716799950966136882) (lf 6862891440528599253016) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465225) (lf 8043681238323460374586) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511223) (lf 1157552661139882058) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 13745439023113) (lf 963859940924637212) (lf 9076707902657212792870) (lf 13745439023113)) (node (lf 34638576115739) (lf 6863008534118911098904) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641470487) (lf 1157540562082611208) (lf 52232641470487) (lf 52232641470487)) (node (lf 3187075) (lf 1044909887320375304) (lf 3187075) (lf 3187075))) (node (node (lf 34636696838159) (lf 1135001675037114412) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548449) (lf 7527109337371195686940) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 134151224066068) (lf 8523604059) (lf 8523604059)) (node (lf 3326251) (lf 9529868302) (lf 3326251) (lf 3326251)))) (node (node (node (lf 109961364504713) (lf 3260771) (lf 945838390623223830) (lf 109961364504713)) (node (lf 129754184654988) (lf 1117009266760155220) (lf 129754184654988) (lf 129754184654988)) (node (lf 59928551710789) (lf 819749698637578284) (lf 59928551710789) (lf 59928551710789)) (node (lf 1966286) (lf 10804936746) (lf 1966286) (lf 1966286))) (node (node (lf 79724190736521) (lf 1080953530431176720) (lf 134153707094086) (lf 79724190736521)) (node (lf 65425170161715) (lf 7526983234382605828120) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948553) (lf 9298239987019668127816) (lf 16174948553) (lf 16174948553)) (node (lf 66528440295513) (lf 1108019659557224564) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1270046982769180699) (lf 878304192522305566) (lf 945864778902454314) (lf 1270046982769180699)) (node (lf 4094009373) (lf 8043681219631762702360) (lf 4094009373) (lf 4094009373)) (node (lf 122609976533143) (lf 141296639754252) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293455) (lf 891789696731086860) (lf 3293455) (lf 3293455))) (node (node (lf 122608365592719) (lf 837768497676632116) (lf 122608365592719) (lf 122608365592719)) (node (lf 5704851525) (lf 9150566931048665137180) (lf 5704851525) (lf 5704851525)) (node (lf 778329) (lf 1157560354231730198) (lf 778329) (lf 778329)) (node (lf 3522871) (lf 82466190835732) (lf 3522871) (lf 3522871)))) (node (node (node (lf 42334217805837) (lf 3539313) (lf 129752707727386) (lf 42334217805837)) (node (lf 11745419407) (lf 6198790635077291409424) (lf 11745419407) (lf 11745419407)) (node (lf 1062963875027697860) (lf 9298140892434703007788) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175145137) (lf 141300800766002) (lf 16175145137) (lf 16175145137))) (node (node (lf 29139004497941) (lf 819744752580083736) (lf 135256305746036) (lf 29139004497941)) (node (lf 1107989974287311014) (lf 7600815246673852039192) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 133605361344659) (lf 9150666042126304673878) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980336827) (lf 882780298318872584) (lf 16980336827) (lf 16980336827))) (node (node (lf 120409073901723) (lf 878300894658461736) (lf 1062977062656868402) (lf 120409073901723)) (node (lf 4228341791) (lf 6198817663272125448220) (lf 4228341791) (lf 4228341791)) (node (lf 5973286937) (lf 10805690382) (lf 5973286937) (lf 5973286937)) (node (lf 3490073) (lf 107761535320076) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 900819991971561526) (lf 1368103) (lf 1368103)) (node (lf 113263121064130) (lf 9297942726354516951070) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105553) (lf 1157560354500165658) (lf 2105553) (lf 2105553)) (node (lf 3260743) (lf 16375513108) (lf 3260743) (lf 3260743)))) (node (node (node (lf 25840603766799) (lf 3375485) (lf 127554489745446) (lf 25840603766799)) (node (lf 11879702673) (lf 8855211853688846254096) (lf 11879702673) (lf 11879702673)) (node (lf 14027448519) (lf 8043618185729653817398) (lf 14027448519) (lf 14027448519)) (node (lf 1675405039931916340) (lf 1098986069003108385) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1252047979033116695) (lf 1116982327987077144) (lf 7305793449980110340134) (lf 1252047979033116695)) (node (lf 12416639157) (lf 7379481339386699038744) (lf 12416639157) (lf 12416639157)) (node (lf 64327135043605) (lf 134151224172660) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980484285) (lf 127552476479496) (lf 16980484285) (lf 16980484285))) (node (node (lf 85837127537679366701088780) (lf 1134999476013858856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1056831) (lf 6862963500321660567580) (lf 1056831) (lf 1056831)) (node (lf 14698569883) (lf 1318932) (lf 14698569883) (lf 14698569883)) (node (lf 3490079) (lf 945832893065019404) (lf 3490079) (lf 3490079))) (node (node (lf 10920940896786848227366) (lf 927843788759089210) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128106595147973) (lf 837756400565698590) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598065704) (lf 13288128545) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359055) (lf 107756703334420) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1677860873) (lf 3539291) (lf 7305658333195195957270) (lf 1677860873)) (node (lf 1342130966160048171) (lf 954875282128011340) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 120410416455883) (lf 819747499614322728) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429734148749316948012) (lf 16510099574) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 927837191354310794) (lf 774708755769425936) (lf 16509747250) (lf 927837191354310794)) (node (lf 134153036562613) (lf 7822122132363240767512) (lf 134153036562613) (lf 134153036562613)) (node (lf 7583965261) (lf 9298077849736501100602) (lf 7583965261) (lf 7583965261)) (node (lf 1684415537923153974) (lf 1157560357721391178) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 84628054252200188107194376) (lf 1116982328255512604) (lf 9076743931454231822374) (lf 84628054252200188107194376)) (node (lf 11584834534455803985946) (lf 9150404799263056248856) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 65427317907527) (lf 1098966828892192776) (lf 65427317907527) (lf 65427317907527)) (node (lf 3318163) (lf 8560199052099731406856) (lf 3318163) (lf 3318163))) (node (node (lf 86441664234464075638292494) (lf 837765199141748782) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105529) (lf 9150422815860589019164) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 141303753916436) (lf 6376054815) (lf 6376054815)) (node (lf 3522861) (lf 115458251046926) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9597722763) (lf 3211625) (lf 8560181045397803286550) (lf 9597722763)) (node (lf 1433647) (lf 1117010366271782998) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 900814491930394668) (lf 59928551710733) (lf 59928551710733)) (node (lf 1687726) (lf 141300532297770) (lf 1687726) (lf 1687726))) (node (node (lf 114910844559503) (lf 734172511369134104) (lf 129755928952906) (lf 114910844559503)) (node (lf 34638307581975) (lf 8043492068447412797464) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033618231379) (lf 9298140910026889052236) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445145505848) (lf 6124949611188743929864) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87421711769739) (lf 927831144039825438) (lf 1108000964973576234) (lf 87421711769739)) (node (lf 12685107373) (lf 900803496814116888) (lf 12685107373) (lf 12685107373)) (node (lf 999917328870719638) (lf 1157533965281181708) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3457297) (lf 1062926485121302540) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627843104910) (lf 918841538447507508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 954875284611965122) (lf 1134992876461064220) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 761937) (lf 17248239642) (lf 761937) (lf 761937)) (node (lf 3350935) (lf 10334978068) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112710479093899) (lf 3252619) (lf 7748380193164053757978) (lf 112710479093899)) (node (lf 3288719405) (lf 9297843639466133225488) (lf 3288719405) (lf 3288719405)) (node (lf 1062963875027648652) (lf 8043618181331607306286) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007283) (lf 141303619682354) (lf 2007283) (lf 2007283))) (node (node (lf 46732801155093) (lf 900809545872900120) (lf 909818389160345638) (lf 46732801155093)) (node (lf 1107989974220062870) (lf 8855193843688383250456) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8929206032956583854226) (lf 9298239996915272777818) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 138554707230906) (lf 7305586267904576503816) (lf 138554707230906) (lf 138554707230906))) (node (node (lf 8043618172539944263826) (lf 878304193193394216) (lf 9076897070334237114436) (lf 8043618172539944263826)) (node (lf 8523341879) (lf 6862900449926877265948) (lf 8523341879) (lf 8523341879)) (node (lf 51133398212635) (lf 882783596853862414) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277083) (lf 127552744914956) (lf 3277083) (lf 3277083))) (node (node (lf 161631296618535) (lf 954863187500105782) (lf 161631296618535) (lf 161631296618535)) (node (lf 48933166964805) (lf 7379517371482252951582) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 17248337958) (lf 1990851) (lf 1990851)) (node (lf 3424585) (lf 882796790993436692) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1215997190170869775) (lf 3473789) (lf 409642) (lf 1215997190170869775)) (node (lf 16174686381) (lf 8043618164838932889616) (lf 16174686381) (lf 16174686381)) (node (lf 13893198023) (lf 927841587252805686) (lf 13893198023) (lf 13893198023)) (node (lf 139104664576181) (lf 909835981346619425) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985504407) (lf 734173611149213724) (lf 9002893904764476096550) (lf 100615985504407)) (node (lf 12416622761) (lf 8043564126041450856472) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 141296371138568) (lf 134704470319301) (lf 134704470319301)) (node (lf 1720445434923499582) (lf 747672307753074696) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 103914386186381) (lf 810742501865848876) (lf 103914386186381) (lf 103914386186381)) (node (lf 466993) (lf 9297933718055750565916) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 10804936724) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 945832893065084940) (lf 3309863) (lf 3309863))) (node (node (lf 128104984289447) (lf 1116994973108994106) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 8043699237328807100446) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 13556596769) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162451) (lf 84672461881366) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 1335443) (lf 3342675) (lf 107762206408726) (lf 1335443)) (node (lf 128105521160329) (lf 954873083104755784) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044949476249747652) (lf 954849990877544478) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117024664621220008) (lf 14093918290) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 96216999387275) (lf 3408255) (lf 15570108458) (lf 96216999387275)) (node (lf 168228903354419) (lf 1134986279391297552) (lf 168228903354419) (lf 168228903354419)) (node (lf 14966972615) (lf 9150666024534118629430) (lf 14966972615) (lf 14966972615)) (node (lf 1135043461982863572) (lf 1157552660871446598) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 118209782210711) (lf 810737553593761820) (lf 8707755006783841157158) (lf 118209782210711)) (node (lf 16711622809) (lf 7379508360984463310872) (lf 16711622809) (lf 16711622809)) (node (lf 16376307908) (lf 141296371318792) (lf 16376307908) (lf 16376307908)) (node (lf 1056895) (lf 7748380183268449107976) (lf 1056895) (lf 1056895))) (node (node (lf 1302559) (lf 900827139401121836) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 8043591149838238384156) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 141300532297748) (lf 6241820701) (lf 6241820701)) (node (lf 3506473) (lf 8707908114877520871436) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 882787994900447254) (lf 40134926016521)) (node (lf 59927477723179) (lf 1135019267223158860) (lf 59927477723179) (lf 59927477723179)) (node (lf 927853687049044106) (lf 9298275998224501112872) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 139104127393965) (lf 909818389160312865) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854089) (lf 900809545336029200) (lf 129755526299716) (lf 26939175854089)) (node (lf 1499191) (lf 6198817661073102192664) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 9298140900131284402234) (lf 14027448525) (lf 14027448525)) (node (lf 135805995245751) (lf 1157559258746617938) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 828750302635278472) (lf 878296495940796446) (lf 108856349179946) (lf 828750302635278472)) (node (lf 4094124085) (lf 7896044216647034552344) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631495) (lf 76974471151628) (lf 122609976631495) (lf 122609976631495)) (node (lf 3482023) (lf 639588114242846732) (lf 3482023) (lf 3482023))) (node (node (lf 105014032031895) (lf 954858789453594670) (lf 105014032031895) (lf 105014032031895)) (node (lf 1614019) (lf 8043699236229295472668) (lf 1614019) (lf 1614019)) (node (lf 14967070927) (lf 1157532866440626198) (lf 14967070927) (lf 14967070927)) (node (lf 3227955) (lf 747675606824828942) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13624369291) (lf 3285391) (lf 10335109146) (lf 13624369291)) (node (lf 11142112670088899674126) (lf 131952335110256) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 130305886871749) (lf 9298077842039919706156) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161132188794928) (lf 141303082745898) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7674638256168252850312) (lf 878294296514854936) (lf 134154512400466) (lf 7674638256168252850312)) (node (lf 101717107859607) (lf 6346436649659320827928) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410953392339) (lf 1080977168723214414) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641238713) (lf 78074452492296) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102814874558603) (lf 1080953531370700830) (lf 1044942872669356082) (lf 102814874558603)) (node (lf 16980091061) (lf 9150548914451132366872) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 1157559254048997388) (lf 5973401673) (lf 5973401673)) (node (lf 3277079) (lf 7748326142271943819276) (lf 3277079) (lf 3277079))) (node (node (lf 270361) (lf 981883685752750132) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 6862963501421172195358) (lf 47834058006599) (lf 47834058006599)) (node (lf 729121) (lf 909811792090505242) (lf 729121) (lf 729121)) (node (lf 3506497) (lf 409620) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 9076743924857162055706) (lf 112711552966797)) (node (lf 3288702993) (lf 702640715162943504) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 7822257255745224917044) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 1157536168062566468) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 927848735823216664) (lf 1107976775717437478) (lf 30238650343447)) (node (lf 8120639543) (lf 7379472332187444281368) (lf 8120639543) (lf 8120639543)) (node (lf 48933972369429) (lf 1135039055949430896) (lf 48933972369429) (lf 48933972369429)) (node (lf 14020102025498824900700) (lf 91268592222216) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 15944730714125) (lf 927833893154439208) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 8043492070646436053020) (lf 12819325103) (lf 12819325103)) (node (lf 12765570287955624935450) (lf 1044913185855119374) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3440925) (lf 747674507313201164) (lf 3440925) (lf 3440925))) (node (node (lf 100066833784994) (lf 1116992774085738550) (lf 100066833784994) (lf 100066833784994)) (node (lf 57729259986953) (lf 7527109338470707314718) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 409633) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244363) (lf 1107976775717404692) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 172041) (lf 3359063) (lf 127553416003606) (lf 172041)) (node (lf 1044936279962468488) (lf 981894680869027912) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044949476249731208) (lf 9150566932148176764958) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 17248878696) (lf 1941613) (lf 1941613))) (node (node (lf 113811198713999) (lf 3539327) (lf 13153894450) (lf 113811198713999)) (node (lf 64325524299827) (lf 6420169582758764707864) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191291231262545068174) (lf 1135007170112225334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982617780) (lf 1157560357452955718) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 963870386419859607) (lf 918823944650850332) (lf 8560199068592405823526) (lf 963870386419859607)) (node (lf 33539064487963) (lf 8043591147639215128600) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426915254343) (lf 1157533965012746248) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105597) (lf 9076545756577952743432) (lf 2105597) (lf 2105597))) (node (node (lf 34636696870927) (lf 963864889196724268) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 8043600157037493141532) (lf 2105535) (lf 2105535)) (node (lf 1826911) (lf 141302814277652) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 84671925010446) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261177481) (lf 3162467) (lf 882787994900512790) (lf 110512261177481)) (node (lf 130304812884109) (lf 1135020366734786638) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921925) (lf 7822230229749414133804) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554371571884) (lf 1157554857747251238) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 82209907429036952849072140) (lf 927831143100301328) (lf 115462009143366) (lf 82209907429036952849072140)) (node (lf 65424767508519) (lf 6715326495137909162008) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432137) (lf 8855355999663247949896) (lf 14027432137) (lf 14027432137)) (node (lf 135805928128694) (lf 1157560359734657128) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 50029859676187) (lf 878300893987373086) (lf 891820483057057834) (lf 50029859676187)) (node (lf 4094074925) (lf 837753102030815256) (lf 4094074925) (lf 4094074925)) (node (lf 118211661586583) (lf 9395511308) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 76968632680460) (lf 3211535) (lf 3211535))) (node (node (lf 122608365592731) (lf 1135002774548742190) (lf 122608365592731) (lf 122608365592731)) (node (lf 1613893) (lf 8043735265026314502172) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 1157540563022135318) (lf 14966972575) (lf 14966972575)) (node (lf 3391797) (lf 9076743918260092289038) (lf 3391797) (lf 3391797)))) (node (node (node (lf 24740957921293) (lf 3457393) (lf 111061009776666) (lf 24740957921293)) (node (lf 11879702671) (lf 138551552360572) (lf 11879702671) (lf 11879702671)) (node (lf 114912724033677) (lf 8855401020266358947884) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177937) (lf 108856349179937) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161240211) (lf 878297595049787416) (lf 135255500439656) (lf 14161240211)) (node (lf 135802505322647) (lf 6862945483724127797272) (lf 135802505322647) (lf 135802505322647)) (node (lf 133604958691475) (lf 9298239993616737894484) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153058410180968632) (lf 747672307484491784) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 120407194820755) (lf 774711505823563816) (lf 1107994367903711282) (lf 120407194820755)) (node (lf 1564735) (lf 1080947481909264408) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 1157507577135939598) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 91268860657676) (lf 3408153) (lf 3408153))) (node (node (lf 1319065) (lf 98966986276916) (lf 1319065) (lf 1319065)) (node (lf 179226167328839) (lf 6862972508620426952734) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827025) (lf 1157552657918656538) (lf 1827025) (lf 1827025)) (node (lf 3162439) (lf 14093533204) (lf 3162439) (lf 3162439)))) (node (node (node (lf 918828892453707914) (lf 3539321) (lf 108862791794726) (lf 918828892453707914)) (node (lf 7583703057) (lf 711647914417700880) (lf 7583703057) (lf 7583703057)) (node (lf 12322848423588720590862) (lf 8855419039062914973748) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727329169461) (lf 1157552660737228868) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252030385236410391) (lf 981874339165716504) (lf 945847186716246054) (lf 1252030385236410391)) (node (lf 3825541145) (lf 6641611576436974796824) (lf 3825541145) (lf 3825541145)) (node (lf 46734814781461) (lf 141300800765985) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792886373586534460) (lf 108860778528776) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237069837) (lf 981877088682983464) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 711654511487467548) (lf 12819226783) (lf 12819226783)) (node (lf 14967070923) (lf 88521021014036) (lf 14967070923) (lf 14967070923)) (node (lf 3408159) (lf 8707610877302113878028) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241161) (lf 900822190994817082) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 8855274911780210950174) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361844068098120) (lf 13154656324) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391821) (lf 129749620178964) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 565269) (lf 3391835) (lf 747680004334469142) (lf 565269)) (node (lf 58827026571307) (lf 109962102554696) (lf 58827026571307) (lf 58827026571307)) (node (lf 1486246156383649867) (lf 1134993975972691998) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 68726792233005) (lf 16375881844) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764490) (lf 734173610343907344) (lf 15570108466) (lf 927828394321764490)) (node (lf 93091568025198314593337364) (lf 7379400274593406222360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965263) (lf 9150485882748046737466) (lf 7583965263) (lf 7583965263)) (node (lf 66528440148023) (lf 1062960569982205985) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84626873552489231146975240) (lf 981874339434151964) (lf 8560235097389424853030) (lf 84626873552489231146975240)) (node (lf 32439015923739) (lf 7379517368183718068248) (lf 32439015923739) (lf 32439015923739)) (node (lf 65426781003847) (lf 1044923633363648520) (lf 65426781003847) (lf 65426781003847)) (node (lf 3219847) (lf 1107960283043086344) (lf 3219847) (lf 3219847))) (node (node (lf 52228882882575) (lf 94568939765804) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105533) (lf 7822257242551085383708) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 141303619682324) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 107761669537806) (lf 3391789) (lf 3391789)))) (node (node (node (lf 109962438246537) (lf 3309923) (lf 1062931982679687190) (lf 109962438246537)) (node (lf 1062952877965025420) (lf 1117009268907638868) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 42336231399437) (lf 7527109346167288709164) (lf 42336231399437) (lf 42336231399437)) (node (lf 1966254) (lf 17247387690) (lf 1966254) (lf 1966254))) (node (node (lf 114908697059469) (lf 1116982327450206224) (lf 135253218738246) (lf 114908697059469)) (node (lf 30239992635415) (lf 7600770210677578252312) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 1080973870188331080) (lf 14027399313) (lf 14027399313)) (node (lf 66528440295481) (lf 1157560360539963508) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1270064576834273307) (lf 900809546275553310) (lf 1107994367903711274) (lf 1270064576834273307)) (node (lf 8389107757) (lf 8855337958876459368472) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068439) (lf 141296639819788) (lf 135804653068439) (lf 135804653068439)) (node (lf 3375377) (lf 909804095509004300) (lf 3375377) (lf 3375377))) (node (node (lf 7010483411371519295630) (lf 900818892459933748) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5704884293) (lf 9298140883638609985564) (lf 5704884293) (lf 5704884293)) (node (lf 778321) (lf 10335035418) (lf 778321) (lf 778321)) (node (lf 3359035) (lf 891795194289242132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 86321394720907) (lf 3178869) (lf 134150754304026) (lf 86321394720907)) (node (lf 12819226767) (lf 6346364587667236257808) (lf 12819226767) (lf 12819226767)) (node (lf 936861435992506508) (lf 9298239971626505338924) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16174948529) (lf 141301337702450) (lf 16174948529) (lf 16174948529))) (node (node (lf 46731190542357) (lf 878301993096364056) (lf 91262820892710) (lf 46731190542357)) (node (lf 1107989974287310998) (lf 7822176175558769311768) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206034056162730178) (lf 1080981566769725526) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16913416410) (lf 891787497707831304) (lf 16913416410) (lf 16913416410))) (node (node (lf 120409073868947) (lf 819747502097350696) (lf 1108019656671526962) (lf 120409073868947)) (node (lf 8523341883) (lf 6346391615862070296604) (lf 8523341883) (lf 8523341883)) (node (lf 8120901657) (lf 9530515470) (lf 8120901657) (lf 8120901657)) (node (lf 3522841) (lf 108861046964236) (lf 3522841) (lf 3522841))) (node (node (lf 30239724216359) (lf 900827140072210486) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661167575234) (lf 7822230222052832739358) (lf 117661167575234) (lf 117661167575234)) (node (lf 1712289) (lf 11140382753) (lf 1712289) (lf 1712289)) (node (lf 3293511) (lf 16509747220) (lf 3293511) (lf 3293511)))) (node (node (node (lf 43432789811215) (lf 3391869) (lf 129753513033766) (lf 43432789811215)) (node (lf 16174686383) (lf 774698309201002512) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 7896107283534492270646) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407238955171892) (lf 1098986072023400516) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 87421443301523) (lf 1134996726496591896) (lf 7453367402570055188518) (lf 87421443301523)) (node (lf 12416639145) (lf 7600842268271616311320) (lf 12416639145) (lf 12416639145)) (node (lf 102762089264516544363790356) (lf 141303753916449) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664527037) (lf 129751499767816) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 92369916510248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499769) (lf 7527046286976412385308) (lf 499769) (lf 499769)) (node (lf 14698504347) (lf 2105364) (lf 14698504347) (lf 14698504347)) (node (lf 3522847) (lf 1044912086343565324) (lf 3522847) (lf 3522847))) (node (node (lf 89464347826477860678582280) (lf 963872585778118714) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 110514274869385) (lf 7896107270340352737310) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 13288874054) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408207) (lf 111055640870932) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 2751602697) (lf 3318163) (lf 7748380190965030502422) (lf 2751602697)) (node (lf 1342130966965354539) (lf 963882481382768716) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 113813212455051) (lf 8043618178033072422952) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788191944845393964) (lf 91270269976614) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1187857) (lf 783715955024183312) (lf 108864805060676) (lf 1187857)) (node (lf 134153036562613) (lf 7895909108658213191704) (lf 134153036562613) (lf 134153036562613)) (node (lf 5436448785) (lf 8043708259921224646714) (lf 5436448785) (lf 5436448785)) (node (lf 1684412239320891446) (lf 1157552661676752978) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 101715094462601) (lf 1134996726765027356) (lf 8707908129171172032550) (lf 101715094462601)) (node (lf 12685107355) (lf 9297978751853001097240) (lf 12685107355) (lf 12685107355)) (node (lf 65427317907479) (lf 1157559253780561928) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 9002920909869565952008) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550798358) (lf 900815593925050414) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 9297996768450533867548) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 17248206870) (lf 8523604047) (lf 8523604047)) (node (lf 3359023) (lf 127552879132686) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403029131) (lf 3309929) (lf 9076689879462610255894) (lf 10403029131)) (node (lf 26941189349415) (lf 1135024764781297750) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 7896125292435443646508) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 141300800765994) (lf 1974385) (lf 1974385))) (node (node (lf 97316510998665) (lf 878287699444989976) (lf 134153975529546) (lf 97316510998665)) (node (lf 65425170161703) (lf 8855148807692109463576) (lf 65425170161703) (lf 65425170161703)) (node (lf 1522266157846528083) (lf 9150666036628746534988) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 113643749955257345633878072) (lf 630578717978099720) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 102815008792731) (lf 954852741804097566) (lf 1108019656671526954) (lf 102815008792731)) (node (lf 12685107357) (lf 8043708241229526974488) (lf 12685107357) (lf 12685107357)) (node (lf 1108007568553951382) (lf 945844441829752844) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3490065) (lf 82472767504396) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627843072142) (lf 927840490224205876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 112163609419970) (lf 6641584558137745408030) (lf 112163609419970) (lf 112163609419970)) (node (lf 1056861) (lf 747686059164614682) (lf 1056861) (lf 1056861)) (node (lf 3375425) (lf 747682203089190932) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112711552835723) (lf 3277175) (lf 8707610884998695272474) (lf 112711552835723)) (node (lf 3288719401) (lf 684626316653428752) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 1080959576537169966) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 135247849472033) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704491029) (lf 900827138058944536) (lf 945847186716180518) (lf 5704491029)) (node (lf 1515577) (lf 9150341748868272947224) (lf 1515577) (lf 1515577)) (node (lf 8929206034056095482002) (lf 1080983765792981082) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16242131130) (lf 9076473698983914684424) (lf 16242131130) (lf 16242131130))) (node (node (lf 8043618172539944263818) (lf 900812295390167080) (lf 9076743949046417866822) (lf 8043618172539944263818)) (node (lf 4228243487) (lf 7379409283991684235292) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905995) (lf 882794047180668942) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 129751768203276) (lf 3293467) (lf 3293467))) (node (node (lf 161631833489447) (lf 963870386754863158) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259987013) (lf 8043600158137004769310) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 344097) (lf 1990819) (lf 1990819)) (node (lf 3457353) (lf 891803990382395412) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1216014782356914191) (lf 3506557) (lf 13153894442) (lf 1216014782356914191)) (node (lf 11879653521) (lf 954842294296150032) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 954863185017077814) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028053) (lf 1157536168196784198) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118208171548823) (lf 878288799225069596) (lf 9076680881059448520742) (lf 118208171548823)) (node (lf 12416622745) (lf 9150368770466037219352) (lf 12416622745) (lf 12416622745)) (node (lf 134154714497220) (lf 725164211529007112) (lf 134154714497220) (lf 134154714497220)) (node (lf 14093889002893308837950) (lf 747672308289945608) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 87971467575436) (lf 878300894926897196) (lf 87971467575436) (lf 87971467575436)) (node (lf 466977) (lf 774704906270769180) (lf 466977) (lf 466977)) (node (lf 8389369947) (lf 8657453076) (lf 8389369947) (lf 8389369947)) (node (lf 3326247) (lf 1062926485121548300) (lf 3326247) (lf 3326247))) (node (node (lf 101716168335497) (lf 102265521160250) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 8855355976573503766558) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355549880520) (lf 13557309514) (lf 136355549880520) (lf 136355549880520)) (node (lf 3195219) (lf 9076491721079005593622) (lf 3195219) (lf 3195219)))))))
set_option maxRecDepth 524288 in
private def p36103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c00e812b03b248dc0728073039606dc0dc836f070e16bc0c09246a4a32bd403c8b30a4871a5434c8b4685270c9c1708285070a490c149524f90f21eba926cb0300f22d12925caf100f22c62924caef00f22c22923ca8f00f22a6a922c299070a490e3d788790f81490609c88010eb721743ad523f85da1e2a090c0e5024148f62fe86cea47734cc69883a4a47309e41a18230a46f03940935235866248d2915c38b070e2efe11984531f912cfe0bd82990ece1ec643487b08da719842f141d9831204ac072801d003e029c0e48073001e00345df81d90312039400e80a7039201cc007800d003648dc1c68121167e0e1c7e38fc505360c5c5568ab106620d3c1b286d3155e2b0c170878a967f04ac9158131167d48de09580e5245e049c7e3866105ae3f5c15d8aae97830d0c14e4bbf87120e44917832317862efc55382fd05ee2ab455782851f8d2efe19582df05fe0c0c17c8bbf178248d614283512413482414941d983b2003c0088fc91f86074c9095233868648c613c83a4967f0e3403981b906de16a42d7812715fa01e459f522f839606da916c4af0776103a915c38d00e606e41b4836f0b5e049c914cb2500f22bca5e1cbc306062ac2913c467079548963b583850e521f1a570c12715c138d671b8e350749388670f8e210749488e1b28322a443049c555521f898a47b68f68742a43b1d743c8c8470f21486e306821c9fdf18343048feea433183410f519ba336087a90bc60b043d049e0e78126a42b182c85e5213874e178a908d1ed0ef1483e3f38800a3e3020c8c9cd7f0fa5452628c91f1079935fe42e87308a2b145428685cc908722143db43d387520f4a381c7070b3e1c0a407c7070e051e2e384858d070a05ec3e0874790f21d9238dc70d0c9216fe1c2884f10a21f120ecc1d90312007400f907d056e03bc3a3871b0ef6077a0ecc01f048a16fc0ec83110f151e5e00283d88e2b221440742bd910a1fd2156c8711085076600f801d031209140ec82b7001e00347988797026216fc00f801d031209140ec82bd055a0adc053800f001a072438a817b0eca1c8c3e08d7f07091c560b2809f0022162c2c687152292424c306821d233610628a4c04100d6112422591488f2f16fc00f82450f17464c10d47158c1608743c587151086187a2dfc01f003a062412281d9057a0ab415b80a70392003c00683350b7e05ec3b287230f820e140078d7e8b7f062400e801f048a076415682bd066a00340e480a70b7e0e143e087230f2e08ac305920da38e0772905c8310bb548263d787b10e461c943e08767070a16fc0bd41d983b203bc903c77b240b211c3a34d879b0e0f2a3ebc81f0fad480e1228220a3ff1c4c38891fea3fb1a2428147958fb2088438fc71f0f2947de30691e98836479e8cd8220a37746341e551b98e3e1dfa741c77f0fa30f3c38bc71f0fb1181e0ea87130e221c3c2e886070cc21b5c36c91bb0c6a1aa43558559061615e422f8509054e11f48dc828b238a1e9474187170fa20f3a8dcce5723e639423acc7590e5f21cc39746078e26181c31a4eb788ce479a757d1b903c1181e1c7870f072e181c8f44e9f8e261c442ff860107b607ac1e581dd1b0f1f5c40f877c8c0f117c8fb81d5071e0e7416a87130e2215648fe83ab0ae611f420e8d870c0e3aa474f87170fa20f2c1ed8e7b0bfe3aba73dc3db07be0efc73d4e9f8e221c3c3ff84c309c20f0c73d84ed1d6e1c7632e86868c0f1c4c38782b90c0e1c5c3d2828b050e0c2c36c865d0c6e08f40f0877d0e3a1f5c1e785171d4e0a446c646078e261c443bc87d103be0f3c1e581eb0a2e0f6c90186071d3d361e7418e8f1b8a361c18b8e3c9b0f46cc3d387ab0e321c743ad8805026e130c06f8d86a3fb0e3c38785d1072e47f42bc52038e261c442f585ed190d48068f783cea3ff17ac2f68cd4a3ef1c3c1cb838f23ee395c8fec66523f70c8c36c51f79cc247e48f584bb0ba215648fb8578a3f31c4c31a51f788be11f472891f58a2e47ce1e791f1898a47be3e891ed90e61ffa8f5c70f072e0e3c8f4c3230db5479e30491788fcf21743f351e58a0631fa8f1c4ed239d47861d584490785477e389870f07420e5c02084490c5208cc03751dd82ce04da8edc2b90a2e47128ecc6410bdd475e335866923ab0a248e9d1c30985474640f8804a39b47342ed51cf8bb6130c8e6c8351007211c40151cb87ea17fa8e4c317234d471e2ed877910e620c28e2c4c50516470e402881f0f55470675b84ed1cf546fe43987a4a37b0ae48d3c5db234e0a2a8ddc711073a0e3c35486ab0a620b4a8dcc7790e2e1e9414551b781ba365a8dac2b71b6946ce15c828aa36320d42ed51afa34e176a8d6c609232945be8b787e6a3570a448d4c5db0512469e41a91a5908e1ea28d1d173043d4686306919f885a46528bcd179083546768cc841aa3371e4c8ccc81f0fd5465e21a8418a32b45e420c51938f1a1c5c3bc81dca2f345e43f35191854e07828c7c3cf231b45fc3f247cd90e21f32296c7110a5a1aa28c5c03d231302d404c51878586077a8c2c03d0015460e2ed83cf230320c48bfc8730fa145f62ed9171044145ee42e878ea2f31c648bbc8330bb545d630a861719b945ce2ed91718f1e45be42e8832a2db07843c6916b90e61de28b4c3a1071e459e0e98258a2cb128413685eb0c91) (ReplayFast.packedGroup 6 0x48ac924c279001e00349248d291a4a0e9419e924ba462057a924c4a904f2003c008801b00d648cc0af92438b4e1074247821307ea3f22919c00f246548a603c807724412cbe28a8b2d02ea06dc00e80a7001e003400d9229165e0d9c9398158965f0e2c941838f071a490c01f8d27165e3cc4918815c9e630d947988af1056e07a47965243871e0e340ad92312485491e2d385d8a4872cbc383924ca4532cb40ba800f001a48a2919c33d244948a69399228a463169c91a5229813e0564935833d04f248966bb8d750749482620e848ea37f0d9c1b5927495ef2adc03a8af6a2e31f041c24b3d8bb645c410e4b35890e1762597c38f07160d3c0e4924724920cc40b987650e461f041c282e105da492c93885fd0d9a0b341084b2d836e003c7de4af1955e01d4578451581ca006c093440b8cca136a0d7c3a7078105d60db80e50042007400f80a701520724039800f0022003400d81cb237e06bc16f8389245e06fc2c785a90b5a16bc0ba813f027604f42058ad115c62b6c56c8acf0e0e0d5c28a82fb05ea2b7c565869316570c9c92f4b13a4ba0e1228acae30e0e2b6427b8ad706ae2b3434c82930dfe2b2c44183010e5a2b7c3568ff9104215241dd85cd0afa2b4a205c3990712072403982fd05ee0c1493a8b2b081614548b3800a8a2b173c1d383a90811102e0e4924924960a4c914417581ca01cc0e58389037e16b42d4858f039205d4072807303960e240df85af0b5a173c91782df03920bf417b83051656102c28a88df11ba49d40a681510015145617b83050d5a2cac17e8515029a2c4c7eb924316361a4c58e4b1396262cbc1498b208a2b49cc1cc838904b2074c10092308817072492692472492492c198835d165a48220d7d1bf0396039400e801f00e614541b79233035e23144638ac900f22b542d781b9027604f400541afa46614541b7838f07160d3c8df81cb01ca008400e80a7015201cc00d9283035e16bc0dc813b027a05042058b3d166a17642ca870709562cdc38088830e5a212432485e50425102e254923f091e0eac21486370bf61964223840a835f48cc28a8387039648940d78180a44b00748df851506de003c1b6802124a2006c1c592330396039403981b9027604f491252818d5a3f5a912d24d24964a0c9409271244a1a547eb528383a60822912d2250d554a062fe821124fb074c0f452338a2a0e1c14d9232a4f317f41095271968201e457f52338a2a0dbc1b68369071e46fc010801d014e0724007800d246649d42d79270a4eb49f459e5271839648d291fc3a9001548d625485d8a46707249259229248e49243c5c2e1246914568df81cb01ca008400e801f014e01cc007800d003648bc0df85cf0ba216b42d78515027604f409f88150f1548c600583a9081920561a2829a8f171e2c46288c700151e2e40a870716561e2c59e481583922054928927b24ed20560e4878b102a09cc92492290526492c16b82d303a61aa4912c5dd001520561d2817d1e551e2e2fe8815081914560728073039606fc2d685a90b1e46fc0db801d003e02a40e4800f001a1e2c0baca8b15c62b6c56c87070b0214540ba478b801a003c072878b00e648bc0e581bf0ba248cc04f8b5196223caa596c1c9249a491c925817306ba0aa49124b11807e01a240ac3a924f11e2e0728073039606fc2d685a90b1e46fc0db8021003a007c05380a90392003c006801b102a2cac3c58acb15162b7c56d8ad906624a023c5c01d237e039403981cb037e006c006800f0152029c00f8021036e205459585ad0b5217442c7922f0392027c938927516221e2a595c7070e162d42588c0e500e6072c0df85ad05ae2a4633086a88f172c3c918832515220d2c3c5829316422c745498b1f06ae48fa3c5ca9516562c545978b2d05da0d743c54b0f800249aa548cb0f15222c3458892818b0205cc2a4926ca4ff1cac4165275801a003c04f807301ca48bc0e581bf0ba249c42d49274902b039403981cb037e16b42d4858f039249fc5658a8b15c62b6c56c833102e61c1c2c085158ec61d943968723102a208c28a8564a4ff01cc0e581bf0b5e16b42d485d10b9e48bc0e4809f24e249d4004927924a22cf493d927d8e0e49da93dc1e305a549e62fe83d9081949de58b8b0705262c8a93ac16124e700fc7955271839605449358279067a0e92935c0691e5546fe0e5926a98531c1c3858c288e8746fc3a1526f8e4a219a936c5cd0eca21e441144f78af613da0ecd22502e506de072801d00e604ac0c481d9036e0e241c8839b245e49b40c08a8889ef164427b429386a20a4a936c39b24d7039400d812285831c2c14c87af0e461f04432838505821aea27bc545097a173427b882324d321e440548298e5220a42e6523786ce48dc55852678b9a20843968883101d48de1a7836b155e2b143f9c707052506de0c4801d003604ac0ec9237036e2a240e687f3068a0602932c3370f351fce00d800d0022003c05480a7003e0074010812b0312076491b81b715662a9c5448aad24c20c941c98349069a2aa4561879b156a498c55c866f04261fcc7ea526387763f22930c1cd03011fce2fe868e8f37162430b822b08821e6c41587f2a4bf0e14407925d8f7e496e4428882a4b310742bc525790e61d0a92ac7050e1e1c445628ac315820d84929c33305da49163359244836f)) (q (ReplayFast.packedGroup 6 0x14561118b3c82a30da40a881bc89ef17e436742c185820cb41948b7c85832dd419b8b9e85271c2c2a485910b9905d61d483d882e712bc587415fa4da05ea090c4a9001648fc1d3840881530e3c2e881bc8043008400e801f014e0724007801b02ea05cc054812102be2a9c5688195032e01dc56a84a9118e23141ce81cd0bb216ac5718ad901da2b3417d82f515be2b2c349874509ee2b3a0afc121039201cc17e82f7060a057c56e8515032a065c03b829311be2ce438584f724ed0a4e56e830505ee0bf41c880e50dfe1cc457288ed16362c345a3870b05260b04593473195ba0c1417b82fd0722239c5848b1916821c2c14982c116491bfe56e830505ee0bf41c880ed11ae2c1458e8b210d261d141608b148a2b0c1417b82fd03922ab45578ac10e160a4c5e188c300e62b7427bc391058307340c081b7828e050c005415f85ee048428a8af115ee057c03a80ed15ea1cc457d415f82422acc28a8af705ee2bc4182839d22ce492c55d4121839a2cb2054c17302ea06dc010801d003e029c05481c9013e003c008800d0036057c0908aa715a201d40ca807715922b541608d7716a213dc1a284a9039a17640c081850b5600fc56c80ed159a0dac1d2827124c601b2160c0e515960b04382870f0e222b849298ade85832b445a882c109ef2b5c25486ff22ce2b6c27b8ad885832b4425481cd01ca17642d58ad901da2b341b582c1074a09c40e68fbd24c606143cdc03f00d90b06568832506920d345638ae10f36498c569415f82e605d40db80e50042007405381c9013e003c008800d003604841608ab300ea065403b8af516621fcc40a8713166e1c3c59d838f1a5235c46c2815f007e2b9c036861308a6364240ac34504e6237c0e683a506d62c5c0768b330b5607342ec84a7077e3f223f9c273039a2c1c8df87f3074a1c1438787111676494c59c47f3867e0d3459d8709177e49da160c173102a0b023d7c1cd028a060237fc1cd248d0b0600d8011001e02a4053801d02ea05cc09081c9058206540cb80770dfe09cc94180e511a61fcc55c8ae5177e1eba572c5ab07a22bcc1d6853c8f5f07343d78b1b168e1c2c1498b27067e0d9c1d286ad16961a546ce47af81da2c743d78ae516421ab43498d9c95cb07341d2836716422c5434987448f5f0bb43858325069a0e1458f87c10cd61c8c3d782988fe709cc0e68bbf16320b843f9927916821c2c1498b25067e0e943878ae516851fce1b38b450fe62c92469c273250603944698b0915e62c340768bbf16092bce2d583d10a7a150c577c6630bc52ae613992788dff01d40728d3b15de01d40cb819503921bfc57f870b05da1cc457d80ed15e22ae43878b0115cb0ccc9224ab985da1c2c58186930e8a2bcc921827924522b923a2c2ed0e162caa398d1670e331c4c31b46ff80ea065c0ca81cd03921c442fe923d22ce1b343338afb0d2248c457e8b030e0e13dc57c867f0dfe2c02160c01b0022003c05480a7003a05d40b9812101ca07245568ab9047a09cc91b927b155e0b0493c8ac0858305cc0e68175003a029c0e4800f0e160bb414992211562020c19f8731074a1c643878745158603c4199866b0a920b02910c2ed0e1607341498ab1067e0e943878ac515860d7434a833316261c0a55cc0e5039234ec9108aad24aa12a40e691671576492455c923315812ae62fe923d0d9a199c3489231158a2af4383859506c213dc55c867f15861bfe199857f0dfe1bac441888510e949268b38abb11822abc924924b95821a5c94052498bfa07a410752338bb20bb4385858f158a1a4c1b0923324862cac5585243839a0cfc1b283a4a4670d84176870b04f22aa4914c32f24bd459e25481cd0b561762090c1cd02412efe1b5927a8817102c2bc4b518e0e2b8a596c0e502452b761cc838922cd05ce0b981b7001e00440068fbd1e56027c01f8b1100d60e641c88bbe8a2b01e403b8aaa82e714540ba81b701ca007400f80a70392027c007800d0036049c5538075032a065c03b8ac91e56003c00d80e5024e3ef446388c502e62b2c5888343053e1e2e32e85e282e72a2c007800d066205cc3b1872d11062b741b3836b159e1e2c5664add962209c456a8a8b001e00349198acf0f162b3431982d715ba2b8c348870d0dfd2c3e1dd84088a2b05d40728021003a029c0e4809f001e003428a8b2d161e2acc03a8af51e56003c5888b51244a46fa5a8ca97001e00340af924924f62c1c591878b162d2c3e5878b51244b0e1c14d4b51961e0034007809f165a057c5a84d3ba4522bda0afc2791a7505760af800102b934ee1a192248cb31c4c25a86589a7334e469d83a49e6317442e983a49a4b198416b4b2f8776115a587cb2d0a2a05d400e80a70392003c0068b2f00023cc4587838d071e0d9c1b5924a961f3cc4006800f013e14545968b2f161e09e4000817501ca007405381c924f6490c6948d25074a0cf4925c15f249601dc918924ca48709e400e80a70392027c039800f0022003400d806b095e49240af924b00ee490c926ca9b16122c943c58b18a4972a245578ab10f162ab2924c279246548ae38986589e63006c006800f013e14545968b2f161e001c000817501ca0074039922915ee49241c6838f24563cc4925522b813e2cbc000806b00e603940ba8b2d0a2a006c0068011001e2c3c00e922915ee) (q (ReplayFast.packedGroup 6 0x1c4c0f485fe8fdf0e741cb829a8c8b1c4c6448711191a07a463c85e71c1d07a65598711191a1c4c644870f191e27b44058c7b0c2207a463f86691d620f0c73986870cbe3a842778d9083d31754322801b03d210342f28acd075e1c4c644880b18f612743878c8f0c2216243888c8d0e0a0e741cb8ad5009211043f787f10e461c9c425887d0c960de456786ee83d32b341d78ab30e2632243878c8f101631ec3088cf3093a1624322801b0e2232344f5870507420e741fa8eab0bd2307410881e915aa01242208ad30fde1c8c411884b0b9a2aec53c826f0c8d2aee2ea83a30742031c047808b15752b564058c7b0c8a006c2ea83a30742032456d8a78959b191400d85d508121c4c644870f191e202c63d861115660e8c1ce8d910252140459081151b620334297810c9017191400d87130e2217544058acd077618042074acd8e2632244058c1d0c8a006c3878c8f07460e74566861315aa30d2566c70f191e1c446468c7f0cd21c4c644880b183a17a45598eab15be3ac2405c64500362acc4f589ed0baa0e8c1ce839710162b342f2840f077631fc6c881291642035c08a8b911b62061402e818115a3032c0054acd90162acc5668eb11d562b4456fc64515661c4438785d10d0e196c32f8eb31d42004473983f51d1214ec28b8c8495a32acc4058645077600447394acd8e2232343878c8f0cce19a463f83bb0a0d202e322801b15661c4c644870f191e17543098af9186a2b4453c880b08ba103c02480670bca2e4456f8c7f15a62bcc5664ad38c8a006c3888c8d07460e742ab8ad2959b1c3c64783390b1a1c4c64484a504de07243888c8d0e0a0e8c5664adf8e1e323c19c858d0e263224252826f03921c446468705074619a42a78acd8d7e219443387230e4a1d9439d882502f202bc2e6812b032201cc0548be290171c4c644870f191e184c61a8af90c8a006c3888c8d0e0a0e8c1ce8397075e0eec63f86690a9e161456685e50d7e2194391880b09f604a459080d715c12b36322801b07420e7410946458e2232343898c8907420e7432285e50bd23074109871319121c4464686450bd230743878c8f0e0a2bc4018802f164229e40e384a5159a31ec3088adb009202cc39f872910a6191a56dc71319121c3c64786111566350c0288ae6959b1c4c6448711191a19142f48c1d005e29e40188b2115ee2bc45668adb15be30d40278ae7955e2e4256fcab307420e5c11d4adb8e1e323c559871319120e841cb8d430c2608ec61a4acd8e2632242528711191a155c0e3870f191e27ac4f6870507460e5c02480b30e721cec39e87230e4a1c9c3b288770ea21f14413811b159a2e44033805d030230d400580cf0c260cdc56f86e8959b03943878c8f0e0a17441d1838f0b1a0ce42e68179070a066409581bb17c519165598711191a1c4c644870f191e27ac4f685d50c8a184c3088c3518f62be457a8ae708aa1174020804900ca019c53c8b91039209bc2c68339159a1ce4391876502f205ec56d85010a923214265800a95f31c4464683a3073a0bcc57b8ad280bf017c0054af58e22323463f854f0e1e323c3348713191219143088c7b0c2630d4559870507420e5c35f88670e4a1cec57c8ad114f209bc57a4af98e22323463f854f0e1e323c33487050d7e219c392873b0e263224322861118f6184c61a8ab307420e5c5788af584762b36024806514f20724566464595661c44646871319121c3c64787051a362bc4322884d0e4a219c57b8af518fe19a42a786be95eb1c446468ab31a362bdc3898c8915e2191442687250f0a2bd42ab8b21006207e460e4af785e20bcc60e803116412bd65598d1b1d56100c3898c8915e21914426872510ce1c4464687050d7e2bce33385068c8b1c4c64487050c892bc6136826f183a00bc53c4ae795661c4c644870f191e0eec63d86111a36100c7554adb82562acc3888c8d0e2632243878c8f0e0a17541d183970a0e06043338b910d7e2b6c0b388670c2618443928c3518f61cec22e806514f209bc566c4a501652ace3888c8d0e261c3c3148acd1566153c2a98c7f18f20eec2804ae584de12943254ae386661bba559cacd0e261c3c314862b07460e5c56f8ab315c32e44033818495672acc3078711191a1c4c644870f191e1c141d1839d0b1a0ce43778adb10ee0df417882f30e463074590884b0252192c01884a118f12b7e3888c8d0e1e323c333866923c92b6e19c858d0d7e1bbc4328ad990f221da567c6670cd62b3a56acad114f2008c569c12916412b462ea83a3074201940644acf854a318a566c9eb13da2b1e33285e2956727ac4f68ab3158e197c2f14ac98776101a563c70f0e260e743158bc10e2232343878c8f18c619ac70c4ab38e2632243888c8d0bce31e43878ac70c522b2422983bb0e1e323c3888c8d18fe19a45594ac9873a0e5c1528ac895971cac3ab4ac98e2232343878c8f18c619ac75384ff1cf231fc2778d96958f2b2428087110e1e0e741cb8ac695931c4c387862919121c4464685e718f20e741cb83bb158f0a6c3474ac19b3a1acc6c74abb98fa16845f14ab98e8e2192559cd970026351a557c3a3072e0612553c0cf00151dfe332877e91a7010c0b148158e261c3c31447f3a38e07823bfc70f0dae15d430347178efe1c5c1e64745856e3aba398c52f02e91bfe06780430015) (ReplayFast.packedGroup 6 0x294396c0c5150903ee388871301f633921f6c7110e263394176870f19ce19ac38288650d761afc3a780f7169e0a3439683ed1b2d03ee07d80f919ae1a5c0f443ed8e1e1c4434783a3073a04a400d869110461f6c3898ce70b1a071467287050ba22bcc1d784fd1b1a2bec1dd8cb7162a00ac54284a30b9a0fb428983c50a76335a57dc713149220541df8051005a2a12396c0a91a5103de17681c50aae035408c40a98e1e1c4c673871119ca012407b8b4f038e155c17987ef18e22c0c57d8b030e2602a460a80f7169e071c5238a4907460e5c0c0812b007e06dc5e1800b195621d40a283550e5a337c3b68597033d2f0e387871319ce1c4467287ef18e219ac1998a4714921c1401f800b028a337c2bf86ea96071c3c3898ce70e2233943f78c710cd602a460a80f7169e0bcc2ab8049148e2924382839d071e039407480e719ae07a416b86910d4e1aec43287230eca30745dd8bc3007e002c0678689160530760e3858d01aa2c225e1c3a3072e0602560cac11b2d2cce0e38b32964b1c4438784fd0cbe1a1a590c0cb162f00fc0054751870a046c3e1860790d21d42108c5d507460e8404780c68153181c3898a4714920e741c7821101520b5c55cc103001502a63038713148e29240058713071e17441d1821101520b440dd812b0d221c4467280f7169e0bcc2ab81c700921c3c673870505ce033c5dd8b030b1a0ce4333817915721aea108c71301ee2d3c38882110d56196c3318b038e1e1c4c673871119ca0e741cb829f0a062c0a108c1e90c0e1c4c5238a490422002a57dcbbb0b1a03545848acf02312b9e3e183849017347c08a8d9684231c443898ce50ba20e8c1c782110d2e335c082853f019e06ea303c3a3007a2c82108c71301ee2d3c2e882110196033c6da853f184108462e883a3071e08440dd42e787460e5c09d818084231c443898ce501ee2d3c17985570e1e339c38283a3072e202c0c08667177607c635d858d067221943918ae681531c4c5238a490e22339417380a90016032c0f88c15020604140f48cd70d5a1a5c3038e3283e31c3c3898ce7072e0b9c5248a470152002c06583a303022eec19c80f7169e202c33380e50e2233941798557038e1c141d0839d071e2bec391874f0f82219408d86bf0d76006c2f2869104220b5461281e903e22c5a57dc70f0e26339c1cb82e71492291c054800b01960e8c0c08bbb0672163407b8b4f1016199c3828ae790ee1baa054c7130e1e0e8c1d0838f007a00fc60e82590152317c60a8075150a016c02c88150c622c147238bc31c5d202e387871319ce1c4467283a3073a0e5c06680cb053e140c0c08c7119a2202c3358d9685cf1c4c07b8b4f148e29241ce83971b3e2b9c60e800b15f60a7c38987110e1e17441ce838f05ce0b4c34381e901d6335c2658b250a7d2bee38987110e1e31c461a870f0e26339c3888ce50cd62bea61ac68905cf1c4c2e8839d071e196c32f82db0a7e0b9a610c0eb19ad2c0e6688b0318e1307601e803f0c0e356a573cd9f0e2603dc5a785d107460e741c78073037e2b9c60a4be3853631c25e1c71307420e3c039824504b2317a5c4c7130e2217fa573c0e705a607a2437c1c7023a02cc3dac75110d21cea173ccd701d607a207bcb7d15ce0394389870f19ce1c44672870501ee2e2407d80f9019a032c60a8bbb19ae07a435685490d2e0b9c1ad8dd51d523984097812d23ae1aec303886f058a1cac3da4ae780921c4c5238a4907460e5c1c7800b007a00fc57380a9177630545e18be30e1e1c4c67383390b1a071438281790ed61ca443f86ea8f6722143d94be3825a0c8c6554bc38e261c3c673871119ca0e741cb8667172319ac14f8c7097130e8c1cb8b7d01960602573c3a3072e2b9a5bec3a3073a0492210d26d02f1107e38985d507460e841cb845708420114023841f19be03140c180a9198e2a145dd8c1500ee04bc6a84b5185e61aec08e8b4b90da2d1e4158754968b01140054b438e26095431b4b418202049a58bc35b07092c2619c817a95c719ac57149ed961227b473283e71cdd2bee72e8e31073a0e3c6d982d315f52c563898b150bce2c5a58ac713162a32da59fcb3710412cee2e68b398ea221a441247278e4e1cf240ec72b10392cde442876c96670474567817a96631e94596c87310b52cae388870f0cb61aa435586890a120a9c1468b278982470c1434b1d8e222c72592c7110d552c8601f80a8963b14e43544b0993da0fac5844b0d9d123a8428b8eb2960b1c4c3878b05161a339a58cc0c915092c5e2f68c24962b17a46104b0f8e221c3c674869719b52c3630a8c5a960b1c4c5824b0987c23a1a583ce61236a38ca582c6110c2e3162580c7130e22175420485fe902b20543898cc10e1e3314580861314f23122581c66b236d2c0640a8e1295ff100c1df4afd8e261c44101860095f70adc0f44af9902a1c4c660870f198a0e5c1d0823b1892184c7094af78e561d0257ad1810bb52bce388870f0d121a3c32f850095e3071459f4ae7807e0602570c299249e1d3a56fc5d507460e8401780c895b71c4c3888600905f20bc2ed4ad58bb645bc20b4ad3819e140a567c76510f21d3a566c727109d2aee1ce83971567199c1524a7987420e5c11949ed9a1e342c1ef8d18909721443ef480b81ba035c5c446458e561e220f4c6450e22)))) (q (q (ReplayFast.packedGroup 6 0xbc600d88650e1e1c4467480a3074617541d085c30b7a129424e8a87198a0314017802d00ca018c0248c2b16a6316c5de82f1066a2ccc06b8ade8eaf13cc3aa80a30e1e1c141d185d50ba20e8420387570c92129424b849d150e332466280c50892123a3abc4f30eaa006c387871119d2213c42a88510f961e243ab8b53006230ac436c2f103f11d5e3a9886b19e23a1c387871119d21c142e882f30aae1af408d86910a420394542475581461c3c136826f185600bc54344f380362194387871119d2028c3828cb90942154c2798b5317123ab46c7875507e21f8441588530c9245941378c2b00562a1a3aac8650e1e0ebc27a8ade89e713cc072870f0e2233a465c85530146128400d8705038e0bcc08d87550eae20ac3e5886d0fc61afc1f883af10cf2194387871119d20e741cb82a50a0e1f7e639866d19a513ce3878b7d16a617441c783a3037e305c65c801b10ca38646cf8d59032e070c387871119d2154c05185e70942219438285d105e603a466d85430d221af4433886b10da21a4428882b104a1f7c3aa85cd07e2047427983af15bf141c6694abb90a62ace415873e954f09bc25280ae950b150c66d4a498e221aa2394c70f073a0e3c39448658e1e21943f78c7290ef0bc41798c2b00622d4a432c7110e1e0a3432e86888e530b5c3948c8e901b1634584876b0ddd202e0e985e28fb70ea41fb83be8e531c3c587872919b51f0632d8b2b09c21a1a3b5c87f0ecb20ac3b5472d8cb6178a395c3f700711ca60758db4815702ac5dc8ba102662dba082c105001502ae0558bf5025e32a2392c3a90bc51c8e1d4847f085518c6022843f86460dc61b8841c883f08f431d441d8e1e1b6a1b8c70f0ba215e433286d883371cac3bb40a98e261c3c40a8631160a02a207dc5bf0c9503de1fb8036815704c40968c1281530e841cb8d43046e02a4533805514ed02a6028805316fd028e38983a3072e02a405181851775029e1fb8034814702a438985d507460e841ce80a301ca03dc0648127150a2d3c053881500a233ec08a8d28814f1c443898ce5072e0e743878ce7014e2e440538713073a028c07280f7024e202c5a740a78baa02a4053845708b2183c388871319ca0e841ce80a301ca03dc0938b4f05e6155c1d180c9150a1c3c67383390b1a071438285d10cce2c9437788770e46208c43286bb0d2214fc66b851b0a3e350468a80ab0b9903de389801b01f633441b88b4f0e1e339c2c6833903361c44672855705e6034c0e280f68337028c07287130ba20e8c1ce838f025606ec60a812f0336337a07dc0a701460394387871319ce0ce42c6871119ca1c142e883a3073a0e3c334854f083a04ac0dd8c15025e337c2bc84bb0dd621ec392880d09f2035c07d441d8e221c4c672870f19ce028c07283390b1a0e8c1ce80fb0a9e071417980d701ef04745678176814f029c38980f70aee337a07bc0a7008e028c0728713148e29242e883a3071e03dc2c985970b22331c60a8cd7037e11fc553853c87db08c431540f7814e04ac1f680a301ca02a438983a3073a049469480f7169d0fb605180e50e260e8c1ce8397024a2d3c06a8be2814f028c07287130e1e17441d1839d071e06ec60a80a706e22d3c07381e9033b349436b40f78e221c4c67282f30aae1c3c67383390b1a071405487050baa0e8c1d081770eca1c8c3a78823023a173400d80ab1631029e05180e50e260e8c1ce80fb0e2603dc0538cd101ae35c207bc713071e174405180e5074606ec60a818d033a33441b88b4f01ae03da1b8c0a301ca2df20cec713014603941d1839d0337029c07dc125169d029e389838f0ba2028c07283a3037630545238a4901d2039c66b81e9098e029c29f40f78e1e1c4c67383390b1a0714054871119ca1c142ea83a3074219a42a786eb10ee21ec43f87230e4a1ca43a78823101a1dac2e684fb161210fc57c841d198e126424a8a85196e032456f802d003630945a782f10239029e35385e281471c3c3898ce7067216343888ce50e0a0e741cb80a30e4621dc053860f15c61bbc5598c70814f02a41d0839d072e0e3c91d80a70e2602a41cb83a1047631641148de4814f1c4c051872310ee1c3c67383390b1a1c44672870515c61bbc55d8c70814b37240658dac81471c4c05187ef18e1028e3e0876f0e9e1c3c3898ce706720714054871119ca1c142ea83a307420bb407b8b4f014a16d42a4855319ae32dc5be80ff020230540f4835b070a068c03980c5150a029c389839d06e209ac0518c25034600c460a80ff024d029e389871119ca02942a98cb70a92335c2da874f01ee2d3c17687c10ede1c3c6738339038a02a43828d2b01fe040460a81e906b60e140d1826b014e30940188cfa814b1c4c3888ce50e9e03dc5a782ed0e1e339c33588650e7207145238a490e0a0e8c1ce86bb0d7e0fb40708129024a334400d80fb001602940cd8a85083e0674059441f81521c4c24f84a315f232dc1dd841e833b02a438983a1072e099c1188c58833700ac0168b14814b0e8c1ce87130e2233943a780f7169e0fb409282ed0e1e339c335870510ca1aec3e0876f0672071405485d50742059c0528cd701fe040460a81e906b6066c1c2807301461cb2052c8230ede1c3c3898ce70b1a0714054871119ca1c142ea83a307421a5c0f480fd182a16742e6819d00e6) (ReplayFast.packedGroup 6 0x2f8e3878397071e1b6436b857506452f0e359869e977b1c3c2b986d697770f3c5d0c69f0faa217e423885e96a72d4c7264b9183d648325a9ce430a2e38f25a7c55909892c1e6c381e08fa31f443d6441f88be107a581cb031b422c1c15d8e22950f1c4c388870f150d2cfe3eb83ce9673032c0d281109633131422f9200962b0a9c8d34b0f8a2e2c268e684c496072c1c15c82c31b492bee8e381de95f30adc8d34af3834a027256fc45f08352b4e74181e095830ae43f948399072176a557c509079d2a1e6718c230bda32d2527ce2f1d660ae472d45158a2a18aa524c60d15a921de1228b3c90cb32f465d86131881213e2ed91810795207622986288fbf0094133804f10dd1e2633d85e28eef1c3413685eb0c951db625c8283018d1d5e25392088eab12bc2ec46498e1a19223a0c4b701891cfe38783010d021b2a0c2c1cd03091cf619c86ec8e53040417c81248d7f173c22c46318b5648d2279c3b109361102212c1c3092601ec2e68b3f03450e8e385854f0b990bc60cf8565103a1dda0c0c1c5066a013c0bd41738e12161433786ee82e30bcc2ab85cd1672046208ac041084902a61788171007a01cc3878a4d149e028c1d183970152006c05a800b150e05cc0e4826f094a02c45de8737030206dc1738145110a04ac6568c1719c21db41aa8597034102a6432839d072e1c3c054850719a61c4467488770e1e0e8c1ce812916a62194054850719a6293452783971a3e365c06b8115177a36cc590818085e31c3c557817317790a4e33086d882e702a4432870f073a0e5c2838cd31aee038442740a982e201cc38780a30e261c4438283a30baa0e841ce83970526179443382f1007a010c0228183177a071431880c9150e09bc25280a90c1e2b94429882b0e7e02c45538051198a13cc0948b53004a035c65c817319a502a62ea83a1072e08dc22c80a88c63100c2ff44f382e20bc401e8d2910ca365c3878043072e0e8c0c18bbd0526219c3888ce90baa0e841ce80c9025233f45438b5300460094028804f185632e46628c5b02e648e43ef42f18e1e293452782f10015133e38b81de85e313cc14988650e1e1c4467483a3073a0e5c1788d97080604a45a984cf158113ce149870f07460e741cb82f1080604a45a984cf19a6035c5de87890309133e4328503099e132c0668a490e510bc65c4829382e201cc432870f0e2233a405185d5073a0e5c178829319a6153c27985e70bd232e4615840d005e00c400d8755150e2d4c0e484a501620bcc39e88510ea6047406e884e89e71c3c1498cd30e2233a44328adf1d590a4e70784f305e205c403988650e1e1c446748a4d149e028c2ea85e70bd232e4615840d077600bc00d8755198a002c543849d039202c43a087cb105a140c26584cd19b633842be829289e70bc40b880730e1e1c4467480a3074617541cb803d0086060c5de81c515f2179c2f48cb918561034017801b0eaa00c45438b53094a0bcc2ab80b10e7a21443a9875702390bc6051870f0e2233a41788cb90bce21945268a4f15f20f040058ad301461c3c3888ce91972179c6e78e590e1e0e5c1c78af285e305c43878a4d149e0e5c1c783f705e2002c021863085e3219438783a3073a0e5c27980cb019e049435f829f0a060bc45a944f390ca1c3c1d1839d072e04a435f8181053e13cc5a94af99cb205c43878397071e010c57c4af39c8a0c8c5794af98646373c7228af3862e32b2433c7130e22472a0b8c17115e62bec1fe83f510ca1c3c1d1839d072e0a9409488670a0e31cc5a98af91b2d2bee579817110ca1c3c3888ce901460e841ce8397054a383c63985e91856084c1fb80311aee141c5a98af981ba334a579c70f0e2233a40518cb90bce2e247074adf873a0e5c43b4ac199a621de336884e8d7f21946cb870f0e2233a41ce839715820a7c639866d19a6140c296c6630a5905c6432870f074617541d0839d072e05c40638a870d7e04a40c28b53177a21dc6948cfd0142352a35fc70f149a293c1d185d1071e1afc56f8c1695b71124020806a8d7f1c3c56d8bbd0baa0e841d18171018e2a1c2e8839d02522d4c57986bf1a9601dc66491df091d1f8e2ab84a504de07242f3802501660fc43a087cb0fc52bce38783a3073a04a45a988650baa10242838cb919a6009406b8cfc95bf06fc59081bc95b705c42ea87890e1e0e841d180c7150e293452785d1073a0e5c1c7812919fa06045a98023164230ac0df8d6d0e32305c073927b191d1e26432870f149a293c1d1839d072e04a40c08b53007e002c0678503053e0bc666980dd18e505c6387871119d2293452780a3074617441cb838f00360bc42f385e9197230ac3aa8031005e2d4c54381c705e6155c2528789016621bc39f87410e7a20ac3e588510f8e20b43a9811b01ca06fc60b80e919b614f40b886bf03022a160678b168d7f2194387839d072e1afa43bc0d5109f0a9463941718e1e17441c783a301ca06fc60b8705072e348c0c28195032e2ef41c281710b991e2602480a30e1e1c4467482f10bce32e42f48c2b00622d4c6bb875790ca1c3c1d1839d072e061435fc2a509e72ef406a8c7285e31c3c3888ce909e621dc27987550eae100c178870f150a213c428886b0e2233a43828789185600c45a9855710ce1afa542c0a30e0a19223c4c1eb15b5170e06b85871665)) (q (ReplayFast.packedGroup 6 0x1d0e07180db050e1d0c079485d87522c8242dc563062e106c14587ad0fd9216663d863d0ab22b7a42bc5630989214623383ce908f1314422c5590dbd0bc60e182f082bf07140af41d9838a07623efc4a30fbd07c638481f082e3071c0b8480d838a203241ec33115e120ee3858b5090570bdc5df45c38aa2170a279c58309e51cf6384873c903f1c2c57144f78e2213da40dc2f724f51f2e388923c8d7b1c2c35e4179838a05e20bbc1c502ed05ee0e2817a8e031c1c38046fb8e0e1bea37ec7070df902b60e480ac8d771c2c35d46e98e121ba2059c1c9016502be0e480ae8c971c34325411d838e047208cc1c70231045e0e381168237071c08d46eb8e121baa377c7090ddd1b9e38486e68ddb1c2437646478e1a191a3cec7cb0f39204e415881a8fc320ac40947bd90561f823bac82b0ee91eb63de87ac8ec31ef43b0474b8f7a1d2a3afc81f0ebd1d2640f87488ff721443fd47f190a21fc23d0c8510f411e664288798902321a440847dd90d21f7240bc879102d1ee643c87b8906f211c42c475d908e1d72419c85d108920c6439883c905b21c442b482790e220ea2edc8370bb5173641685cc904b209c2e64823904a1732410c8230b991f1e41085cc870b1f1c1c247c58f8a0e12402c3a72309067e0e1819e8343070c0d040b1839202c20d1c1c303451dde25087768eaf169c3ab474183a21d0208ac3ab022905ce19981728fd7072455347c98e1a2b920a8c1cb02a11f0e2578b2e8193074406440c783a2031a1dfc3a7077d03160e880c482ff07340bf4183839a060a213c3ab084d06fe0e581be8377072c0dd43c3874e0f0a26dc3ad09b513661d684d889af0eb426b47bf8c1a10623cfc70d22c90ef61d383bc87af0ea41eb43d587520f5226ec3ad09b9137e1d684de88470eac211442b875610aa094c1cf0251048e0e78122824b073c09241e583a60792214c3ab08511be638786f88d9f1c4436741e783a6079a366c7110d991b2e38886ca8d931c4436441b9839606e20dec1cb03791db60e8876c8f230e9c57f4729839e1ca23c7c3850f861e1643487848ef30a2c3c8821e89cf1b8436e44638c3a105c1d1c63f08be18e2186c3850b9a49fc3e442499bb641d48398dd720d641dc2ed8831106e20cc439881f10ba216c3f588050f1e0924110821d06160c341898317044a41141d184c1098a15ec2ac855f0f3e0aec1559001070a1de43e48f910f9620b47e184e708c617323cfc69f0d661b7c32e9078874737746ec8ac08493176c41b881f100a1fac418887310b620f46eb8ddb18fa0ad41558c8d044a089c1c287bf0f9222143e588830f3e20b41248c89098213142bd855f0e021a6c1d1846388c610c420b4c8d8576400415582b50bb620cc42e88450f1e20dc40f88050fd620c4439885b107a375c6ed821f06160c3418b90450ef23e4412083850f7e1f2444287cb110620b44408c89098213142bd855f0e021a6c35983a30dd610c430f4c899bae376c28485130a2e142c34b906f075205d41eb845f07b6106c8ec855b0b991de63bc8b4f0fe931f611e85db106621744228837103e20146ee8dd9234e0c2c10a87b71583142428b906f075205d41eb848724691de6284851718e241ba00cc01921262b04122823d217242f47cd91bd0bb60c2c10a88371066207c42e8805108a1de43dbcc7d09891de6284851718e242b200cc019213242543bc8de71bd6176c41b8833103e21743f588050f1e08741108225044e1fcc15f82af070a1efc3e488850f961edc416831b0ac6131426184190a26142c2c184310b992ce61c2831b10861efa3bcc245048608fc11e90971f2a176c41b881f100a1de426285632092322415382c3200a2ce457985ab091614ea644c5db106621743c7883110e6216c6f58de70d421a7c35b86b31912197484d4c898ab2157c36f87010616220c10f8885044e32163df83848ef3142428b8c712121006600c877898bf0e143e587c88ef30ae486590c50ef21fca3d4c28b04421e463c887a88ef309147d0823d0572176c8de8831106e0c2c18b8873103e415442d87eb100a1de42ac87f52022146c34f86b30dbe19748684779898a106c28d845f15e6404200cc2b918be176c41888730ef200648de831720a2078418585db106621744228837103e1fac41888730ef208f410a8c7d048a3e74021823d0832106c21e845f1eb6077c0f791891de500662ed883110e61de415c91bd003231fe10a81e0906b00f405a806c803346f418582b90bb620d442387a9050e176c419885d0f1e087411e8845003231f62ac8c7b8db61b8430d8c798c7e18da639c8d318e30ea463848d3a01241343fac0cb034a234a1ecc3d920121c86579904c803309142ed8837103e20143f5883110e61de426284c30832106c2898517092610f421a846f0fea221439081df03de038c00c4c7189160f6262fc2b90bb646f44188835061a0c4c43988470ef21ea414381e1047e317c0ef4c6389162bca62fce091c1a0ba41c287c310d21e140fc8b01801e3f42579c04315e52bf657e8b0098b73a7428b8e9298b314648c14c49819a0b5a61ac56322f130ae8c6841a85271c3c1494c258e1e15dc611c6610dad30868bf87a4982f19bc66c4c158ab20c2c8e24c138e221aac35482a70a122b4a5c8cb91006d1cd640f873497eb38f472283df1c75) (q (ReplayFast.packedGroup 6 0x3aae0ba8ea788be122c6e78f9687b309246d083d91d4d38be441920a87b3089c1128e2f07b23aac59cd20b0bb645dc8bf916b23a245ec1e7885708be18f411e81e104420ae415f82af1bd6379c59c4eaba1220ae48488c7fa416469c8b58c7e9d4f09246d083d919a5220e8bf8859079d218644188609d0f49bc4444e2f87ea219c6d683d5197a16ac22f8475091638bc1229173044208741138e79a416176c397916b2332020c0f0841b06b60ae4161855f0636067c718c7750f7538be6aa85d887b30e9c28485170a16146c2898dad1c5e45cc71883bf085a0f62737c30b062e1b7c2b8904c87b3145c28d85092416176c8b59199082e1efc22f856307b2085472cd09105720782719c24503c138c66d68c738bb645dc8cc883318e538be2848dad0a2e100c70c8eee87b3480c1108f99047a0f62711d16d0439386628b800f1f9507b621c84311c1e07840ef824303da0c32707c2bf055e0c32639cdf51bf2087c10e83a30616091421c84311f321f1c15e846f083615642b18c729c1b1fec4124dad87ea0f5a6d0cdad1b4241bc706906d2416176c8bf91d109820ed41e64e0d9b4236b48378e0995ea19cc0d784e11a49372657a83cc9b4336b41248da107aa117c6e78dc920d9373e21a8ad49b9336841ea8db188be342e2ed919923a2105c2168d0b077936b6124851720de14241eb8da187fa0fd46cfcee71b2f00448364d8f85f2042a6c6c1cd0bb1092625d860f08221a4400c82489b0f0f6c27081ae9b0b412c00b8fbc9aef1a7c2f681de9ae30f6c68581ae9ab708a421e84e71ab3156420c4d51848a08726a5c69f0d362bc6383835d15e21c026a3c4c508260f3a30fc3e70799139e10f861f0616139a1e0cd0b078134ee261842d09c20f0a442c69f110a109615381eb03cd0ad618b828b0272088415a84249a531acc33a4cf1960a33c2692c8830bb5348e233918f082d347e1df83c307b6138468dc3cd1a3347bc2604d15857632aa687c1a50129342e27084c099fb49f40f281ab19f70bdc16b4cf38ac64652582c31f160933c632e86de99d3117c56a4ce7850e03742604cdf85220a1a63dc43d15a92c1619083a4908b0d340c246b78cea1ad641687a28ce70f6c1e64641851a1a2a231c3e107990fa628b851b20110aae155882f105a45dc8bd85db23a246649058b2d10621cbc8bf81d308c6215c4228b05044a089c3c4823d04aa088463d82a706a2079c0f588850d661ad435b864120ae3e3c8268bbf07d23ada320c6b70d6a079c0f582270452089433984c507d31c2c2af855b19be19042f983df07d237d418646418e16190266fd09f1bda3e5c186846707c60f22442c5f10c7e185444286348ce70e9c3394c7b86161a8434f83570d6613142af8c7a8f13079431e863709561e22582c46319a5216622f863c908b0aac2ed91d108c6215c417882d22ee20cc8bd919924162cb441881d310b22c1411e82210616337c67386b320ae19745df904b086a211420c4ce78d3e0a9c0f381eb0bea17c41ed8615110a0f5266fc229075219cc66f4ce5a11e338e00b8fc699bf0c2c2608cdf19c313b42788fc899bf13142ac84c10dbe197466dd0a909de3f52320c641061a070c0e4807d1aa531ee350869f108e1c1c38086b70cba223c70a8c5e8ce7074c5df86730196130463d909b09e23f1a63dcc7b0d6613c434f82bb1f6131ee8098fd505761d0a339c1d318fa31ec359869f054e079c7a981eb050a17c43098672960b079431e863708ea1e26140922a88c745dc419917b0bb64664905883103a6145c28d87892012118c1148f57160a08f41108cd7209a0c5c8484cd7819631f4668d09f002e3f2a582d20b1062176c8cc917722f620cc28b878908c6089c1128df51bf246c48d281d324fa079415381eb212231e414391a70d661adc18990b522e22efc927909f002e0a62231c1d3043a08f40f281eb18f21acc85a8bbf213e10d423147898a1245dc419917b0bb64664905883103a60ea41eb817507b6117c23a84870836105c25e88590446185430b85ef0be61acc34981eb160a07943198cd119ce1e2470b85d898f72efc58b8f6098f331e42f842ab8bb646648e882ab20a6158c42b841b0a12145c22f817521610aae84b81d30bb6474463d90b10a2e13142ad855f0ab213048d891a522ee20cc8cc8e0d1c12334c112822719ae429421a84e3082e117c2308ae510520ad4155838499af2efc86684f11fa1334e2ed917723a245ec419821f043a0c2c11e87b699930a9c93e4c7b83a6176c8e88cc704523f4463d84c109de13c48528bbf219931ee28d8c7a998f45dc419917b0bb6466442cc21f043a0c2c11e8858998b215c20d8cc18a12117c0ba4cbd8ac60f541eb845f0a1232e620d920f10ad32de2b18857241e1efa656c25503c90e8e10e84170c3a08f41d14cab89e20a445934ca98ac6215c18b8801238a45ec1538221047a49f2647c3db191b117c1ea4c89802e3f4263ec03f074e002a63dd00f10ba3d725dfc3a70f152d463598b2fa4162cb434f4aff89da1302578c82911192b96145830b0db618d4370863f0c312b8e57987f5047a0c2c11047a18f421f1256fc5ef15a318fc31a4ac18d6613c433a4aa78d6619c430885ee849312ec124488588be105a441d1d1098121e60218ad090e7105c1ed8871885a0efa434c66f0511) (ReplayFast.packedGroup 6 0x15642ba87bf208a2b9426d80cd200241ac15d91c895cb138427e8aa720f11cc61ed83c9083614248b340f78cca37646ee92130ce60ffc00385091b5a048200cd0cd003245dc41987e7086a373c20c85592362469422f80171f8e0ae457240198032433204fc4fd035d006600c920b22d6007c04f80f70e62401c56fc2c305e3078411e863c81ef482c8b591770fce45ec6bf845f1d4e105c20d8245240610e40f08083057e0b0c099859705e1027e8bb87e722f620cc3328d5b0efe482c8b583a90c1e1fcc04f84170832117c2ac83d50e6205d41f983f70a4e03dc59a8adf0776178c00384dc966b3cfc75d82c303de077a56fccf10bb10aae0078fd481ef1dfc70585d8813f45dc3f387f30efe482c8b58d7f19ae0aac1ea83d708be14bc56f8245241a078404081eb03de0b0c04f80f71db12b7e1ea848b1aaa2cd2155d1770fce1fcc2168cd7241620c41ed83f722da2b7c3598cc70c2a17cc0f782ab1df145b622f83d10836459e2ac861c99af1dfc7058b3507ee1d6c7e84019803e428c30784110d2245dc3f38cd7082e117c1ea83f50031335e2168cd70c1e10443488018a19b433439051659dce003c7e150cd803e41cc6ee8dd9219a41d48bb87e7241620c46639165082e117c1ea817507e6149c2ec51659bb237742168615166a0f6c2f786b3055641e2866c3f5166b0f5423a8b34a01f119c75b83cf0ab214240904e2f8c0617fc6fcc3050d9534566d68d149b7710b41e14db1840e1b2a6d6c56b0bb1345633286de99e30e7c1ca81cd03a208cc038461d8cca0eb430e4cd787ea0efa647c3f707aa117c20b842d0fb5187609082b5800e178a155c4fd0785048633284de803f0ad40908d15196e007c0e9860f055617946e791770bb6335c3f3883323a2089420c855f0ab6130427184ed191e36dc6dd90570f160ea482684611042209456c8acd0c921872647cd15056a176c8bb87e70832156400f860f055604848e88dcf08be005c64784c109da3f2c69191f91cf235d47ea8f8b19e2095410081e4991f074c1d48017191e13b46a3c78b1fa9323e26088010ffa1f9c3e68417191e0ee2679cfc919a7003c77642b5856a048468a801f19a6427c6918f9704aa38ba669c2b5003e048468a8cb72096183c155869119e6334c7aa4b3f88ce2cfa68ac2b5086a345484f85db23a21f5c0908d469a2b007c15a8435087a3d54090860f0d220aac679904b1952423a679c4bb1f9233cc0078e191dd933ce1d481d31641058614682868243048428b82b5003e183c1558d1507d233cc84f8015209a032c73c909f1bf637dc7ab803f1b5a10642ac80111dde080c0f281e704a60b1c1d28b0502fa05826d6d04d1eae00fc73c8dfb1bee427c30784110fda1c7c0088eef040607940f3823d04a60b1c10e83a5044605f40378b110182115268ac1210a1233a40ba4c35a11e00447754121803e0ad428b8435213e14241eb817508be146c803843d1eaa183c15583fd024230d4825412183a600fc065812099a708a466b475b801e3bd2285d20f09850ad615a801f0c1e0aac66982291b5a38242854513801e3be2285c1d31d5a3d5c8488ca91a2a413215ac01f0c1e0aac66982291b5a0e9c0e985170a16146c28983e91bf23d5c5909091209a158c8d68563085a10e41e184e109862004403875b22f61f9c3d682b5083536b61fa8dad07aa14246d84cd78bb645dc8cc917b10660e8a669ccd719a534561d38b21201234547e54ead977e42d2755cb4f0db5335e00f860f0556074c28485171b5a0fa484885db22ee46648bd8833043e0e8c18b843d209a335c7ab4e79849a07f60fe81e49b1b36340ad4e2389e2130270cc3fd07aa0f5c243853e9973158c65c47358e6a1e4a6d0c403035d356616180f48c3b187430c82270dd52cf638f821c96730fcc1ea48d387ea0f523f9c3f507aa117c43884168e4341b41ecc0171f85092616181e08487495c07a401f849236841ec8243003e0b0c3f9446985721ea200fc7210486007c11382250bb645dc8cc91d122f6215c110830b08d22cf459c909f1f3210d46ac88d2967b176c8e88857241645ac75383d507fa078415c82bf055e0c6c4218b3d18e7005c0088ecc967b37c46f68c8488d3176c8e8885724162cb48b5872f1cf2078423482b9057e0abc18d87bb0f721dd4443819f0e0201f434d81c90e1645c2390c243003e089c28b85090bb645dc8cc917b04420c2c3908eab213e3e6421a84190ab2158c4694721a41645ac28b850903c20ae4390845f02ea4242390c5db2332106c2b18e788487007c1138229044a09141218721167a0b0c90585db24ae2cb48e880f301ea1a8434f8857038e0bcc2d181a10e0e318e3ba8384967b007c1148721044e089459c801f04521c84122823d0bb6474442b8b3d213e40247cc904d1b9e117c5794b3d9d4e18f2390c245047a142428b8eab1eae427c7cc803d1b9e386422f91891ddd007e00f82c31c46146c11e87208f6f117c0c3809c8e43176c8bb91d122f620cc3db830b2431007e00f8b3d047a145c717401f803e2cf411e824518c6427c8048f99086a373c65b845f0e41318e122823d0bb645dc8cc91d122f620cc42b83a3086a401c7cb8c632095007e284850b0a2631cc1eb81751d560ff422f82451b9e0874776878d0e5e45ac040801f03b931ce8bb917b18e5))))) (q (q (q (ReplayFast.packedGroup 6 0x390c5958e36887f1c4438791b717c6145421f865d0db21b5c343868906161564270828d23aa38da21fd1b717c6145425d85e51cb21c442ea8397071e393472586b323f20fb427f8e3b1d4e13b451a8cb3146e101c1e88ccb0a36368c590843ea37f114c118471b8c1a1c6a420d1b9108146ee22f91f897c746dc5f18e430a2b1c6411e860d0a292f8e3328be2a36f3964700471b8e36105a8dac6b31d3545a63899169091618d2753ce590e261c3c2ea8ea698b7316c73f51afa01e191a8d6cd19079d46ae38983a1071e09642428634984b0e5c1c78293184a0c8a8d1c3df109d1a6e359869a977b19945de519d8e2611f431a519789da34928c7c4c709fd463627684be82af055c58b5189820606ea8c1c3a90baa0e8458b80c4a3032b64410516fa2de1a828b9d19d0f251a7634e916f90be46c28b3d1af050d1a9e3539166a2db474c1435167873a0e3c16b50cda41620c42fa481da376105a1f6c7130e1e20741f6500f959a222a7c6c5591ed30c2c36d43ed8e261c3c1d0839707d93a3e3598e8e8a2b1c4c38785149d5b3a5473f83df1ccd3a9e22b86289cdf010422584269cb31c4c38783a1072e18ac314844b0461383e17d86cc980309d459080c4975730040968baa9ac30dbc0de4d5f9abe35842ec4e0b8cca15d406784dc9c130f6c3014e0786d637c617c82d4999308f46644b15847a085458a4ded8a2e0f3a6adc0171f653086610828688d30c5c2344d5995b245c26a9c23d054e1ea269fc229234534c615c81de9a2b0da41914b15962a49f2678c575019e048266bc2c31f19331e19d8322998b0aec1454a85875a2a1237fc3ad0dfd32de6a08d3f07493236129863683b70ae40ed4c7f85720a1a63cc4b124552cf621e84351ed12cd68bb85db0fce1f5c16c477b90be1dea579c5171c112b9682d80171f7d2b8e2b191968ce732dc42b842d0ffe0efc8bf8672954f146c6ac48858a2e0f32441c4ab07a921ce589870090e3053400548338ac645dc2ed87e723a233123f9c50902e91dfe31c828301311cc61ed850907ad1c6e59e87ec8ad7323420d455d8cca074c1d685e28a1f143c28ec011001e3f22287ceed002e3b3200fc4751671006600f8665075a202c00c44e78dbe1b5c230c3410df10fe6101803887470d1c37c42f185f61b2a0f6c47507f20f5200fc019003e07b416ed0a3057f005c7e741ed83a6007c1d38bbf218e45dc2ed917b0fce20cc3eb8ae51eb60afc86187f3215e07b422f84671f3a095431e42bf8d66482c596883122ee1f9c8bd8d7f03a60afc11e8255044208747ce88850a120b74857852108ce3adc8068083164204cc82842dd82ea0f5c22f83db082e18542f742d988ce07b215fc1e503d631e2157c9df044f0b741c482d883db21cc1e540f7862e46ca00cc0f703da373c00c846708c20e8c33291770fce10d420c85590b26117c2ed87d7106645ec2738225044e0abc63f8ce2855f143c15f82af05720bc4067851c85e30ae416182af057e143c2ac8435024214241e683df05e2157457190048abb0ae415782bf0a3b37ac6f390490aba0c32178cd571aa60c3438d857f0c31006607b81ed1b9e117c00c8b35241645ac17843a383da03dc8bb88330fce45ec00c801f215e2b947ad85db0fae143c6e784671f3a11847018e0722ee1f9c21a84190ab2164c22f883322f6482c1d1851d044a089c1618e0f201a157457190508a1f0f7428783cc8a3b119c7ce845f22d6078411e918b0623004477941ed81ee0064438856b213e07b406780cd2096401c66b908e83db07b415c908e83db176c3eb900f1f2e45dc8bd87e710662b947aa8ded1be2482c8b581e1110608f411f85090a3a143c09085590aea1efc20d904b08be462c77681ed0622089c10f456b81ee2bcc905856b000e033c0668bbf0e620b0c29088828e633ec48098ffd198e40122b5c77f22ee45ec3f3883315ca20bc416920b1062176c3eb856b154e1cc47a94aa79a6219941ed83cd0a12136c09084e109fa15646d68f610f7e0ffc5538f5c8ad7176c3eb860f22ee1f9c2b5920b0efe0efc216844f08321564090850911060b0c15c90051bd214ac2ec4883a2d6220c0f04731877e0ae42168c7f074515ae3bf8665075a0f6c39883cd08be142426d8121077615ac67885e30bb2000c25a84b70c7201b40358271069208ca66bc2c323912bce07b801915e6001c0678ead209a42447e58cc7862e46aa579d17722f61f9c4198ae51eae1dfc5798df70cca06bc1df84fd2122113c7e585d9216a39bc8d54af3a3624694905916b15e642c46fb877f0d22331c80482c303be07840f7823d048a3bbc7cc8401231636b424685430241331e6fb8cc71f3200f484882b903be07840f581ef047a3bbc20080b51b5a025401980ff0241331e1228e58966b0ae48484af39bee1dfc1ff8d1521220c2c8d94871803e21c48514ae5845210f41d1487181ee006400f90af10e2482c8bb87e707b645ac1df9095085a0ae420b81e1078e220e11e888290e3176c3eb801f079a0f2c290845f08ce40347ce9095241645ac15c81e1047a2bcc8e4905081ef00648378721003e41cc8bb87e701ee19940d7887120d613f420c8fc320f215648d5861d86161b7a07bc5db0fae007c83983db01ee41d430e8509079918761ed882f105a482c41891770fce007c83986650c3a) (ReplayFast.packedGroup 6 0x109a33ac6150c2632722b5c02510dd12fe1198068844b1c4c38784210db618dc330830b047a088472641db8e26076c31a421b88ce213a0edc56b097e086c11287190c12076c2f285d50ba2117c2478675085a207233ac03d014a17541d08397077e103405a823300d915ae11291f908be1c4c31b823d0ce912fe38c822503b61c4c8fc845f0ad638f469e843d045212fc38d456b8c122074389843d1a6a15ac31b42e785ce201210dc2250e32076c2ea80a508aa179420389ed086a28dc71d86090e1e086a51bc7130e1e28da4f6c0a507420e5c4f68a4e8e33029438c8eb1044a391c30681db1cb620e453887ad1b2214240528e470e221c3c148828705120a9c18583170d5a374458685750db529c60528e470c1a37247444a4f846630ea38cc7191bc928de30a8617196927b6389870f195e184c65847198e32089238ec5171a491c6632e91bb0e26309c25fc23d0c6d086e8bb917b0fce087c7c6821a844b46ec0ed8e3f014a3a64305884f1cfd076e05287130baa17441ed8225097e18dc31a823d08be123c5a1808f03b63a6473f8e3f1c52182c1f38b911a21076e2f280a50e2217441ce838f0cea1c64332866103b614ec58682d5149e320238cc7110e1e17441d0839d072e0e3c36b86d9184e0c8c5fa8e210aea0e9c609853b16a628f42f141db8c1217441d0839d072e0e3c3328661241614bc29d916b16a638d47268e2123fe076a33ac52f1c79186e2978e46897f0f6c389863707ae14248fc845f047a186425f861b1c7e390c30491770cea373c3f38c8f1c7519d61ed8d0b17c5186e305852f0a2a3a4a30cc66508430ea44058420897f0f6c0528e9907aa117c72384bf0ad708f4297c60d0e1e20e42ed871f233208847c6841a8a5b0aec59745158e1e20e48d8871f100608847c684c4897f029474c842107b6391c30683d70a121c3c93e82a71cb612fc75091a723620c2c4018eaa897f0e741c7852d0a5e0b5a210c713084218d2156c3630e01089615683db07aa089415684218e260e841c7848b0527096431b4225855a179c05182250b2a154c2f683db0bca0294389870507420e741cb83d50526084c1198a8703ca30642bf8337042229c40e484a3104220a456c888d0dd61acc37d42938e260a4c31b441d8d22203a149c41d07b617942f385ed05260ab41d483d707aa08942ac85d50ba20e8401a808f018a178c8f58c01150a107e330853e883b107c0f3802b072e0e840528233055a0ea411285590bca179c2f682930aa617548f5812b083a06dc5888459084210fe7098de5045234ca210c0a30b2a1c4c387870518ae29d45bd8c430afe0724251833900a2108220fc3db055a1ca41eb42ad844a15643878c23044a15642f380a30e261c3c36d830b083e177432e82ad0a2a10fc25f8e9d1cf618d42168ce8897f1acc34a91a71cb910fe7478e8c883f1c3c11285590dad0a4e38983a1073a074c1058970844b02941128e9907b60294723860d0526176c8cc856a855b029432e86611d621acc7594293814a3a2472391a1052508962f380a30aa60f6c2f287130e1e1c142ea85d107420e741cb838f0a2a12fc8d8882f0bb6200c15691990c32186c216849b077e107c33a8225045210fc21a84391a72106c22f859f0b9a2bdc1ea89ed1cca006c75b80b31abe02d4541443f8bca0f6c21683bf0e261c3c66e8ead1cce0ec466783d70a12131c21f8e92897f14541ed84bf085a185c1df86751c0220e42ed871f2332086a33ace3f086a38ea28ac6090c1638fa25fd1950bce0f6c05285d50a2a11540d784e1097e3a6c59291b1146e3a4a25fc4e10e22199c359866b1d3a198435485090cea3a4c8e684be8ceb1c4c1ce8397098e0a7c63745158bce0f6c2f287130e221c3c65d91b1077e200c7568e6707ae142421f8e930cca14b42638687236a3a7221fc7110e1e12fc8c684e10e3a3a6a20fcced086a33ba1f6c74702f10dc60cf819b0b990a4e1ed80a507be0efc739421b8e26087420f841a82af20b441740a59cb22bf428a8e95087e0f6c389870f0baa0a4c74e81570db20dc436d85df0bba1974332812b0ab218a43158e9b1caa3a4c1f686b3098a1ffc3fe8b2d105a47e45e182b9057638a40528b891a0a086c22b8285035e138433a41578a2a396472a830b1cb214541498e9d0e3208f4389870f072e0e3c19181570bbe177433286290c5647e422f83ed043639fc5c48e2907830ae4569421b87da088c28a8e591d260a4c71f843f07b61c6411e85d50ba20f5c29f80cb043634143c9845723a20f021f6c2930a2a10fc1ed8e590a120f5c62d41578e1e1b5c1f685151cb22bf421f87191d5a3a9c1d4916902ad341672c8afd0a2a10fc229803f247e3ab228ac5151bc9309e306870f184d332e8f38416984f1b5c36c8559061647a25f1ce3b07d6341a543c3db0e221c3c54385eb0bce309a5c4ce590baa17445a1848e95fb10fc1ed8b88887f1c4c38783a1072e10fc31591bf0c5110fe21f8afd1c8a396428a8e9495fb1c6411e8be315fa47e422f8ddd19673a7c6fd4be39be61c4438985ff07fa00446824a379006130a21fc43f052728dc1498e590e3208f4388870f072e0e3c18583230cc21b5c35486ab0ab215d428482a7238a3a4c7218b2b8c1a1ea251bce5907420e741cb838f1caa145471a4a358e221c3c32d868709c2)) (q (ReplayFast.packedGroup 6 0x186c05287130e2217541d0839708b208ec541405f8b460d8c186402180be050c11280210dc61a9a02ec1db07521c44387839d071e028c00581d30bbe0b4c4f486ab1605008607280210286380430d81db0d4e04ac3f187af15fa0e7407281250042017c0a1805d00921c3c2e8838f0a7e1c6c16b8e611b3a1fcc1ae83ed102a1d8c5a480e7181520565b280e7153d1d8e19c858d02f21d8c92d86fc87db0d742cd80ed01d6203c5618a89110e0ce42c683ec8fe70174024814300be008438787f30b36219440a8be101d22c7a432cb5b01d22a4a40ac3390b1a05e43b1925b0df51fce6418b8d163632ac5a147e3873a0494700861b0c1217441c78e431af61f8c29f82d71c9a1a4c34a8b8d1636035c69247e3871e0e5c1ce83a11c6a390c3888661146a1aac3548e4b0ceb0a9c2848caa899b496c38041f1974e2ff40968c9880bb0e841cb80a5046e03940a182250baa116402e805f099a19d421f81f08ceb02942ea84590c36380421e8a751a8234d469b83c30f5e140c3e08d4883e30e7407281250e1e17441cb8b77188e2f2457482f30aae03a461f853f0d2207c433386690cd6140c14f8c2e899b1b8c26691ea80bb028c02e44cd87420e5c05282370baa116430d8e01071e133419183c314ea19d46de46e3819e15d40ad42258286017c37186a70fe615640ae830b1c02186c30481db0e260e841ce8397071e1f8c8fc863708be08f420b87e90fda469438f82250442331471a47f383b61b8c35383a1072e029411b85d508b2380430d860910ca15d43f184190fd2200c57e84210e36197426184c509c2146c1e191c08fc7186c0ed8e01087a34d43d78afd1a911ebe30480188ceb1c4c38787af0fc619d464d47e38e261c3c5d5861317fe04b45d447af986e2ddc0968bc88e37380430d86091d521b9600c8e428dc700fc35346b996ae2f2c0988bc68d4f076c38785d1072e0e3c21086650c870c8c2bc86da828f131c2bc4143872e050c0a3814924c1051e38783970db6051c930414383b60ea438781990db60b9c0a1800a85cf1c3c2ef86d682870e5c0a192608333076c1d483970f5e065e3878397071e177c36c814b064506561148bc914e601dc03a871a80bf03942e8838f037606fc02181db0752017c005870f029b177c36b81550db102a605a803480bb076c1d480a50e1e002c02e899500de10fa051c61b03b60ea43898711073a0e3c005805d03a6177c16986ab1606260430989e480cf146c692405f8e1e053202ec0a514f1008607285d1071e02a45be8021037e06ec02e833900bd017605285d50c36205422c8455014602a430981db07521c3c0ca806700ba05360a7814d0db506564cb82e716fd017e05285d50c36205422c812b00e6012405480a303b605942c681790ed21d94393887f0fd61bac333866900be019404687f314ed017e45d8a7f150a140a02ec92100be2dfa010c0a50baa186c40a84590092028c05486130e0a2d3402e8021158a2a9457681c3067216340bc80650ed21d943a38a5f0e4e21fc13784a50fd61bac0ca8197070a1ae4410402180ba2d3405285d50c36205422c804908aa028c05486130e0a071c179855703321a9c0ca819700421b8c19c858d02f21d943a383850c862082371cb7f00ca299a010c1970aae071c2ea80a50c36205422a83af08b2012405480a30e0a09bc25287e30dc62094393802101651b8e2c68585174a0eec5d846a7875e01245e68b6f00ca0ce42c68a6f02f21f8c3b28bfb10fe0eec3758669180d066602e8b4d014a175430d881508b2012405180a90c2606645e68b6f00ca0ce42c68a6f03d305e43f587270ed106662ab82f3038e1754052861b102a116402480a30152039470086090e0a039c07481e914ee0194353826f094a1fac39d872724de06648b786ba83331b9437187c503322092353ca810d4e2c9253bc5d5014a186c40a84590092028c054861303b60ea44cb8b7f18a20ce42c681790ed21d94393887f0fd61bac53b86670cd2016c626800b0996140a02ec5d5014a186c40a8455075e116402480a30152184c07281db0e221c3c02e806700c62f345768a7701ce03a43f181e918a230f435383d107761a1c6258097189a01dc3348d6a969b0e5c0959261169a186630c81da969b04ac05485d10af202ac1858b89169a19a45bd8e010baa029430d881508aa18240ed8cbd0ac60eec6664b899c02186c4f680e50c12076c2e886910a7e05d422f84170fd246946628e570a3632e25a6c12b0ba215e40548e01169a158c5bdcea90cc22c925a6cbb9169a2d0e179855703e12c9621081da962308f43d4461b814a380438991f908be18dc11e861a884b20c459685f5084a1a7a40ac9ed10292196389870f10ca310462a861118a5219611187130e1e45d4432486b85e6155c35e8649159a21aa3e0c7110e1e1f02297c649157602c20edcb1103b6380438991f90c6e08f422f8cb30a5e3912588c5d50ba247e42478b431bb92bf633084208d5b1c441ce838f05a61ab2569c53905a92a1e653812d176d2a0e5388cbe90cb1c4c387886494eb0e841ce8397071e29d421e8d39086a29d60528e73086e350a538c7110e1e330c3098c44949f158c26147af8f5e002a51bc187047a02724f6c0a30c2202a239ac2210e6a020a427cbeb17b603ac558481d8082002a38cc0410892) (q (ReplayFast.packedGroup 6 0x4b40e88a6d06560e6c39f86cd05e22edc60885e50cce1bac43e8acd14f12fd63758c1097d70094251811d02ce02ca562c02304d62b1408e4be3809202ca5f0c683175d2f364118bcb9022148a5e4c1d1039629ac1378bee978f072c0e68bf1025e2e72051c1cb039a028a5dec1cb039a073c54a812f15612ee63f5816702312ed65da812d181d2ede096858d18212ec60e581cd039e2af40968aa097571c9c3e24ba981ce0b9463181a28147028c5f94ba58892219438c4b9f8a2e388a25fc39f072a07340e884be9723338466d4b8da0aa06247d04b89838a07240e18a61005a2d7a5bfc5a50a792df60e381c30a3203c23acc3df1b9108660e281c90386086410b81350eb201f25bdc1070b5a06ea5bbc039018d2d5e18086830d9d2d4e2238428969b0b443f74b4987ae12a40ba4b43869609c41184b258cc21b7a58fc429094e10aa58ec65d0de21b72567c229087a2b3a58dc3f707ad2c6625386ad02412c361fa8602960b17f42034ad38736072c1c681cf02122b4c0854b038a36471257ec5010d192bb60e881cb08fe025a574c6c10d112b3e3df860d23352b163038ae69587168c1b181a095270ce43754a8787d60f7c6864a35895a28d2541c2fd05ea079a0a3c5a5028d08e61fe83d4846b08d41c98238950300e401984b7014929fe002827f04e6026253cc26f094a19223dac2f30aae046c3da80b094ef0eb41d4853a886701d41af81a2885f10bc219882294eb0bcc35d4a73808a11fc21348838cb2220c9154a7195b21e0a537c4b9006d299e242842685970b2c93e4a5f8a32130251ac275011e03124f6c6db0dbe197437c49958c6a18f4433c277245521962148197077d21061ea8175107f16940ed48158b5a35823b0c7610fd91fce229840e8fdf095493e47e3a29a0f848a346e58d9e1aaa2fac6b30dca17d23e5c57302411f063c781f28ec7080c0f247558836483c26245d58baa383a38dc33f02964982389c36d020e16b40df47118b5e18f2387c51923e51c161ef85f307961b963eb883e8dc716b40dc46ad8b560292353c5730851190e1b485a902aa06ea318c03d016a20d4035861b8692498230cc635011e18da2ecc2f10bab1a8c2f145d18d4a0bc228ac0cd0a62198c26d450d860a1f2a269c0d50a960462265c35105c245c221fc58d08732b64376443181fa0492134c2690c8d026e04d80990b5a041c1b6804303751086305821c883f111c21343ed860e04a21d2c28301910e860f785f51082077a1cec1290f22141a1cbcacf02310e3e22983be85cf193431a42db80de01ac13d80c68547193431642a18e5e495c0418cc101e908ee10082378592079a00cc0191b19089600c8dac8423006458241db80321d520ccc0190c61065e00c9230832b006492140a58032176202ec019074900861518391054100668fc845f0ba200645de8c25233a14ec0ca805d0cba029438780211d12396c5868eb1079e47cc3ea85591ed20662010c0210c16065400c8c2522ee45ec3898637047a47e422f919d00421c3c110830b0db615640cb8e5123ea39820cbc0190e1e1c4c31b823d032a30948bb917b0042088418586db0aee467418b85151baa145c6e2419580322ef401080a50e261c3c7508e570c1645dc8bd8637047a088418583170db615dc6e64021832a008471e41958032065c2ac8397071e1c3c36d8323008e10ac22f830b00ba1974725839d074238d45de8e43032a39342e883c50a2e14ec0cc87d5079d0666388870f234a200c14484c10cda305a0cbc019177a390c0ca802116a638f458c91f8832b309400c4143950e3042051c12f173d017600c83ab0e2618dc2f181d3235500868ce80198c36076c70080a507420e5c010805d0146000c2ef82e704662c740cb806f087e262421e80188147076c30d80211c0218248fc86a715fa117c42e8c7b0033380430d86091a6a00646a4405d81461754052845903b610842ef82108043028c112805d0d4e00846d1861b03b6380405285d50ba20e841cb838f007e010c22c8d2b046e06fc8c18d4f087a0652051c0211c02186c30480a50baa050c22c80a3033236940678daf04760f0c28187c105b508ee0108d6d002e369a0a1c0a3000e00846d281990286368a0ccc0211c02186c304819904760b6e6da80191b45050e0108e010c3618243888a851b5e35b400c8db50cc21aac11d87c1054e14246558db281471c3c2e88397071e033406586428043008405187110e1e076c07282db02863362051c2db0c36028c01080e503b61c4c388861119aa050e0a1842087a3168c1b1926685b7186c16d851b1c02182430c86e485b7142416d850d0c3208ec75442db8a120b6c30d80a313da166c700843908621c14414888d0df50b6e67b823b8e222a420ccc70f0ba20e5c1c7864309a647aa0a1c5d10cca107a051c0e50042028c2ea80a50286115411281db0e221c3c2e8819907ae06bc10884cb0a7e19843f791fc8423076c1d48210844b000c003805c83330e740ed85d5014a050c22a886707420fdc10983970042028c119819907a247e20ccc1db07520664108cb170d4d06660ed817507521c3c1cb8001044a079c0f2821100d2066436d81b72445089601080e50c360e741c786ad05b62c0c38987110e1e321c64586131865050e010861b014a1c4c38883a1072e32fc1198a708147) (ReplayFast.packedGroup 6 0xe6c1c687b501ca039c16b8b8e82d707340e8803b14ca05a4058873724b62acc5cc81cb16ce0d540e78aa1185e1a440b58bb50f6a063440780aa82d705b40e6803b1732072c5b38355038205bc0c08385064e05aa0c0c1cd185e072c38380aa82df073c0e6803b15420bac0b5c16b170d05b60b481cd00762e6461781cb16ce0d540e88a6502da16cc055816f031e02c439b818124b610720c7c1cf039a2a840e8801d14c906060e6803b1732050c196870903962d9c1aa81cf15421fac307839b03821ce45598ad9070a1ba417986670d962ed20b7c03b039a072c5b381d114ca01dc5d68075170230bc055816917321fac3078633032646bc5d9416d8286073401d8b99065a1c240b481cb16ce0d540e78aa1185e1fac307839b03821bb443a887f1102496c62f82f305d62ed45c380ab0b46203c41486910aa22f843654169839a00ec5cc81cb16ce0d540e78aa103a2299448b8919185e1fac30781c10b9216f424f84a503e22ecc312862102860b04376888118be0bbc17282f316e62e3c5da85f90ba900ee617803b02da05bc5ff816882df07440e58c2f007604b453687eb039a1c343848bb3182218843118bfd00e20144675416d83a2072c617803b025a29b41378bb30fd6073413386b90c461b6a0b4c1cb185e00ec096832b176207040e681690b6a16ec2a885570aaa30145da8bf9178a02ac62f8bf482d3072c617803b025a2ec43f5860f039a05a417282f305d62f7c5da8bd9015605ac0a18bb70e7a21fc43a925b02da166c60486a5186e2fec5d9416d83a2072c617803b025a29b40e08829094a203c5d98691186d05ae592873e82d307440e58c2f007604b4536832b17621fac30781c1039a175c3e28c5f22e20e143cc8acd11022d1c5f58bf902d205b41868bb70b1605ac2c381f1023a3014310801b07762ecc20785e501f505b6617803b06561fac30785b30c8e2ecc0b686ed028505b60e881cb185e00ec0968a6d06561fac30781cd0c461ae4027822a82d307440e58c2f007604b4536832b0fd6183c0e6849f094a07c45d98621087e050a01dc7eb163a073c594803b176a155c38582ad02d2074453e81cb17da30bc0e081cd02da328c600816e82db072c5f68c2f039a300401d8bb50e160ab40c0816903a229f43f5860f038207340b68c5f031e220461c804f1a8a01c431081430b1a1bba0b6c1cf165200ec5da85570e1606040b481d114fa072c5f68c2f0fd6183c0e081cd04ce30e40b6862502863264055858d0dde127c2d1918080770ab40c0816903a229f40e78b29185e1fac307839b0382301c6068cf50d9e179407d8ca309ee17dc60f803b00463472156c18102d2074453e81cf1652072c5f68c2f0fd6183c0e081cd07020bcc1758bb518d202ac2d182ad0d021a0c0a18ca10b1a154406b86ef101a21fc0278051105230e40f884a50c4a328a156c1cf16520bcc5da82e5171627e44fd85d88303073c59489f913f6199c0c082e505e62e2c2ec8bb48303199c0e78b2906ee074453e82ad1872099c0b48c2f038219ac2e285bb03021d9460383848cd7199c0e88a7d055a30e40e78b2913f227ec61781cb039a1f7c64a866b0b16161c0f88ca107762b1c27f466b83a229f40e78b29055a30e43ef8c95009e099c333816903962fb461781c103022ccc3b387650046181c60f81190a1a062c5da870b07090ab633381d114fa0e6c1ca816d0286063c135826f183e328c27b8bb50cd61daa0c7c16d0286074453e81cb17da1fac0c78ca30c4a326424f80510ed21c9c057807500ee0ab23b4c1d114fa1fac0b68143031e328c3128c9900a2073c594839b072a1da460e876b853e31a20c7c58d0e12074453e81cf1652072c5f68c2f0fd6183c1cd81c1039a063c2528bb50d9e301c2f287c910a621545668ab31876307c2868c95015615542d1882482db05a40e88a7d039e2ca43f586230c4e328c64c80510b1605b43b4817b06ef27b406a8c6882db074453e84a504de1fac307876a82d330bc3f5837706f20cd40b6833102d20ce461c8c69194e188c6518c3d03a229f425281cf16521fac30780b310de2acc2a8855710a632845da864b0bca2d5a61ec1d114fa073c00e8b2881f709bc25280fa8cfb07340e88a65173230bc3f5826704de2de43118bb28cf7073c0e68aa10cf619f45d78b8701ba35f2606cb1d0fd52ece0e581cd176604b46064c3b80460bbc059816d18bd30de1cd86cd0c9a1faa5dacc2f176a32920a1cc2f039607340a14bdb87360e5406b80d5053e140c6334bb5839607345da4b8b985e072c0e68c7517b604bc5c54c33808210a2617c1cb039a05746dc44258d661092613c5171a3d30963268636983312142154c17852235ba609c26f0c8d1dae566864682f31dac0bc4c0f8082112c2144ac585de2b12605c6c10bfd2ee628b83c093db0e6c1ca82a48fd70e544f642ad993e18cc62e41938b460ab20b7c193094a09bc186838502d605bc5598b470fd6062408c419384de064a0c7c26f0aae0bcc19c818f0327064c0c8818d070a2acc5a38bb8831f0ce42c684a504de155c179830d0b9a063c0c58af70fd6059c0b84c0783962fb40e68c0186c602aa5f5cb47156615545f54bc583960bbc1758bc517b21a0c2864bf58736072c4478881101e1a4436586670cfe2fd25ffc1cb039a0d5c0554bfb8396)))) (q (q (ReplayFast.packedGroup 6 0x1da690884c08ecf0ff41eb4765a4ae03ca3acc50b08311d4628c87588e7f0a9c28484f68e7b20fc215473988fa39ba374c27704b11ae623e823880bf1c1c02f467d838e2ea2051c551014503ee0e480fa8cf70724562466b86ca0b5a1e8c1c307a117663048dce803300fc00c45cd8c1a216a0b5c35102d504c617181308077072401d45c980822e92265c327099517161f980a48b7b219421345bb8aaa1f7a0b8c70b02e116d619c880c8b2f071c41d418d84de0632269c2eb09a501362ab804c841f1634549420d841e0e6410644fb8aae29d2218c2f908611086114842089ef198435744178c1a105a21fc58d0e7910e618284f6883b0db45bd43a5808a2bb21c0c3070d9d0df625c83a486f30c1c092437789da0cb644282c58a2e3462160c00b006a032c156c30302490a9625680c484c7005c7c541f1888e1f6a0c8c64d0c01063e1c5839905a5063625280af1576304a0c5c52107990606138825882df071c175917082db098c324416b864e0b843e2416984e60dac0f1825882870e641c9829a82630d842a580eb0d32075c08d82c50f661d32055c443077e12a4213404d85e61af200ec1cb039a30bc00e80aa80770ca41338c5e803b050c617803b009a04c40e581cf039a04cc54482f30aae0744530870b0fd6183c0e0859506ae00745b6857f065a1bb443f88811052317c24f84a504ce2d845b486250d7100760268357007616540a18c2f0262072c0e781cd02662a2417981d114c21c2c3f581c1003a15f45b086210c4e2da435c826f065221ca00ec7eb185e00ec0268131026605a41ab85950286072c0e781cd15120bcc2ab81d114c21c2c1cd81c1071a1f1c2e6925b1596203c348869516b6007408d80e505ad05a60e681d10396298424f84a516c218845b4404d8fd62c7402640a381ae047427d92690e9d01360a18c2f00762ef417985570e161fac0e881c1039a05a42cb812f14c605ac5cd826f094a01345ba816d02de15fc2be80a30c4e2e520b6c1cd007630bc0b4812f03a2298c00e8bbc809b00ec6178169025e2ef40c587eb185e00ec0b68169025e07342be8b950af62e5c0e88a6302d62e6c252826f02862ef417985570c1e06040c4811b0ea61c9c02680b2831707340e8801d14c506060e881cd14c6129413780b11566214c3e485e70a0e0eec5c9416d83a2073401d8c2f02d204bc531816b17361294137859702862ef417985570e1607042e68af7003a05b4058416b839a00ec6178169025e165c0a18bbd0aae1c2c3f5860f0382063c0c58b7102d61734412882915ee1fc443f818116ea06440c68b948303063c0e6860f07360e5431180a3103e06020c8c1d1039a298c2eb826700a602cc220801b004a0ebc5c985fb081d06360c7860f039a189431082c10dda028a0b5c03b185e05a409781cd03a2298c0a18bbd05e61c2c3f581cb093e2e543128b7504ce02ac1b1816a83171fac617803b02862ef417985570e1604bc0e681d114c607045de8597031e063424f8b950c42028c31282c1004609ac307816b0dda062c43d86070235063e0e6857f0afa028c3108b94831b008c135816f82da173457b80b082d707440e68a630c1e07042de849f172a189431082c10146317c44086ec82d3072c0e88a6b185e1fac0e6816b1792099c35c862517ce127c0b4416b8076072c0e68b5d0b0207445358143185e2ef4179870b0fd6183c0e080ab02d2127c252849917ce2fbc5f486250c4218cc35c80a3179e0cd437683611ab105a6617803b03960734055859516ba16040a18bbd0e16174c1cd838d039e2c9436f866517b605c407282d70a7e213a0a1c7eb163a30bc01d81430262072c0978bf1126a24cc1cd86d30d95050e01d8c2f0fd605a4606814302de2ef40e881cd14c62dc4011826b05de0e6c36785e50c1e19340b58b9a83030a945c1416f873600ec60686cf0bca30bc3f581cb039a04cc5aa816f0c9a2da20b7c1cb039e0734617803b02662a240e88a61004609ac17787eb0c1e05ae3e488550c8a07e20a1cc2f007605a41cd8c0d0d9e17943f5860f028614340b781d1039a2ef45318b9b02d62e4a0b7c39b0076303436785e5185e1fac30781d1039607340e7813314c22a245b48b5f02d709bc25287c90aaa00944298ab30f7a02cc00a83f082d3072c0e68bc702662daa0a1c39b039a05a40a18b9c82d300ec617839b039607340998b6b0287303427b403b985e0e6c0e881cd0076246448b8b9914ca05a4135826f16e62ecc0a18bb509ee17e439686cc828700ec0b48c2f039a2e640e88a6504de2ecc0b5826b16e609845c0837d03962d9c0e78aa1071a155c0a1811b01ca039c40d8b8e828700ec0b4867d028607340e88a6504ce2de43f58c2f173209bc5d98625174e16241bc860f08721d3a0b6c18903222cec08d416b839a0744532826b16e6073c550839b073e006c0128ba30bf6084a0b4c1cd00762e6448b8919185e0e6c1ca816d02d20c3c1938b87054a19ec2f1416983960734617803b02da05a45b380ab0e0e06440c48b9906aa073c550839b038205ac0c08bb502de3214573925b0c0e203c08d86910aa21b2c33f8bae8303155c179875082d7073401d81d114ca073c00e8aa082d3073401d81cf15420744532801d0fd60e6c0b58169176a2c743654169839a074401d8a6502d2072c5b381cf1542) (ReplayFast.packedGroup 6 0x2102230c3ab01ca12ec23086c10f16000c5488b7f0a7a120421544618756198436981d3216a13b48379081056e0c5c00a828b1eae1eac8e884c30ab21b5c36f8c0f08c135262d586ae9a8f20747ab479788fa130c26085590a121e5c2154d43808a21026a0c1d3168b0eac5a24d3d83a6002a69cc0151e512ba632d8ae89a6f1bc43174d35857238ca699c64d0bfd327600b8c9c9a571bc43154d1987be0cb2688c45f2359327664e8d110012001c7e28d470a2e13b48cb84c10c161ffc7e9917f235a0f3422f83df0c6a19347e84c37a2fe45ac1e58c3703b9344600480070da63f5a3b2c11d0ec904ce28c82bb076a297c8a48aed0f561f546629205026603d2421c84306392b86570811c9a1b4134065900884a30b34128927c9a17070c0e380ee9a0f0f6c5764d058a2e130252fc7d723a22bb41da8a5e99f7005c7e24cf785223f1267ac65b0d821a1a64ecc9d1f952c0e15d8b0299df18342b18ceb99d6473a64ec4bb193933b6378862899d70edc8ca4c9d80ce338a64ac64d0c05019e00b8066986f07ac7044067992a039461b8067193932566098067802e019a645c0111df5019e6458cc31fae019c7e28b951fae0ae46608c9499d31ffc2604c8b802e322c6618ce88137026c3268c8699d33f5c033c0671f89337600480070f15019e00480070bc63254306865d075e019a645c0171915336680080cb2089322e6458cd91fc22f1c7ec8cdb8c1a20ca66ccb951f9a32047e24cd5862e3352371c6f10d1906e637181b908f605d266ac2b9188d0a860c482a09983158c18b85cd19824712667c5790039142e2b1850b0fb5333665e8c8107fa41d2661c009197f001c36947158e2a149265dc2d101a132e6343834705351da6124851b0ed132d628d82bb2362469c9028803154e04cc26246418d621902659d05901964052033cb9100cd32c6276886093f7146c4fd8cc4995f005c7f04ca78cb61cf2652d0bb07fa3bc2651c80f14e7068c0cdc19b111d1cf6360868a874b0e9423f873d14e5328636086a8993f08e41fe820303ca18cc3014c9d9812414264dc50918e13266280868a992b00046ba87bd1f99323e00a8f6a991700046ba87bc990f122c12a8638962b20e438f8b1499070a4485a47a38f4620b46944c818c1a0c5c2b18ca90a1205d422f85cd199247da63dc2c7103500ee171803a98eb0a448b34c6f88a20292634c4f51fd9319e299848902e9318e2bb8c0e98bb18347e247618f7e1d8409c4bbd977a0a2a160c2c1006d316e1c5823298af471c7194c558a66121c0ba4ba58aee10a204dcc71091609543f78cad18aa2e9404d4c5598e2122c12a87ef195a026c01783d498a7122c8c548618a360aec4308bc294eb10ac53a842898a30dac12c4c4d8d66146c2964c4ba482130a420ca7308fe0e944204bb1862e2ec2623c2451d5d2c5618b821f162a0882420c841085531162bc86de973304ac5cc4c4386d206ea615c46718562142620cc41019e03347fe4c41a0a2032c8064c3fa14603348034c3da00e032c8254c3ba016032c8274c399f6603347f14bc7978e3eca61bc12b01a11ede11e87b68487090c1454c2f8a32215a60fc0f502660a2a60ec04d1696046a609cfb1019a3f3a608c2b71f8530361ef8aec9813033c7e74c07a18a03348084c0589da293a600c017002a3cda5ffc0151e812ff600b8fcc97f7005c7e04ba1802a2e825fcc229242d2fd60098fce9743005c79c418b9742062a5f8c5af03752abe22f8aae97df004c7e34bdf97be3d525f6c4ed14bd2fae57691ef14bd2fa63058d3e97c33d4400a907e97bf004c7e44bdb8a3213b468c8aec97b33e0400b8f3c979f3d440098fc4979300cc3a08038978b005400b8f2a90ff13bc5e24813902621fa5e3c0cb1f7d2b2e56588808c8b07dc3228854978b13b47f84bbd82721d7c3d54bb78d66148415d8bba903f0a4440f4bb5a3e20f2a599c001166610aa5d9c2b71c652ec61228744975f005c7ea4bad8aee10aa03fcb4f031201fa5d4c45f16ad2e9e93e82f703c92e9613f8b788487090c3d24ba3a40e2a9a5cec0b500652e6e05a8068973303940684b97a2fe2d3a03fd19300fd087e18b821e972b3ec45c7c0cb1f792e2e153855923892e1e07880f505ca04725c1c7d9100e1eca5bdcb7b20912e061ef8ef496f7032c8024b7983ca49f417b821296eb425c0f7906a96e73f2c0078eee96e3003c7d84b61816a2d825b6c00f1de52d9e3048cb896c302a45afc2ad006d2d7609280329667000405a8b330b52025a5adc27500b92cce0008b3296af08f48c54b4f8a320f3a59dc5192402297a599c0b52316025c594c36f03752c7e00b8fb095ef13c46924aed8a320f32562c2631f2d2aee9308068952714243b34a7d84fa0a0c0364a7588f61112536c3430465299619d829c80bf070c02f4a638a2e31fc4fdd1c3098127e65988bc293db0b3448cc25324f9245e1b2805c888b11140524865a4fa33ec0f2485b8c3601b2427c6b30a5920ee19f9260903f0c5c14446ad88562c7c356481b83fe079a406c36f0c791fae2c488288d6b141c26d422f84ea031a116c22f045a017233bc6b50ced1f7e2b1831723a91f6e2b184188f8b47b407947bd88fa10ac42084268f6b01042388445084d1ece1e7845f169e10aa3ccc45f04710dde1ef83768ed715cc3538b190855)) (q (ReplayFast.packedGroup 6 0x2a4a5d7cbaf1cd2362427a8ea2975f2ebc6c084f11ce92ebe27684ef1b252e361a4805d04f22e325d6c13f174b0cfc9114b8d84f600ca5a0c2f91681245e17a8916970f1bc436c4b7d965a45ac8bf8517057235dc44242cb84a60b2a5abc3e90a3242da595c51b243e03d257cc09517e20262574c32705d23212571c39324c12a4e14180c494eb0dac13b805c9083121c31a4827825204223e7c65f09fa136a3c1c5a5014919f633e81ae8e8b0cec14d467d878620fc26e45ef936e26fc1e389c48b6b074c834459788920efa274c4ed18d111961ad867c87a3010453a40a38b0e028a07dc70d01f50e9638383d085530eac5634261808a0e920dccbaf2151058638485b48267011c5d240f1808e2eb2041c0b5006d01fe04187450a3203c41ef8c0d002e2fac5ed91490f9e1f4c3ea84e909c604cc2b08563104e35fc90291a5002a307c15382a90f06004403f87ef1f3503c604187450a3205840dc90bb0f2e421a041c7450a3232741d5878303a6020c1ef8c0d002e2fac5ed91490f9e1f4c3ea84e909c604cc2b088271afe48148d28015183e00441548d4100fe2074793407f96fa14640c4807f01e22e1c23285970c0e17bc386882281071e0c0e983ab02c2327400a80170016010479d407f8a32062403f808301e209842cb886f094a17ba3c1c7450a3206e41ef8c0d002e45243ea9205234a304460f41b983721d16549874510821e0c6408739217e2a4c3a288410f0632041d481d302c242ec65886d321812a4e3a283a9193a21040e9800b00820054420874502c23d740e983a90e723d8465886d31ec51e0e54987451082074c00a8161193a420c8438f510ac627ec7c981890e72422c2768cb118964234185878295271d141d48c9d1082074c005801500823d424fdc3a92309220e00b8fd890831d1400888411dd23b9c18b8bb115f23b1c3068d431de121063a280151082327444189fb1507158c00b8c5d19d5297e05a803d18e2122c04b918b0b5a2ca24fdd07121060adc5d883171d5e3e6c11e8c5291070ea4020800b1a8635ac4418dd90f79220e5d88d550f7921067a88f4f062e2ec457c8f290c1a350c7ac47e9802e3cb23a2c745215a33bc8404745802a32743a281d30756351a3a2c74520dd1e1e1d586d28e8b005400887451f322ec48404745a1023d5c7778317090a2d5c3a24783825612ec62a857916491d9614088828e7b0cf419143d98de21b5a1dac47d07a90c3e00185e2848711f40ba416182c21464187801104861e0c1ec82438e7a004400a830f02c2146464e82431df60ed4774473d80220c3c0b085190e7a1d943c1cef10f2e3ba23b2c73d07b3005418781610a32080c18a82a70eca30bc841831707b20a2a3b2c7ff100e495c3d680f501e60a2c089831700663d4405a81891f251cf618786b9875635ba121cd410756074c18a800b054e01047a88f29062e062412143b582660ed21ecca5f0f550c3e2f2816103730f6400880170a320adc52f877d0f5607840ef828b050e097c18782e903f21e1c3c18b47249e0a645f68bdb0ffe0f743b2416181ca327425d81610372074c00a80110d720ea40058e191df63aec02087390fd11ae600880170372058485b86b90cba1cf476b46b9a16a1ae4840473987521ce23f4c2bb0a361fa42768cab13f60c5c76847e99e26320478f47978c1a32a239ec0e50406079418a836b05ae2a0c363868b09c21cf23c7c3ab0e73074c3c546b989da0ed618b89fa862b080c0f341b982c2039411383150f1e1e5c15d83b5037241c4660906883730ea409580e50cba178c42081b90d723e421dac2bb0a360ea400880150bca32d439c878b0fd20c5c30689fb194a0ed44ea47e9a106215c3ff92571b191ce615d83a9002a04ac072878b108206e46b589310c1606245c687391e511e5e00b8fe7056e2ba400a8ae28f1f039411384bb0a8242dc28d82bb13c2277c3c546b9831224c218ac1610bca1ae427687e9002e00443cb851b057627ec2608315061e0c5c3ff880724ae45ac59687ad01e6342c14382eb0f1e3f623cbc4ed0f2e2a4c40387ad0a160a2c18b8ff2952713b460284c115263c82574d0c1198242323cbcfe7056e3fcc18b828b0f5647443cb4ae39c3a3d8c436c0410f791e3e350869f0492077c383825f0f1e21b23f4c6b909da058485b873d9abe27ea35cc161216a004435c873d0fd2364488947e9996a1e6685f860d21151cf68919161227e0adc66046b980221ae477c450b856e41ea230c3a90f1505860b081d30cc2118400887251dde080c0f281e7047a0a9c840828d862e2caa0b0c461002e00443cc850b02c241a430685e5199a3b9a0b0c661056e05842b182b7051a1bc466090888a17142c15b8fde8a1719842b1828d0de23fec0b0c4350c122b8c28587e909c246940b0873c851b33d457484e1051a45b23ccc01108c235b46be85631b22301440087e720d2183420d87991dcd364678690e507fa183465e4d7d856e004400a8d7d180a1ffc40392570f5a0a2c18b8d8d9ea23ba43b383fd0a1203d40798189022602a47c94d7d856e33048454d6da0de0adc23090b5180a201c3d6828b1abf0c5c840446188c235b46af4d7b80223bc26b7c1d30da535b66ff81ed18aa02926afd0ad08c311841d58d5f0da535ae0018de10f79357e00187bd1a9f005c6ba48418006) (q (ReplayFast.packedGroup 6 0x3a4205cc1c700ae07140e18a89010a0db402c922f1bbe1c4c54f81bf0b9e16bc048803f0392294405f85a9154204ac55285c107060dfc1b985b9044601bc05c8a8f04b207540ba8701110e222440b87850aca12f454e816900362a2c01c81f70bca2b2205cc1c7038a22f40e18a89117e08544388a94812307140e381c914a22a4c5f8405980ae02140e281c703862a243898a9f06da22f40e48a51117e040c0058091151a09ec02c80c5054a1d042e784b315360f4c54b81bd15320f1c02381531cfa104c5504091838e071402b88bd117e070c54481031bbe021400581c914a2024425b80b91526031413a8a8f042a2a541158150817307140e381c900ae2944048802f117a22fc0e18a890206377c042800b06da0a9c590805b008206f454c85a90b5e2a8454d84131aca371c05c8e53062e08643d440b9847a09140f28e268123071c0e28057117a22fc0e18a890206377c0428713153e002c0e48a51152e00e413f8169151e085454a81510b9e16a42d780c515422a6c1e9805b00820f1c54c84131cf902160e281c700ae22f40e48a5103862a2445f8085157207140e38057039229440e18a8901162a3c6ef8091151a085454a836d0172070409d805d0682190c0ce413b838a071c02b81c914a2070c544808b151e377c0488a8d042a2a5404288bd117e0e444389222812307140e381c900ae294405a8091072220aa048c1c5038e015c0e18a8906da072452880b9038201741a58aa3016a17041bd83730b720b5c34882350c1e1bb443a925b101e2a9202bc1b700ae024409d817e812318ec02b8ddf0b820e0c1bf837b038e072400d887b0122075426a834d03c604f452b8a550dd6297209ec13d09aa0cfc46541e3827a135419f809110f618ec0db8ddf038e07240f188e7118504f626a833f072621ec31d8057036e0db46ef81c70392224c0b4813c912718ec02b8bc88123015c0db836d119e238c0488183034a0b4a048c8e310f618ec0db8ddf038e072419f88cb1126224446180910015232e43d863b036e232c6ef48e7810a1e72471c87b0c76015c0db836d1bbe071c0e484d507260cfc628813d918603142e781bd027a1e7226ac1b7119e21ec31d805706da377c0e381c111c6060c02e813d077a135413a82730065233e43d863b00ae06dc6ef839907220bdc5e488cf11c704fc0c148cf8066232e0458085038e1e761de84d589aa1e7400548c394b2295c10a8a5a90f718ec02b81b706da07041a48b8d10570e64118463b886206da1a2c3ab074e18ac31784b108ad0b1e0e982d280af06dc21881b706da071c0e48057016a00f444980331122002c081813b037616bc415918a80af06dc1b68ddf038e07041a2806100ae02fc0318bad058e01740be834d245e06f408185a90b5e0ef408a887b17d634f44648c510c7521ee0e388e311e2232c47c88e70c5e185c2098e96858f377c0db8345017e2eb402b80610e260db40e3887b02760ef4461800b150a0ea447684d504b237d470182c9058e14641f4901491872b743ce487b817e0db46ef81c7245e040c1638c51077a13545f5879d919218ee10a88cc89ab232c10a88ce877b236446d800a868b06dc1b68ddf038e07040e48bed0066295c17b816914b2085452d813f032a06f4140822b8b5e18ea0dbc1c709aa070c0e48a53068a018c55a806115520ef446188c1028a06dc55e8ab104562adc08a84131bf90d160e181c709aa230c46083bd1bbe24d449c8aa90f3a061419f834510f62ab249cc349046124d60e481c3038e13545298ddf04f609d45548aab042a2ac41de81c3038e135446188c1036d24ae1b58b5a924f12cc22b481384f608c226ac4d5102521ee0a28d731c22379c1488b1d1c29204e6b980131a5d1bae3ce81f314e21bb20a4c8130dd505160a48145001513561de82f90392070c43d83bd05f224e426a817d1bbe07040e180bf032a01741b58927126a085449549278386377c01f82f9024a03e45908941042a24a226ac1c3124a249c26a4939877a0be40e481c300c221ee44b889909ab2c8409243bd89aa0ef40e381c9038605fc05a8a5310f6136617c84d890f707240e188971132002a42ac9371272002a3cec2291a5d186e43d87b1053113561de803d02fd0ef642a879d005a00ac30d8ddf02fe012402b80bf00c60ef426a8a6b870e49824a0c933126a002a26ac23d05f206542e583830382070c02e834d128208545f38be509aa2fca4a0c2f903862494493800b01f22ec21dec79d02fe015c42a861b05f2070c9308345077a2494493868f8016136607c8124877b498442a879d02fe018c05f8057009200b42e5838303860e1c1a683bd17a62f445ea84d5876649921dec2f904b2074c1de812501f2002c1df83ad0a010ef639483d703860ef434784d5175e300c4a08d3d01f232ec70183e91c3513560e9872905f20eb426c8d3d09aa178a347c68f06f203e469e85dd0d19136626c84d70cc631223cec1c903861e745d28a6a946b38b41228d6890ab070c0e38ba515621e766ef8db7062e379a134c33f064508ae6ef81c7038608ac10a8aaa845707240e181c714a628d40248063156a172c1c1837b038e070c3198abf0c2a09a442a879d04552fc606282750c752fae05a8bea97db00cc17b8b8c97d70db455c922e97b712cc0318458976307941694a938972) (ReplayFast.packedGroup 6 0x474409d855903c505c60e881cf1d4a362c66f87a522fe0f2c00783db006a344a09ac0d30a0604d40b88d8b002e39ac6d0837282e300641e281cf0396174c29d810f07de032c00082a701a605fc2158559027608640b8417f80320f140bf83ee826b00641e283ef01960e541c6813503c70c8c00e413580320f140e781cb0ba614ec08783ef01960a9c06980e5026905c60e881cd0516078c3d58adb23a2353c09d8e6a826b0e541cd829f0a061b2c1e281d1039607342eb838d039e0c8c1158407006a04d40fc8be5192632445c98a7b192e2c8c63285a10932161c070817083f307e464e8dc1062e38e2115c5d30af215640e881cd15b6078c0fc813b0433201c3d682871bc20c5c60b8dd283f3372c18b8e4083c70e6c1ca839f071a0a2c3d5875f23a204ec6e58cb723ba362a09dc4c50986145c75a84f11b31034e00c83c501a6032c1f780d31c0a072c0e780cb0212042c28482a707060dea069c21901a6073c0e5813b021204f61d38cbe8277086409d8003177d04ee06982d104320e6c0e8839f039e04ec01980350806082a09dc65d072a175c1cf838d027a04ec0f1922b0de247ea0f1c0d305a21a4410c866700320f140e58395073e0e340e786c1177e078c237810b064609641ed8509003a18f43ab83c309c2346c0fc8d8a827707440e5813b0c66025209ec22b0276121409e422b81a60b441cf838d0525034e10c8019078a034c1bf421980320f1410c83ef0396073c10c810905a2175c00c83c50456101c1cd81d1039a0e541cf838d027a1e1c0018323041600d409a885511ba27bc48688a712be008c0968cfe845708640e581cf02120b440e781cb0432042c2848109054e1b0400c83c5072a175c1c6813d06461e1c00e855908de1024152822b238a36fc18b8e1e88df0e6c0e8839f039e00d49418604843300641e2821903c60dfe2e9839b03960e340e7853b05aa043a10cc78f02fd078e00382188033078c1bf8019000e2efc64e8dee86ff0dfc6fb43ef8ba6072c0e7853b02150e0e00280030da50dfe00c873915a50dee0e581cd02b230540ad40d383a62efa00ccd7501a60dec06581e30ba607440e585d7039e0dfc745810902160a9c28482870f56474426084c509de156473b8019014e35140068d1c86ff032c097c1cb039e042433a810a81a70e541cd829f0a06078c0e681cf025e374c14884f1170a034c585412f83c604bc1bdc2911c2d04be1ca839b053e140c0e881cf025e13bc2788e771d16029c0078d1c825f072c0e68b8517ae04bc09691d483c73a040f18d8b039e07440538373801e344a152c1cb039e042408582a705a2142429c8e2b1d0208ae0e881cf006600d40f583db099d08663c3817e83f3005c0078d211a3a342468984fd0a29078e6c580171cd506de0db8c7701d22f720dbc0eb01ce2fda09ac1b7026a398a0e0c5590ea906ee35983a0836f04d473683e71a1106760ad832282ff03340bf413d8ba60e541c6813c82ff174c1ca838d019604f20b6c17f02a20e9c0358003007e05b42f1417f83a20734000806a82db174c3328579020505a68b9821c82a7082430141519a9e37ba09ec323199d04ee0e881cb012d04d65438d1707c23a1208ac55906160072081c5d303960e542eb838d003a00641914101808a027207cc1fb04960792077c27f019102fe2cf870704de497a048c10d037502261df8500810b129c22b407d882615f44108059902e159a02bc0590862070c0e2805700b201f40e48a6111fa23fc17c808516c60224347408581221fe402b81c50386016403e8b8900e6172c2dc808508dd02460e181c500ae006c02c807d17120724530802b16aa02fc5b1809116dd02fe3c281c5038623f447f81c914c20e0c1bf8089001603e405f81f701de07543488226817f23f447f80be81df49bc0e281c30b8e0dfc35e837916d502463ee926f00ae07140e18059039229840158b5500fa2e2403982f90b96171c1bf83730b72006c0778691101e222c3fd846f078e2d9404886a50d7a2daa077c08507de17942f68e0f16d5021617c83c716ca0404092407d80b2015c0e281c90386006c03e808514c22e240158a9316aa2da42f580ef0f0a21343cf40ef87060dfc0fc40b98b960e0c1b985b90c92403c380407d80b201f405c836d01fa16bc0df40b980b2015c0e281c90386298447f8b8911fa00ac5aa80b9017f17942f685d516d502e60e28057038601640e48a6100562d5405f802d0172142403e845f1bbe006c07781d518a22d641228d670ece358c301864d146a182c0818d5d0f22165c2168ad51ac9040e1c1837f02061e140fc41039ace07140e188fd11fe117c2e583730b722224426816d16d219345b78a35101e14842ec8d4d1aca03e440e40ef838a070c5aa838306fe07dc3c0925b038a070c1b985b90e022dba03ec07d017307140e1805700b210c43948b64812317942f68b6b0d4a1b3203ec50902ea016402b81c5038602145c48b63078e358c6ef80590392015c0e181c514c200ac04888fd11fe0a9c03e8733240a1d7405c8b211b86393c18b81348173071c0e180ef1b51024611e824503ca3892042c43100b3015c0e381c50392070c5448a5106da02143898a9f00b206fc91785cf0b5216bc5508a9b012202e45468065153204542098dab020605d473e4103838e071445e8519150a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fb43ca810d0ff2269c4ee89c111d228cc48981d701aa202a3fcc007021a074c3fc89051212241c48a88bd03ae1d64405c0eb1f651fe62c380a311a21d6441e47ed92d2231405189008f2b16b408485408e6b0e4439a84af014a0bec36486f90d5e18843c9c5ab0c691cd633c86610d911cbe18985a3062e1aee0cf819b8336203a1bec59d0b46290209cc66d05da1aea040c1390b4e16bc2d5800701020df40884081810240521bec5df000e074c113810b05f20b541b286de83670d946f840818272169c84681b306fa1cbc0408487229d1cbe12284871f590df60d981d301ca089c2ef8007027216ac2d384df211a0df415b808113be091428c8fae86fb06cc2ef8007027216ac2d384df08be42343c18fa906fa454c122830b0f2a2d3a0d9c48d0273177c00381d3007606cc0ba909d0e5e16a40d881ad09be089c09c82b713be278c39a90650ac6457a39ac2b7211a1e0c28c9067062e2c4431e413980761cbc0d881b302711cbe0d9803b000602743b5901503a606cc001803b013a1dac113823d213a01cc2c7908d0f060adc49887a906aa0c5c0d08775111a203c4f5461d8bbe16a436f41b38076000c2d285ad013a08f40d9808121390df62ef86de810342343c185df056e02020d9c003007616b404e823d012e09d42d2908d0f06177c00386df0dae0c2c1b3834104420c8c798878d0f2618d40ad916b23a240548c885ad0a12001c2958109023e0bfc183837d00c643242ef84c109c20f0c3458b908077177c0e9803b0b4a1cbc31e403b8c7a423401d81751f5a09148a781d315ba06cc113903f056e277c30e85a9126203a409288d48c3b453c84687830bbe020630e87a88077177c003863d047a1cd40d98fa508ce00ec51584df0102146480a473583a6177c2d2872f8c6a09dc12c83670dbd06ce0e9878103661ba431a4081a11a1e0c8a980810f02061c0d48735062e419a040d15303a6089c3fc90408077119c11e858f211a1e0c0e985590b5247dc0698a310ed624f41aa87e50fda1c1c40782270e5e45ac38f888f13b602040ee803b1aa11fe615b89da8fbb09cc12c47bd87ae0f542d5879f88ea02923c1c60d21191e0631e876b800e074c0858e0702211d762b183170ec113762ef800709b6169426e45278bbe001c29381750b4e137a09cc187205a183481c85df000e16a40d684df1ffe41042b1831702721d7c2ed45fd83a6006c0128023136e254c2fe820c8eb3038406e88bc8d5b1ab44be47578bbe008417f8cb8872b12bc203839508a91d560e98fc31f923b347e883eb03de257a2f3c97112e6179c4af473384f24a0a1cac4af014a11ec1ca829f02e91c5e0038003035a15c40ad46eb9fa608a479544f59722428c86384f51f9d1a3e0018235067a1a3a356c98d01c2240a347c06b04f608ca274c4e9226213c47f4467d90fe44ca33ac33d0461190e31282348c770d2c31185d784fa08ca2eac493082611b22e9cf55086a3d622dec5bd17b1172e03a89048b9300c494145c7943a035c47045c5809e01444c445c1846a18a413e823080fb164c249807c8b7b429c21b90bc8b730da466345a183a6015c6eb81ef1a01159e0ba8b490b4e0292187c005061d040e0858103022114e63d287ff19cd05c628b87a50f5645fc8e8817083ff478438c84e11a2107ee0fd81ff00b914c61a6926089b33bac77c82911d990ffe25383ff077d135632f84fd003113461d68ac6899f176486244c988ce46b200cc01909b512fe74181dc88df12a4222c4b50c6910265008a030bc50fe63da80a48033006433e43f3803224aa1f7c01914e90f4600c86ac879300643c1439f8032245a1cdc01918dd0e5600c83d0871b00643b54383803211121bfc01910d90dee00c87bc845b0064116437380321722152c01915010a7e00c883e8527006458c422b80321712112c0190b79086600c82248423006410841db8032076a0ccc0190331065e00c8196814b0064052405d803201720fcc4ed0eb107460088ee8839f0fcc22183be839b006402283d30f0610aa0b6caa7146e09220a8c31509b20fe209ac04518310456383835d15cd040e17c812881a7183420d40a79146075c44f401983a204540a881cd15b605b42298019000212fa00cc135022a05440e681d115b605b41d380190ba6073c06980a71a7a00d401f83bb0206102c6b78542826b034c0a8839b03a20e7c0e78033026a082a0f1c3a70da504561cd8395073e0e3408a923a82db07440e6816c83971834665417f808a299a0b8cd71110904ee27091ac826b07440e78403006904be38b81e0822b004c6ba410f8de21a2200ccde9003203341d6839b03960e340e78109021614c416a81d3022a043c26485e2822b00641d680cd039e072c084810b07360e3429882d509a2202a087c66509b9034e681800f1ae9007622383be8033381400c8cc3003a04bc6ba401d803a043c06986d30031043e06581cb039e000c08581090a120a9c1bd40d381a60e9c73b80171b29007600c8cc30396073c08580d30032374c66181cb072a0e340e7850906463924084801d062e2e2a00cc0d300320f142e981cb039e14ec08782a707de032c281813508be05c464e817f1d6a39dc28b81af07b60f243ea91a510060a2c08a813a82ff117c0b885030ba605fc1458cdf0616360c00e9259078505fe1ca838d0f56) (ReplayFast.packedGroup 6 0x15fc4ec88a313d224244f285c501aa18440b0457f8afe15b20a4c50103a63bac0a487f31dcd05262ef817516720f2436b409f80ca018436186c7060a0f540a4809f102e257c064856d0fe63baa40bc8170052009444d481787aa15b440587f39d9a3bbc77d8ef51de60ae428b8b7d0a711f064d9857f85723bea2b6c1d31dcd05261ea806500c21b1c18281490a4e226c012832a8a4f0324195ceef17023bb20a4c061060a0c0417d89d512be26dc06481490fe627ba0a4c301136e0c1403086c707220e2419181490cfe1f020a4c12b136e199c2ef868d142a140419984bb0aea283c2bf81490ac903260118029114d019603086c30d8e177c0038003060a0c0417d830707220e24064852707aa027c03288dd11aa2344462832b0cfe205c052880b050a0ef4191856d0dad205e47b81d3097212cc47988e10c5218442f5916322aa0ae488f432b8a4e237426e88e9014a12e425988f311c217ac1d890a480cb03241c88399065608cc1188065102d208e2a88555140d205e2ef86f10c5212e410c86d6865703242ef839107120cac19185750262382a195c0c90bbe0cac2ba8e0b0cfe1b723f1c7e307ce0fac8a0480b9dd642441f390968ff33bec15c8ee686571b1c03080c90a4e0c1418082fb07224984195890d120e2404484890b00521fce1428eea8657071c36380610192149c182830105f60b7c19587f301aa035c4d98953137e26d44db897d138209941a88555092a19fc4e687090b1a0c32293c4b7081a149c05247f3813e1d521cac5a9035a0e52319c2b705723eea0b2c95700522752064c06102ca12cc36383990192031c18084b30bbe265430c84530c422bf222bc0a5000e16b4084854107aa1fcc4ca41b791ca23540038175021a23ac20688dd078e42dc80482bb2121059603086c30d8e001c182830105f60c1c0b283bf07aa02240db872b021a18cc46a88dd11c223a447588e507620f1c22b903b056e4502395c5ad0a7518ce1ea83bf000e043439586330f8226da319c6330fda00a4777472b877e17bc3e0874d0e561fb64ab80eb12d91cae0148755002e3bb20dbc3d5077e001c08485410e5603a40db85ef0e9a1f06503879581ba1d523a6c795078e1d344b3479592da1d360148ed8836f15040748633036d03a607489df01ce250a395c00702120f541df88d511ba238447488eb11ca23041d883c701da40ea074c0e901d624c2319d03b207a0fac76e41b78a8206dc80443e9921a24541e389108533037406a891282cb018436385df096e0294206840f02ea0f0c2d281318cfe1b5a030c6c30d8e199c00381d3060a0c0417d830705be0e441cc801b006600e425b80a50b1e018433f813102ca101c1d783bb09fa1e54086829907d218cc51f88f712ea03ac2a5811d0236075c3a689af166e2b74045807312960d6c0d14633807200cc1c8839906661cac31988e111ca1624249874f0f821bbc22087f110f91f0630786110c2e19641198aea8e9f012411881851192015445e472b87220e645158a1f0b12124c39586ef10fa1fc42208049046206144c7805512291cae1c883990c1e184430b86590466313a319c1c70036074c16f8391073203ac2a5811d02361d3c3038ad90c6616242c68963121e075c0c289a3016a2b72319c70910461bbc30786590c66286c24b8a228c67124c24e8a2c87d323544ec89e913be276c0e3858909261c24199854b10422b64377860f0c22185c32c823318610a662ef85a70dad05be0478adc82cb00e401984b7014a149c3958500826300e401984b7014a006c16f89b311a2254c4e68165080e05bc4cc8217138a04c44e742178b5618f20b7c4b707220e6456e808f016a350c11887c30c5e26520b2c70911a2071c4d9858f0036001c0e983bb07ee13f44dd87950b1204344e280eb0a96046c303811d1046075c249849d133226fc31989c8823b40748118517203d028e05284070a4e1402030c307060a00e401984b7014a1b0c36386670bbe074c18082fb05be0e441cc868d09ba028c1e183e9016a2b740b78165023a0a644d9899912a6241c0eb80610b6a43a44be8217042a46a214cc03300361f0446a829912ad1f0622b874101ba3fe415c8ff48e8323140eb88cc88af074c83641658006059403782978de208ca08ec0390066199c08e890700c234dc32c8636823b00cc00d81d308ae255c46289511202071c2a880dd06b2018408e894f0e9e2d1c197825d249e0e1414b8d790572366a22bc1d30532235446681d71f8613bc839429983a6154406e811d0e9e493c14c832f08ae1c5c0eb8fc28e2f2604030890888af25ec030890482df0124019801b03a627744e0896911d228744d381c704be075c1ac816f122601844c6832f1bb61f020b7c33101aa162c0bd8d790e8e05ba1f4c6c7060e0c1401c8033096e0bec18086c301460f0c20380a50bbe0e441cc83890e82061424481750e2e16941cac3230dbd028e0038039006612dc05284dd0036199c16f839107320e543a0818508ae0ebc1fb8795021a028c51989dd138223a448980eb01aa3ec2051c007021a0fa40518909120e24543ac80eb1f610fa646888eb0eb23f5c1f48fce88af101c6a18456872b177c3468039006612dc052866705be012403180b515ba1fb4378839486570cac19a833118591fb600384dd0072006c0e983af07ee)) (q (ReplayFast.packedGroup 6 0xcc25b803888db1114183846d00bd149e329860288db149c23680c88a4f2374013889108db12e431a443b91ca00a4502409f834a0422030c6530c69017e182805f013e00643648061060e0c044a9848903db00e426c405f813e0c1400c82fb060e017c25484ab0c061b2204fc06106020c144a9830700320bec0f6805f095a027a0f6c1ed060e0c1421d8039096e02944b386c5118a0bec4ab80190bbe000c35785370b5a1694491842b12de039c805841312c61cd436b443b80c20c041828953057b006426c41ed860a0184180895300320c1c04fc03309b101861828307118a0c044a982fb07220e240308457013e1b1422288c508ae259c2e781c712ae177c00383d512be1554012889b097212cc4b88963077e1c343f1828512b60c8c095807d12de05542ba86af021214f204fc305060e231403084570602254c17d80190d92027c2f285cf118a071c4ab800707220e240f686530c72150c4b88e2f15ba042438684b7034a226c191826f14f2256c566816a813f17944b38491118a071c4b685990a96194c31c89711c5e2b7438684b7095e01cc44d896304de29e44248853057a2acc414846d087602ba030c305060e231417d8957000e018404f810d12da1fb480a869912ed126681885172069027e00c80610d920c1418382fb00be02942c788c512ae16b4491897701ce0d6c04f895f091317dc31a409f9246006c1ed80250c06226c3b6807303461dd4446819280c30c1c17d8305014a163c00d88c512ae0e6434886c500c214cc2d6840d12ee248c4af835d01ce009444d80c700e6328a030c5df0d5d017e05285df1a9223144ab8007014a16bc2d58977021203a4220896c8033177c003830505f60c1c3618019013e017c4ab88c500c2115c05285a70b5e16ac4b784df021203a44b68699208212f4098896888af12b4254889b036f00944af4061860a0c1c02f88c5013e006403086c305f6115c0528491095a06dc254855512bd115e4628957000e16bc2d5810901d225b434c8ede836f017c182889b0602254c18388c50032018416f8391073212ac253897104de057c11982310c52012433f886f01ba25a20afc96312e2226c001806d129e18b402986151d89017e00c80610d861b1c18282fb060e0e640db84ad095212ac02f80c902be03244ea89e50bd63bd2228c2bb056e3c3a0dbc007014a16bc2d5810908a2235446088eb01da06da228c0a50b5616bc07481b71db2008c0b288a3081a122406341b79db2074c5ba81b72001110634c9014813f006403086c30d8e0c1417d830712ee027c2ef800703a602942d385af0b5623ec4f5810909be03a45208487081a047450b8029052f3bac15c8ede813f006425487bd060a25dc04f805f8032129c2568491060e017c470409f8d86006425484a7077e12b403086c705f603240af852713a900661828019013e259c2cf8976813f0c1c17d86c300c2006404f858f014a0a5c228859f088111460af89da8883006417d86c30b1e02941838061013e0a5c0af89ea853f131c34642978052008c14b859f117612dc50b4297940a12dc45741b783de0ae4867409f91ca167c47d406596ea3baa00cc0610d861b1c18282fb060e0e441cc806500322354462889111ca126402f88e1013e2324119823108a61144207815f0293009c46e409f860e006403288e51122126402f88e1060a231418082fb11aa018436186c70bbe074c04f868d245a0f5446e80270ff2202a04fc305060e0064462830111a2019447288910932017c47082fb11aa018436186c7072219fc474809f0292057e2bf8eea8293009c46e84af014a06dc26e845681473f0c0f78fd0813f061445e8759009e3caa02fc307060a231418088d105f62354333800307220e64216805f0cfe23a43a7829700da06143ac8f2a80bf224413581c905be0e441cc88f70e120ccc2c4805f119208cc118860f00921bbc43e88810e4e317c057835900e62b74466405f885a000c11180530c2e01b43178f5e8033019403086c30d8e199c0e9830506020bec16f83910732027c051895712a6259c44d8499003208c44a7832f04ce017c4b1805302be19fc4ba81490c2e3dbc7bf82b91f11057e4a98969030a154406e85831202349c0af405f895e0294207840d077605d44b4829f0b5a15444b7892312ee15ec02f4019860a028c4b380651136126417d809f00c21b0c36385df000e0c1c220801912c5110602483050602254c03086c70cce000c1c88399085a01b411986f10293183c2168629088225d2051c0a3013e019403086c30d8e199c001830105f60c1c1c883990712008c45188a1115e05240248611115601b424982330c1e196433f88b90c5211061998589096a1bbc207887d075e1fc422046598bbe1b8a308c5df000e0066257840f081a0eec00c845702e9052645085df03a608c45ba8285114a0c8c0788149115612bc3e186e308b1052644e81d3085a34dc32c88b50c2a432c0f790768147027c03280610d861b1c182830105f60b7c1c88399014619fc0a4895712a625a42bf80dd1da5052677581490afe277406e8ecc82933bac0e989b3114226fc3e089c1093209ac7878ecf0aa20aec06b811b120e1d4c0c2872717c5028e33385df03a6000c346814909fa028c25784b5084e18a4119806d030a3bac30887c113763c1459e8f0a8c23) (q (ReplayFast.packedGroup 6 0xc2c43484c282a30f5c0a883d48f3b121c3cf408f895a023a3bbc51717760f3c8d6866d18411d4e31a863d04ee31423a7c2bb03121d2e5e180f50e96218a3a0c2cd0dc91cee1ef821b8c1a086a39ac2530f111c8e16884f683171acc29082bb031501c6038862f0f3614c2381c703002e00540088eb88e071c0c76a800d1e651c0e009800f1d8110f621e8d2285b31f5c8cc82d880b7080c02d46ef85762caa265c0450e450c6e193828509961ee418d439f86760e7a30dc5a7094e02920b9c66f02e6038430d46c58b5602921ffc767047205462d583ff0149021e14887a318fd016e0f283a708061e440a88037096634f4043805b018908be1c3839304b1056e0b1815b067e0612047c08f045d1b0e35990cc8d7b0bd416a8387053919660ba853501491926223817e888b11140524645807200cc25b840683770ae40dd461187260e6414e45fd88be1c122f7c57709cd166610a9086877b166c1de416f8b3605ba2c3c28105ee01721cbc0d70b0e0e5c0bb45918eee009c2f586448aa3168c03d8ca28a9f16541ae8695101e3a1c35e411b804a0b942aa811a818b09d4062452f8522415a1bdc629168618b2187c30f06f512761a0805c892f128c2aa802505d60354437446d801216bc2d5810a88cb17dc36644418cfe1b3a1dec693101d0e5633f86ca8273153c09c42bd897a16445e64127860e049a112c03d106a0d2403541ed877e00dc2cb838f17b5065e18386ca82df1a644074165893a191a08bd0b31eae08a48404115883e2d4c0cb801c814f1124112405f95ea2212011c2c30a4203ca00cc30505f60c1c2ef801900be029c08a85cf0b5e16ac21d86af0d92045c01188d502ca17dc0f640238bbe1abc01180e9118203b4475402382de0af401188fb088223aa15ec8bb088222c20b7c16f052e075c80a89b10d3226a214bc1d3200107b600d839911aa008c4518619018d045e08a801905f6029c2ef85ab0d5e1b24183843b0b5e0c1408b8033007205bc2fb8636822f074c08b82971dcd045e46a80e91db10456053830505f60c1c08a88d50292059408b41498952029208bc30105f604544d9830700320c140f64115814e017c00c830506020c1c0528491095a12a4255854b0c0602c426c88a1139204542f589b6822b09ac0e98f090a5e075c4cc40b18192052444840a78162029408a80a71dd60af40e982fb060e10ec76c82b71dcd029e15e80a7022a02c402f80190bbe0c1418082fb060e0e441cc80330d920294348858f0c7a1abc56e808b0a5201cc05a8231077a045c4728a31131624f4383832f04ca119208bc2df022e0ccc0e380e707290cce47d88c911821c1c1ae8703065e09940e18b12822f01cc052843b0b1e0b7c08b83332009045e0e38117072b2534492870706ba0e5208bc35b03461dc43ba8607111a045c38180dd0a0628ea1dec8d1137e273c496835d0e06039c53942bd860e0bec46a81c7060226cc053805f00320c1415e80330d921a444ed82df07220e6431e89eb15ba022c38380b5126208c41b18981072b1c0c197826516250af617d83011366045415e40a7822a02c400c830506020bec18386c5014a10ec05386350bee00e414b84d913650a5e1de829683ef09b41328990814f179408a805f03a60c1417d830705be029c4ed8ee7007217dc4f2826d092e07dc3c2884d0c91029e05380b1014a1b1408a830505f60c1c1cc8395091200e2228c00700061e7221dc007021216b40864395800e074c0638eff08a23b6c0d88108814f04540e98305060e00cc77380b1014a177c00183910712029c1ca8096877b074c22882c31e2d029e02f82fb15ba029c17d805f15ba0ef418383050066045400c83010876266c03c8ec6887713642a843bd93b6075c4d242b38e82235208ac0b100be0064183801b014a04541de8891004e0acc46e43bd8162029408a801b00be006406482b389121b24206853302e9045656883990162006c063807308da017c00c800703a6000c18282fb060e0e441c481150d922dd4159869108760ccc0148165050a27bc31e8a170646022c1ae8703025607d442a433380e6001c00183910712235414283bd11f617bc191835d0e06230409581f5911a1dd456141158b1e0e64058801b018e01cc236805f00320bec18382df07220e242f2859911aa239447988fb0e0e0d742f788c10386193437c823311ee23241998265022a32143c2925b166e07d438182c3034517be2ef83948b331b141cc80b10036031c236805f00320c1417d81c7005218d42fb81650b3203ac0738a0b0b5a24da2ccca1706ba1c1c1ea858f0bbe001c0e980030b3202744cf85ad036216a40eb8a0b09be04722ccc073000e000c16f83910732022c32688550df208cc0d18a15130a2cdc1998265190915fe15c900488db006c058805f00320c04183839911a217f401488a1136e031c05282b315a217dc4e442b38d92319c20640b188da0c1c182854b00be00640018301057a26fc22283d5136e02c425c84b31392180c21383bf137617ac78c8f1b1e3a0ec42f784131382463c4e340b1860e0c04182854b057a234422289b70aaa26fc17d89b30922017c00c82df114215441358add00e6149c05886c91dd61cdc39d869124b6181c08d82b30e06273a2a8c8a1137e074c00189990132075c03c8ec88a5f2b74039852e8a97) (ReplayFast.packedGroup 6 0x293430b865e87bb0f6c1eb83dd0a8e045c4c747858b12162c48f46fb927628a44b189bb1312070c1be836305d21bde132880a8dcf2a4400385df0d5e006436c8365058e042c1ed86d707260c8c2b880a50cae18dc13a8273006e0fb2279c1d3102d05860e28161147228545178a2709e62932364c3670db1192e136864a8cf7070c0e48a688cf30d9416a41679d86059c772467780f6068a051c0a31d99198e0c3850901d203b446a45a38b46328a32fc709093616244108ad90dcd0c0628d82c313bd0a6e32f86f10cba1b64343833b06020a6a026c04d0aae2d2c08c42cd8cee0a22164c2cd05920172322c5730845188e79482291f41166636283d68aa3198c26f453385fe0492271cd5b203510c62e78430893f00f405a8af882a30fd40a8443b812e2ca404c442f875a2bba1c2d0c705224252186cfb7070a3eea056c0ad06190fae44488110a490c36140830508721b3432d830c870b145c7dc430d8bc6074c1054295863e1b620ebc08b102906d6002848d036a095c04e40ad80ca0c142ee80ad0d1a1b3a056c3ad074e1402032c0a50b1e02b41d383ad070a138c1d4840700ca0eac206829d08761b540eb86f110ce48ac4ca81e50e22096c1cc82830b561b3401b8691052a0c3433c8a08861b00dc0f285dd0a660fac4c3840912c226844548a19141a0cbc17481c9093e151418643eb8a9a10bc1f5849b094622b2299c5830af62882217c3a70752205c4bc43eb8e0e1bec1d2888d11320bee0e48828852b26e44e189bd13a224bc2a6849b0b060e920ebc0ad074e0eb41c284e30752101c1c086cf0c8a0bec0f383ad074e14cc27a867880cb10bc05683a709c60ea4203806503ae00da032c0ad07560e9c20683ad070a0a5403283a9214a0fac195442f815a0e9c1d6838509c60ea4203829d0702154436743858cfe13fa14ac4e300ca02b41d483a7080e0a7421782950d9e0e1413b828303ca00dc40b4295860e0bec14a44e3860a0a0421c86c90d9a1bdc129878524f910ee13e8623245510be4b583b112c90fae1d383a907ce0fac84f429583ce0e9c1d48645102e10ec4aa41d785060e12032c0ad07520e9c203829d13e226e42cc89d7050a075c1c084390c8a25840f3806483af02b41d483a7080e0a744dc89f10b32275c14283270cfe28240eb830505021bdc48c86c883af199c1d483a7080e26e44eb82e1075a17741d5896103ce2dd40eb922b0c421024052858f211e379c14a9095212637ac27187b1085d075e4b082770506268401b81d71dfd166605683a9074e101c14e89b913e20c9c17d8e0f0d9e11043528a09143228341ab85450f0a258433d87e104fa09dc141898703ca268401b82150b3241a40f78ee88fc30bec37b82cf06f119ee1d483a7080e258450c870711be037433d88a905062ddc37b82570c7a1234052478585f60a0437b82cd0d9110ee0f383a70752205c195843b118d19e61d383a9102e25aa2a8c2fb0aa213d44e1455180720e9c1d484d90a661f8c21d88d7050a236a299c3ad074e13d4504443b874e0ea43f1802912ba0a144ac40ad815a0a761a3829c886312044ca440d8c421152199c817140d02b633c80ad0bbe20ac19986af0226074c00c80070d9e02941c28277107a063a1c2c6f124550d7e0648ecc8667006436780a50b5616941ec899483e7035406b89c0815b19e441581f307020de40528537015907ce33c882b03a600640cd81f304ee0a0c19986a5015a1b3a199c033118a177c0e986af05663b9c05280b10a6610320f9c67911a2074c00c819b118a0ba441586910c76177c0f9835f0d5e235405285ab0b5a0ccc472435f91f61a4435288350b3623aa0f9d22b0cf2006441581f3059e1bd402e41f3887602920cdc281041502b62ef882b0d5e1a4431d80190cfe02942c7883501ca0b3c37b828304ee02b445089c51382273c46889990a8a10c41b0892d086615443b889bf1022169c29184bd138d02b637b827705020a0c12d80e5014a163c31d8003015a265c4bb89b1117623ec19782e9039210c404a894d06be10cc03a8b371aae3212056c7070dee0a04141825b01ca02942c782a70c7602b44bd89a912a2269c44f88cd065e151417481c9086204a4494801b006e0d8c1ed838515ce066c3f08785034614940f98077160d02b638386f70506096c07280a50b1e18ec1b0883f086204a400d8057015a0ba40cd9229124a10cc44e40ad85020a0c1c9825b129e212444d89230ee601d439380ad0092013c0c289008def48ac37b805c90930a0c140889b0866248a41fc007014a20f6388810a906b00640e98379058e063c46888fb11920d3c1b5836d04161c1c19788cd1182231412e81c3101e0ba4589482b80321b32075c1d3044e285c50389b713aa237450580dd01d61a647dd44f3892a1c1c2cf84f2902f205c19583eb07c242c240bceed214a07bc836480b8e0e21ca3fcc54d0aaa2b5a3f8c3070d991b26182820a861b1c1c1b0859b061913ce2c1854d104a1fc4279467da0da41d41ef906e89d313a433e913a8cf31b4c2f186790d911a063838357099a2ba214ec3010d020a723f9c363101d1fb62e7853c8a5314a431a87c389620292371c4430149197e32e86e287b319741ec415782ae34a214fc65f0daa0a7a3e0c143073d1e8e25484b7012d1e7e3708803234a198461186d90ab2)))) (q (q (ReplayFast.packedGroup 6 0x65c3f886f10466249410a83ed210a145c27087671b4244bc2778fea80af0a74496800700061b544a085df09c2136c4a1802d00ae044449882852072454c07485191182453c093c7f10ece049a02bc94d1286166c00380030daa25041ab880f111a1514383802d03a6089c1028780805b177c00380030d221abc548801900ae00b40b98943129a166c3838195127e15140e286d512820d5c407888d040b169c30d80a512761244256858305f6225a0e2c545129a166c2ef86df128a0d041b283230af612f4163812b0aca03945e58818832b00b402b8a91000e19fc0ca85510a05065633f85a70c3605241df850682e700b402b8a910032177c35786910bc2001c0ca836b058e039410281c502e6169c30d80a508e2099451d840b02560582132c0070216006433f839d088105ce34885df0d5e2a4400c8057005a0654003836b058e08140e280e50dbe15441a08323025605840b9420586d60b1c07285df092202942d386df06820c8c1f983ef0256058452384a5117507162ef86af152200640ca836b058e03940e180570d22071436f834106460fbc09581611482290c52385450af61c3415e41c5800e177c27084db15221abc00c819506d60b1c072837d038600b402b86910daa169c30d80a5095611c42bc812b02c2081452089ff148e160c2a283550e1a0dc20cac02d1522015c00c85df0d5e001c0ca838707261bcc1a082c70dbe042c2d3838101c202920cac02d00ae2a4431b84ab00ca1b0432686f882e728ec33f850281730efc2798a16805b2a4402b80190bbe1abc01686df068218f41f78634805b177c357802d06d618f2044c99912a205cc1368265135618ec4bd402d80ae1b5454880190bbe1abc34881d3058e0394016808906fa0e7c05c4173933a2ba44a840b9800627fc5188921069a18d431d83ef132e26c404e807b042a3e4a044ca9100ae0a7400c85df0d5e1a4400380031282250c4a688fd125a0d5c2cd834d101e017492d80891246161c31a408984b61c1c1ab8ae90392168405c88970506251a016c5df0d5e2a4400c82c700ae1b5434880e50112001c0858a910bbe1abc0e9800307da00b40ca4089811229044a689ff1462285c2ce8355025a0f1c2a3819f0a4a20443b84089811209a40b989ef038a24da134c94313ee0716096816082e7001c001854702e6250449e8357078e0fac40741738a8e05843f9812d111227d440883c70a49015e54880190bbe1abc34886d90dae0d9416380e500ae186c0ba817302960cf40448269038a285451f894b145e151c1e383eb0fe509a647e891501120fa448687f30a8e0faa0a5c14b04d102262d98088838b05cc2ef86d715221abc36c836500ae186c0ba86910b1a0cf40e280898b6e166c2cf80891415071654885df0db21b5c357836500320b1c02b861b02ea0cf42c681c502e61c1c072869103a60cdc1cfc3630fe622343ba81a300e61d4a19bc943127a0cdc49b433d8c3600642ef84af03b615c4191833b09121b3c20383bb0d1905ce2ef86d71522001c35780190db20d94163810b00ae186c0ba80e50d2229044a68a4d146216740e18709067a0c8c39e8393064a0cec19f8997139e24842c68337142e12bc2e4821912ee0ba41cf817314760eec27f8ca1080d0e7e3078613148e17dc63c43378a8e0f1c24a8336867b1c2430d8a310ae2052c0ed80a51242285c248858d0a8e0f1c19bc7150f8d081649d8a2902c30df41b186ba811328ac49e8a310a8e0e9202bca910032177c36c86af06ca001c163810b00ae1454044839d0d9d038632987b08113177c36c86af06ca1b5c2ba832307262a440038019058e042c10c81d31942082c1f6846f14de1ec202bca910bbe1b64357836500320b1c07286d7067a015c102862f000e042c0e9800301c232840b0808906460e4c3d8922b095612e40cac0970ea502262b880a508de02220b0c5df0f821a32070c0190bbe1b6436b833d0d9e140c532819507261ec432985f7014a281c4c28a15136e169c19f890d01c2015430b866f02c1065600c86cf00ba195400c86cf064601742b88195014a180c20283ec840b00642ef840912762624513837d066e1f84333850d14ca1bea0cac0190d9e08141f6405787b60efc54880190bbe1b6436b86af06ca0cf431786910006015c37386c10cbe01740ca839f0f620c9403784390ca60f7437d821909360ec43c284ff127e0e9451d405787b60efc54880190bbe1b6436b86af06ca0cf400382c702161704367865f00ba0e7c19287b10872194c37d80a50432163c27f854d032a13fc24d80190d9e17943c283ed0036015c1f8884b0fc61c1c41247e389ea28ea2a6c54d0a8e28ca3d8c1d30c6e18d412c85a70d1f11e4052465f8caa180c13986368b832a4400c85df0db21b5c3578365067a0b1c07286911942197a19ec73d067a052c2e0822d0d1d197e33383db07ae0efc2ef86d70db234dc32f837d0fc21ec42a38a3f131e185c8ac83e522b51f865148a2706c6064c443888d15b21dd4107819f121e04ac13447b18f621c6c3c2465f87b60efc492894b1286253449d86170a8e166c738865e8dcf2a442ef86af00321b641b286cf0cce0f6c1eb869103a6000c373805d041606541cf8325067a34dc03786fb0f0a0f743d8892511fa252c08b80550c2e0f7c7c347b18936070c1be83a5132e) (ReplayFast.packedGroup 6 0xbe416a83870bbe05cc36c86f90dbe065610c81038bbe001c35a810302f710040b7c44d077d04e601680810112039c07680070216044417c817303a60b541c3838b0272177c36f86d90a2e1bc4119816120fa42640038003045242547a98cf104322aec060810282c3265c34989928273177c36c8517000e0e5426d909481db148480240e78112020402b802d0bbe074c076822701ce0f5c0ba8121023200642b386cb0292049c36b86f108f6198c81b90330f5e4092090c6930d2e27aa08cca4b0d32279a073c1d3044e40c4073866313d61a4c1bc89e681db00b42ef80070222042c17c81730dbe159c8484089810200b42ef8007011203b43b58111021626a417c81730db21b7c4fb8567224e085408c40ed83a6089c4ef80e707ae05d4243814881cf074c81882c321d5022602b8a4106c602041be802d0bbe001c04487cb01ce03943b58111021626a417c81730db21b7c4fb855901da04660d9898e81db0ca410a831922521eec8fa87750ced039e52081d3044e277c34a8a3d0032048407390048113020401681d3011203b43b5822713be04640e98cd71f4d046602b8a41011203b40c9888d0eea00b43b5836306fa177c09c9033204a067c3068c2b0256156408c86de827300b40e980ed0ed6089c4ef808915ba015c0738121824a23aa076c0891482020402b837d005a03b41b181d31f4e064c44687750346039416182ae81db00b402b80811352177c003807b00ea28ac45884ad014a169c36b86df09be065431b8a4103a6089c4ef8695147a00643668465072a309407681af08a90226040802d01120294090848d14550486016808101120294520805703a6000c22f809d012e16c43b582750432089c4ef8695147a006436682e70242119430c41218032277c05281d3141603b435f80b5024a082447580e70e9903b650581d3077e287c1d9902f21d20c048a240898006022422f80df812e12e430c408980061e8c50581d314560f3c25384ad0fb20efc50f809523720ecc11e876b205e09248744081805a427402b802d000e02240408121032a0c2c00385df09b60df40e9822702de27ac4ee89df0fe622343ba80df158603b428c84bd13c6159c89b8c47221503b60e9913d188e447206fc37d03a6089c4f587f3110e1d1c56c89df13ba001c2ef84db211a432418584bd0516278c3d587a70daa1d7c8bd89e9026e161419c843f01be2fe40bd4081805a001c044805701020a9c08880ed027227da076c285202a039c07688eb138a0de43ab4081805a0584860802d0112074c0e2808120f507167eb801721560f0c0ed81ae82c305842ef86df00ae00b42bb81d320b20c5c4e989ff044e0d8c072876b045e41ea0b0c02d2119022602b837d005a177c0038121038a1b640b0811113d6277c3f9888d111e496c3ba908d13a60814331853313660c9c1b1870703860c5c5618073024a0b7c1818add18be090404442058e5e40b20b0c5df038a1b7c2ac86d90242138402b802d000e074c11380e50ed6042c17c82d5072a0d3c0b08205211a08be18b89ff133a09142d1416186fa070c0e98161033e29044d889ff14961dbc3b88b370e1615243dc88110a46130c40387ad050e0c9c1768c85063a08fc83d41c5805a001c0e28195832a04420e2c30b0242015c1be802d03a6089c4f587f3111a1dd40b781c515860814623908c840b074c83d41c5824200b40e9822700ae277c33185331366423483d8057031200b40e9822713d60d8c1be81c31d5e08f411f81d3044e0a2c3d2916b03be000c174880b1f4a0c94198832f012a260438b881282df0df40e9822713d61fcc446877506c6408c8168161034604ac03982450232266a090c02d000e0a9c0888120827303b480a4121a02a074c285411983a603a61b3822f0645015e016894d0232015c074894303a6089c4988699202a250c0e9822712621a6428540e98616250c0e9822712620d740b7888d0d321c1c2cd80071cbe40e489680e9229e1464288813919e21f2c090821920c645442ac86d509221d843f5894a81d3074c8798b4902ea0294040847b22a1015e4a1894d005a074c08c822712621a6402b893f0bbe001c00186d91282071407488c10a6624b4142909c838b001c001894103a6089c4989039050a24b434280208233015c49f894d0e0e250c2cd802d0bbe001c00180e50ed604440858929054e0be41b081730db21b7c4a083950ab225243498549077a222444788110a4604648968215124a06ce31d86368233074c26188070f5a0a1c17683271c36317c83d823f2119015e4a68943005a177c00381d309c2136c08c80570dbe251425e8139044e06566c781728273250c00381d3022224c434c9153223a0adc8204119929a250c01685df000e1b644a58119003205cc08889310d3204e4333866f14ca24b209cc4e10bbe04e43a2868c82e7074c33c4119929613844a185df000e074c34389490cd21a4c08c81390366044209cd15703a6448c1139043056e24c208cc00703a6042c460822701d2410a02bc0070bbe138426d89430a8a253401681d300061b544a0835700ae252434983bd111249bc3038139125a05cc08588c1044e03a427d82f3208213c408c417389c21d5a02bc94d000e000c36a89410bbe138426d8943005a074c00c80570d3224c411382d50ed6042c1c3838b1252)) (q (ReplayFast.packedGroup 6 0x232430988f682431d6414c88e881030e441cc802b0712177c0e980810b521b7c19181ad04b21c42040c0910149015e0e989c51366015c04040c99df6003c7eb40918056177c00380030b9e048425584b1097212d41df819505da03241c4839100320af42eb86f900da0a5c124822f0b0e0bf40488cf1193108be01a8b49045e0bbe0588eba8193048432b84ab0056032417786f305f50bbe09084b9096a0bb401a84b1077e000c01585df0db21b5c1b4814b00d61c0a064c1210cae12e425a82ed006a4a0c0ca84b1077e000c25584270b9e17842ef800701921b6436b82110a0e102a064c4b9096a00d425883bf09562d24001863b0df20e8c0368325069a06cc1178249047e0bbc06485c30a0e13644e042ed85da048425581d300c2066c085812885f7203402e42ed832a048425c84b10056177c00183990722006417c82330d52046403682bd0df20a5c1248f62857b0e441c485df0db21b5c0aa8322832b193c090c02b032a04820d9c1b311c909761c38c5a849309741248988855f1bac79742978bbe0a1c0c186f3067e1b62143c5df028204fc36f419580322d242e781870bbe074c31b863508f208f41b7845f094e12a42568259030206fc1398603006e1b3435780fd042a02c477a80b10c5a0efc0ca832b1421085625484ad006e0a1c4624195800601b42ef85eb114e10244c28117176a0852090cb490b9e00ac2ef81d30d520a5c09081190c6e18d423c836f094e12a42568259030235842ff827319e2433c2f382bd148a065451e412183a60db46f841198242046451e4297852e12b431a4297852e0bb4157803485db074c10682af0bfd04860908a410d2a277a14bc297055f12a431a42978a960a5c15782c7857a29142f58a12857b17a42f68a10855f152c14b80b10c023bd214bc6010bbe1aa44bb8973113625b446285e712be1a4c0128f24809b0bcc0264287894e115c0af41b391d623740d988c880fb25cc44d88c512c625bc2ab807c84eb240c4be80d51191092612e82491205097613a804f04b909d644a8053121d09b64518285114901f60e4807c84d325c44ab895b12a61c340b54265878613cc453420f8bbe0504107425d915609262e280551139090644e8025119108fe48183e9022d08be4b6894f12ce06cc4af421580a618540c6420583a60812107c13f0db9081618180350419067e25c819e838b22c444e88af114e06ce1e3811683471ebc77b419f895a05cc0458638832f0d4418d4195932622dc512879b0c5a014c30a81171f12145c7c2417383a612b4044863882c30ac45d541398baa15f470640bd88f2000c12780bd0131049e15b909c80f3049c4948079112d049e03d8077113d047600c81d30bf2066a085c4b9096a00da081c003012a12b404e40ab800602ac28040dd894e12ac314408984ea0962040c11d0102442c28c911c8103146c290910280af0ae41618498805b177c34581af03a613d4199402b805a0204044802b00ae074c11389df05760ae4800405781ba015c0158a4106c602241be802d000e0394088810b05f205cc0cb89f681bb015c0158a4106c60204044837d005a001c0e985b50572277c11380e502160be40b982d513ee0e1c06e89c5064e049c095812d24c2245206ec1d305f2489416a402b810200b42ef800703a600ac06e822702160be40b986df0ace040c84085172109049e0cf8e310639040e0e9802d01ba001c113810b05f20b541c58387069e177c0b986d90ed600ac0408057038633c426d839502061c2c34989ff1362049c34286f1027208cc930832705da265c490825d025a210c6424127805a074c06e8227000e068a081c02d000e177c26d80dd03a6089c08582f902e61b641ca86df04320b541c3802b00ae27f409381030df1049e0038cf10f9e498448e812d17f6418206ec089010200ac2da82b900ae00b42ef80070222048408c8019024e1b2c1ca86830db21b5c4d9856702c2037467881251076198c46a890901aa3ed20b0c5170a3640a2093c5df000e136c4ee80dd0a2e146c25e90290ace278a06ed02b0a42198c093913480570224040805706fa00b40e9802b044e048408c8161032a0d8c34c81b301ce199c0e286d50cfe278c4ee8545097a15ec266880909f203741bc88d4838b074c11381210232065434c81b301ce199c00c85df0dae27a4092871b0cc62354484820f1596134a0d9c6990242046400c8745136506560e9822713d60ae415d829682c3020401681d30056089c09081190112177c36c829d02c227ac4ff8285139d0586040802d03a600ac11381210232177c36f85670db20a7402b80070d32039c33f84db06f2074c11389dd1366198c46a80dd0619039e00c86ca80570224040805706fa00b42ef800703a603943b5811102160be40b982d50db20d3c1c3838b01ce1bc41198161032a00ac14e8197136900ae0ca81c3032e26744c1825d065e064c405888d05d21dd44ad8433250600ac4524197862e067c3ba888d0e0106564ff89b1042a265a0b0c161032a1a4c4ff8215136106564fe82151359039e040802d000e042c0cb811103a61af409c82f905aa0e1c2ef81730db21be436f856701120654073851701db320c7e540e7870a3f3a044c0810112039c28b80ed212904e64e78693139503b6003802d0102022407380ed0222074c09c81a38216) (q (ReplayFast.packedGroup 6 0x9414e8685033e18140d7814318f248ac12484ab055e3d7c21385d30b8e243a012c025015616e414140ab8096041c03e80b1017a02ac01d804f05361bac7e2404f806a074c06b85ff009e083418440d783a6035a055c0bd0162041c01a807d005616b40e980a50156141c1df844d033e035e00c81530d9d02ae01585ad014a02f40258223004a041c03e85df017e067c33f86d90dae0a7c0558146817b0094083802b0b5a177c00180bd014a12ac2588427077e051c28380d70d121bcc09040d78056000c2d680a5096212ac21381470bbe04c205ec03b0096088c01585ad014a12c4124864f055d02c6012802b0b5a0e2c0de80bd0149013e01a81d303e61814051829680970094083802b0b5a012c11a804f01620e2c13e81bd0352013605284a701ba063c6768160809701340128107006a261444e89030482046c06a894f130a008402580d7131a1a0c30289930bda059a08dc90304ea012e0258eb8817f1bc469b87c30c5502c62ef8235046219d4040404d804a041c01a81b300fa00ac2d681d311aa237444888bd009a232411a860f009e23441708331016208c433a83910dea236410488f706a22314384843f04d63562058c25b04f209c413e88c505661644479404f8686050c118404d91ba224425188bd006a06cc027804d01aa231405882e3017d03560e982fd02860822026c891117a013c133822311ba128c01a81b311a23aec05888c5009a4a0c1c48391003206f468a88f500e6236438580af0e4e05aa026c39304e6345422888d9050a3dca012c107006a01f401585ad03a604ac0268019014a035401288d5112222f446882e10662046c1118267009e3aec05888c5023a0824106827311e60e4c2f288cd0e1a0d640ec80fb0076065433f816e82370094083804d01aa232411a814d0de20582012c107009a0354015803500fa00940a6811b02c219fc01d815482c3006401a86cf02c218ec399860282c300d44c2897d048213620aac1d30de21b0411a820d06be253a08dc02b003204ac03e85ad0d960e543788e0b104608d429f898112fa240c4c680e505ca0cc41cb40d5853a0532012c5ad014a124400c8035036600944db89b3120e22840e382e5009e02fe67c8160804b0064095803502360094486804f114d00962d680a50446092425384b1065e0bac24881b305da155406a8025009e3bac2b6891112360ac415c80bf12410356197812b112a22d445780d50e1a3f1c1368155116616042c9926d02ed046e19782eb006a074c0bc82ed1d7600a4012889b112a082406a825b023505e619782eb03a6275448688a701aa099c08dcd271f8e3cb415881d8809b04ac083803500fa074c08d81f702f207cc106828107220bf42f28231054a085450988dd13aa243445389b7009e03547e3804d1e59085603e81070256046c0fb8179006a07cc17e8281072208c415282bd11ea22dc48e82151396099c24b42bd80fa041c01a812b023607dc0bc81f305be0bf40e9820d0bca0a041c88231054a0bb40d9870b0aa60af4177889111a2099c0cb88d902aa23bc2a788fa85df074c0128895114203547e38fc3009b0adc15c804c85db23544518909136603542dd42bd8ada3bac2a9870b03660af444888bd0946058215ec2b705723072152c035130a09d41208ecc82f300d40d9897312ae257c462889b12021c2c1798025094605844a78179046905860e9833504ce013c0598ebd02c23afa0bcc60f0c7618944ba89630b120ce421f805102f107de08d8107006a177c0588ebb03ee08542f6890d114e014402784090c86261210ac8b7123a01440278a250c86264a0fbc107006a07ac30280b11de9046e083803500fa17fc0cf860f023602c40e2c2c71de9046e0e980350bfe08344ab895f118a226c2f38971004a1f247848f1510a60adc5a3811a833f074c01a85ff041a08d40cf895f118a253c44d85e7120200940278ec2833f08d42ff803503a602c40fb8eeb1d7607141638f091e223c8c1148993130a26444c084a1057221aa0c7c1d3006a17fc106862919da18b437a82310c220a5c051803b02de0292090cd150dbd043e0c086388077048401d890680a7014c2e98f5e820f00ac2d6809080fb00ac2d6807d012311bc052407d8056107408381d3044e0a1c1b682d305f20bd42d682f7054a0af41c886a50256063c389800700060294048853d071a15d4705816f021e13f411982ed00de01f425584ad042a0924177407d833e000c037824905de259c614807c85db000c259806908b505be283816f0df1024623b83d48057024401580a48507177c36c423f81da42420f9c1d32506083414085fe838f006c014802512a6228413f92828233046431b41c5917a23240278890836707240e388908353000c13d8271013104fe37982948233177c31d827d01d7084436c40818dea1b6202bc003049e1dfa01dc12103e62342015c081012200ac2ef800703a6000c2d785a90c3a05d421584df0dae0da41a08323027e3cc40d681a904b60b4c357803b02321b2c14e867f0de2015c1bc863508ca0a0c31d81af01d601a422a823f038a06cc1248496807718d400182830c7601a401d82490c42116201dc1d31ee200ec7c141b78162226c0db88c485333f5c00b90aa852f181401c88c512be179c44d80251de9043e2ef810e845f1214078419591e6) (ReplayFast.packedGroup 6 0x13c00381d3014a02c41c383930722038410540078042001a02cc04b007724ec514802d83ea064a003c027004a00ac0e98007033200b42e7858f0b4a01a4027807d0f2618f437c836704ee0b9c310805d0646096403282df025601cc025803b1375012e02c804b03421dcc3ba87fb111a1c0451885d51485016649e89450afa175420980590fed012e0e1837506c60d6c5188a4b148627ac249813905f2155c47d403b92762624514896303860cbc1b186f6805b0244003c02d0726001c01d8651011500ee00380790055001e0168399071600ec01280070b9e023c413808c805b012c0168387072201f40528129011f00dc08580bb02e500b6015802d00ba02cc04780a4816702c41b380ab8c6e12ac31e402d8076012c055802b0f7a00942ef800700060e2400c811f015e00b4052853b0166141c0b784c7077e1b74227815b064502ce70583230163009c2ef86d90df2193c31a84a70c5900b630280e50f7a074c2d5852b0c7a140c016825912ae248c4b9897700e60d7434a85a2815700ac3de80ab0712006405785430a8201a404484dd108a141c0f68122815f177c3554089804a00ac00380030b4a0222055c02b011a0174047c5ab009e01461b3863c809700ec0288007004a0424025805d00fa023601585df0f7a02942a185270dc901f60348341009d01ae1a6807c80a30064184404b8056177c1c3806b00a2141c28183bf098e012c36b406b807218d406b860100d618dc04781b71de901461c483870076177c02886e50ca63254045c0a50df201a2028c389070e001c012803b021200ac365808b24c20c84705804f0a7d00ee01585df00760dac1b286370c7a1b7c25583c8807700ac2e8800703a61ca401c803b0a0e140c1df84c7052614a4113852b014a12cc2588050807700ac39480390ba218140d7803b12a623143ca8968807700ac39487bd03a6028c016803b1c1614c403e408b835e00e4302803b0ea902260ce804e80eb2114317404f8056177c2d286de8097188437c40278096009c02780c1005601d403cc793014901d60258027009e0304044404f804e01d4047804f009602dc03c80898c7601a405240798c32009a03ac02700ea0094015800302061b1404e407584f61db406384ad0c7101ae16385e6809f177c0e981810d9218ec31a40278096088c012802b0a12177c0e98003009e18ec1a58027009218dc11e8271030208cc173836708be06642d586df0f7a180c2ac83f903d6074c03a84bf0b6a01ac8384075a15a4204035c60d02d1009e027863b004a00ac0e98003004e09e41058389040a06640444027809e18ec01281d30006009c02481810c6d012604b848d0d1d009e035804f0c76012c02480250056177c1a7838904ba18dc31a860f0de2189c1b3836b033216ac36786df0d5600dc3de82c7014a14ec24884c704ca02e4135807511161c9c56680b30c96009c508407583261bf44a48695126101ae027834b0c76012c024802503a619ec44d897104de01ac13882330c1e1bc4313896302ca0634566807303022b746288367178209a2035c971094a09bc012892312a201d4057873724b6064c4bb404f8096000c03480a5009e12c453e806b0692193c119404f80d20294025802503a6000c027825d00f2129c044c097021d01f62ef86d702961b6203cc003009601a4027806b069208cc1388636809f0e6c314404b804a177c0e98003046a012c312862700d2013c05280dd012e18e4364818080d300ac2ef85a50dad013e11a804b0c4e177c13d804e80a3074c2ff820d052e06dc0e2404b8bbe012c31d827d009f19d436c404b846a00ac1bd804b0b5618e2026c079127a22bc03a89a48097029411a8ced0c520d2c118861104f2096c1c5802506f6000c02780950c1e088c248804b0e7a060c034807d00a20224045804d112e22d445081c306aa1c34055404d804a01e4307802b039201341aa8075120a26644d589a506620ba40cc80fb0bd6267a026c0250056251c496893d0e1a06640268197168224c2045c08d0392022c4a38929125a1c341a980ab85d20c9c2df8646811b225c0968894811704b42e540899266229403a899c80a308d4314834b03060e2c39e804f1f1e3ca47ca8f93062e242c452805113e501f6491889b12a2258c4b8895312b6240403a8327025a162c02881e880d300ac01b81990c71012e11a8629069608c41cc837b023100960448025009601a4549863480d3012c0348025005616b400180a5096601f4037814114d606f203ec089004a00ac0458025011200ac2d680a5096e0f54061806900fa177c2ba853d0a76069c0a6834b0d56006402e408b83ae18f2044c025005616b40444069804a00ac2d68069011312b40524069804a012c2ef86df06d218f40e98088809f0d2c409404b804a0234045863c804b00ac083802501fe0ab401b8122804b009414380250a62009410785df10761b62012c10700fa00ac2d685df00060094024806b00d2012c05880bd0d1a1f0c01d804f04b609e405540bd8056177c052844f0a02131c36b40b180060094034806b005616b431d834b0c4e08cc13880a5094e18e2055c603006a074c01d80a3118a255c4b8895f11361fe417284a10ad5012e001802500d201ac01585ad0736050c5364025815600840558107006a0354025822300fa00ac2d68003017e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0cbc6b10ce105fe0bf9044832b000c2f14193961a37e48e5418f992a36c469941798a2e05e20c0c003177d05fe6c2905902fe06348289053074e04b482b81812091063633281838006484a0bfd059209e05048289049057205fc826851720920e9c096905719563ef20bfc17f07fe3b841fa838f001a3d02041c3db010505d621681748303013c7de417fa08e1ebc82a417988a6347a0bbc4ed0e3905d611182a282e7176c3eb851708c505be178819082db145c1f385f50c3d05ae6c3888482d3000c392416785a20c520b2c51716a105860018b4482bf02943ce83fb07a902de00180b682b7004c7de41559f7a054e0098f40829b199422e84fd09cd04160018097020a10ea01acb5f0069052e0d6809682930ae462b414788a618c20a1c51b000245fc92b916b079e117c0b6407d884611c403e40a188e60282094c10b014a10a4094800109bd050600184d0824b0aec092404d839e0984026413988020292098c6e30c8a05241df412d80061e2a094c5a50b56108a092c9f919bd048e1ed838e824313f414d411d8cca029410c852b09bd040e23e83d50846111c081411b8026003476641198bf61d92087c60b0452087a085c5690149040e0818431045503a616191870ef61a82018c06908fa0dfc018810304721c0a018c47d07aa090c28483db06fe03c40018d4307561b4c18782a90216108c21684af021e111c08380a5081e210410b863f0ca2188436d836701d20c8c1c8812505ae2f240f58119006242a482b909b00fe404a08cc119006300c4864411999c213043ff87fd10621f341dc85f32149043e23e83d50216108c2578994821711f41ea856f088904267b084ed1ea9041e1ea81750a6a076a081c47d11a503f61fa802681f702d411240f58d861cc45a840ef8a2e2142073c2911f9d0386849904f217201fc80540df81fa0252067c047019e0e3206ec5171705035e28c80f481ab000c36940c38676488a060c367093902fe021809c817b112c0bf40b983f6079205bc3ab10390216359869c806300c402b90a28063430c842909500ce197486381e724fa021485c8d43048611f41da850901e20f6c0189051102a109418b81090f4a33148064085a12a019c1d7865d218e1acc0f381eb24fa08f40e983a9082218343d7917d24161b0c862831710620f6c82885f107aa2c5c31f808506f502ce0068eee8117022c7e540b19ec6004c7eb40af80263d4a056c0131eb5028624180a4812314e4079408f801e3baa046c00f1de1022e0098f568113003c7704087889205fa03ec481014901e693e8ba716f20e2c16b4077889204ca036c1890ddd01ae07184c080d3000c230406386da4622030c5950e010166168811080af2c6c1fb801f0d8a0f52029c6610bdd014627684c8809f13c4043404d88fe0732025c0e516ad00ee2fc80ac806f196c650402b80120ad2013c48b07a90096360865b0d0e0d1c653401984021b1c30040078d5e1fb42d680a48007001c0138025005614240018019006e012c01d84271a6e013425c84b500da0f541df8051009e16f450d893b00ee22aa027c1170006109c027822900b2420a028c925131601dc44e404f8006109c08b85d31eb2119c50d404d80960064039802b014a013c10b81d300d500ee0258037003201cc01d8007004a00ac0e9800309620f2405283d100d2013c1ec840d132a01443b6806b009901466d084030cfe1812025c635006f0064025803b000e009c0158509033216ac05280bf094e0efc2558603095a00dc22f847508e2015c3018037000601b408b805100a50166304843c80a7180c01b800300da074c4af889b02be12fc05083e71ed901461df84f31402014c45340198076001c013802b000600640cc85ab014a02fc25684a700da00dc1df847508f2018200cc007004a00ac0e98003003218d425880a50792013c028821707a20f641b38bdb04ee012412c4019803218d202bc94f09e6261200cc003004a018c04e82570092015c01584b9014a163c2d2804f00fa0c8c02e812b00320162031c03b0056074c03180a5009e1e4c10b806b86ce1ba2031c007004e34dc31a8003021612d425c806a809700ec0038027004a00ac001823d0096018c04e82170c72029405f810b096a12e4258806b87aa0efc036806080c7012c11e803b005616ac052802b0332129c1df84ad006e009c001806d004a040c00385ab017e11d4030cf931f2e188c7cc8ec707c22612025c23d004a00ac10b80a5009612ac31b404b8c7212e4026403b83d6009401585df03a6000c01d845f0b56023405286d9011612b425584a70c6e08f41398add04160664013800300da001c37980bf005614240e987bd077e17fc6058395053a0614124804b097e1c82025c1170d5a3cd201dc007004a00ac001863d0c6a09cc08e8061014a163c2d2804f00fa01441ec808906ce0c8c02e899500e601240958207009603bc031803a80c318d431e81d30006022c0308add0335001e0358007004a00ac03c863d0b560232035c007004a01ac03c8051011901ae015800704e601ac930808f01ce04ac0128079011a1c6c10880890b1e16ac034879300e61be43108058811f001c03c821100320bdc057406b870e01aa046c003014a022c055808983a60222045c47901bd02261b387dc80a300ac2d5807d00a2022203cc5df0dbe) (ReplayFast.packedGroup 6 0x82e5b88ed883df322c85540f5857603d20c9c64d032507a612f8353064e0ba4123416ba02a05ac80840b980ba093405c41d387b610920d6c7af1f4105ae3d790028287096462040db898e2dfa050c3890e8100b6842802d0c1a425406d8f9d0142038e1d480d481b700b41d48c710a12085c84a860d005a0ae45a88069218d00b616e9095215e0724864802d210901c60f490c4805b18340168f9d043234d2016c2b9009a00b48e48088805b002c011c04d004642e4026909304ca3f32011c02d0046019c038800901aa337406d8fc91fae3f5400f805705721acc76683a107b616641ea40db99ba002406a800f04c2015c77d804f1df101c6016802300ce3f3c8518033801e015c7794023805a00cc00480d50046036c7e58fd700e22e5206dc02d0066002406a8023193a036c071825900e2427a071c02d0066002406a802301b6050c6868b7d04161ffc0718d04828700b4019814300e32df428b80708287083c7cc8cd52101036e00480d5193a32cc85585630f06074a038c7ff10ad008e64e80e5056e012c2a08071003603647e58fd71f922df43ff82b7041605c48d9832702d61f54902885f00462f0c34f82f30aae2b8206cc743164e130406c87c480e30754072822700960adc2f2820d183607bc0518eef1df61d0c5be8ce8806700cc620802d00120354864807119aa4212038c02d0012035486482b91f9e005c85180131eb6003c7798f9d016a421430683170f5e1de4862822308a601c2019c02d01ca03447e780172146004c7ad800f1de642bc00480d5219214840198f9d08ce0f0412290848067000405a8b61009206b409c402d805a425464e8fc7211e015c047402da12a42440168b7b193a423c00480d5213a145c339907c805b42548488b991f8e1464072800903aa035484e82270a8200b407784670faa46b490280db004500b61618fc700263d4c0078eeb0a3203947ca802d028602d40f587ff16ba00cc68282ff01c63182132c009009a035466e90c1009e42fa130cc9d0012035466e90ab009e42a2107c009000208ac15c80e9210102463ea917f240a02420edc0b516ba0e241c88af903b62aea074c563062e0a342e687b7177900b628d80e9005a083a12ec56303a5096e05a8b5c848f1e84123400b8086002a120d14b038e3df2118d127038e3dca041c1eb010503761d380dc843b1834117417588ce1934122860d186e1e343f2821d02ea105a005c3a70015014628b8050845f2bd4077414d807e053210cc2d90ef9083e5d19186841705c463f411d82f604720f4c60916690666233870e832f336c892415b87fa32f2032c2a703c208f431b863d0956019424785a7184505560cb8a90829b0ea400541038cba2e1a026c1c5009903de332857300021a9c215814d09ae06640d740a182924322026c04d01420dcc16e40a184020136050822f020601340508133089203c422f80f720fe3e5c847824517720862081c04d014204cc224824101ef083c02640a1809a0dcc0508d84809b013411780a102a9013602680a104862f3c07b8f291e820914078813308be111c7a98bb903d23d8a07bc0f70486040c099844701e2117c0238bcf009a0eac122815b1772082c099844703d2434a0add099084203743c68b972009040e050815a809b040c118804d011508c6081823101e211fc7ab81f1802a427a081c24303e215dc081808a83e3090c11480a11f1e41347a0800d1dc207c4105905484b3327461e423181422ffc825421585721dda0f4c19f00a50376065800a814312ec0f480a1097608540f4804504622f3c06e825884872f145ef4231897607a40458bc5009a2f7a0fbd09f00fe40220f4c231048607dc22487191866117c2ac91f5089230cc2b781c303d203220fbc1f7042a2f3c66a8259838602c2125cf5f00263f4a121c231042a090c020824b01ba0eac06a820f2155092e107907e848708541d58be10496335406a8242849734e47cb4249a14e00547af4243a15600547b14231842a08c41148cd504690906018909e846b0eac018822a846300c47cc422b81aa42da114c03121010896579909c83eb12140fa411b82363aec0078f2a843f176c8e887d70a2e1eca10cc3ab0411085e06a90c8842b07f484a8373211e083e64e80b68417182c114887684130354855420781aa3d8a102c0151ea108065fa8f5a83fb2fbc7a941f79e5203de0098f8a814301040508427085615bc1c140dd81ba1eb407b40c785b62b8c06341f587562ccc0db41f38ade01f20b5c16b1a09053622184470ae605320f6c60b15e50136265856f08fe013411583d283d304e42cb41e78a2e04ee09d829a83cb03340cd411d819a04720c6ccc922f902266c281c9011105fe59f85da811336140bf904f031a41641d390472092183409690571f7a14bc278815720a6016c044418d9b0a063482841e3849607f208cc027190e046465641db844608f490d41d9862a354c3b141d788be0b9a083c79d020d074e8e784e1233e0f0a0e7d16b22fe077c0ee82a7047a13dc557863c833f0e9c0cf417f9b0a07240bf4003800610ba0e6c003162d072600181e2828b000c0a241c7800627ea0e2c0030551070e0018786837b000c16041b7800646120d9c0030dfd06a60018c7c834f000c43c41a1800621720cfc0030e5906760018b208337000c402400b8006)) (q (ReplayFast.packedGroup 6 0x2e9c040828900e9009602a8d41004a0224856816d0ac6420485983170f2e2b3c2848f57033607dc84f8059086a061c3ae402580aa350402182550fde32b45d3816d0cc209445a686370502161c3c48211030635bc3298b250db21154012834d06960d1c037823f022e25fa0b6d0ad028b0ab484040818cc2094412a87ef195a18dc5d386510b0e08440404079863e0844164881a80eb025413f821102b2309403c800b016a249c49c8074826f1bd414a40f9895e00d202acd4104aa32b40f58173056a015484380f90cc218dc0c1863f0c7a17f483f40f9856a015484390830fde0a9c846851701f202242b18857238a1ffc1858b2d02062f0c84540f9995a09545d382b500aa423409b80f9210e010c0058211051241fc0ac80951a3202d449384e9127234da09bd08703d6084c774865104f205b4695908a80ab1fbc1538cad04aa01543308251169a18dc0c185870ca218f437a8b7908be1b6418f8089093e173413440558fde0a9c0d181450112015400283a701d2428486090bb053a346202ac31705161eac8cc875f0f4a2cb409681b702c6158c3cb860d0f7e04dc28b80550ef1058e86090bb217e145c5e1414581f209545d387ef008608440b18289012a056405a8145127221141a2428984aa0a220d1c7ef054e09545d38cad042601e43288279011218e4695845f0b9a068a15ac2551849068e8608777217d05ce12a8d4103461e2484190890c121fbc1538cad04aa1d8c7748173211a198431b81830ca617ec83f83e1086a115420441738566422c0c0817320fd0ace28b871d22ce19b459741a3834609543c4405580aa3d8a158c60d2429068e12a8d410ec6143c12a8763074e066c06a81a3001a3d647b187af1ebd068e77881a31df50a8e28b88468513069467e423b847601720f1c06d0a1d06a602b8258829f0a248ea87ab09c246640d4410189c2341c0d740d98a320362031c2550fde04d42428101029e1c440314105a252041489c40db85464252012c02501b600da012c25103c608ec012805c80f332b412a804316f201e413f8d0e817f33f405f42af8f5e43220d6c1ad1f4905ae0b5900a855b42dc3d790b28553021c07b42a59f163e8c7cf80e31f490a8e08290b8811b42b47e6806d01190a86111852105310a7e3b18310853b1384276829b217d0a5e0098f3e8527431c63a8fce851b41fc64e9084850f176484442838e3a427213ec60d166904c61d381a7028d04a622386650252173c09842418a2e111c12040dd808e0372048c2b715da1464048427789d613941f1885f0ac2352a120c01d07860f6c27082c50799057e0af90a48473424c026906a84633ba40078fc483a3074483f41cd801a3d5a0d4cdbb0831065e0cb808882c7010c3fa8162832f06a408d411982323bca0b4c12d218d04160a08fcf082204145b64119801e3f3a04dc09b023101b602b816900da05340adcc9d211d01b6036815b011105a60a6828281c713c4071414d80ae01b4082904f02824284033814c820b015c0368169020906260e68088820b41fc0c481050752035430690ab075205247cb8277034e401a0c4c06d011104160828189032e00541d4814100ce07343f4419780da04145724189a0da0416036810502d302240a08067075207345e2415f802a3d72082c10518aa057a082c141193e41fc30690ab214a1ce408290a882b70ea40e68242820b13d47e480e38522055a036c05701c601b413e40f59f9a004c7ac40e382b603d403690a102d208c4082818901c61eac86091d119aa2bfc64d8f9a82d3065c0b4423180da420a07ac15b020a01b4850807f2106182c80580f520e1072e35b828881eb31ec85e82cb01721bd407a8268832f19743cc415b80da05041d481970396019c41c871f02b5072e03690a0832f01b48418b1520e106260369083103e3f320add08304d20c5c90181b71f3504160a090b900db015c036402d805a430a036c06d02b604140cb8833193a0f143068188820b01b40ad812b0282451400a8c71091605041d483c504823df40008a5f016a14d40824189802a08c20adc15b00da05041468067038e20cc3068be082b701b40a0828700ce071c0a08ba0820f10d412281ca81eb08b4083862e80db038c036876707fa08e4284845f01ea056c5b3860d00d2063c84440f580da08e422f83fd02820ea4851812d031e133a036c06d031203d414683a9025a338c419860d211a41a48459087009e3f1207acc7b028201a4419860d20fa1b34846908b210e33dc07a428d9066183483f40f58d6603d20c4c2830282430c016907304ea421207ac50509d20084636406d8282386403680f519c6336c03f900281eb01a40a09095028240340a090c721923e7470190c301ea183484240f583120aec3a5851f241603d40429167234e0a8412fc25f0d0101b6034814100da065c8a2406d850e20cc30690270ac601b485590a51f2e146c3a7406d9f5601b48ae42878282428a141c141212909f67fb8017228509ee15d91670c8214b213bc48b107246e456f42758c1a2c520b1c2d70356058a0c6c18d234d09ce00a8f4284df32bc87b426d816e090a0a6c14d04d109ae3d6881e84d3300485042679af64282132cbfd2141098667d907e84b3023c7e342479f860a4483c4223963e401a10ccec7001e3e2a107ceff001e3f6a106c0150fd1) (q (ReplayFast.packedGroup 6 0x5c07390c3218e2e841ef80b70d72304c0c590c881cf00541d58c9d016e057c0848d19040d031603083ab004204b405c90a3018a03548558ded08be39bc12140c58faa469405c904b20fe42a440f8fc880430eac05c8061078a031409580f108be09b4121819d0286337435c850509ea00840dc8541054231ac59d80e6818b042c05c80c9018a005c0a2410b8172032430590a7218a327405b824881930a3483f80b70409031658a904a8173032402d83a700c2060406280d50282007408582cb18f602e437a8117045a114c317411781920184062801d01ea09f45e7410b8216119c13e908d2116421c5db9002821742e485f90bb2182402c4308d870315007600e844703e604e2062c55d0192016c0308181018a072406e85db24161f5c596810b166a37f485f90bb024a4302085c11721090376158813321050316064805b0e6a0e9c1b986b90216011c07880dd090211c44328139018a06f2085c0c900b6018435c8373030204fc0858013179e051658a8fbc827f2f3c305824a8193157406441338562182484440c98192046208bd0b9218a072415740c980c2046c05081c90192114c1c78c2707b6430410d908c8193018408d80a1074e03240ce8089039204cc09f800f022d04ce84182b116290326030811b01420e9c064845301aa0f0c61384e1218240542338b3a819301840c0811b014207240998061039204fc0078fef15e6032209fcef71df61ebc7744133a10642fc860900b05620aec15940a1889201043da81330141049628b805f0e3a05946f6869b07ca0f8c275846b15e103a633080e8810b1834092401980320212092c22f0531045e7f78b3480fb05ec03e410b8216045c58a8f4c822f46c49058b151006217c8bf8f471e9234b47a58d05110a37b428b86b309d613941f1846b1a95042e6ef8f751ef63d147bb8f79161e1c7428b91b100be1acc13b4101832a080c18a80850d460642076c57309cd01f6223810b00f9031e3eb81d71bd902ce73c82c88143031c42d82da810300c4036406180c2424405080310101028603081a92121019e3ce865880c3019c030806f83023342031c65d027d018603380610aba42ba030c06700c601bc8568101209a03b4059909f00c2193464680a10cc218dc09b8115849a08ea050cc73010b080c0b7831480c342d430790b100c242dc33080a118e50186276860d02ae46c4359828f23c620dc338855b0dda21d40c6925b06260a140308084816712ec85a81152162016c77780b3039904561d38d6f216e1834417882d01363f2a081c4e1097a074c0d740ed80ce018c03790b5215a183485981450392427c276843503f215646118b250dc20c2c07682cc820309d485640198c9a323400c822d1a5502ce22980d28143028405940e993da02ce09b81fb046e02e2037c06700c603a42ae90af193a427c03780b3030242d2059cf57075635bc85b80010166045407b90b1216642bc3058d3f189a0c5c68640e980c6019c07480eb875604b2074c0b71eae07c407480b39eae016c05940e99eae0eac8588d3d008e413418b80e917d242ca074d0b5088e0f0c11a84e10d6603b40e540db981e112c3688628814f111c0994067814e00c40a6814100ce33cc03180a70062054466e814101b605341d480e901d6320404480cb01aa04041558b010416313406441019dea3bec77c8c4d1db103ae1d490bb217e03548608c4d162a30ea074c60d0119034e28183c2817f07240d640a7828200c406d8063014e02fa061c437086a3d7a05fc031029a0ea4381826719020622053c141014e00c406d40a780c6015c018808d1902065a04dc291158102060368c3480c7018c83e406f8002029a031d08100c641fc114814d18e5018e840805704610156290812480971574012402f80c63502012c09b005e425401790af004a00bc00480d519ba1fbc153806304aa421485c90c70c1a2c5486490511882032c60480bf0a42337c22f87d0805f0094017909120fa002406a8cdd00c61fbc15382552126426c84e860d00de0152017c025005e42043f782a70012035466e8063000242b485a80e91a1a3f2c0258caa805f002406a8cdd0fde0a9c017908b211a145c6558fc4805f002406a8cdd0fde0a9c031800101020ad40d1802f062e03a41458b3102c500be3f782a704aa2e9c0318cad0002022406582890cd6219405f8095070e117c05a802f018606bc12140c389c206140ae855909861ffc4008b2d0fce034c0b14081993a0ac458a808901022e4438e90aa8103032c0b5851915e643546558fd680eb46648e887db0ac634ea02cc5190bb634943eb8100807709ac4034025804a42540129085195a07ac12a80251a8242bc01d86370c7e18f422f81c921461c1414f90c2807742e430687ef054e43243d790c5052609545d38cad0fde19740ca86f1007600140408289012a09fc075402584aa01640128d41212241f4849860d00ea423c061909b02ee42745a68637200a19343a890968187424c83e860d04aa32b43f7829b00761384040828280eb1fbc1538255074e060406a909b213a01be0b28c25212d01660128d41212641f4656825500aa19843c48183040630d202ad0990f5e4272012cd4100aa009404482550fde0a9c856908110b2173201dc65d02061bc406186370d12193c01d4025804a35040218255195a) (ReplayFast.packedGroup 6 0x421c30690ba815f0a440e540a18022436201ac4a90069023e13c825a810b019c7e3803100da023a033cce300cd020e28b81d72359019e00c808300ce423c8489095001203541124083a11e0e9c0418fc680cf021484782a900ce07f2046c0a501760122042cfc7075a020e0db80ae80cf079401e8fc72126023c0d98066807f00fc05a848d029501c68b5917f0796020c0ee406f807a2e6a033c60d22ee45ec31881db085a07ac5248ba9241901961ed832c80c700f405a8257012a06ac55d4061856e036202fc0f709aa199409480ec80b7111c06940538f06430200fc01f00cd014615b9014809705040824047814e014a020c20d20d900de01090728067012c00a4025882201b2010c0250029006600c802102823e72010c019158a00641d380211f323e2c01b80d51f4a004c019403780323e4c00a8f91009a02fc7cd403382f23ca2010c019158a006402b8218803300840a0801905ba42bc0198fce80430054010801920de1c8402b916480430064010806f006200840c081e28043006401090912102091402690ad216a33447e5808b047e0e9c27887df209a0674804876900bd0086010804d03c50086026802100320232010c04d006e0084304860d009a42243cc806d20fa07241c78ee9032642341ed81bb210d0086010804d006f01b408d4021809a01b401081a104ba0222010c839237209641188bb3041500660a08015003200dc839865d009a42e42338183004100de02384670082006400a818120da00dc83d85d90a2e04ec83b4037802a010400c8047030241b423383c50bb241dc14d83d909c215648d684c30a121ffc01b917f0cfa489a023c01900820054075907080830064020804708ce016c59a8051053613848d6851708ce42ac84691a302ea433a028c467045e014202dc4110c1a03740f3908c80a342ac2ec90d2808f0064020846700a2016c03c804680b7067c2ac83d9164a0c2c83e908f020e4262028c0190082067c0628019008e1564592830b02fe1cfc8d3404788ce10441e2841b18561f94284916b152213dc01b806480830134849804d0032420c32e804121820ae469a8c470efa0c2c8e882a280830064026819f04c900660a0801500820064839804d2172119c010d0a3099e013485c80630059006600c801500821c8200cc041002a0134042802100b6011c00c860d0f32014484640198032119c06e80c3045e1764855405b88ce016c030817520f9018603c80a080430214233804d008201c405980610bb202e400cc021003205d48464071810a0134020801500e2031c0ba8260818f0284062c60d04c101c623380dd22f2176c0bf8ad5097a1f5c0389227076642a2061d0d3214e014486840b9a1a6085486840b3a1520854855401988ce08bc00c90aa81430f142ed920b02fe1f5c0e78509244e07ac54883db102e0e0401c4085809a0104850807f809a2ff2038d1b11a4a20dc3cf850902a901060a08015008241cc02690b9005a01c4031c1752109010600a804120d2072483d8063043a41c2031c24103da41da020c063009a010484981c9166a183406e8179211901e6306907c80c701340209093039202c428b80ef0faa200c84d8e231f8d01060208467009a07240308b34808301040269083048a07248608517057205240978123056101863068799042a4232020c3a70082119c06a806300260182031cf61042a3d8a030cfd5042a3f5a020c04d01e90086010804080bf072485b405ba11e176484c4041845e017c85083df2175008606385da802b157400a8ce500c200547ca8021212641f43069095045e072484e4021802a0dcc0fe4015802a098c2ae80151f3a3e4c7cb804100b600847cf4041802a0862010c01500423e6c3068061030207247d18fa50e3a482c0818b0e80430054562855d002a3e747c981810042028408d402180b6007435c8fa10c160a9200cd1a3219d00562ae80b905ba018405c8021008202cc64e8c73002e005418a87631cf2094c03f80190cc203240318167059201e436f86d901ba15642b8834d037e056401f82691ec2030c0fc40198042018405c80410166005c7e6806108ce02146398be100320a1a03fc315054e0184044807f018a059c070900308ce1732062cfcd08ce158c2e691f5211902ce03080b900420104850846720fe1834062850f03b2059c1859007164a14640e040638cc21b0403180b30d550326330864d184a04dc6468114818b01048508047a0fe183411790aa8083010415f83ab193a03140238d3c818b32743c783ab18e6005c00a80b7019204047de8f5f062e182c0ec40418f1e428c020904b01e2117c0e190ab0a2e13d48d640418f1e0eac0208101032a193406d8702808341fc18b83ab214e182c0ec87030082087c06a81ee804302e4030802101ce322403080b90042042407380c5021603a439d8cfa81d342e414e80e91a324302085c06101ce005c06e91a308ce3f32073d0a3214241fc306846718b208bc073817e8213008405c80610112042400b8fd100c202e401080890212042c85c873b2109042e03083df002e02247e684670ac6489c3e987d50fce200c20a83b7149d042685190a108ce158c0cc91f323ea039e80385090e4642aa062c02100c202e463990a51dda428483f83e70435008605c8021018a318c12140c580c20eac09680b9018a)))) (q (q (ReplayFast.packedGroup 6 0xe00181b6800b00445844003808e00440298003003200f400340038022001c0018005059e0a9c1d58089003200bc18b87a9047a462c02780ab08da0292002c0030032001c00284f7008614dc07f808c80872e7405483a70bba0ea42378b050d55000e00c80b5000e0eb401083a90756010c08f804900961cac00190b9215a430428b82b913c1000e0d283ab011201441d683a70752000c84f90ab21460c5c2b191da80a30eac04483ad15060afa025c3ad00120ea40028097022216ac29d4043816a0eb40108009173a012c53b810d0086012602482d4809700140d8846d012d010e004811f05ee043201fc0111b9100d60088afa800f001c01a80190bba00fc02586aa807f0c141838b9c806b0eb401083a90a82089c01f8035007e0eb40108227201a0eb41d485412012145c2bf89e0807f40541d68021044e0ea42a08043007e42da021c3ad219100fe28c812713c100d61d683a905862784290851b215d001e00880070756006401a8089007e127c11e805b00aa0c5c3d4846900a100fe01a8019016a0eb42ee80050756095c0da80951886311201ac019016a001401a81ab04ae025201ac019007e02d41168035008609c411980fb01f2017a01ac019016a00d400c803f045a017402fc3a70756115407d405d803200fc047805c807f01bc0be825b00c6017453f803f0d1d001e1d680210bba0ea4002805f00ca006405a809503560b4c003406580be00641d685dd0752001405a849f012a0124003405f803208f402f83ad004200242ee83a9000a093c12b805d04220b4c0be800702b1017e00883ad074e0ea41d5808900aa016c18b82210f1a017c0fb90ae80bf45ac05a83ad0bba0ea400281e100e20a9c22f8007012d016e01780558022014e042907c808f0eb40108046809f02d400280df093d012e17c82f717390126002836b06da0252023c3a70e410116008920a80770044417401d8022176a00ac4bb00410046019803b002200540948046802b007400a8d968077005400e800f0075005600e801b0032004400a80bd008a121420f8702802b00547e6860d00063f1a023c0110302016a01dcfe10c1a3f6200ac00f0039004600a803b0c16037400e8011001a012402390fa8093013406e404786e63dba00ac01501b900ee02380dd00be1574026803a808f0374026802a8077028400ec047003a013406e803b005e1834778814121720124270829b0f32368427690a080930134017860d01ba050485c806d01720064326808300a6035431a86370c320014049804880770074026803b008e00bc30680b900da3bc2023c047003900ee00e803b008f075403c823880770074059804d01ba00bc3068ef1007642841d380d51f9a430403590b9023a048480580550f3100ee017860d00fd00be0268003210500560178014803b00cc027860d0c1600747829111028200ec3068661030609ba01dc03b030209ba01dd115221a444c01d910f008e43dc02b90ed2202012c5cf8fe08097445488687fd105a026c7f04047a2260ddc03691008077444c88a910d00da01a488090f709da01940c7401d809e182c01d801d0096011c78380cf1dc5011e023807320b601f482e4073819e029c87c404ba232033c82f4047808e41742b98c0f04e5011e0678c63191d0076027803b00e6182c00e8f011e16029c771401d809e182c01d8073008e007487d807720bd0076631801c808f013c01d8073008e012c00ec01d20b5012e0538040808f182c87d905f0302011c025912080e7327405b820c807701cc01d8c9d013d00ee039804f0c1600ec87d860b0096070c890404b8c1600c4883851703fe02647b7403b875604b4039804f009643f401890f50756035487f90e91fba00ec5cf404b8062013c02580af2211012e223807307560074613804a815f111c01883ab1e061e4406a83c3220a442c87584e10d660c5c0e582911fbd01ce0278073038a182c87c8f072232060c0c084470cc2446c1e1879121de44742709117062e1acc0578fe280e701cc04fc161003102660098fe480e701cc0a08f0680e700640398135025603940fa8573191d01ce00b8c38809f3bf4027888321b100f605a803d034a0122027c04f21be01cc86e860921c63f6400c81b3028e02fa039c04f21be017e1b9805e809f015c86d818121ca013c86e860921c6060c33090d700d243848738073173e3f62039d0e70ffa20b404d8fd880d3100c0c7404f86e602ea025c0d51e1d010e0218098805700848344003809e012c00190851bc6377c00c80730822482c8d8917f1006030c8468661039e00ac03482a7056e13dc35590030a120f3c42b84c508be02242ac863d013e2c94611824f060e0302034d20b22d6469c0349166818746c48d2920b22d60ae45878517237a34c463f81e10abe097c8b74003809e378c6ef801900e6000c84682b9237a459c57d920b22d601a60f481e08097006402784112102012c638850904c206047e28af72115013e20880c32102012c03681d100d2422c00c81c901fa3f14846804f210d030e06181412109030e0628cfb018641fc05983a7030203548458fc5211a13c404140c399f641fc0c18fc50cc2030a062c41101b9030e846806b8a2e2df43d287ff00d631fa03ad1b316061eac03a8d0c817f004c7b240bb9eca004c7ec40b98c1a013485640b3809a) (ReplayFast.packedGroup 5 0x940d784e10012004c0338fca804b054400980e500462dcc0458b610031008e006800900c2004a006c009002600340118025002244ac0a88007224d009600680090976009401090f0804b004c004801521ae008c0a8800700c90036006802382b6002200fc013000e0022006c009003e005c011801521d641c41b98f6700ae003477f4015802a0022011c0090976008400b90eb002e0094107401f800e004a00bc0090976008a004c141212a00240098037056e3f3c02381688027004c00f8c3f003e005c6094013804e0334009801f1f9e006404380ac8027007c01380cd00123f3c85c8019210a00ac0098f5b0262301c3d782168057009c0668119003f009c015801f0056078c018802b804e0334017802b00b600be025804d193a00bc0288cd920d63f0c00c906d062e021c32481351e9e41dc2ac810f243a4772028c04b009a00bc8388c9d19b241ac83683170ac6014c0c08246809b0024008805100aa0c5c02c804d19ba035402e90d521820a442b1805280bb05c48d9405980b201347e6405980aa004418b80090ac6476c06a8fd680ab009c5c78051004e032c0448019010e054a028cc9d004e032c8258c9d00a20134850405180220c5c64e80090ac6476c104404b993a427c028804b210234340178065215a158c18b800900be08aa028c02f20dd012e017804d20dd00be01380cd0041009e11181411986009c808805503aa0144025802f20161ebc80a405580960154010907080ab009c02a80212041015602a8021202d015666187af0042408a028d01900224092013c141004e0342025c04b00323ec404382968097013401984e2800b158c00240498ac6014201dc03120e100b60128d9e804f009c01681c9028200cc835803720de41ec7e18181032641e402e9074804f01540c08019005a0724053803b1faa3f5c7e5806d004e064c76683db03763f4201dc1410392060400c802d0076432486a90b709e2018c638403b814e00b40c0803b216a01b4289403b8572011a016c1c90282029c01d8181009200b485c8fcd217e4304278829114c500b601d80190282060402481c9005a0e9c0d380590c663f547eb804b02f23f44034811a80b30184009901502f23cfa016c181005a01a408c4049878a016483e403b806605040e4803b030201a48b2403b830241e401d882d20d6006401b907520f6026c024812b178e002a033c51900790126290804880cb004487540638a1200f2008c0110109017e008807480bb004407140598022019a029c011029d01460088b0e809f004413d404b80220592024c011109d011e0088c7480870044626403d80223492003c01100b1)) (q (ReplayFast.packedGroup 4 0x640038bce8017004c045400582820044010906f028200840068011003a41ec0a0802120e2145c0058001000a022200ec011028200848774011802200740018ee8803b00445e740098012046a005c0330015005e0018be0802b0064003811a802700640018b72801f000c121400b9b3e000c02040018002002a006c00102c1002600081c6800700040014007833600060078015000200ec0008015001e00b40038015001e04f483d4007801e0054003800d0012004c02190790cba005a003c00f001212ec010800720e9005e00980090a36003401e84e1009d000600780010049003e00b8001000e42c400b800f003a001c3ad401d803a003400982b70069003e02b800e803b075400380a3000202047e5400f803a002464e8cd30002002464e8081213d0006019800f003e0002007c01f0e41001e01180090026001c0118151001e009600a906e80470054390800f801e008c00ec009193a3f22000c00d00260adc01281e103be00740f5823d0026002428c800d056e327400087d70e920f345a780d701e60f6c22f818700f6044c014809d00723b2a012d16b0089008e011800f0012327484f808119a5003e0068009004a004c013809102a2039400c800f1dde100c5b0808a801f003c013c02502a23f2c00480130a3200fa012c3db02a2) (q (ReplayFast.packedGroup 2 0x440018201000e0f1400c801100360014007800d002a004c0008089062e000c2b191db016100560a08019001e00340008089006600dc83d804920e1004e0a0800f217243047e68517057232ac0c090be80230054007c00f0032143c0018bc4801f1474776800f0031001e1188007075e005c00c4007a0fe) (ReplayFast.packedGroup 0 0x781c9001e0004005801900ae0022000c1410032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36103 : (runProg 6 (evenMask 217) (s36103,get4 s36103 0) p36103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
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
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h18 h50 h51 h57 h67 h74 h82 h85 h89 h108 h110 h114 h115 h119 h125 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s36103 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3701,(R (R Z7307 u18 18) u82 82),(R u65 Z28 65)⟩,⟨Z1024,Z4554,Z1024,Z1024⟩,⟨Z1857,Z5283,Z1857,Z1857⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6372 u18 18) u82 82),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3879,(R (R (R Z7503 u18 18) u82 82) u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),(R Z4893 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2017 119),Z5695,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2985,Z6574,Z2985,Z2985⟩⟩,⟨⟨Z548,Z4126,Z7597,Z548⟩,⟨(R u96 Z1452 96),Z4977,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R Z5973 u18 18) u82 82),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,⟨(R (R Z3235 u55 55) u61 61),Z6808,(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4322,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1638 32),Z5110,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2352 48),(R Z6193 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3508,Z6996,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3758,Z7327,(R u2 Z154 2)⟩,⟨(R (R Z1068 u5 5) u17 17),Z4604,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1906,(R Z5381 u127 127),Z1906,Z1906⟩,⟨Z2774,(R Z6404 u85 85),Z2774,Z2774⟩⟩,⟨⟨Z354,Z3998,(R (R Z7523 u18 18) u82 82),Z354⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4916,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2047 48),Z5733,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6636,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4186 u127 127),Z7625,(R Z612 u74 74)⟩,⟨(R u125 Z1508 125),(R Z5001 u127 127),(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2209,Z6022,Z2209,Z2209⟩,⟨Z3329,Z6861,Z3329,Z3329⟩⟩,⟨⟨Z748,Z4384,Z748,Z748⟩,⟨(R u96 Z1656 96),(R Z5147 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),Z6244,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3540,(R (R Z7090 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3800,Z7381,(R u65 Z227 65)⟩,⟨Z1151,(R Z4690 u127 127),Z1151,Z1151⟩,⟨Z1950,Z5476,Z1950,Z1950⟩,⟨Z2852,(R Z6466 u85 85),Z2852,Z2852⟩⟩,⟨⟨Z392,Z4054,(R (R Z7544 u18 18) u82 82),Z392⟩,⟨Z1379,Z4934,Z1379,Z1379⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5813 u127 127),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3080,Z6721,Z3080,Z3080⟩⟩,⟨⟨Z648,Z4228,(R Z7688 u89 89),Z648⟩,⟨(R u96 Z1549 96),Z5033,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2239 u108 108),Z6076,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3399,(R (R Z6932 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z777,Z4442,Z777,Z777⟩,⟨(R (R Z1762 u66 66) u114 114),Z5196,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2464 48),Z6310,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3615,(R (R Z7190 u74 74) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z287,Z3856,(R Z7424 u85 85),Z287⟩,⟨(R u32 Z1209 32),Z4751,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1978,Z5592,Z1978,Z1978⟩,⟨(R u125 (R u113 Z2930 113) 125),(R Z6528 u89 89),(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩⟩,⟨⟨Z478,Z4086,(R Z7572 u85 85),Z478⟩,⟨(R u32 Z1414 32),Z4950,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2136,(R Z5868 u127 127),Z2136,Z2136⟩,⟨Z3158,(R (R Z6779 u18 18) u82 82),Z3158,Z3158⟩⟩,⟨⟨Z669,Z4276,Z7815,Z669⟩,⟨(R u32 Z1581 32),Z5064,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2308,Z6132,Z2308,Z2308⟩,⟨Z3449,(R (R Z6956 u18 18) u82 82),Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4492,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z5256,Z1822,Z1822⟩,⟨(R u113 Z2520 113),(R (R (R Z6354 u18 18) u82 82) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3658,(R Z7219 u74 74),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R (R Z7311 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R Z1036 u82 82),Z4564,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1866 u108 108),Z5298,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2687 49),(R (R Z6377 u18 18) u82 82),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z330,Z3883,(R (R (R Z7507 u18 18) u82 82) u85 85),Z330⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4904,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2021,(R Z5704 u127 127),Z2021,Z2021⟩,⟨(R Z2994 u114 114),Z6584,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z559 u67 67),Z4142,Z7602,(R Z559 u67 67)⟩,⟨Z1463,Z4983,Z1463,Z1463⟩,⟨Z2189,Z5990,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6812,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z735,Z4334,Z735,Z735⟩,⟨(R u96 Z1644 96),(R Z5126 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),(R Z6205 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3515,Z7029,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z3762,(R Z7334 u85 85),Z161⟩,⟨Z1105,(R Z4618 u127 127),Z1105,Z1105⟩,⟨(R Z1922 u117 117),(R Z5416 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6420,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z360,Z4012,(R (R Z7528 u18 18) u82 82),Z360⟩,⟨Z1363,Z4922,Z1363,Z1363⟩,⟨(R u112 Z2061 112),(R Z5746 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3046 u115 115) u127 127),Z6648,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4198,(R (R Z7636 u85 85) u89 89),(R (R Z617 u74 74) u108 108)⟩,⟨(R u32 Z1521 32),Z5007,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2227,(R Z6036 u74 74),Z2227,Z2227⟩,⟨Z3337,(R (R Z6887 u18 18) u82 82),Z3337,Z3337⟩⟩,⟨⟨Z763,Z4398,Z763,Z763⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5161,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2431 112),Z6257,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3559,(R Z7126 u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z247,Z3826,(R (R (R Z7400 u18 18) u82 82) u89 89),Z247⟩,⟨(R Z1173 u55 55),(R Z4720 u127 127),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1957,(R Z5480 u127 127),Z1957,Z1957⟩,⟨(R Z2865 u55 55),(R Z6482 u85 85),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z405,Z4062,(R (R Z7550 u18 18) u82 82),Z405⟩,⟨Z1395,Z4938,Z1395,Z1395⟩,⟨Z2112,(R Z5837 u127 127),Z2112,Z2112⟩,⟨(R Z3099 u108 108),Z6735,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z653,Z4242,(R Z7692 u89 89),Z653⟩,⟨(R u96 Z1559 96),Z5045,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),Z6096,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3428,Z6940,Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4454,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5213,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2468 48),Z6320,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3619,(R (R (R Z7205 u18 18) u74 74) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3861,(R (R (R Z7489 u18 18) u82 82) u85 85),(R Z294 u66 66)⟩,⟨(R u32 Z1216 32),Z4768,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1992,Z5603,Z1992,Z1992⟩,⟨Z2958,Z6541,Z2958,Z2958⟩⟩,⟨⟨Z519,Z4094,(R Z7578 u89 89),Z519⟩,⟨(R u32 Z1424 32),Z4957,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,(R Z5872 u127 127),Z2141,Z2141⟩,⟨(R Z3180 u61 61),(R (R (R Z6794 u18 18) u82 82) u85 85),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨Z677,Z4286,Z677,Z677⟩,⟨(R u96 Z1601 96),Z5069,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,Z6149,Z2332,Z2332⟩,⟨Z3455,Z6961,Z3455,Z3455⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4506,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1830,Z5260,Z1830,Z1830⟩,⟨Z2646,(R (R (R Z6358 u18 18) u82 82) u89 89),Z2646,Z2646⟩,⟨Z3666,(R (R Z7228 u74 74) u85 85),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3719,(R (R Z7315 u18 18) u82 82),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1040,Z4574,Z1040,Z1040⟩,⟨Z1871,Z5305,Z1871,Z1871⟩,⟨Z2748,(R (R Z6381 u18 18) u82 82),Z2748,Z2748⟩⟩,⟨⟨Z340,Z3974,(R (R (R Z7513 u18 18) u82 82) u89 89),Z340⟩,⟨Z1317,Z4908,Z1317,Z1317⟩,⟨Z2030,Z5709,Z2030,Z2030⟩,⟨Z2999,Z6601,Z2999,Z2999⟩⟩,⟨⟨(R Z564 u67 67),Z4158,Z7607,(R Z564 u67 67)⟩,⟨Z1474,Z4988,Z1474,Z1474⟩,⟨Z2198,Z6000,Z2198,Z2198⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6823 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z739,Z4354,Z739,Z739⟩,⟨(R u96 Z1648 96),(R Z5137 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),(R Z6216 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3522,(R (R Z7082 u18 18) u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z187,Z3767,(R Z7344 u89 89),Z187⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z4646 u127 127),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1927,Z5450,Z1927,Z1927⟩,⟨(R Z2786 u114 114),Z6440,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z378,Z4026,(R (R Z7533 u18 18) u82 82),Z378⟩,⟨Z1371,Z4926,Z1371,Z1371⟩,⟨(R u112 Z2070 112),Z5759,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3052,Z6680,Z3052,Z3052⟩⟩,⟨⟨Z628,Z4206,(R Z7645 u85 85),Z628⟩,⟨(R u32 Z1531 32),Z5013,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2231,(R (R Z6046 u18 18) u82 82),Z2231,Z2231⟩,⟨Z3385,(R (R Z6906 u74 74) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z768,(R Z4418 u127 127),Z768,Z768⟩,⟨Z1723,(R Z5177 u127 127),Z1723,Z1723⟩,⟨(R Z2453 u127 127),Z6276,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3566,(R (R (R Z7174 u18 18) u74 74) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z262,Z3830,(R (R Z7404 u18 18) u82 82),Z262⟩,⟨Z1191,Z4733,Z1191,Z1191⟩,⟨Z1966,(R Z5498 u127 127),Z1966,Z1966⟩,⟨(R u119 Z2870 119),(R Z6500 u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4070,(R (R Z7558 u18 18) u82 82),(R (R Z455 u74 74) u89 89)⟩,⟨Z1406,Z4942,Z1406,Z1406⟩,⟨Z2121,(R Z5849 u127 127),Z2121,Z2121⟩,⟨(R u125 Z3137 125),(R (R Z6752 u74 74) u85 85),(R u125 Z3137 125),(R u125 Z3137 125)⟩⟩,⟨⟨Z658,Z4258,(R Z7710 u89 89),Z658⟩,⟨(R u32 Z1573 32),(R Z5055 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2255 48),Z6112,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3434,(R (R (R Z6947 u18 18) u82 82) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4468 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z5225,Z1796,Z1796⟩,⟨(R u112 Z2475 112),Z6332,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3644,(R (R (R Z7209 u18 18) u74 74) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3866,(R (R Z7493 u18 18) u82 82),(R Z299 u66 66)⟩,⟨(R u96 Z1229 96),Z4795,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2006 119),(R Z5649 u127 127),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6549,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4104,(R Z7582 u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z4967,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2146,Z5930,Z2146,Z2146⟩,⟨(R u125 Z3189 125),(R (R Z6798 u18 18) u82 82),(R u125 Z3189 125),(R u125 Z3189 125)⟩⟩,⟨⟨Z690,Z4298,Z690,Z690⟩,⟨(R u32 Z1629 32),Z5077,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u125 Z2337 125),(R Z6176 u74 74),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3463,Z6969,Z3463,Z3463⟩⟩,⟨⟨Z1008,Z4516,Z1008,Z1008⟩,⟨Z1844,Z5265,Z1844,Z1844⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6363 u18 18) u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3675,(R (R Z7235 u74 74) u85 85),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),Z3737,(R Z7321 u89 89),(R (R u2 Z61 2) u18 18)⟩,⟨Z1051,(R Z4588 u127 127),Z1051,Z1051⟩,⟨(R (R Z1896 u5 5) u33 33),Z5323,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2755 u50 50),(R (R Z6392 u18 18) u82 82),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z349 u67 67),Z3984,(R (R (R Z7517 u18 18) u82 82) u89 89),(R Z349 u67 67)⟩,⟨(R Z1333 u18 18),Z4912,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u48 Z2039 48),Z5720,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,Z6612,Z3018,Z3018⟩⟩,⟨⟨Z588,Z4172,Z7613,Z588⟩,⟨(R Z1488 u61 61),Z4994,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨Z2204,Z6008,Z2204,Z2204⟩,⟨Z3322,Z6842,Z3322,Z3322⟩⟩,⟨⟨Z743,Z4370,Z743,Z743⟩,⟨(R u96 Z1652 96),Z5143,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),(R Z6226 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3531,(R (R Z7086 u18 18) u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3774,(R Z7351 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4666,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1932,Z5459,Z1932,Z1932⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z6454 u85 85),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z385,Z4042,(R (R Z7539 u18 18) u82 82),Z385⟩,⟨Z1375,Z4930,Z1375,Z1375⟩,⟨(R u112 Z2076 112),(R Z5788 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3068,(R Z6714 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4216,(R Z7660 u85 85),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5018,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2235,Z6062,Z2235,Z2235⟩,⟨Z3393,(R Z6910 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z772,Z4432,Z772,Z772⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5186 u127 127),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2460 48),(R (R Z6294 u18 18) u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3591,(R Z7181 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z276,Z3847,(R (R Z7409 u18 18) u82 82),Z276⟩,⟨(R Z1195 u85 85),Z4737,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1974 u110 110),(R Z5505 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2892,(R Z6512 u89 89),Z2892,Z2892⟩⟩,⟨⟨(R u2 Z473 2),Z4078,(R Z7568 u85 85),(R u2 Z473 2)⟩,⟨(R Z1410 u89 89),Z4946,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2131,Z5860,Z2131,Z2131⟩,⟨(R (R u125 (R Z3153 u117 117) 125) u127 127),(R (R Z6765 u18 18) u82 82),(R (R u125 (R Z3153 u117 117) 125) u127 127),(R (R u125 (R Z3153 u117 117) 125) u127 127)⟩⟩,⟨⟨Z665,Z4268,Z7736,Z665⟩,⟨(R u32 Z1577 32),Z5059,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2295,(R (R Z6116 u18 18) u82 82),Z2295,Z2295⟩,⟨Z3443,(R (R Z6951 u18 18) u82 82),Z3443,Z3443⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4478,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5242,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 (R (R Z2487 u108 108) u110 110) 112),(R (R Z6350 u18 18) u82 82),(R u112 (R (R Z2487 u108 108) u110 110) 112),(R u112 (R (R Z2487 u108 108) u110 110) 112)⟩,⟨Z3651,(R (R Z7215 u74 74) u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z310,Z3875,(R (R Z7498 u18 18) u82 82),Z310⟩,⟨(R u96 Z1238 96),(R Z4848 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2013 119),(R Z5671 u127 127),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2973,Z6560,Z2973,Z2973⟩⟩,⟨⟨Z541,Z4116,Z7590,Z541⟩,⟨(R u96 Z1445 96),Z4972,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2159,Z5955,Z2159,Z2159⟩,⟨(R Z3210 u110 110),(R (R Z6803 u18 18) u82 82),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z695,(R Z4312 u127 127),Z695,Z695⟩,⟨(R u32 Z1633 32),Z5097,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2343 u110 110),(R Z6183 u74 74),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3500,(R Z6979 u85 85),Z3500,Z3500⟩⟩,⟨⟨(R Z1015 u18 18),Z4534,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1850,Z5272,Z1850,Z1850⟩,⟨Z2672,(R (R Z6367 u18 18) u82 82),Z2672,Z2672⟩,⟨Z3683,(R Z7255 u74 74),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3703,(R (R (R Z7308 u18 18) u82 82) u85 85),(R u65 Z29 65)⟩,⟨Z1025,Z4556,Z1025,Z1025⟩,⟨Z1860,Z5292,Z1860,Z1860⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6373 u18 18) u82 82),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3880,(R (R (R Z7504 u18 18) u82 82) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z4899,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,Z5696,Z2018,Z2018⟩,⟨Z2988,Z6576,Z2988,Z2988⟩⟩,⟨⟨Z550,Z4130,Z7598,Z550⟩,⟨(R u96 Z1456 96),(R Z4978 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R Z5974 u18 18) u82 82),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨(R Z3236 u55 55),Z6809,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z721 u110 110),Z4326,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u32 Z1639 32),Z5116,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2359 48),(R Z6194 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3509,Z7014,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z158,Z3759,Z7330,Z158⟩,⟨Z1095,Z4606,Z1095,Z1095⟩,⟨(R Z1918 u117 117),Z5413,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2775,(R Z6408 u89 89),Z2775,Z2775⟩⟩,⟨⟨Z356,Z4002,(R (R Z7524 u18 18) u82 82),Z356⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4919,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2048 48),Z5743,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3029,Z6641,Z3029,Z3029⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4190,Z7630,(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5002,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2212,Z6032,Z2212,Z2212⟩,⟨Z3331,Z6869,Z3331,Z3331⟩⟩,⟨⟨Z749,Z4386,Z749,Z749⟩,⟨(R u96 Z1657 96),Z5152,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),(R Z6248 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3553,(R (R Z7092 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3810,Z7395,(R u65 Z231 65)⟩,⟨Z1159,(R Z4706 u127 127),Z1159,Z1159⟩,⟨Z1951,Z5477,Z1951,Z1951⟩,⟨Z2856,(R Z6468 u85 85),Z2856,Z2856⟩⟩,⟨⟨Z395,Z4056,(R (R Z7546 u18 18) u82 82),Z395⟩,⟨Z1380,Z4935,Z1380,Z1380⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5814,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3082,Z6725,Z3082,Z3082⟩⟩,⟨⟨Z650,Z4230,(R Z7689 u89 89),Z650⟩,⟨(R u96 Z1556 96),Z5034,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2240 u108 108),Z6084,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3424,Z6933,Z3424,Z3424⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4444,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5197,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2465 48),Z6313,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3616,(R (R (R Z7202 u18 18) u74 74) u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z288,Z3857,(R Z7442 u89 89),Z288⟩,⟨(R u32 Z1210 32),Z4757,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1981,(R Z5597 u127 127),Z1981,Z1981⟩,⟨(R u113 Z2933 113),Z6534,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u2 Z479 2),Z4088,(R Z7573 u85 85),(R u2 Z479 2)⟩,⟨(R u32 Z1418 32),(R Z4951 u127 127),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2138,Z5869,Z2138,Z2138⟩,⟨Z3175,Z6780,Z3175,Z3175⟩⟩,⟨⟨Z670,Z4278,Z7835,Z670⟩,⟨(R u32 Z1582 32),Z5065,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,Z6133,Z2313,Z2313⟩,⟨Z3451,(R (R Z6957 u18 18) u82 82),Z3451,Z3451⟩⟩,⟨⟨Z967,Z4494,Z967,Z967⟩,⟨Z1824,(R Z5257 u127 127),Z1824,Z1824⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R Z6355 u18 18) u82 82) u85 85),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3660,(R Z7220 u74 74),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3708,(R (R Z7312 u18 18) u82 82),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1037 u82 82),Z4566,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1867,Z5301,Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R (R Z6378 u18 18) u82 82),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z334,Z3884,(R (R (R Z7509 u18 18) u82 82) u85 85),Z334⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4905,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2022 119),Z5705,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2996 u114 114),Z6590,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z560 u67 67),Z4146,Z7603,(R Z560 u67 67)⟩,⟨Z1466,Z4984,Z1466,Z1466⟩,⟨Z2192,Z5992,Z2192,Z2192⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6813,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z736,Z4338,Z736,Z736⟩,⟨(R u96 Z1645 96),Z5127,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),(R Z6206 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3517,(R (R (R Z7039 u18 18) u74 74) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z184,Z3763,(R Z7336 u85 85),Z184⟩,⟨(R Z1121 u18 18),Z4626,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R Z1923 u117 117),(R Z5417 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2782 u114 114) u117 117),Z6422,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z366,Z4014,(R (R Z7529 u18 18) u82 82),Z366⟩,⟨Z1364,Z4923,Z1364,Z1364⟩,⟨(R u112 Z2064 112),(R Z5749 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3047 u115 115) u127 127),Z6656,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z618,Z4200,(R (R Z7637 u85 85) u89 89),Z618⟩,⟨(R u32 Z1522 32),Z5009,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2228,Z6040,Z2228,Z2228⟩,⟨Z3339,(R (R (R Z6903 u18 18) u74 74) u82 82),Z3339,Z3339⟩⟩,⟨⟨Z764,Z4406,Z764,Z764⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5163,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2432 112),Z6261,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3560,Z7134,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3827,(R (R Z7401 u18 18) u82 82),(R u2 Z258 2)⟩,⟨Z1180,(R Z4726 u127 127),Z1180,Z1180⟩,⟨Z1960,(R Z5487 u127 127),Z1960,Z1960⟩,⟨Z2866,(R Z6484 u85 85),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z443 65),Z4064,(R (R Z7552 u18 18) u82 82),(R u65 Z443 65)⟩,⟨Z1403,Z4939,Z1403,Z1403⟩,⟨Z2113,Z5840,Z2113,Z2113⟩,⟨(R Z3101 u108 108),Z6738,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z654,Z4246,(R Z7698 u89 89),Z654⟩,⟨(R u96 Z1560 96),(R Z5046 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),(R Z6104 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3430,Z6943,Z3430,Z3430⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4458,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5217,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6322,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3620,(R (R (R Z7206 u18 18) u74 74) u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3862,(R (R (R Z7490 u18 18) u82 82) u89 89),(R Z295 u66 66)⟩,⟨(R u32 Z1218 32),Z4773,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1995,Z5632,Z1995,Z1995⟩,⟨Z2959,Z6542,Z2959,Z2959⟩⟩,⟨⟨Z522,Z4098,(R Z7579 u89 89),Z522⟩,⟨(R u32 Z1425 32),Z4962,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2142,Z5879,Z2142,Z2142⟩,⟨(R Z3181 u61 61),(R (R (R Z6795 u18 18) u82 82) u89 89),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z678,Z4288,Z678,Z678⟩,⟨(R u96 Z1603 96),Z5070,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u125 Z2333 125),Z6160,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3456,Z6964,Z3456,Z3456⟩⟩,⟨⟨Z989,(R Z4510 u127 127),Z989,Z989⟩,⟨Z1834,Z5262,Z1834,Z1834⟩,⟨Z2647,(R (R (R Z6359 u18 18) u82 82) u89 89),Z2647,Z2647⟩,⟨Z3668,(R (R Z7229 u74 74) u85 85),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3722,(R (R Z7317 u18 18) u82 82),(R u2 (R u1 Z40 1) 2)⟩,⟨(R Z1041 u82 82),Z4578,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1873,(R Z5306 u127 127),Z1873,Z1873⟩,⟨Z2749,(R (R Z6384 u18 18) u82 82),Z2749,Z2749⟩⟩,⟨⟨Z346,Z3976,(R (R (R Z7514 u18 18) u82 82) u89 89),Z346⟩,⟨(R Z1328 u18 18),Z4909,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u48 Z2032 48),Z5710,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3005,Z6604,Z3005,Z3005⟩⟩,⟨⟨Z565,Z4162,Z7609,Z565⟩,⟨Z1477,(R Z4990 u127 127),Z1477,Z1477⟩,⟨Z2201,Z6002,Z2201,Z2201⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6826 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z740,Z4358,Z740,Z740⟩,⟨(R u96 Z1649 96),Z5138,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),(R Z6221 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3524,(R (R (R Z7083 u18 18) u82 82) u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3769,(R Z7345 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4650,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1929,Z5451,Z1929,Z1929⟩,⟨(R u119 Z2823 119),Z6444,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z379,Z4030,(R (R Z7534 u18 18) u82 82),Z379⟩,⟨Z1372,Z4927,Z1372,Z1372⟩,⟨(R u112 Z2071 112),Z5771,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3054,Z6684,Z3054,Z3054⟩⟩,⟨⟨Z634,Z4210,(R Z7649 u85 85),Z634⟩,⟨(R u32 Z1532 32),Z5015,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2232,(R (R Z6048 u18 18) u82 82),Z2232,Z2232⟩,⟨Z3386,(R Z6907 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z769,Z4422,Z769,Z769⟩,⟨(R u2 Z1725 2),Z5183,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2456 48),Z6284,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3572,(R Z7175 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z263,Z3831,(R (R Z7405 u18 18) u82 82),Z263⟩,⟨(R u119 Z1192 119),Z4734,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1969,Z5499,Z1969,Z1969⟩,⟨(R u119 Z2872 119),(R Z6501 u89 89),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u2 Z470 2),Z4072,(R (R Z7559 u18 18) u82 82),(R u2 Z470 2)⟩,⟨(R Z1407 u89 89),Z4943,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2122,(R Z5852 u127 127),Z2122,Z2122⟩,⟨(R u125 Z3138 125),(R (R Z6753 u74 74) u89 89),(R u125 Z3138 125),(R u125 Z3138 125)⟩⟩,⟨⟨Z659,Z4262,(R Z7716 u89 89),Z659⟩,⟨(R u32 Z1574 32),(R Z5056 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2259 48),(R (R Z6113 u18 18) u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3436,(R (R (R Z6948 u18 18) u82 82) u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4470,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u115 115),Z5226,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2476 112),Z6338,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3645,(R (R (R Z7210 u18 18) u74 74) u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z300,Z3868,(R (R Z7494 u18 18) u82 82),Z300⟩,⟨(R u96 Z1232 96),Z4804,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2007,(R Z5652 u127 127),Z2007,Z2007⟩,⟨(R (R Z2968 u50 50) u57 57),Z6552,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4106,(R Z7586 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z4968,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2155,Z5934,Z2155,Z2155⟩,⟨(R u125 Z3191 125),(R (R Z6799 u18 18) u82 82),(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨Z692,Z4302,Z692,Z692⟩,⟨(R u32 Z1630 32),Z5083,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u125 Z2338 125),(R (R (R Z6177 u18 18) u74 74) u82 82),(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3464,(R (R Z6971 u85 85) u89 89),Z3464,Z3464⟩⟩,⟨⟨(R Z1010 u18 18),Z4518,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1845,Z5266,Z1845,Z1845⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6364 u18 18) u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3677,(R (R Z7236 u74 74) u85 85),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3739,Z7322,Z141⟩,⟨(R (R Z1063 u5 5) u17 17),Z4590,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5357,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2756 u50 50),(R (R Z6393 u18 18) u82 82),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z351 u67 67),Z3986,(R (R (R Z7519 u18 18) u82 82) u89 89),(R Z351 u67 67)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4913,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2041 48),Z5721,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6620,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z4174,Z7615,Z590⟩,⟨(R Z1489 u61 61),Z4996,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2205,Z6012,Z2205,Z2205⟩,⟨Z3324,Z6850,Z3324,Z3324⟩⟩,⟨⟨Z745,Z4374,Z745,Z745⟩,⟨(R u96 Z1653 96),Z5144,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),(R Z6227 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3533,(R (R Z7087 u18 18) u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3793,Z7353,(R Z193 u66 66)⟩,⟨(R Z1147 u82 82),(R Z4670 u127 127),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1933,Z5464,Z1933,Z1933⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),(R Z6456 u85 85),(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩⟩,⟨⟨Z386,(R Z4046 u127 127),(R (R Z7540 u18 18) u82 82),Z386⟩,⟨Z1376,Z4931,Z1376,Z1376⟩,⟨Z2083,Z5807,Z2083,Z2083⟩,⟨Z3075,(R (R Z6717 u18 18) u82 82),Z3075,Z3075⟩⟩,⟨⟨Z645,Z4218,(R Z7670 u85 85),Z645⟩,⟨(R u96 Z1546 96),Z5019,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2236 u108 108),Z6064,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3394,(R Z6911 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z773,Z4434,Z773,Z773⟩,⟨Z1749,(R Z5189 u127 127),Z1749,Z1749⟩,⟨(R u48 Z2461 48),(R (R Z6295 u18 18) u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3595,(R Z7186 u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z277,Z3852,Z7413,Z277⟩,⟨Z1201,Z4740,Z1201,Z1201⟩,⟨(R Z1975 u110 110),(R Z5508 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2921 113),(R Z6516 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u2 Z474 2),Z4080,(R Z7569 u85 85),(R u2 Z474 2)⟩,⟨Z1411,Z4947,Z1411,Z1411⟩,⟨Z2133,(R Z5862 u127 127),Z2133,Z2133⟩,⟨(R (R u125 (R Z3155 u117 117) 125) u127 127),Z6766,(R (R u125 (R Z3155 u117 117) 125) u127 127),(R (R u125 (R Z3155 u117 117) 125) u127 127)⟩⟩,⟨⟨Z666,Z4270,Z7754,Z666⟩,⟨(R u32 Z1578 32),Z5061,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2300,Z6120,Z2300,Z2300⟩,⟨Z3445,(R (R Z6952 u18 18) u82 82),Z3445,Z3445⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4482,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1818,Z5247,Z1818,Z1818⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6351 u18 18) u82 82),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3653,(R (R Z7216 u74 74) u89 89),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z320,Z3876,(R (R Z7499 u18 18) u82 82),Z320⟩,⟨(R u96 Z1241 96),Z4849,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,(R Z5679 u127 127),Z2014,Z2014⟩,⟨Z2978,Z6564,Z2978,Z2978⟩⟩,⟨⟨Z542,(R Z4118 u127 127),Z7592,Z542⟩,⟨(R u96 Z1446 96),Z4973,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2162,Z5956,Z2162,Z2162⟩,⟨(R (R Z3232 u55 55) u61 61),(R (R Z6804 u18 18) u82 82),(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨Z697,Z4314,Z697,Z697⟩,⟨(R u32 Z1634 32),Z5098,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2349 48),(R (R Z6188 u74 74) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3503,(R Z6980 u85 85),Z3503,Z3503⟩⟩,⟨⟨Z1021,Z4536,Z1021,Z1021⟩,⟨Z1851,(R Z5276 u127 127),Z1851,Z1851⟩,⟨Z2673,(R (R Z6368 u18 18) u82 82),Z2673,Z2673⟩,⟨Z3684,(R Z7260 u74 74),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3704,(R (R (R Z7309 u18 18) u82 82) u89 89),(R u65 Z30 65)⟩,⟨Z1034,Z4558,Z1034,Z1034⟩,⟨Z1863,Z5293,Z1863,Z1863⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6374 u18 18) u82 82),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z328,Z3881,(R (R (R Z7505 u18 18) u82 82) u85 85),Z328⟩,⟨Z1255,(R Z4900 u127 127),Z1255,Z1255⟩,⟨(R u119 Z2019 119),(R Z5697 u127 127),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2991,Z6578,Z2991,Z2991⟩⟩,⟨⟨Z551,Z4134,Z7599,Z551⟩,⟨(R u96 Z1457 96),Z4979,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z5976 u18 18) u82 82),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3264,Z6810,Z3264,Z3264⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4330,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1642 32),Z5120,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),(R Z6196 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3510,Z7017,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R (R Z7332 u85 85) u89 89),Z159⟩,⟨Z1099,Z4610,Z1099,Z1099⟩,⟨Z1919,(R Z5414 u127 127),Z1919,Z1919⟩,⟨Z2776,Z6413,Z2776,Z2776⟩⟩,⟨⟨Z357,Z4006,(R (R Z7525 u18 18) u82 82),Z357⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z4920 u127 127),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2050 48),Z5744,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,Z6642,Z3035,Z3035⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4194,(R (R Z7633 u85 85) u89 89),(R (R Z614 u74 74) u108 108)⟩,⟨Z1519,Z5004,Z1519,Z1519⟩,⟨Z2214,(R Z6034 u74 74),Z2214,Z2214⟩,⟨Z3333,Z6872,Z3333,Z3333⟩⟩,⟨⟨Z761,Z4390,Z761,Z761⟩,⟨(R u96 Z1658 96),(R Z5156 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),(R Z6252 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3555,(R (R Z7093 u18 18) u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3813,(R (R Z7398 u18 18) u82 82),(R u65 Z233 65)⟩,⟨Z1160,Z4710,Z1160,Z1160⟩,⟨Z1954,Z5478,Z1954,Z1954⟩,⟨(R Z2862 u55 55),(R Z6472 u85 85),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z403,Z4058,(R (R Z7547 u18 18) u82 82),Z403⟩,⟨Z1385,(R Z4936 u127 127),Z1385,Z1385⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5816 u127 127),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3087,Z6726,Z3087,Z3087⟩⟩,⟨⟨Z651,Z4234,(R Z7690 u89 89),Z651⟩,⟨(R u96 Z1557 96),(R Z5035 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),Z6090,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3425,(R Z6934 u85 85),Z3425,Z3425⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4446,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5203,Z1765,Z1765⟩,⟨(R u48 Z2466 48),Z6316,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3617,(R (R (R (R Z7203 u18 18) u74 74) u82 82) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z289,Z3859,Z7459,Z289⟩,⟨(R u32 Z1212 32),Z4763,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1984,Z5598,Z1984,Z1984⟩,⟨(R u125 (R u113 Z2936 113) 125),Z6536,(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩⟩,⟨⟨Z512,Z4090,(R Z7575 u85 85),Z512⟩,⟨(R u32 Z1419 32),Z4952,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2139,(R Z5870 u127 127),Z2139,Z2139⟩,⟨Z3176,Z6787,Z3176,Z3176⟩⟩,⟨⟨Z671,Z4280,Z671,Z671⟩,⟨(R u96 Z1599 96),Z5067,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2318 u61 61),Z6137,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3452,(R Z6959 u85 85),Z3452,Z3452⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4498,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1826,Z5258,Z1826,Z1826⟩,⟨Z2628,(R (R (R Z6356 u18 18) u82 82) u85 85),Z2628,Z2628⟩,⟨Z3663,(R Z7222 u74 74),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3710,(R (R Z7313 u18 18) u82 82),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1038 u82 82),Z4568,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1869 u108 108),Z5303,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2700 49),(R (R Z6379 u18 18) u82 82),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z335,Z3885,(R (R (R Z7510 u18 18) u82 82) u85 85),Z335⟩,⟨Z1307,Z4906,Z1307,Z1307⟩,⟨(R u119 Z2023 119),(R Z5706 u127 127),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2997 u114 114),Z6592,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z562 u67 67),Z4150,Z7605,(R Z562 u67 67)⟩,⟨Z1471,Z4985,Z1471,Z1471⟩,⟨Z2193,Z5994,Z2193,Z2193⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6815,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z737,Z4342,Z737,Z737⟩,⟨(R u96 Z1646 96),Z5132,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R Z6208 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3519,(R Z7057 u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z185,Z3764,(R Z7341 u85 85),Z185⟩,⟨Z1137,Z4634,Z1137,Z1137⟩,⟨Z1924,Z5432,Z1924,Z1924⟩,⟨(R (R Z2783 u114 114) u117 117),Z6429,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z374,Z4016,(R (R Z7531 u18 18) u82 82),Z374⟩,⟨Z1368,Z4924,Z1368,Z1368⟩,⟨(R u112 Z2065 112),(R Z5752 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3050 u115 115) u127 127),Z6664,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z621,Z4202,(R (R Z7641 u85 85) u89 89),Z621⟩,⟨(R u32 Z1523 32),Z5010,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2229,Z6041,Z2229,Z2229⟩,⟨Z3341,(R Z6904 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z765,Z4410,Z765,Z765⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5167,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2434 112),Z6264,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3561,Z7143,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3828,(R (R Z7402 u18 18) u82 82),(R u2 Z259 2)⟩,⟨(R u119 Z1181 119),(R Z4730 u127 127),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1962,(R Z5493 u127 127),Z1962,Z1962⟩,⟨(R u119 Z2867 119),(R Z6488 u85 85),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4066,(R (R Z7554 u18 18) u82 82),(R u65 Z447 65)⟩,⟨Z1404,Z4940,Z1404,Z1404⟩,⟨Z2116,(R Z5846 u127 127),Z2116,Z2116⟩,⟨(R Z3103 u108 108),(R (R (R Z6750 u18 18) u74 74) u82 82),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z656,(R Z4250 u127 127),(R Z7699 u89 89),Z656⟩,⟨(R u96 Z1561 96),(R Z5050 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2253 48),Z6105,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3432,Z6944,Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4462,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5221 u127 127),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6324,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3632,(R (R (R Z7207 u18 18) u74 74) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3863,(R (R Z7491 u18 18) u82 82),(R Z296 u66 66)⟩,⟨(R u32 Z1219 32),Z4779,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2001 u55 55),Z5635,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2962,Z6546,Z2962,Z2962⟩⟩,⟨⟨Z531,Z4100,(R Z7580 u89 89),Z531⟩,⟨(R u32 Z1426 32),(R Z4965 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2144,Z5914,Z2144,Z2144⟩,⟨(R Z3182 u61 61),(R (R Z6796 u18 18) u82 82),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z679,Z4290,Z679,Z679⟩,⟨(R u96 Z1604 96),Z5071,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2334,(R Z6172 u74 74),Z2334,Z2334⟩,⟨Z3460,Z6965,Z3460,Z3460⟩⟩,⟨⟨Z997,(R Z4512 u127 127),Z997,Z997⟩,⟨Z1840,Z5263,Z1840,Z1840⟩,⟨Z2648,(R (R Z6361 u18 18) u82 82),Z2648,Z2648⟩,⟨Z3670,(R (R Z7231 u74 74) u85 85),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3733,(R (R Z7318 u18 18) u82 82),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1044,Z4582,Z1044,Z1044⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5309 u127 127),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2750,(R (R Z6389 u18 18) u82 82),Z2750,Z2750⟩⟩,⟨⟨(R Z347 u67 67),Z3978,(R (R (R Z7515 u18 18) u82 82) u89 89),(R Z347 u67 67)⟩,⟨(R Z1329 u18 18),Z4910,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u48 Z2035 48),Z5712,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3006,Z6608,Z3006,Z3006⟩⟩,⟨⟨Z567,Z4166,Z7610,Z567⟩,⟨Z1478,Z4991,Z1478,Z1478⟩,⟨Z2202,Z6004,Z2202,Z2202⟩,⟨Z3318,(R Z6833 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z741,Z4362,Z741,Z741⟩,⟨(R u96 Z1650 96),Z5139,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),(R Z6222 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3525,(R (R (R Z7084 u18 18) u82 82) u89 89),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3771,(R Z7346 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4662,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1930,(R Z5453 u127 127),Z1930,Z1930⟩,⟨(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127),(R (R Z6450 u85 85) u89 89),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127)⟩⟩,⟨⟨Z380,Z4034,(R (R Z7536 u18 18) u82 82),Z380⟩,⟨Z1373,Z4928,Z1373,Z1373⟩,⟨(R u112 Z2073 112),Z5784,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3060,Z6702,Z3060,Z3060⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4212,(R Z7653 u85 85),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5016,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2233,(R Z6056 u85 85),Z2233,Z2233⟩,⟨Z3388,(R Z6908 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z770,Z4426,Z770,Z770⟩,⟨(R u2 Z1727 2),Z5184,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2457 48),Z6288,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3579,(R (R Z7176 u74 74) u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z267,Z3832,(R (R Z7406 u18 18) u82 82),Z267⟩,⟨(R u119 Z1193 119),Z4735,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1971 u110 110),Z5501,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u119 Z2873 119),(R Z6504 u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z471,Z4074,(R (R Z7564 u18 18) u82 82),Z471⟩,⟨(R Z1408 u89 89),Z4944,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2128,Z5857,Z2128,Z2128⟩,⟨(R u125 Z3141 125),(R Z6754 u74 74),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z660,Z4264,(R Z7718 u89 89),Z660⟩,⟨(R u32 Z1575 32),Z5057,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2260 48),(R (R Z6114 u18 18) u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3437,(R (R Z6949 u18 18) u82 82),Z3437,Z3437⟩⟩,⟨⟨Z936,Z4474,Z936,Z936⟩,⟨(R (R Z1814 u67 67) u115 115),Z5233,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2484 112),Z6344,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3647,(R (R (R Z7212 u18 18) u74 74) u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z308,Z3873,(R (R Z7495 u18 18) u82 82),Z308⟩,⟨(R u96 Z1235 96),Z4809,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2009 119),Z5658,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6557,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4110,Z7588,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z4969,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2156,Z5943,Z2156,Z2156⟩,⟨(R u125 Z3193 125),(R (R Z6800 u18 18) u82 82),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z693,Z4306,Z693,Z693⟩,⟨(R u32 Z1631 32),Z5091,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u125 Z2340 125),(R (R (R Z6178 u18 18) u74 74) u82 82),(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3465,(R Z6975 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R Z1011 u18 18),Z4522,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1847,(R Z5267 u127 127),Z1847,Z1847⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6365 u18 18) u82 82),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3680,(R (R Z7238 u74 74) u89 89),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3741,Z7323,(R u2 Z152 2)⟩,⟨(R (R Z1065 u5 5) u17 17),Z4594,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1899,(R Z5362 u127 127),Z1899,Z1899⟩,⟨(R Z2757 u50 50),(R (R Z6394 u18 18) u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z352 u67 67),Z3990,(R (R (R Z7520 u18 18) u82 82) u89 89),(R Z352 u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4914,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2044 48),Z5723,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6624,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z591,Z4178,Z7616,Z591⟩,⟨(R Z1490 u61 61),Z4999,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨Z2206,Z6018,Z2206,Z2206⟩,⟨Z3326,Z6857,Z3326,Z3326⟩⟩,⟨⟨Z746,Z4378,Z746,Z746⟩,⟨(R u96 Z1654 96),Z5145,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),(R Z6228 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3534,(R (R Z7088 u18 18) u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3794,Z7364,(R u65 Z221 65)⟩,⟨Z1148,Z4682,Z1148,Z1148⟩,⟨Z1934,(R Z5472 u127 127),Z1934,Z1934⟩,⟨(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127),(R Z6460 u85 85),(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127),(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127)⟩⟩,⟨⟨Z389,Z4050,(R (R Z7541 u18 18) u82 82),Z389⟩,⟨Z1377,Z4932,Z1377,Z1377⟩,⟨Z2084,Z5809,Z2084,Z2084⟩,⟨Z3077,Z6718,Z3077,Z3077⟩⟩,⟨⟨Z646,Z4222,(R Z7671 u85 85),Z646⟩,⟨(R u96 Z1547 96),(R Z5020 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2237 u108 108),Z6068,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3395,(R Z6912 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z774,Z4436,Z774,Z774⟩,⟨(R Z1759 u114 114),(R Z5192 u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2462 48),(R (R Z6296 u18 18) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3613,(R (R (R Z7188 u18 18) u74 74) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z282,Z3854,Z7416,Z282⟩,⟨(R u32 Z1203 32),Z4749,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1976 u110 110),Z5537,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u125 (R u113 Z2924 113) 125),(R Z6524 u89 89),(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩⟩,⟨⟨Z475,Z4082,(R Z7570 u85 85),Z475⟩,⟨(R Z1412 u89 89),Z4948,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2134,Z5864,Z2134,Z2134⟩,⟨(R u125 (R Z3156 u117 117) 125),Z6770,(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩⟩,⟨⟨Z667,Z4272,Z7766,Z667⟩,⟨(R u32 Z1579 32),Z5062,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2304,Z6129,Z2304,Z2304⟩,⟨Z3446,(R (R Z6953 u18 18) u82 82),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4486,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z5248,Z1820,Z1820⟩,⟨(R u113 Z2518 113),(R (R Z6352 u18 18) u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3654,(R Z7217 u74 74),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3877,(R (R (R (R Z7501 u18 18) u82 82) u85 85) u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),Z4854,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2015 119),(R Z5686 u127 127),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2979,Z6569,Z2979,Z2979⟩⟩,⟨⟨Z544,Z4122,Z7594,Z544⟩,⟨(R u96 Z1450 96),Z4974,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,(R Z5964 u74 74),Z2170,Z2170⟩,⟨(R (R Z3233 u55 55) u61 61),(R Z6806 u85 85),(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨Z705,Z4318,Z705,Z705⟩,⟨(R u32 Z1636 32),Z5100,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3505,(R Z6985 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z1022,Z4542,Z1022,Z1022⟩,⟨Z1854,Z5280,Z1854,Z1854⟩,⟨Z2674,(R (R Z6369 u18 18) u82 82),Z2674,Z2674⟩,⟨Z3697,(R (R Z7293 u18 18) u82 82),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3706,(R (R Z7310 u18 18) u82 82),(R u65 Z31 65)⟩,⟨Z1035,Z4562,Z1035,Z1035⟩,⟨(R Z1865 u108 108),(R Z5297 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2680 u114 114),(R (R Z6375 u18 18) u82 82),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z329,Z3882,(R (R (R Z7506 u18 18) u82 82) u85 85),Z329⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z4903 u127 127),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2020 119),Z5702,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2993 u114 114),Z6580,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z557,Z4138,Z7600,Z557⟩,⟨(R u96 Z1458 96),Z4981,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z5984 u85 85),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6811,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z724,Z4332,Z724,Z724⟩,⟨(R u96 Z1643 96),Z5122,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),(R Z6200 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3514,Z7022,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z160,Z3761,(R Z7333 u85 85),Z160⟩,⟨Z1104,Z4614,Z1104,Z1104⟩,⟨(R Z1920 u117 117),Z5415,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2780,Z6417,Z2780,Z2780⟩⟩,⟨⟨Z359,Z4010,(R (R Z7526 u18 18) u82 82),Z359⟩,⟨Z1360,Z4921,Z1360,Z1360⟩,⟨(R u112 Z2058 112),Z5745,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3041,Z6644,Z3041,Z3041⟩⟩,⟨⟨(R Z616 u108 108),Z4196,(R (R Z7634 u85 85) u89 89),(R Z616 u108 108)⟩,⟨(R u32 Z1520 32),Z5006,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2226,(R Z6035 u74 74),Z2226,Z2226⟩,⟨Z3335,(R Z6884 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z762,Z4394,Z762,Z762⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2429 112),Z6256,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3557,(R Z7096 u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3823,(R (R (R Z7399 u18 18) u82 82) u85 85),(R u65 Z238 65)⟩,⟨(R Z1172 u55 55),(R Z4718 u127 127),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1956,Z5479,Z1956,Z1956⟩,⟨(R Z2864 u55 55),(R Z6476 u85 85),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z404,Z4060,(R (R Z7549 u18 18) u82 82),Z404⟩,⟨Z1394,Z4937,Z1394,Z1394⟩,⟨Z2110,(R Z5834 u127 127),Z2110,Z2110⟩,⟨Z3093,(R (R Z6734 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z652,Z4238,(R Z7691 u89 89),Z652⟩,⟨(R u96 Z1558 96),Z5044,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z6092,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3427,Z6939,Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4450,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5211,Z1770,Z1770⟩,⟨(R u48 Z2467 48),Z6317,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3618,(R (R (R (R Z7204 u18 18) u74 74) u82 82) u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z293,Z3860,Z7472,Z293⟩,⟨(R u32 Z1215 32),(R Z4767 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z5601,Z1990,Z1990⟩,⟨Z2946,Z6540,Z2946,Z2946⟩⟩,⟨⟨Z518,Z4092,(R Z7576 u85 85),Z518⟩,⟨(R u32 Z1420 32),Z4956,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2140,(R Z5871 u127 127),Z2140,Z2140⟩,⟨(R Z3179 u61 61),(R (R Z6793 u18 18) u82 82),(R Z3179 u61 61),(R Z3179 u61 61)⟩⟩,⟨⟨Z676,Z4282,Z676,Z676⟩,⟨(R u96 Z1600 96),Z5068,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2319 u61 61),Z6145,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3454,(R Z6960 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4502,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1828,Z5259,Z1828,Z1828⟩,⟨Z2645,(R (R (R Z6357 u18 18) u82 82) u89 89),Z2645,Z2645⟩,⟨Z3665,(R Z7225 u74 74),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3716,(R (R Z7314 u18 18) u82 82),(R u2 (R u1 Z37 1) 2)⟩,⟨(R Z1039 u82 82),Z4570,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1870 u108 108),Z5304,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,(R (R Z6380 u18 18) u82 82),Z2734,Z2734⟩⟩,⟨⟨Z336,Z3886,(R (R (R Z7512 u18 18) u82 82) u89 89),Z336⟩,⟨Z1314,Z4907,Z1314,Z1314⟩,⟨Z2025,(R Z5707 u127 127),Z2025,Z2025⟩,⟨(R Z2998 u114 114),Z6596,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z563 u67 67),Z4154,Z7606,(R Z563 u67 67)⟩,⟨Z1472,Z4986,Z1472,Z1472⟩,⟨Z2197,Z5996,Z2197,Z2197⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6816,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z738,Z4346,Z738,Z738⟩,⟨(R u96 Z1647 96),Z5133,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2401,(R Z6212 u74 74),Z2401,Z2401⟩,⟨Z3521,(R (R Z7068 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z186,Z3765,(R Z7343 u89 89),Z186⟩,⟨Z1141,Z4642,Z1141,Z1141⟩,⟨Z1925,Z5436,Z1925,Z1925⟩,⟨(R (R Z2785 u114 114) u117 117),Z6432,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z377,Z4018,(R (R Z7532 u18 18) u82 82),Z377⟩,⟨Z1369,Z4925,Z1369,Z1369⟩,⟨(R u112 Z2067 112),Z5757,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3051 u115 115) u127 127),Z6668,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z622,Z4204,(R Z7643 u85 85),Z622⟩,⟨(R u32 Z1530 32),(R Z5011 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2230,(R (R Z6045 u18 18) u82 82),Z2230,Z2230⟩,⟨Z3384,(R (R Z6905 u74 74) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z766,Z4414,Z766,Z766⟩,⟨Z1712,Z5173,Z1712,Z1712⟩,⟨(R u112 Z2436 112),Z6268,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3564,Z7156,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z261,Z3829,(R (R Z7403 u18 18) u82 82),Z261⟩,⟨(R u119 Z1184 119),(R Z4732 u127 127),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1963,Z5495,Z1963,Z1963⟩,⟨(R u119 Z2869 119),(R Z6497 u89 89),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u65 Z450 65),Z4068,(R (R Z7555 u18 18) u82 82),(R u65 Z450 65)⟩,⟨Z1405,Z4941,Z1405,Z1405⟩,⟨Z2119,Z5848,Z2119,Z2119⟩,⟨(R Z3104 u108 108),(R Z6751 u74 74),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z657,Z4254,(R Z7703 u89 89),Z657⟩,⟨Z1572,(R Z5053 u127 127),Z1572,Z1572⟩,⟨(R u48 Z2254 48),Z6108,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3433,(R (R Z6946 u18 18) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4466 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5224,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6328,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3642,(R (R (R Z7208 u18 18) u74 74) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3864,(R (R Z7492 u18 18) u82 82),(R Z298 u66 66)⟩,⟨(R u32 Z1221 32),(R Z4783 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2002 u55 55),Z5643,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2965,Z6548,Z2965,Z2965⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4102,(R Z7581 u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z4966,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2145,Z5922,Z2145,Z2145⟩,⟨Z3184,(R (R Z6797 u18 18) u82 82),Z3184,Z3184⟩⟩,⟨⟨Z680,Z4294,Z680,Z680⟩,⟨(R u96 Z1606 96),(R Z5072 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u125 Z2335 125),(R Z6174 u74 74),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3462,Z6966,Z3462,Z3462⟩⟩,⟨⟨Z999,Z4514,Z999,Z999⟩,⟨Z1843,Z5264,Z1843,Z1843⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6362 u18 18) u82 82),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3672,(R (R Z7233 u74 74) u85 85),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3735,(R Z7320 u85 85),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1046,(R Z4586 u127 127),Z1046,Z1046⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z5312 u127 127),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2754,(R (R Z6390 u18 18) u82 82),Z2754,Z2754⟩⟩,⟨⟨(R Z348 u67 67),Z3982,(R (R (R Z7516 u18 18) u82 82) u89 89),(R Z348 u67 67)⟩,⟨Z1330,Z4911,Z1330,Z1330⟩,⟨(R u48 Z2038 48),Z5714,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3009,Z6609,Z3009,Z3009⟩⟩,⟨⟨Z586,Z4170,Z7612,Z586⟩,⟨Z1483,Z4992,Z1483,Z1483⟩,⟨Z2203,Z6006,Z2203,Z2203⟩,⟨Z3320,(R Z6837 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z742,(R Z4366 u127 127),Z742,Z742⟩,⟨(R u96 Z1651 96),Z5141,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),(R Z6224 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3528,(R (R Z7085 u18 18) u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3773,(R Z7348 u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1145 u85 85),Z4664,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1931,Z5455,Z1931,Z1931⟩,⟨(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127),(R (R Z6452 u85 85) u89 89),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127)⟩⟩,⟨⟨Z383,Z4038,(R (R Z7537 u18 18) u82 82),Z383⟩,⟨Z1374,Z4929,Z1374,Z1374⟩,⟨(R u112 Z2074 112),(R Z5785 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3061,Z6704,Z3061,Z3061⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4214,(R Z7658 u85 85),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5017,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2234,(R Z6060 u89 89),Z2234,Z2234⟩,⟨Z3392,(R Z6909 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z771,Z4430,Z771,Z771⟩,⟨(R u2 Z1730 2),Z5185,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2458 48),(R (R Z6293 u18 18) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3589,(R Z7179 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z275,Z3842,(R (R Z7408 u18 18) u82 82),Z275⟩,⟨(R u119 Z1194 119),Z4736,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1972 u110 110),Z5504,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u119 Z2876 119),(R Z6508 u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z472,Z4076,(R (R Z7567 u85 85) u89 89),Z472⟩,⟨(R Z1409 u89 89),Z4945,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2130,(R Z5859 u127 127),Z2130,Z2130⟩,⟨(R (R u125 (R Z3152 u117 117) 125) u127 127),(R Z6755 u74 74),(R (R u125 (R Z3152 u117 117) 125) u127 127),(R (R u125 (R Z3152 u117 117) 125) u127 127)⟩⟩,⟨⟨Z663,Z4266,(R Z7730 u89 89),Z663⟩,⟨(R u32 Z1576 32),Z5058,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2261 48),(R (R Z6115 u18 18) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3439,(R (R Z6950 u18 18) u82 82),Z3439,Z3439⟩⟩,⟨⟨Z941,Z4476,Z941,Z941⟩,⟨(R (R Z1815 u67 67) u115 115),Z5240,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2485 112),(R (R Z6349 u18 18) u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3649,(R (R (R Z7213 u18 18) u74 74) u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z309,Z3874,(R (R Z7496 u18 18) u82 82),Z309⟩,⟨(R u96 Z1236 96),(R Z4812 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,Z5666,Z2010,Z2010⟩,⟨(R (R Z2971 u50 50) u57 57),Z6558,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z539,Z4114,Z7589,Z539⟩,⟨(R u96 Z1444 96),Z4971,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2158,Z5946,Z2158,Z2158⟩,⟨Z3202,(R (R Z6801 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨Z694,(R Z4310 u127 127),Z694,Z694⟩,⟨(R u32 Z1632 32),Z5093,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u125 Z2341 125),(R (R (R Z6180 u18 18) u74 74) u82 82),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3467,(R Z6976 u85 85),Z3467,Z3467⟩⟩,⟨⟨Z1014,Z4530,Z1014,Z1014⟩,⟨Z1848,Z5271,Z1848,Z1848⟩,⟨Z2671,(R (R Z6366 u18 18) u82 82),Z2671,Z2671⟩,⟨Z3682,(R (R Z7240 u74 74) u89 89),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z3756,Z7325,(R u2 Z153 2)⟩,⟨(R (R Z1067 u5 5) u17 17),Z4598,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1901,Z5368,Z1901,Z1901⟩,⟨(R Z2759 u50 50),(R Z6402 u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z353,Z3994,(R (R Z7522 u18 18) u82 82),Z353⟩,⟨(R (R Z1356 u74 74) u89 89),Z4915,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2045 48),Z5727,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6632,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z599,Z4182,Z7618,Z599⟩,⟨(R u125 Z1502 125),Z5000,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2208,Z6020,Z2208,Z2208⟩,⟨Z3328,Z6860,Z3328,Z3328⟩⟩,⟨⟨Z747,Z4382,Z747,Z747⟩,⟨(R u96 Z1655 96),Z5146,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),(R (R Z6240 u18 18) u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3536,(R (R Z7089 u18 18) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3799,Z7368,(R u65 Z225 65)⟩,⟨Z1149,Z4686,Z1149,Z1149⟩,⟨Z1937,Z5475,Z1937,Z1937⟩,⟨Z2840,(R Z6464 u85 85),Z2840,Z2840⟩⟩,⟨⟨Z391,Z4052,(R (R Z7543 u18 18) u82 82),Z391⟩,⟨Z1378,Z4933,Z1378,Z1378⟩,⟨(R (R Z2105 u9 9) u33 33),Z5811,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3078,(R Z6720 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z647,Z4226,(R Z7685 u85 85),Z647⟩,⟨(R u96 Z1548 96),Z5031,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2238 u108 108),Z6074,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3397,(R (R Z6918 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z775,Z4438,Z775,Z775⟩,⟨(R (R Z1761 u66 66) u114 114),Z5195,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2463 48),Z6298,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3614,(R Z7189 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z283,Z3855,Z7418,Z283⟩,⟨(R u32 Z1206 32),(R Z4750 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1977,(R Z5583 u127 127),Z1977,Z1977⟩,⟨(R u113 Z2927 113),(R Z6525 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u2 Z477 2),Z4084,(R Z7571 u85 85),(R u2 Z477 2)⟩,⟨Z1413,Z4949,Z1413,Z1413⟩,⟨Z2135,(R Z5865 u127 127),Z2135,Z2135⟩,⟨(R (R u125 (R Z3157 u117 117) 125) u127 127),Z6777,(R (R u125 (R Z3157 u117 117) 125) u127 127),(R (R u125 (R Z3157 u117 117) 125) u127 127)⟩⟩,⟨⟨Z668,Z4274,Z7780,Z668⟩,⟨(R u32 Z1580 32),Z5063,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2306,Z6130,Z2306,Z2306⟩,⟨Z3447,(R (R Z6954 u18 18) u82 82),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4490,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z5253,Z1821,Z1821⟩,⟨(R u113 Z2519 113),(R (R (R Z6353 u18 18) u82 82) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3656,(R Z7218 u74 74),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3878,(R (R (R Z7502 u18 18) u82 82) u85 85),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),(R Z4888 u127 127),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,(R Z5692 u127 127),Z2016,Z2016⟩,⟨Z2984,Z6572,Z2984,Z2984⟩⟩,⟨⟨Z545,Z4124,Z7595,Z545⟩,⟨(R u96 Z1451 96),Z4976,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2183 u108 108) u110 110),Z5970,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R Z3234 u61 61),(R Z6807 u89 89),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4320,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1637 32),(R Z5101 u127 127),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2351 48),(R (R Z6191 u74 74) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3506,(R Z6987 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z1023,(R Z4550 u127 127),Z1023,Z1023⟩,⟨Z1856,Z5281,Z1856,Z1856⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6370 u18 18) u82 82),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3699,Z7305,Z3699,Z3699⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36103 ok36103)
